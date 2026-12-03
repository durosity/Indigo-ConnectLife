#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import sys
import os
import indigo
import asyncio
import json
import logging
import re
import threading
import time
import traceback
from datetime import datetime

# Dependencies installed automatically by Indigo from requirements.txt
from connectlife.api import ConnectLifeApi


class Plugin(indigo.PluginBase):

    # Device type IDs grouped by capability.
    APPLIANCE_DEVICE_TYPES = frozenset({
        "connectLifeAppliance",   # washer (tested)
        "connectLifeDryer",
        "connectLifeDishwasher",
        "connectLifeWasherDryer",
        "connectLifeFridge",
        "connectLifeFreezer",
        "connectLifeWineCooler",
        "connectLifeAC",
        "connectLifeDehumidifier",
        "connectLifeAirPurifier",
        "connectLifeOven",
        "connectLifeRangeHood",
        "connectLifeWaterHeater",
        "connectLifeGeneric",
    })
    # Types the plugin author hasn't been able to test against real hardware.
    UNTESTED_DEVICE_TYPES = frozenset({
        "connectLifeDryer",
        "connectLifeDishwasher",
        "connectLifeWasherDryer",
        "connectLifeFridge",
        "connectLifeFreezer",
        "connectLifeWineCooler",
        "connectLifeAC",
        "connectLifeDehumidifier",
        "connectLifeAirPurifier",
        "connectLifeOven",
        "connectLifeRangeHood",
        "connectLifeWaterHeater",
        "connectLifeGeneric",
    })
    # Types that report per-cycle energy consumption (kWh). Also used to
    # gate the cloud-side energyConsumptionCurve stats call and the
    # query_system_data program-name lookup, since all three concepts only
    # apply to cycle-based "wet"/cooking appliances.
    ENERGY_TRACKING_TYPES = frozenset({
        "connectLifeAppliance",
        "connectLifeDryer",
        "connectLifeDishwasher",
        "connectLifeWasherDryer",
        "connectLifeOven",
    })
    # Types that get the air_duct_energy cloud stats call (AC-specific;
    # the endpoint returns zeros for everything else per the library docs).
    AIR_DUCT_ENERGY_TYPES = frozenset({
        "connectLifeAC",
    })
    # Minimum seconds between slow-poll calls (self-check, energy curve,
    # air duct energy, program catalog) per appliance. These are cloud
    # statistics endpoints, not the live status poll, so they don't need
    # the same 60s cadence - matches the 10-minute interval the sister
    # Home Assistant integration uses for the same endpoints.
    SLOW_POLL_INTERVAL_SECONDS = 600

    def __init__(self, pluginId, pluginDisplayName, pluginVersion, pluginPrefs):
        super(Plugin, self).__init__(pluginId, pluginDisplayName, pluginVersion, pluginPrefs)
        self.debug = pluginPrefs.get("showDebugInfo", False)

        # Indigo device objects (Indigo dev instances)
        self.account_devices = {}        # account dev.id -> indigo dev
        self.appliance_devices = {}      # appliance dev.id -> indigo dev

        # ConnectLife API state
        self.api_instances = {}          # account dev.id -> ConnectLifeApi
        self.appliance_objects = {}      # appliance dev.id -> last-seen API appliance object
        self.appliance_cache = {}        # account dev.id -> [(puid, name), ...] for config UI

        # Threading
        self.update_threads = {}
        self.stop_threads = {}

        # Error tracking
        self.error_counts = {}
        self.last_error_logged = {}

        # Cycle data logging
        self.data_logging_enabled = False
        self.data_log_file = None

        # Energy / water accumulators (per appliance dev.id)
        self.energy_accumulators = {}
        self.water_accumulators = {}
        self.last_door_status = {}

        # For delta-based instantaneous power calculation.
        # dev.id -> (last_kwh_reading, last_reading_timestamp)
        self.last_energy_reading = {}

        # Last time the cloud statistics endpoints (self-check, energy
        # curve, air duct energy, program catalog) were polled for each
        # appliance. dev.id -> unix timestamp.
        self.last_slow_poll = {}

        # Last time each appliance was confirmed online (offline_state==1),
        # as a unix timestamp. dev.id -> float. Seeded from the persisted
        # lastSeenOnline state on first use per session so a plugin restart
        # doesn't reset or lose the offline-grace-period clock.
        self.last_online_timestamp = {}

        # Per-device-per-session flags for one-shot warnings about legacy
        # devices missing states that were added in later plugin versions.
        # Keyed by dev.id.
        self._migration_warned = set()

        # Per-device-per-session flag for untested device type warnings.
        self._untested_warned = set()

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    def startup(self):
        self.logger.info(f"Starting ConnectLife Plugin v{self.pluginVersion}")

    def shutdown(self):
        self.logger.info("Shutting down ConnectLife Plugin")

        # Close data log file if open
        if self.data_log_file:
            try:
                self.data_log_file.close()
            except Exception:
                pass
            self.data_log_file = None

        # Signal all update threads to stop
        for dev_id in list(self.stop_threads.keys()):
            self.stop_threads[dev_id] = True

        # Wait for threads to finish
        for thread in self.update_threads.values():
            if thread.is_alive():
                thread.join(timeout=2)

    def deviceStartComm(self, dev):
        self.logger.info(f"Starting device: {dev.name}")

        if dev.deviceTypeId == "connectLifeAccount":
            self.account_devices[dev.id] = dev
            # Start update thread for this account
            self.stop_threads[dev.id] = False
            thread = threading.Thread(target=self.update_account_thread, args=(dev.id,))
            thread.daemon = True
            thread.start()
            self.update_threads[dev.id] = thread

        elif dev.deviceTypeId in self.APPLIANCE_DEVICE_TYPES:
            self.appliance_devices[dev.id] = dev
            # Legacy repair: v1.4.1-1.4.4 washer devices were missing
            # SupportsEnergyMeter/CurPower props, so the Indigo energy meter
            # dial never appeared. Patch existing devices in-place so users
            # don't have to delete/recreate.
            self._ensure_energy_meter_props(dev)
            # Appliances will be updated by their parent account thread

    def _ensure_energy_meter_props(self, dev):
        """Ensure appliance devices that should have energy meter support
        actually have the required pluginProps set. Fixes devices created
        under v1.4.1-1.4.4 which were missing these flags, and now also
        covers the AC device type, which gets real energy data from the
        air_duct_energy cloud endpoint as of v1.5.3.
        """
        if (
            dev.deviceTypeId not in self.ENERGY_TRACKING_TYPES
            and dev.deviceTypeId not in self.AIR_DUCT_ENERGY_TYPES
        ):
            return
        props = dev.pluginProps
        needs_update = False
        if not props.get("SupportsEnergyMeter"):
            props["SupportsEnergyMeter"] = "true"
            needs_update = True
        if not props.get("SupportsEnergyMeterCurPower"):
            props["SupportsEnergyMeterCurPower"] = "true"
            needs_update = True
        if needs_update:
            self.logger.info(
                f"Enabling energy meter support on '{dev.name}' — "
                f"the Indigo energy dial should now appear."
            )
            dev.replacePluginPropsOnServer(props)

    def deviceStopComm(self, dev):
        self.logger.info(f"Stopping device: {dev.name}")

        if dev.deviceTypeId == "connectLifeAccount":
            if dev.id in self.account_devices:
                del self.account_devices[dev.id]
            if dev.id in self.api_instances:
                del self.api_instances[dev.id]
            if dev.id in self.stop_threads:
                self.stop_threads[dev.id] = True
                if dev.id in self.update_threads:
                    thread = self.update_threads[dev.id]
                    if thread.is_alive():
                        thread.join(timeout=2)
                    del self.update_threads[dev.id]
                del self.stop_threads[dev.id]

        elif dev.deviceTypeId in self.APPLIANCE_DEVICE_TYPES:
            if dev.id in self.appliance_devices:
                del self.appliance_devices[dev.id]
            if dev.id in self.appliance_objects:
                del self.appliance_objects[dev.id]
            if dev.id in self.last_energy_reading:
                del self.last_energy_reading[dev.id]

    # ------------------------------------------------------------------
    # Config UI
    # ------------------------------------------------------------------

    def validateDeviceConfigUi(self, valuesDict, typeId, devId):
        errorDict = indigo.Dict()

        if typeId == "connectLifeAccount":
            if not valuesDict.get("username"):
                errorDict["username"] = "Email is required"
            if not valuesDict.get("password"):
                errorDict["password"] = "Password is required"
            try:
                interval = int(valuesDict.get("updateInterval", 60))
                if interval < 10:
                    errorDict["updateInterval"] = "Update interval must be at least 10 seconds"
            except ValueError:
                errorDict["updateInterval"] = "Update interval must be a number"

        elif typeId in self.APPLIANCE_DEVICE_TYPES:
            if not valuesDict.get("accountDevice"):
                errorDict["accountDevice"] = "Account device is required"
            if not valuesDict.get("applianceId"):
                errorDict["applianceId"] = "Appliance is required"
            try:
                grace_days = float(valuesDict.get("offlineGraceDays", 0))
                if grace_days < 0:
                    errorDict["offlineGraceDays"] = "Must be 0 or a positive number of days"
            except (TypeError, ValueError):
                errorDict["offlineGraceDays"] = "Must be a number (0 disables this)"

        if len(errorDict) > 0:
            return (False, valuesDict, errorDict)
        return (True, valuesDict)

    def closedPrefsConfigUi(self, valuesDict, userCancelled):
        if not userCancelled:
            self.debug = valuesDict.get("showDebugInfo", False)
            if self.debug:
                self.logger.setLevel(logging.DEBUG)
            else:
                self.logger.setLevel(logging.INFO)

    # ------------------------------------------------------------------
    # Account update thread (one per account device)
    # ------------------------------------------------------------------

    def update_account_thread(self, dev_id):
        """Thread function that runs async updates.

        Takes dev_id rather than the dev object so we can refresh
        the device from indigo.devices each iteration and avoid
        stale state.
        """
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)

        try:
            while not self.stop_threads.get(dev_id, False):
                try:
                    # Refresh dev object each iteration so we see latest state
                    dev = indigo.devices[dev_id]
                    loop.run_until_complete(self.update_account(dev))
                    try:
                        interval = int(dev.pluginProps.get("updateInterval", 60))
                    except (ValueError, TypeError):
                        interval = 60

                    # Sleep in 1-second chunks so we can respond to stop quickly
                    for _ in range(interval):
                        if self.stop_threads.get(dev_id, False):
                            break
                        time.sleep(1)

                except Exception as e:
                    self.logger.error(f"Error in update thread for device {dev_id}: {e}")
                    self.logger.debug(traceback.format_exc())
                    # Wait a minute before retrying, but stay responsive to stop
                    for _ in range(60):
                        if self.stop_threads.get(dev_id, False):
                            break
                        time.sleep(1)
        finally:
            try:
                loop.close()
            except Exception:
                pass

    async def update_account(self, dev):
        """Update account and all associated appliances."""
        try:
            username = dev.pluginProps.get("username")
            password = dev.pluginProps.get("password")

            if not username or not password:
                dev.updateStateOnServer("status", "Configuration Error")
                return

            # Get or create API instance
            if dev.id not in self.api_instances:
                self.logger.debug(f"Creating new API instance for {dev.name}")
                api = ConnectLifeApi(username, password)
                self.api_instances[dev.id] = api
            else:
                api = self.api_instances[dev.id]

            # Login and get appliances
            self.logger.debug(f"Logging in to ConnectLife for {dev.name}")
            await api.login()

            appliances = await api.get_appliances()
            self.logger.debug(f"Found {len(appliances)} appliances for {dev.name}")

            # Cache the appliances for use in the device config UI
            appliance_list = []
            for app in appliances:
                name = app.device_nickname or app.device_feature_name or "Unnamed"
                puid = app.puid
                appliance_list.append((puid, name))
            self.appliance_cache[dev.id] = appliance_list
            self.logger.debug(
                f"Cached {len(appliance_list)} appliances for account device {dev.id}"
            )

            # Update account device states
            dev.updateStateOnServer("status", "Connected")
            dev.updateStateOnServer(
                "lastUpdate", datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            )
            dev.updateStateOnServer("applianceCount", len(appliances))

            # Reset error count on success. If we were previously in a
            # sustained error state (>= 5 consecutive), log a recovery message.
            prior_errors = self.error_counts.get(dev.id, 0)
            if prior_errors >= 5:
                self.logger.info(
                    f"{dev.name} recovered after {prior_errors} consecutive errors"
                )
            if dev.id in self.error_counts:
                self.error_counts[dev.id] = 0

            # Update all appliance devices associated with this account.
            # Iterate over IDs so we can refresh each dev from indigo.devices.
            for appliance_dev_id in list(self.appliance_devices.keys()):
                try:
                    appliance_dev = indigo.devices[appliance_dev_id]
                except Exception:
                    # Device may have been deleted between iterations
                    continue
                account_dev_id = 0
                try:
                    account_dev_id = int(appliance_dev.pluginProps.get("accountDevice", 0))
                except (ValueError, TypeError):
                    account_dev_id = 0
                if account_dev_id == dev.id:
                    await self.update_appliance(appliance_dev, api, appliances)

        except Exception as e:
            # Track consecutive errors
            if dev.id not in self.error_counts:
                self.error_counts[dev.id] = 0
            self.error_counts[dev.id] += 1

            error_count = self.error_counts[dev.id]
            error_msg = str(e)

            # Check for specific error types and make them user-friendly
            if "Account Pending Registration" in error_msg or "206001" in error_msg:
                user_friendly_msg = (
                    f"ConnectLife account requires action: You need to log into the "
                    f"ConnectLife mobile app and re-accept the Terms & Conditions and "
                    f"Privacy Policy. Once done, restart the plugin."
                )
                self.logger.error(user_friendly_msg)
                dev.updateStateOnServer("status", "Terms & Conditions Required")
                return  # Don't continue trying to connect

            # Check if this is a transient server / network error.
            # 5xx, timeouts, connection resets etc. get very sparse logging
            # because they're typically self-resolving and noisy if logged
            # every poll cycle. Non-transient errors always log.
            status_label, is_transient = self._classify_error(error_msg)

            if not is_transient:
                # Real error — log it and the traceback.
                self.logger.error(
                    f"Error updating account {dev.name} [{status_label}]: {error_msg}"
                )
                self.logger.debug(traceback.format_exc())
            else:
                # Transient error. Only log at specific milestones so a
                # sustained outage doesn't flood the log every poll.
                # At the default 60s poll interval, these fire at roughly:
                #   count 5  -> ~5 minutes in (confirms it's not a blip)
                #   every 60 -> ~hourly reminder
                # In between: debug-level only.
                if error_count == 5:
                    self.logger.warning(
                        f"{status_label} for {dev.name} — {error_count} consecutive. "
                        f"Will log again if it persists."
                    )
                elif error_count > 5 and error_count % 60 == 0:
                    self.logger.warning(
                        f"{status_label} for {dev.name} still ongoing "
                        f"({error_count} consecutive)"
                    )
                else:
                    self.logger.debug(
                        f"Transient error for {dev.name} ({error_count}) "
                        f"[{status_label}]: {error_msg}"
                    )

            dev.updateStateOnServer("status", status_label)

    # ------------------------------------------------------------------
    # Appliance update
    # ------------------------------------------------------------------

    async def update_appliance(self, dev, api, appliances):
        """Update a single appliance device.

        Handles the common preamble (find appliance, common state updates)
        then dispatches to a type-specific handler.
        """
        try:
            # One-shot warnings.
            self._check_appliance_migration(dev)
            self._check_untested_appliance(dev)

            appliance_id = dev.pluginProps.get("applianceId")
            if not appliance_id:
                return

            # Find the appliance in the list
            appliance = None
            for app in appliances:
                app_puid = getattr(app, "puid", None)
                if app_puid == appliance_id:
                    appliance = app
                    break

            if not appliance:
                self.logger.warning(f"Appliance {appliance_id} not found for {dev.name}")
                dev.updateStateOnServer("status", "Not Found")
                return

            # Cache the API appliance object for debug report / forced refresh
            self.appliance_objects[dev.id] = appliance

            # Cloud statistics endpoints (self-check faults, energy/water
            # curves, program catalog) are throttled separately from the
            # main 60s status poll, and - per the library docs - stay
            # available even while the appliance is offline, so this runs
            # regardless of the online/offline branch below.
            await self._maybe_slow_poll(dev, api, appliance)

            # Basic identity / online state (common across all types)
            device_name = appliance.device_feature_name or "Unknown"
            device_nick_name = appliance.device_nickname or "Unknown"

            dev.updateStateOnServer("deviceName", device_name)
            dev.updateStateOnServer("deviceNickName", device_nick_name)
            dev.updateStateOnServer(
                "lastUpdate", datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            )

            # Despite the name, offline_state works like an online_state:
            # 1 = online (connected to WiFi/cloud), 0 = offline (not connected).
            # effective_online folds in the optional per-device offline grace
            # period, so an appliance that's simply powered down between
            # uses (a washing machine sitting idle, say) doesn't read as a
            # fault in Indigo until it's genuinely been quiet longer than
            # the user has configured.
            is_online_now = appliance.offline_state == 1
            effective_online = self._resolve_online_status(dev, is_online_now)

            dev.updateStateOnServer("online", effective_online)
            dev.updateStateOnServer(
                "status", "Online" if effective_online else "Offline"
            )

            status = appliance.status_list
            if not status:
                return

            self.logger.debug(f"Status for {dev.name}: {status}")

            # Log data to file if enabled (applies to all types)
            if self.data_logging_enabled:
                self.log_cycle_data(dev.name, status)

            # Populate rawStatus on any device type that defines it — this is
            # the primary debug hook for untested types.
            try:
                raw_str = json.dumps(dict(sorted(status.items())))
                self._safe_update_state(dev, "rawStatus", raw_str)
            except Exception:
                pass

            # Dispatch to type-specific handler
            handler_map = {
                "connectLifeAppliance":    self._update_washer,
                "connectLifeDryer":        self._update_dryer,
                "connectLifeDishwasher":   self._update_dishwasher,
                "connectLifeWasherDryer":  self._update_washer_dryer,
                "connectLifeFridge":       self._update_fridge,
                "connectLifeFreezer":      self._update_freezer,
                "connectLifeWineCooler":   self._update_wine_cooler,
                "connectLifeAC":           self._update_ac,
                "connectLifeDehumidifier": self._update_dehumidifier,
                "connectLifeAirPurifier":  self._update_air_purifier,
                "connectLifeOven":         self._update_oven,
                "connectLifeRangeHood":    self._update_range_hood,
                "connectLifeWaterHeater":  self._update_water_heater,
                "connectLifeGeneric":      self._update_generic,
            }
            handler = handler_map.get(dev.deviceTypeId)
            if handler is not None:
                await handler(dev, appliance, status)

            # Log unrecognised keys once per session at debug level so we can
            # see if the API returns anything new on any device type.
            if self.debug:
                self.logger.debug(
                    f"All keys for {dev.name}: {list(status.keys())}"
                )

        except Exception as e:
            status_label, _ = self._classify_error(str(e))
            self.logger.error(f"Error updating appliance {dev.name} [{status_label}]: {e}")
            self.logger.debug(traceback.format_exc())
            dev.updateStateOnServer("status", status_label)

    # ------------------------------------------------------------------
    # Cloud statistics (slow poll - self-check, energy curves, programs)
    # ------------------------------------------------------------------

    async def _maybe_slow_poll(self, dev, api, appliance):
        """Run the cloud-statistics calls (self-check faults, energy/water
        curves, air duct energy, program catalog) at most once every
        SLOW_POLL_INTERVAL_SECONDS per appliance. Each sub-call is wrapped
        independently so one failing (e.g. an endpoint unsupported for this
        device/firmware) doesn't block the others.
        """
        now = time.time()
        last = self.last_slow_poll.get(dev.id, 0)
        if now - last < self.SLOW_POLL_INTERVAL_SECONDS:
            return
        self.last_slow_poll[dev.id] = now

        # Self-check / fault codes - generic, works for any appliance type.
        try:
            await self._update_self_check(dev, api, appliance)
        except Exception as e:
            self.logger.debug(f"Self-check unavailable for {dev.name}: {e}")

        # Energy/water consumption curve - washer-type and cycle appliances.
        if dev.deviceTypeId in self.ENERGY_TRACKING_TYPES:
            try:
                await self._update_energy_curve(dev, api, appliance)
            except Exception as e:
                self.logger.debug(f"Energy curve unavailable for {dev.name}: {e}")

            try:
                await self._update_program_name(dev, api, appliance)
            except Exception as e:
                self.logger.debug(f"Program catalog unavailable for {dev.name}: {e}")

        # Air duct energy - AC-specific.
        if dev.deviceTypeId in self.AIR_DUCT_ENERGY_TYPES:
            try:
                await self._update_air_duct_energy(dev, api, appliance)
            except Exception as e:
                self.logger.debug(f"Air duct energy unavailable for {dev.name}: {e}")

    async def _update_self_check(self, dev, api, appliance):
        """Fetch active fault codes from the self-check endpoint and surface
        them as faultActive/faultCode/faultDescription. Clears the fields
        when no fault is currently active.
        """
        response = await api.get_self_check(appliance.puid)
        data = response.get("data", {}) if isinstance(response, dict) else {}
        failed_list = data.get("selfCheckFailedList") or []

        if failed_list:
            fault = failed_list[0]
            fault_code = fault.get("statusKey", "Unknown")
            fault_desc = (
                fault.get("description")
                or fault.get("statusValue")
                or fault.get("localizedDescription")
                or "Unknown fault"
            )
            # Capture the previous value before overwriting it, so the
            # transition check below actually compares old vs new.
            prior_fault_code = dev.states.get("faultCode", "")

            self._safe_update_state(dev, "faultActive", True)
            self._safe_update_state(dev, "faultCode", fault_code)
            self._safe_update_state(dev, "faultDescription", str(fault_desc))

            if prior_fault_code != fault_code:
                self.logger.warning(
                    f"{dev.name} reports an active fault: {fault_code} - {fault_desc}"
                )
        else:
            self._safe_update_state(dev, "faultActive", False)
            self._safe_update_state(dev, "faultCode", "")
            self._safe_update_state(dev, "faultDescription", "")

    async def _update_energy_curve(self, dev, api, appliance):
        """Fetch the cloud-authoritative energyConsumptionCurve (week view)
        and surface today's figures (derived from the per-day curve) plus
        the rolling week total. This is independent of, and a cross-check
        against, the local door-unlock-edge accumulator - it comes straight
        from Hisense's own servers and stays available while the appliance
        is offline, so it doesn't drift the way a purely local counter can
        after a plugin restart or a missed poll.
        """
        result = await api.get_energy_consumption_curve(
            appliance.puid,
            appliance.device_type_code,
            appliance.device_feature_code,
            stat_type="week",
        )
        if result is None:
            return

        # electric_curve / water_curve are keyed by ISO date for a week view.
        today_key = datetime.now().strftime("%Y-%m-%d")

        if result.electric_curve:
            today_kwh = result.electric_curve.get(today_key)
            if today_kwh is not None:
                self._safe_update_state(
                    dev, "energyToday", round(float(today_kwh), 2),
                    uiValue=f"{float(today_kwh):.2f} kWh",
                )
        if result.water_curve:
            today_l = result.water_curve.get(today_key)
            if today_l is not None:
                self._safe_update_state(
                    dev, "waterToday", round(float(today_l), 1),
                    uiValue=f"{float(today_l):.1f} L",
                )
        if result.electric_total is not None:
            self._safe_update_state(
                dev, "energyWeekTotal", round(result.electric_total, 2),
                uiValue=f"{result.electric_total:.2f} kWh",
            )
        if result.water_total is not None:
            self._safe_update_state(
                dev, "waterWeekTotal", round(result.water_total, 1),
                uiValue=f"{result.water_total:.1f} L",
            )
        if result.cycles is not None:
            self._safe_update_state(dev, "cyclesThisWeek", result.cycles)

    async def _update_air_duct_energy(self, dev, api, appliance):
        """Fetch the AC-specific air_duct_energy cloud stats (day view):
        electricity, cost and runtime for today.
        """
        result = await api.get_air_duct_energy(
            appliance.puid,
            appliance.device_type_code,
            appliance.device_feature_code,
            stat_type="day",
        )
        if result is None:
            return

        if result.electric_total is not None:
            self._safe_update_state(
                dev, "energyToday", round(result.electric_total, 2),
                uiValue=f"{result.electric_total:.2f} kWh",
            )
        if result.cost_total is not None:
            self._safe_update_state(dev, "costToday", round(result.cost_total, 2))
        if result.duration_total is not None:
            self._safe_update_state(
                dev, "runtimeTodayMinutes", round(result.duration_total)
            )

    async def _update_program_name(self, dev, api, appliance):
        """Look up the human-readable name for the currently selected
        program via the (undocumented, gateway-defined) system data
        endpoint. Written defensively since the exact field names aren't
        confirmed - also stashes the raw program list so a debug report
        can show us what's really coming back if the guessed keys miss.
        """
        selected_id = dev.states.get("selectedProgramId")
        if selected_id is None:
            return

        response = await api.query_system_data(appliance.puid)
        data = response.get("data") if isinstance(response, dict) else None
        if data is None:
            return

        # The program list's exact shape is undocumented; try the plausible
        # container keys and plausible per-program field names.
        programs = None
        if isinstance(data, list):
            programs = data
        elif isinstance(data, dict):
            for key in ("programList", "programs", "list"):
                if isinstance(data.get(key), list):
                    programs = data[key]
                    break

        if programs:
            try:
                raw_str = json.dumps(programs[:30])
                self._safe_update_state(dev, "programCatalogRaw", raw_str)
            except Exception:
                pass

            for prog in programs:
                if not isinstance(prog, dict):
                    continue
                prog_id = prog.get("id", prog.get("programId", prog.get("position")))
                try:
                    match = (prog_id is not None and int(prog_id) == int(selected_id))
                except (TypeError, ValueError):
                    match = False
                if match:
                    name = (
                        prog.get("name")
                        or prog.get("programName")
                        or prog.get("title")
                        or prog.get("displayName")
                    )
                    if name:
                        self._safe_update_state(dev, "programName", str(name))
                    break

    # ------------------------------------------------------------------
    # Type-specific handlers
    # ------------------------------------------------------------------

    async def _update_washer(self, dev, appliance, status):
        """Washer (tested against Hisense WF3S8014-PVW001)."""
        # Pull out key values once
        machine_status = status.get("machine_status", 0)
        door_status = status.get("Door_status", 0)
        remaining_time = status.get(
            "Selected_program_remaining_time_in_minutes", 0
        )

        # Main status fields
        dev.updateStateOnServer("machineStatus", machine_status)

        # Zero out certain fields when machine is not actively running.
        # machine_status: 0 = off/powered down, 1 = standby/ready, 2 = running
        if machine_status in [0, 1]:
            dev.updateStateOnServer("currentProgramPhase", 0)
            dev.updateStateOnServer("selectedProgramId", 0)
            dev.updateStateOnServer("temperature", 0)
            dev.updateStateOnServer("spinSpeedRpm", 0)
        else:
            if "Current_program_phase" in status:
                dev.updateStateOnServer(
                    "currentProgramPhase", status["Current_program_phase"]
                )
            if "Selected_program_ID" in status:
                dev.updateStateOnServer(
                    "selectedProgramId", status["Selected_program_ID"]
                )
            if "temperature" in status:
                dev.updateStateOnServer("temperature", status["temperature"])
            if "Spin_speed_rpm" in status:
                dev.updateStateOnServer("spinSpeedRpm", status["Spin_speed_rpm"])

        # Door status
        if "Door_status" in status:
            # 1 = closed/unlocked, 3 = locked during cycle
            # For boolean display: True = closed (door is secure), False = open
            is_closed = door_status in [1, 3]
            dev.updateStateOnServer("doorStatus", is_closed)

            if door_status == 1:
                door_text = "Closed (Unlocked)"
            elif door_status == 3:
                door_text = "Locked"
            else:
                door_text = "Open"
            dev.updateStateOnServer("doorStatusText", door_text)

        # Other discrete states
        if "error_code" in status:
            dev.updateStateOnServer("errorCode", status["error_code"])
        if "Child_lock" in status:
            dev.updateStateOnServer("childLock", status["Child_lock"] == 1)
        if "Energy_estimate" in status:
            dev.updateStateOnServer("energyEstimate", status["Energy_estimate"])
        if "Water_estimate" in status:
            dev.updateStateOnServer("waterEstimate", status["Water_estimate"])
        if "Extra_Rinse" in status:
            dev.updateStateOnServer("extraRinse", status["Extra_Rinse"] == 1)
        if "Prewash" in status:
            dev.updateStateOnServer("prewash", status["Prewash"] == 1)
        if "Steam" in status:
            dev.updateStateOnServer("steam", status["Steam"] == 1)
        if "AntiCrease" in status:
            dev.updateStateOnServer("antiCrease", status["AntiCrease"] == 1)

        # Remaining time (show 0 when not actively running)
        if machine_status in [0, 1]:
            dev.updateStateOnServer("remainingTimeMinutes", 0)
        else:
            dev.updateStateOnServer("remainingTimeMinutes", remaining_time)

        # Energy and water consumption for the current cycle
        energy_int = status.get("Electricit_consumption_int", 0)
        energy_decimal = status.get("Electricit_consumption_decimal", 0)
        current_cycle_kwh = energy_int + (energy_decimal / 100.0)

        water_int = status.get("Water_consumption_int", 0)
        water_decimal = status.get("Water_consumption_decimal", 0)
        current_cycle_water = water_int + (water_decimal / 100.0)

        # Initialise accumulators from persisted state if needed
        if dev.id not in self.energy_accumulators:
            stored_accum = dev.states.get("energyAccumTotal", 0) or 0
            self.energy_accumulators[dev.id] = float(stored_accum)
            self.logger.debug(
                f"Initialised energy accumulator for {dev.name}: {stored_accum} kWh"
            )

        if dev.id not in self.water_accumulators:
            stored_accum = dev.states.get("waterAccumTotal", 0) or 0
            self.water_accumulators[dev.id] = float(stored_accum)
            self.logger.debug(
                f"Initialised water accumulator for {dev.name}: {stored_accum} L"
            )

        if dev.id not in self.last_door_status:
            self.last_door_status[dev.id] = door_status

        # Current-cycle running totals (visible while a cycle is in progress)
        self._safe_update_state(
            dev,
            "energyCurrentCycle",
            round(current_cycle_kwh, 2),
            uiValue=f"{current_cycle_kwh:.2f} kWh",
        )
        self._safe_update_state(
            dev,
            "waterCurrentCycle",
            round(current_cycle_water, 1),
            uiValue=f"{current_cycle_water:.1f} L",
        )

        # Delay detection
        delay_end_time = status.get("DelayEndTime", 0)
        delay_minutes = status.get("DelayEndTime_Minute", 0)
        delay_active = (delay_end_time != 0 or delay_minutes != 0)
        dev.updateStateOnServer("delayActive", delay_active)
        dev.updateStateOnServer("delayMinutes", delay_minutes)

        # Cycle running: machine_status == 2 AND not on delay
        prev_cycle_running = dev.states.get("cycleRunning", False)
        cycle_running = (machine_status == 2 and not delay_active)
        dev.updateStateOnServer("cycleRunning", cycle_running)

        # The sensor's onOffState reflects cycleRunning so HomeKit can see it.
        self._safe_update_state(dev, "onOffState", cycle_running)

        # Cycle completion detection: door was locked (3), now unlocked (1),
        # machine still reports running (2), remaining time 0.
        prev_door_status = self.last_door_status.get(dev.id, 1)
        cycle_just_completed = (
            prev_door_status == 3
            and door_status == 1
            and machine_status == 2
            and remaining_time == 0
        )

        if cycle_just_completed:
            self.energy_accumulators[dev.id] += current_cycle_kwh
            self.water_accumulators[dev.id] += current_cycle_water

            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            self._safe_update_state(
                dev,
                "energyLastCycle",
                round(current_cycle_kwh, 2),
                uiValue=f"{current_cycle_kwh:.2f} kWh",
            )
            self._safe_update_state(
                dev,
                "waterLastCycle",
                round(current_cycle_water, 1),
                uiValue=f"{current_cycle_water:.1f} L",
            )
            dev.updateStateOnServer("lastCycleCompleted", now)
            dev.updateStateOnServer("cycleComplete", True)

            self.logger.info(
                f"Cycle completed on {dev.name} at {now}: "
                f"+{current_cycle_kwh:.2f} kWh, +{current_cycle_water:.1f} L. "
                f"Totals: {self.energy_accumulators[dev.id]:.2f} kWh, "
                f"{self.water_accumulators[dev.id]:.1f} L"
            )

            # Fire the cycle completed trigger
            self._fire_cycle_completed_triggers(dev)
        else:
            # Reset the one-shot completion flag once the machine is idle again
            if not cycle_running and not prev_cycle_running:
                dev.updateStateOnServer("cycleComplete", False)

        # Update door status tracking for next iteration
        self.last_door_status[dev.id] = door_status

        # Update accumulated totals (custom state — backward compat).
        # Note: energyAccumTotal exists as our own custom state on the washer.
        self._safe_update_state(
            dev,
            "energyAccumTotal",
            round(self.energy_accumulators[dev.id], 2),
            uiValue=f"{self.energy_accumulators[dev.id]:.2f} kWh",
        )
        dev.updateStateOnServer(
            "waterAccumTotal",
            round(self.water_accumulators[dev.id], 1),
            uiValue=f"{self.water_accumulators[dev.id]:.1f} L",
        )

        # Drive the Indigo standard energy meter states so the dial appears.
        self._update_indigo_energy_meter(
            dev, self.energy_accumulators[dev.id], current_cycle_kwh, cycle_running
        )

    def _update_indigo_energy_meter(self, dev, accum_kwh, current_cycle_kwh, cycle_running):
        """Populate Indigo's standard energy-meter states (accumEnergyTotal,
        curEnergyLevel) so the built-in energy dial and reporting work.

        Instantaneous power is computed from the delta in cycle-kWh between
        polls. If the appliance doesn't report a kWh change (idle, or between
        low-power phases), we report 0W.
        """
        # accumEnergyTotal is Indigo's standard state, auto-provided when
        # SupportsEnergyMeter=true. Write our accumulator to it.
        self._safe_update_state(
            dev,
            "accumEnergyTotal",
            round(accum_kwh, 3),
            uiValue=f"{accum_kwh:.2f} kWh",
        )

        # Delta-based instantaneous power: (kWh_now - kWh_prev) / hours_elapsed
        now_ts = time.time()
        prev = self.last_energy_reading.get(dev.id)
        power_watts = 0.0
        if prev is not None and cycle_running:
            prev_kwh, prev_ts = prev
            delta_kwh = current_cycle_kwh - prev_kwh
            delta_hours = (now_ts - prev_ts) / 3600.0
            if delta_kwh > 0 and delta_hours > 0:
                power_watts = (delta_kwh * 1000.0) / delta_hours
                # Clip absurd values to something sane (30 kW max).
                power_watts = min(power_watts, 30000.0)
        self.last_energy_reading[dev.id] = (current_cycle_kwh, now_ts)

        self._safe_update_state(
            dev,
            "curEnergyLevel",
            round(power_watts, 1),
            uiValue=f"{power_watts:.0f} W",
        )

    async def _update_dryer(self, dev, appliance, status):
        """Tumble dryer — UNTESTED. Best-effort mapping.

        Assumes similar status shape to the washer (machine_status,
        Door_status, remaining time, cycle-completion via door unlock).
        Actual state key names will need adjustment based on debug reports
        from real hardware.
        """
        machine_status = status.get("machine_status", 0)
        door_status = status.get("Door_status", 0)
        remaining_time = status.get("Selected_program_remaining_time_in_minutes", 0)

        dev.updateStateOnServer("machineStatus", machine_status)
        dev.updateStateOnServer("remainingTimeMinutes", remaining_time)

        for src, dst in [
            ("Current_program_phase", "currentProgramPhase"),
            ("Selected_program_ID", "selectedProgramId"),
            ("error_code", "errorCode"),
            ("Drying_level", "dryingLevel"),
            ("Target_temperature", "targetTemperature"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        if "Child_lock" in status:
            dev.updateStateOnServer("childLock", status["Child_lock"] == 1)

        # Door
        if "Door_status" in status:
            is_closed = door_status in [1, 3]
            dev.updateStateOnServer("doorStatus", is_closed)
            dev.updateStateOnServer(
                "doorStatusText",
                "Closed (Unlocked)" if door_status == 1
                else "Locked" if door_status == 3
                else "Open",
            )

        # Cycle running
        cycle_running = (machine_status == 2)
        dev.updateStateOnServer("cycleRunning", cycle_running)
        self._safe_update_state(dev, "onOffState", cycle_running)

        # Delay
        delay_minutes = status.get("DelayEndTime_Minute", 0)
        dev.updateStateOnServer("delayActive", delay_minutes != 0)
        dev.updateStateOnServer("delayMinutes", delay_minutes)

        # Energy tracking (same key convention as washer)
        energy_int = status.get("Electricit_consumption_int", 0)
        energy_decimal = status.get("Electricit_consumption_decimal", 0)
        current_cycle_kwh = energy_int + (energy_decimal / 100.0)
        self._safe_update_state(
            dev, "energyCurrentCycle", round(current_cycle_kwh, 2),
            uiValue=f"{current_cycle_kwh:.2f} kWh",
        )

        # Drive Indigo energy meter
        if dev.id not in self.energy_accumulators:
            self.energy_accumulators[dev.id] = 0.0
        self._update_indigo_energy_meter(
            dev, self.energy_accumulators[dev.id], current_cycle_kwh, cycle_running
        )

    async def _update_dishwasher(self, dev, appliance, status):
        """Dishwasher — UNTESTED. Cycle-based like washer, plus salt/rinse-aid."""
        machine_status = status.get("machine_status", 0)
        door_status = status.get("Door_status", 0)
        remaining_time = status.get("Selected_program_remaining_time_in_minutes", 0)

        dev.updateStateOnServer("machineStatus", machine_status)
        dev.updateStateOnServer("remainingTimeMinutes", remaining_time)

        for src, dst in [
            ("Current_program_phase", "currentProgramPhase"),
            ("Selected_program_ID", "selectedProgramId"),
            ("error_code", "errorCode"),
            ("Salt_level", "saltLevel"),
            ("Rinse_aid_level", "rinseAidLevel"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Child_lock", "childLock"),
            ("Half_load", "halfLoad"),
            ("Extra_dry", "extraDry"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        if "Door_status" in status:
            is_closed = door_status in [1, 3]
            dev.updateStateOnServer("doorStatus", is_closed)
            dev.updateStateOnServer(
                "doorStatusText",
                "Closed" if door_status in [1, 3] else "Open",
            )

        cycle_running = (machine_status == 2)
        dev.updateStateOnServer("cycleRunning", cycle_running)
        self._safe_update_state(dev, "onOffState", cycle_running)

        delay_minutes = status.get("DelayEndTime_Minute", 0)
        dev.updateStateOnServer("delayActive", delay_minutes != 0)
        dev.updateStateOnServer("delayMinutes", delay_minutes)

        # Energy + water (same convention)
        energy_int = status.get("Electricit_consumption_int", 0)
        energy_decimal = status.get("Electricit_consumption_decimal", 0)
        current_cycle_kwh = energy_int + (energy_decimal / 100.0)
        water_int = status.get("Water_consumption_int", 0)
        water_decimal = status.get("Water_consumption_decimal", 0)
        current_cycle_water = water_int + (water_decimal / 100.0)

        self._safe_update_state(
            dev, "energyCurrentCycle", round(current_cycle_kwh, 2),
            uiValue=f"{current_cycle_kwh:.2f} kWh",
        )
        self._safe_update_state(
            dev, "waterCurrentCycle", round(current_cycle_water, 1),
            uiValue=f"{current_cycle_water:.1f} L",
        )

        if dev.id not in self.energy_accumulators:
            self.energy_accumulators[dev.id] = 0.0
        self._update_indigo_energy_meter(
            dev, self.energy_accumulators[dev.id], current_cycle_kwh, cycle_running
        )

    async def _update_fridge(self, dev, appliance, status):
        """Fridge / freezer — UNTESTED. Continuously running, no cycles."""
        for src, dst in [
            ("Refrigerator_temp", "fridgeTemperature"),
            ("Refrigerator_temperature", "fridgeTemperature"),
            ("Refrigerator_setpoint", "fridgeSetpoint"),
            ("Refrigerator_target_temp", "fridgeSetpoint"),
            ("Freezer_temp", "freezerTemperature"),
            ("Freezer_temperature", "freezerTemperature"),
            ("Freezer_setpoint", "freezerSetpoint"),
            ("Freezer_target_temp", "freezerSetpoint"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Refrigerator_door", "fridgeDoorOpen"),
            ("Freezer_door", "freezerDoorOpen"),
            ("Super_cool", "superCool"),
            ("Super_freeze", "superFreeze"),
            ("Holiday_mode", "holidayMode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        # onOffState: True if compressor is running / any door is open.
        # Without knowing the real API, default to "always on" if online.
        self._safe_update_state(dev, "onOffState", True)

    async def _update_ac(self, dev, appliance, status):
        """Air conditioner / heat pump — UNTESTED."""
        power_on = status.get("Power_switch", 0) == 1 or status.get("power", 0) == 1
        dev.updateStateOnServer("powerOn", power_on)
        self._safe_update_state(dev, "onOffState", power_on)

        for src, dst in [
            ("Operation_mode", "mode"),
            ("Mode", "mode"),
            ("Indoor_temperature", "currentTemperature"),
            ("Current_temperature", "currentTemperature"),
            ("Set_temperature", "targetTemperature"),
            ("Target_temperature", "targetTemperature"),
            ("Fan_speed", "fanSpeed"),
            ("Vertical_swing", "swingMode"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Eco_mode", "ecoMode"),
            ("Sleep_mode", "sleepMode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        # Mode text (guessing the value mapping)
        mode = status.get("Operation_mode", status.get("Mode", 0))
        mode_names = {0: "Auto", 1: "Cool", 2: "Dry", 3: "Fan", 4: "Heat"}
        dev.updateStateOnServer("modeText", mode_names.get(mode, f"Mode {mode}"))

    async def _update_dehumidifier(self, dev, appliance, status):
        """Dehumidifier — UNTESTED."""
        power_on = status.get("Power_switch", 0) == 1 or status.get("power", 0) == 1
        dev.updateStateOnServer("powerOn", power_on)
        self._safe_update_state(dev, "onOffState", power_on)

        for src, dst in [
            ("Operation_mode", "mode"),
            ("Mode", "mode"),
            ("Current_humidity", "currentHumidity"),
            ("Indoor_humidity", "currentHumidity"),
            ("Target_humidity", "targetHumidity"),
            ("Set_humidity", "targetHumidity"),
            ("Fan_speed", "fanSpeed"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Tank_full", "tankFull"),
            ("Water_tank_full", "tankFull"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

    async def _update_washer_dryer(self, dev, appliance, status):
        """Washer-dryer combo — UNTESTED. Combines washer and dryer logic:
        wash phase then dry phase within a single cycle. Uses washer-style
        key names as the starting point.
        """
        machine_status = status.get("machine_status", 0)
        door_status = status.get("Door_status", 0)
        remaining_time = status.get("Selected_program_remaining_time_in_minutes", 0)

        dev.updateStateOnServer("machineStatus", machine_status)
        dev.updateStateOnServer("remainingTimeMinutes", remaining_time)

        for src, dst in [
            ("Current_program_phase", "currentProgramPhase"),
            ("Selected_program_ID", "selectedProgramId"),
            ("temperature", "temperature"),
            ("Spin_speed_rpm", "spinSpeedRpm"),
            ("Drying_level", "dryingLevel"),
            ("Target_temperature", "targetTemperature"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        if "Child_lock" in status:
            dev.updateStateOnServer("childLock", status["Child_lock"] == 1)

        if "Door_status" in status:
            is_closed = door_status in [1, 3]
            dev.updateStateOnServer("doorStatus", is_closed)
            dev.updateStateOnServer(
                "doorStatusText",
                "Closed (Unlocked)" if door_status == 1
                else "Locked" if door_status == 3
                else "Open",
            )

        cycle_running = (machine_status == 2)
        dev.updateStateOnServer("cycleRunning", cycle_running)
        self._safe_update_state(dev, "onOffState", cycle_running)

        delay_minutes = status.get("DelayEndTime_Minute", 0)
        dev.updateStateOnServer("delayActive", delay_minutes != 0)
        dev.updateStateOnServer("delayMinutes", delay_minutes)

        # Energy + water
        energy_int = status.get("Electricit_consumption_int", 0)
        energy_decimal = status.get("Electricit_consumption_decimal", 0)
        current_cycle_kwh = energy_int + (energy_decimal / 100.0)
        water_int = status.get("Water_consumption_int", 0)
        water_decimal = status.get("Water_consumption_decimal", 0)
        current_cycle_water = water_int + (water_decimal / 100.0)

        self._safe_update_state(
            dev, "energyCurrentCycle", round(current_cycle_kwh, 2),
            uiValue=f"{current_cycle_kwh:.2f} kWh",
        )
        self._safe_update_state(
            dev, "waterCurrentCycle", round(current_cycle_water, 1),
            uiValue=f"{current_cycle_water:.1f} L",
        )

        if dev.id not in self.energy_accumulators:
            self.energy_accumulators[dev.id] = 0.0
        self._update_indigo_energy_meter(
            dev, self.energy_accumulators[dev.id], current_cycle_kwh, cycle_running
        )

    async def _update_freezer(self, dev, appliance, status):
        """Standalone freezer — UNTESTED. Chest or upright, single compartment."""
        for src, dst in [
            ("Freezer_temp", "freezerTemperature"),
            ("Freezer_temperature", "freezerTemperature"),
            ("Temperature", "freezerTemperature"),
            ("Freezer_setpoint", "freezerSetpoint"),
            ("Freezer_target_temp", "freezerSetpoint"),
            ("Setpoint", "freezerSetpoint"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Freezer_door", "doorOpen"),
            ("Door", "doorOpen"),
            ("Super_freeze", "superFreeze"),
            ("Holiday_mode", "holidayMode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        # Freezers are always "on" if online — reflect that in onOffState.
        self._safe_update_state(dev, "onOffState", True)

    async def _update_wine_cooler(self, dev, appliance, status):
        """Wine cooler / wine cellar — UNTESTED. May have 1 or 2 zones."""
        for src, dst in [
            ("Zone1_temp", "zone1Temperature"),
            ("Zone1_temperature", "zone1Temperature"),
            ("Upper_zone_temp", "zone1Temperature"),
            ("Zone1_setpoint", "zone1Setpoint"),
            ("Upper_zone_setpoint", "zone1Setpoint"),
            ("Zone2_temp", "zone2Temperature"),
            ("Zone2_temperature", "zone2Temperature"),
            ("Lower_zone_temp", "zone2Temperature"),
            ("Zone2_setpoint", "zone2Setpoint"),
            ("Lower_zone_setpoint", "zone2Setpoint"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Door", "doorOpen"),
            ("Door_status", "doorOpen"),
            ("Light", "lightOn"),
            ("Interior_light", "lightOn"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        self._safe_update_state(dev, "onOffState", True)

    async def _update_oven(self, dev, appliance, status):
        """Oven / combi microwave — UNTESTED. Cycle-based with cavity temp,
        modes (bake / grill / microwave), and preheat state.
        """
        power_on = status.get("Power_switch", 0) == 1 or status.get("power", 0) == 1
        dev.updateStateOnServer("powerOn", power_on)

        machine_status = status.get("machine_status", 0)
        dev.updateStateOnServer("machineStatus", machine_status)

        for src, dst in [
            ("Operation_mode", "mode"),
            ("Cook_mode", "mode"),
            ("Cavity_temperature", "cavityTemperature"),
            ("Current_temperature", "cavityTemperature"),
            ("Target_temperature", "targetTemperature"),
            ("Set_temperature", "targetTemperature"),
            ("Remaining_time", "remainingTimeMinutes"),
            ("Selected_program_remaining_time_in_minutes", "remainingTimeMinutes"),
            ("Cooking_time", "cookingTimeMinutes"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Preheating", "preheating"),
            ("Preheat_reached", "preheatReached"),
            ("Door_open", "doorOpen"),
            ("Door_locked", "doorLocked"),
            ("Child_lock", "childLock"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        # Mode name guess — oven modes vary a lot by model
        mode = status.get("Operation_mode", status.get("Cook_mode", 0))
        oven_mode_names = {
            0: "Off", 1: "Bake", 2: "Fan Bake", 3: "Grill",
            4: "Fan Grill", 5: "Microwave", 6: "Combi", 7: "Defrost",
        }
        dev.updateStateOnServer("modeText", oven_mode_names.get(mode, f"Mode {mode}"))

        # Cycle-based like a dishwasher: running when machine_status == 2
        cycle_running = (machine_status == 2) or power_on
        dev.updateStateOnServer("cycleRunning", cycle_running)
        self._safe_update_state(dev, "onOffState", cycle_running)

        # Energy tracking (assumes washer-style key convention)
        energy_int = status.get("Electricit_consumption_int", 0)
        energy_decimal = status.get("Electricit_consumption_decimal", 0)
        current_cycle_kwh = energy_int + (energy_decimal / 100.0)
        self._safe_update_state(
            dev, "energyCurrentCycle", round(current_cycle_kwh, 2),
            uiValue=f"{current_cycle_kwh:.2f} kWh",
        )

        if dev.id not in self.energy_accumulators:
            self.energy_accumulators[dev.id] = 0.0
        self._update_indigo_energy_meter(
            dev, self.energy_accumulators[dev.id], current_cycle_kwh, cycle_running
        )

    async def _update_range_hood(self, dev, appliance, status):
        """Range hood / cooker hood — UNTESTED. Fan speed and light."""
        fan_speed = status.get("Fan_speed", status.get("Speed", 0))
        dev.updateStateOnServer("fanSpeed", fan_speed)
        fan_on = fan_speed > 0
        dev.updateStateOnServer("fanOn", fan_on)
        self._safe_update_state(dev, "onOffState", fan_on)

        for src, dst in [
            ("Light_brightness", "lightBrightness"),
            ("Brightness", "lightBrightness"),
            ("Filter_status", "filterStatus"),
            ("Filter_life", "filterStatus"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Light", "lightOn"),
            ("Light_switch", "lightOn"),
            ("Boost_mode", "boostMode"),
            ("Boost", "boostMode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

    async def _update_air_purifier(self, dev, appliance, status):
        """Air purifier — UNTESTED."""
        power_on = status.get("Power_switch", 0) == 1 or status.get("power", 0) == 1
        dev.updateStateOnServer("powerOn", power_on)
        self._safe_update_state(dev, "onOffState", power_on)

        for src, dst in [
            ("Operation_mode", "mode"),
            ("Mode", "mode"),
            ("Fan_speed", "fanSpeed"),
            ("PM25", "pm25"),
            ("PM2_5", "pm25"),
            ("PM_2_5", "pm25"),
            ("Filter_life", "filterLife"),
            ("Filter_remaining", "filterLife"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        if "Child_lock" in status:
            dev.updateStateOnServer("childLock", status["Child_lock"] == 1)

        # Mode name guess
        mode = status.get("Operation_mode", status.get("Mode", 0))
        purifier_mode_names = {
            0: "Off", 1: "Auto", 2: "Sleep", 3: "Manual", 4: "Turbo", 5: "Pollen",
        }
        dev.updateStateOnServer("modeText", purifier_mode_names.get(mode, f"Mode {mode}"))

        # Air quality band from PM2.5
        pm25 = status.get("PM25", status.get("PM2_5", status.get("PM_2_5", None)))
        if pm25 is not None:
            try:
                pm25_val = float(pm25)
            except (TypeError, ValueError):
                pm25_val = None
            if pm25_val is not None:
                # WHO / EPA-ish thresholds — µg/m³
                if pm25_val <= 12:
                    band = "Good"
                elif pm25_val <= 35:
                    band = "Moderate"
                elif pm25_val <= 55:
                    band = "Unhealthy for Sensitive"
                elif pm25_val <= 150:
                    band = "Unhealthy"
                elif pm25_val <= 250:
                    band = "Very Unhealthy"
                else:
                    band = "Hazardous"
                dev.updateStateOnServer("airQuality", band)

    async def _update_water_heater(self, dev, appliance, status):
        """Water heater / heat pump water heater — UNTESTED."""
        power_on = status.get("Power_switch", 0) == 1 or status.get("power", 0) == 1
        dev.updateStateOnServer("powerOn", power_on)
        self._safe_update_state(dev, "onOffState", power_on)

        for src, dst in [
            ("Operation_mode", "mode"),
            ("Mode", "mode"),
            ("Current_temperature", "currentTemperature"),
            ("Tank_temperature", "currentTemperature"),
            ("Water_temperature", "currentTemperature"),
            ("Target_temperature", "targetTemperature"),
            ("Set_temperature", "targetTemperature"),
            ("error_code", "errorCode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src])

        for src, dst in [
            ("Heating_active", "heatingActive"),
            ("Heater_on", "heatingActive"),
            ("Boost_mode", "boostMode"),
            ("Boost", "boostMode"),
            ("Vacation_mode", "vacationMode"),
            ("Holiday_mode", "vacationMode"),
        ]:
            if src in status:
                dev.updateStateOnServer(dst, status[src] == 1)

        # Mode name guess
        mode = status.get("Operation_mode", status.get("Mode", 0))
        wh_mode_names = {
            0: "Off", 1: "Eco", 2: "Comfort", 3: "Boost",
            4: "Vacation", 5: "Auto", 6: "Heat Pump", 7: "Electric",
        }
        dev.updateStateOnServer("modeText", wh_mode_names.get(mode, f"Mode {mode}"))

    async def _update_generic(self, dev, appliance, status):
        """Catch-all handler — dump raw status and log unrecognised keys."""
        # deviceType from the API for reference
        dev_type_name = getattr(appliance, "device_type_name", "Unknown")
        dev.updateStateOnServer("deviceType", dev_type_name)

        if "error_code" in status:
            dev.updateStateOnServer("errorCode", status["error_code"])

        # onOffState: mirror the online flag as a default; not much else we
        # can do without knowing the device.
        self._safe_update_state(dev, "onOffState", True)

    def _safe_update_state(self, dev, state_id, value, uiValue=None):
        """Update a device state, but skip silently if it doesn't exist.

        Existing appliance devices created under v1.4.0 (as type="custom") are
        missing states added in v1.4.1+ (onOffState, energyCurrentCycle,
        energyLastCycle, waterCurrentCycle, waterLastCycle). Writing to them
        produces "state key X not defined" errors on every poll. This helper
        skips the write in that case so legacy devices keep working — the
        one-shot warning from _check_appliance_migration tells the user how
        to get the full feature set.
        """
        if state_id not in dev.states:
            return
        if uiValue is not None:
            dev.updateStateOnServer(state_id, value, uiValue=uiValue)
        else:
            dev.updateStateOnServer(state_id, value)

    def _get_offline_grace_days(self, dev):
        """Parse the per-device offlineGraceDays config value. 0 (the
        default) disables the grace period entirely - offline shows
        immediately, exactly as before this feature existed.
        """
        raw = dev.pluginProps.get("offlineGraceDays", "0")
        try:
            days = float(raw)
        except (TypeError, ValueError):
            return 0
        return days if days > 0 else 0

    def _resolve_online_status(self, dev, is_online_now):
        """Decide the online state Indigo should actually show, folding in
        the optional per-device offline-grace-period: an appliance that's
        simply powered off between uses (a washing machine sitting idle,
        say) doesn't flip to "Offline" in Indigo - and look like a fault -
        until it's genuinely been quiet longer than the configured number
        of days.

        lastSeenOnline is a real, persisted Indigo state rather than just
        an in-memory value, so the grace-period clock survives a plugin
        restart intact instead of resetting (which would wrongly grant a
        fresh grace window to a device that's actually been offline for
        weeks) or being lost (for one that only just went quiet).
        """
        now = time.time()

        if dev.id not in self.last_online_timestamp:
            persisted = dev.states.get("lastSeenOnline", "")
            if persisted:
                try:
                    self.last_online_timestamp[dev.id] = datetime.strptime(
                        persisted, "%Y-%m-%d %H:%M:%S"
                    ).timestamp()
                except ValueError:
                    self.last_online_timestamp[dev.id] = now
            else:
                self.last_online_timestamp[dev.id] = now

        if is_online_now:
            self.last_online_timestamp[dev.id] = now
            self._safe_update_state(
                dev, "lastSeenOnline", datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            )
            return True

        grace_days = self._get_offline_grace_days(dev)
        if grace_days <= 0:
            return False

        elapsed_days = (now - self.last_online_timestamp[dev.id]) / 86400.0
        return elapsed_days < grace_days

    def _check_appliance_migration(self, dev):
        """One-shot check for washer devices that predate v1.4.1.

        These are missing several states and are of the wrong Indigo device
        type (custom vs sensor), so they won't be visible to HomeKit Bridge.
        Log a clear one-time instruction, then stay quiet. Only applies to
        the washer device type (connectLifeAppliance) since the other types
        didn't exist prior to v1.5.0.
        """
        if dev.deviceTypeId != "connectLifeAppliance":
            return
        if dev.id in self._migration_warned:
            return
        self._migration_warned.add(dev.id)

        # onOffState is only present on properly-created sensor devices with
        # SupportsOnState=true. Its absence is the reliable tell that the
        # device was created under v1.4.0 or earlier as type="custom".
        if "onOffState" not in dev.states:
            self.logger.warning(
                f"Appliance device '{dev.name}' was created under an older plugin "
                f"version and is missing some states added in v1.4.1+ "
                f"(onOffState, energyCurrentCycle, energyLastCycle, "
                f"waterCurrentCycle, waterLastCycle). The plugin will continue "
                f"to work but these features will be unavailable and the device "
                f"won't be visible to HomeKit Bridge."
            )
            self.logger.warning(
                f"To enable the full feature set, delete '{dev.name}' and "
                f"recreate it. Note that this will reset the energy/water "
                f"accumulator totals and any triggers pointing at the device "
                f"will need to be updated."
            )

    def _check_untested_appliance(self, dev):
        """One-shot warning for device types the plugin author hasn't verified
        against real hardware. Fires once per device per plugin session.
        """
        if dev.deviceTypeId not in self.UNTESTED_DEVICE_TYPES:
            return
        if dev.id in self._untested_warned:
            return
        self._untested_warned.add(dev.id)

        # Nicely format the device type name for the message
        friendly_names = {
            "connectLifeDryer":         "Tumble Dryer",
            "connectLifeDishwasher":    "Dishwasher",
            "connectLifeWasherDryer":   "Washer-Dryer Combo",
            "connectLifeFridge":        "Fridge / Freezer",
            "connectLifeFreezer":       "Standalone Freezer",
            "connectLifeWineCooler":    "Wine Cooler",
            "connectLifeAC":            "Air Conditioner",
            "connectLifeDehumidifier":  "Dehumidifier",
            "connectLifeAirPurifier":   "Air Purifier",
            "connectLifeOven":          "Oven / Combi Microwave",
            "connectLifeRangeHood":     "Range Hood",
            "connectLifeWaterHeater":   "Water Heater",
            "connectLifeGeneric":       "Generic Appliance",
        }
        friendly = friendly_names.get(dev.deviceTypeId, dev.deviceTypeId)

        self.logger.warning(
            f"'{dev.name}' is a {friendly} device — this device type has not "
            f"been tested as the plugin author does not have access to this "
            f"hardware. The plugin will do its best but some states may be "
            f"empty or wrong. Please open a GitHub issue at "
            f"https://github.com/durosity/Indigo-ConnectLife/issues with the "
            f"output of the 'Generate Debug Report' button on the device's "
            f"config UI to help improve support for this device type."
        )

    def _fire_cycle_completed_triggers(self, dev):
        """Fire any 'cycleCompleted' triggers configured for this device."""
        try:
            for trigger in indigo.triggers.iter("self.cycleCompleted"):
                # Triggers without a deviceId scope fire for any device,
                # otherwise only fire for the matching one.
                trig_dev_id = trigger.pluginProps.get("deviceId")
                if not trig_dev_id or int(trig_dev_id) == dev.id:
                    indigo.trigger.execute(trigger)
        except Exception as e:
            self.logger.error(f"Error firing cycleCompleted trigger: {e}")
            self.logger.debug(traceback.format_exc())

    # ------------------------------------------------------------------
    # Error classification
    # ------------------------------------------------------------------

    # HTTP status code names for the ones we're likely to see from ConnectLife.
    # Anything 5xx is treated as a transient server-side problem and gets the
    # throttled-logging treatment so the log isn't flooded during an outage.
    _HTTP_STATUS_NAMES = {
        500: "Server Error",
        502: "Bad Gateway",
        503: "Service Unavailable",
        504: "Gateway Timeout",
    }

    def _classify_error(self, error_msg):
        """Classify an error string into (short_status, is_transient).

        short_status is suitable for the device's `status` state and the log.
        is_transient is True for 5xx / network / timeout problems that should
        be throttled rather than logged on every poll.
        """
        lower = error_msg.lower()

        # HTTP status from the connectlife library's "status=NNN" pattern,
        # or any bare 3-digit code in the message.
        m = re.search(r"status\s*=\s*(\d{3})", error_msg) or re.search(r"\b([45]\d{2})\b", error_msg)
        if m:
            code = int(m.group(1))
            if 500 <= code <= 599:
                name = self._HTTP_STATUS_NAMES.get(code, "Server Error")
                return (f"{name} ({code})", True)
            if code == 401 or code == 403:
                return (f"Auth Failed ({code})", False)
            if code == 429:
                return ("Rate Limited (429)", True)
            return (f"HTTP {code}", False)

        # Network / timeout patterns
        if "timeout" in lower or "timed out" in lower:
            return ("Timeout", True)
        if any(s in lower for s in ("connection reset", "connection refused",
                                    "connection aborted", "cannot connect",
                                    "name resolution", "nodename nor servname",
                                    "temporary failure")):
            return ("Connection Failed", True)

        # Anything else — keep it short for the device state.
        snippet = error_msg.strip().splitlines()[0][:60]
        return (f"Error: {snippet}", False)

    # ------------------------------------------------------------------
    # Config UI helpers
    # ------------------------------------------------------------------

    def getAccountDevices(self, filter="", valuesDict=None, typeId="", targetId=0):
        """Return list of account devices for dropdown."""
        devices = []
        for dev in indigo.devices.iter("self.connectLifeAccount"):
            devices.append((dev.id, dev.name))
        return devices

    def getAppliances(self, filter="", valuesDict=None, typeId="", targetId=0):
        """Return list of appliances for the selected account."""
        appliances = []

        self.logger.debug(f"getAppliances called with valuesDict: {valuesDict}")

        if valuesDict is None:
            return appliances

        account_dev_id = valuesDict.get("accountDevice")
        if not account_dev_id:
            return appliances

        try:
            account_dev_id = int(account_dev_id)
        except (ValueError, TypeError):
            self.logger.debug(f"Invalid account_dev_id: {account_dev_id}")
            return appliances

        if account_dev_id in self.appliance_cache:
            cached = self.appliance_cache[account_dev_id]
            self.logger.debug(
                f"Using cached appliances for account {account_dev_id}: {cached}"
            )
            return cached

        self.logger.debug(f"No cached appliances for account {account_dev_id}")
        return appliances

    def refreshApplianceList(self, valuesDict, typeId, devId):
        """Callback to refresh the appliance list from the account device cache."""
        self.logger.debug("Fetch Appliances button clicked")

        account_dev_id = valuesDict.get("accountDevice")
        if not account_dev_id:
            self.logger.error("No account device selected")
            return valuesDict

        try:
            account_dev_id = int(account_dev_id)
        except (ValueError, TypeError):
            self.logger.error("Invalid account device ID")
            return valuesDict

        if account_dev_id in self.appliance_cache:
            appliance_list = self.appliance_cache[account_dev_id]
            self.logger.info(f"Found {len(appliance_list)} appliances:")
            for puid, name in appliance_list:
                self.logger.info(f"  - {name} (ID: {puid})")

            # If there's only one appliance, auto-select it
            if len(appliance_list) == 1:
                valuesDict["applianceId"] = appliance_list[0][0]
                self.logger.info(
                    f"Auto-selected the only appliance: {appliance_list[0][1]}"
                )

            self.logger.info(
                "Appliances loaded. You can now select one from the dropdown."
            )
        else:
            self.logger.warning(
                "No appliances found yet. The account device needs to complete "
                "its first update cycle."
            )
            self.logger.info("Please wait a moment and try clicking the button again.")

        return valuesDict

    def generateDebugReport(self, valuesDict, typeId, devId):
        """Generate a debug report for forum posting."""
        try:
            dev = indigo.devices[devId]

            # Pull the cached API appliance object (NOT the Indigo dev)
            appliance = self.appliance_objects.get(dev.id)
            if appliance is None:
                self.logger.error(
                    "Cannot generate report - no appliance data available yet. "
                    "Wait for the first update cycle to complete and try again."
                )
                return valuesDict

            status = appliance.status_list
            if not status:
                self.logger.error("Cannot generate report - no status data available")
                return valuesDict

            self.logger.info("=" * 80)
            self.logger.info(
                "CONNECTLIFE DEBUG REPORT - COPY EVERYTHING BELOW THIS LINE"
            )
            self.logger.info("=" * 80)
            self.logger.info(f"Plugin Version: {self.pluginVersion}")
            self.logger.info(f"Device Name: {dev.name}")
            self.logger.info(
                f"Device Type: {getattr(appliance, 'device_type_name', 'Unknown')}"
            )
            self.logger.info(
                f"Device Type Code: {getattr(appliance, 'device_type_code', 'Unknown')}"
            )
            self.logger.info(
                f"Device Feature: {getattr(appliance, 'device_feature_name', 'Unknown')}"
            )
            self.logger.info(
                f"Device Feature Code: "
                f"{getattr(appliance, 'device_feature_code', 'Unknown')}"
            )
            self.logger.info(f"Device PUID: {getattr(appliance, 'puid', 'Unknown')}")
            self.logger.info("")
            self.logger.info("Current Status Data:")
            self.logger.info("-" * 80)

            sorted_status = dict(sorted(status.items()))
            formatted_json = json.dumps(sorted_status, indent=2)
            for line in formatted_json.split("\n"):
                self.logger.info(line)

            self.logger.info("-" * 80)
            self.logger.info("All Available Properties:")
            self.logger.info(", ".join(sorted(status.keys())))

            # Fetch the gateway's own property schema and static device data
            # for this exact type/feature code. This is what actually lets
            # us fix an untested device type without anyone needing to own
            # one: whoever has the real hardware generates this report, and
            # we get the canonical property names straight from Hisense's
            # own servers rather than guessing.
            try:
                account_dev_id = int(dev.pluginProps.get("accountDevice", 0))
            except (ValueError, TypeError):
                account_dev_id = 0
            api = self.api_instances.get(account_dev_id)

            if api is not None:
                loop = asyncio.new_event_loop()
                try:
                    self.logger.info("-" * 80)
                    self.logger.info("Gateway Property Schema (get_property_list):")
                    try:
                        prop_list = loop.run_until_complete(
                            api.get_property_list(
                                appliance.device_type_code,
                                appliance.device_feature_code,
                            )
                        )
                        self.logger.info(json.dumps(prop_list, indent=2, sort_keys=True))
                    except Exception as e:
                        self.logger.info(f"(unavailable: {e})")

                    self.logger.info("-" * 80)
                    self.logger.info("Gateway Static Data (query_static_data):")
                    try:
                        static_data = loop.run_until_complete(
                            api.query_static_data(appliance.puid)
                        )
                        self.logger.info(json.dumps(static_data, indent=2, sort_keys=True))
                    except Exception as e:
                        self.logger.info(f"(unavailable: {e})")
                finally:
                    loop.close()
            else:
                self.logger.info("-" * 80)
                self.logger.info(
                    "(Gateway schema unavailable - no active API session for the "
                    "parent account yet. Wait for a poll to complete and try again.)"
                )

            self.logger.info("=" * 80)
            self.logger.info(
                "END OF DEBUG REPORT - COPY EVERYTHING ABOVE THIS LINE"
            )
            self.logger.info("=" * 80)
            self.logger.info("")
            self.logger.info(
                "Please copy the debug report above and paste it into your forum post."
            )
            self.logger.info(
                "This will help us add support for your specific appliance!"
            )

        except Exception as e:
            self.logger.error(f"Error generating debug report: {e}")
            self.logger.debug(traceback.format_exc())

        return valuesDict

    # ------------------------------------------------------------------
    # Actions
    # ------------------------------------------------------------------

    def _reset_energy_and_water(self, dev):
        """Zero out both our custom accumulators and Indigo's standard states."""
        self.energy_accumulators[dev.id] = 0.0
        self.water_accumulators[dev.id] = 0.0
        # Our custom states (may not exist on all types)
        self._safe_update_state(dev, "energyAccumTotal", 0.0, uiValue="0.00 kWh")
        self._safe_update_state(dev, "waterAccumTotal", 0.0, uiValue="0.00 L")
        # Indigo's standard energy meter states (present when SupportsEnergyMeter)
        self._safe_update_state(dev, "accumEnergyTotal", 0.0, uiValue="0.00 kWh")
        self._safe_update_state(dev, "curEnergyLevel", 0.0, uiValue="0 W")
        # Clear the delta-power tracking so we don't spike the next reading
        if dev.id in self.last_energy_reading:
            del self.last_energy_reading[dev.id]

    def actionResetEnergy(self, pluginAction, dev):
        """Reset the energy and water accumulators for a device."""
        self.logger.info(f"Resetting energy and water accumulators for {dev.name}")
        self._reset_energy_and_water(dev)
        self.logger.info("Accumulators reset to 0.00 kWh and 0.00 L")

    def actionControlUniversal(self, action, dev):
        """Handle universal device actions like energy meter reset and status request."""
        if action.deviceAction == indigo.kUniversalAction.EnergyReset:
            self.logger.info(f"Energy reset requested for {dev.name}")
            self._reset_energy_and_water(dev)
            self.logger.info("Accumulators reset to 0.00 kWh and 0.00 L")

        elif action.deviceAction == indigo.kUniversalAction.EnergyUpdate:
            self.logger.info(
                f"Energy update requested for {dev.name} "
                f"(no action needed - updates automatic)"
            )

        elif action.deviceAction == indigo.kUniversalAction.RequestStatus:
            self.logger.info(f"Status update requested for {dev.name}")
            # Force an immediate refresh on the parent account thread.
            try:
                account_dev_id = int(dev.pluginProps.get("accountDevice", 0))
            except (ValueError, TypeError):
                account_dev_id = 0

            api = self.api_instances.get(account_dev_id)
            if api is None:
                self.logger.warning(
                    f"Cannot refresh {dev.name} - no API instance for parent account "
                    f"yet. The next scheduled poll will pick it up."
                )
                return

            # Run the async update in a short-lived loop on the calling thread.
            # This is fine for an on-demand action; the long-lived per-account
            # polling thread continues to drive routine updates.
            loop = asyncio.new_event_loop()
            try:
                appliances = loop.run_until_complete(api.get_appliances())
                loop.run_until_complete(self.update_appliance(dev, api, appliances))
            except Exception as e:
                self.logger.error(f"Error refreshing status for {dev.name}: {e}")
                self.logger.debug(traceback.format_exc())
            finally:
                loop.close()

    # ------------------------------------------------------------------
    # Data logging
    # ------------------------------------------------------------------

    def log_cycle_data(self, device_name, status):
        """Log raw cycle data to file for analysis."""
        try:
            if self.data_log_file is None:
                log_path = os.path.expanduser("~/Documents/ConnectLife_Cycle_Data.json")
                self.data_log_file = open(log_path, "a")
                self.logger.info(f"Data logging started. Writing to: {log_path}")

            timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            log_entry = {
                "timestamp": timestamp,
                "device": device_name,
                "status": status,
            }
            self.data_log_file.write(json.dumps(log_entry) + "\n")
            self.data_log_file.flush()
        except Exception as e:
            self.logger.error(f"Error logging cycle data: {e}")

    # ------------------------------------------------------------------
    # Menu items
    # ------------------------------------------------------------------

    def toggleDataLogging(self):
        """Toggle cycle data logging."""
        if self.data_logging_enabled:
            self.logger.info("Turning off cycle data logging")
            self.data_logging_enabled = False
            if self.data_log_file:
                try:
                    self.data_log_file.close()
                except Exception:
                    pass
                self.data_log_file = None
        else:
            self.logger.info("Turning on cycle data logging")
            self.data_logging_enabled = True
            log_path = os.path.expanduser("~/Documents/ConnectLife_Cycle_Data.json")
            self.logger.info(f"Data will be logged to: {log_path}")

    def toggleDebugging(self):
        """Toggle debug logging."""
        if self.debug:
            self.logger.info("Turning off debug logging")
            self.debug = False
            self.logger.setLevel(logging.INFO)
        else:
            self.logger.info("Turning on debug logging")
            self.debug = True
            self.logger.setLevel(logging.DEBUG)
