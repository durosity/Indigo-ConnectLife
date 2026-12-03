# Changelog

## v1.5.5 - 2026-12-03

Fresh history baseline for Indigo Plugin Store submission. Previous repo
history (the original v1.3.0 "vibe coded" release from December 2025, plus
an unpublished v1.5.1 tag that never became a real release) has been
replaced with a single clean commit.

### Repo structure
- Plugin bundle renamed from `ConnectedLife/` to `ConnectLife.indigoPlugin/`
  so the Plugin Store recognises it.
- `CFBundleIdentifier` unchanged (`com.durosity.indigoplugin.connectlife`) -
  existing installs and devices are not affected.

### Plugin changes since the last published release (v1.3.0)
- Twelve additional appliance types (dryer, dishwasher, washer-dryer combo,
  fridge, freezer, wine cooler, AC, dehumidifier, air purifier, oven, range
  hood, water heater), each marked untested until confirmed against real
  hardware, with a one-shot log warning and a "Generate Debug Report"
  button that also pulls the live property schema for that device from
  the gateway.
- Cloud-authoritative energy and water statistics (energyConsumptionCurve /
  air_duct_energy), independent of the local cycle-tracking accumulator.
- Fault code reporting (get_self_check) and best-effort program-name
  lookup (query_system_data).
- Per-device "offline grace period" option, so an appliance that's simply
  powered off between uses doesn't show as a fault in Indigo.
- Fixed an energy-meter regression and a dependency pin that had left the
  plugin unable to log in to ConnectLife's current backend at all.
