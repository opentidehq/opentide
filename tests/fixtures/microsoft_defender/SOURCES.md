# Sources

Copied from [opentidehq/specifications](https://github.com/opentidehq/specifications) at `b624cdc786f1192b6c5cf819428b3c174d180843` (the Defender spec 1.3, specifications#128; RFC 0021):

- `microsoft-defender.yaml`, `microsoft-defender-complete.yaml`, `microsoft-defender-minimal.yaml`: `fixtures/platforms/`
- `rule-microsoft-defender*.api.json`, `graph-beta-properties.json`: `fixtures/platforms/microsoft-defender/`
- `rule-microsoft-defender.get.api.json` (new in 1.3): the update golden as Graph stores it, which the stored rule comparison reads as unchanged
- `invalid/`: `fixtures/invalid/rule-microsoft-defender-*.yaml`

Three goldens are not byte for byte the spec's: `rule-microsoft-defender.update.api.json`, `rule-microsoft-defender-minimal.update.api.json` and `rule-microsoft-defender.disable.api.json`. An update sends an explicit value for every key the block can set (#1891), so these bodies also carry members the spec's goldens omit: empty lists and objects for the unset entity mappings, automated actions, custom details and device groups, and, in the minimal rule, the lookback the frequency fixes (`PT4H`). Follow-up: bring the spec's goldens to this form. Every other file is copied unchanged.

The tests compare the compiled bodies with the `.api.json` goldens byte for byte, check the invalid rules' codes, and check beta coverage against the property snapshot.
