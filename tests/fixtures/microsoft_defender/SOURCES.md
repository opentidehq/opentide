# Sources

Copied unchanged from [opentidehq/specifications](https://github.com/opentidehq/specifications) at `6e18324e1f271af750b97e09b4752eb001c684da` (the Defender spec 1.2, specifications#114; RFC 0021):

- `microsoft-defender.yaml`, `microsoft-defender-complete.yaml`, `microsoft-defender-minimal.yaml`: `fixtures/platforms/`
- `rule-microsoft-defender*.api.json`, `graph-beta-properties.json`: `fixtures/platforms/microsoft-defender/`
- `invalid/`: `fixtures/invalid/rule-microsoft-defender-*.yaml`

The tests compare the compiled bodies with the `.api.json` goldens byte for byte, check the invalid rules' codes, and check beta coverage against the property snapshot.
