# Sources

Copied from [opentidehq/specifications](https://github.com/opentidehq/specifications) at `323f839141ff9f51622f13c26b1bb9fbecaaa611` (the Defender spec 1.5, specifications#134; RFC 0021):

- `microsoft-defender.yaml`, `microsoft-defender-complete.yaml`, `microsoft-defender-minimal.yaml`: `fixtures/platforms/`
- `rule-microsoft-defender*.api.json`, `graph-beta-properties.json`: `fixtures/platforms/microsoft-defender/`
- `rule-microsoft-defender.get.api.json` (new in 1.3): the update golden as Graph stores it, which the stored rule comparison reads as unchanged
- `invalid/`: `fixtures/invalid/rule-microsoft-defender-*.yaml`

Every file is copied unchanged. Since 1.4 (specifications#129), the update and disable goldens carry the explicit values an update sends for unset keys (#1891), so opentide's bodies equal the spec's byte for byte. 1.5 (specifications#134, the dry run that reads each rule, #3437) changes no fixture.

The tests compare the compiled bodies with the `.api.json` goldens byte for byte, check the invalid rules' codes, and check beta coverage against the property snapshot.
