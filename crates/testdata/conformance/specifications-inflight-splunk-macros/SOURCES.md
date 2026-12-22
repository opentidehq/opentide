# specifications-inflight-splunk-macros

The fixtures of the Splunk search macros inflight record (`splunk.macros.inflight::1.0`,
`specs/deployment-state.md` "Name-keyed state in pull requests", `specs/platforms/splunk-macros-1.0.md`
"The inflight record"), copied from opentidehq/specifications `fixtures/inflight/splunk-macros/` at
d031f2d (deployment-state 1.25). The file of `valid/` loads and renders back byte for byte; each file
of `invalid/` fails with `deployment_state_shape` and the message of its own defect, which `crates/opentide-workspace/src/state/inflight/named_tests.rs` lists
for it (the table of the specification's `scripts/inflight_name_keyed_fixtures.py`,
`EXPECTED_INVALID["splunk-macros"]`): every one is checked under the file name that script gives it
(`tenant-mismatch.json` under the `splunk-es.json` name, the rest under `splunk-prod.json`).
