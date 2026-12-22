# specifications-inflight-deployment

The fixtures of the inflight id record (`inflight.deployment::1.0`, `specs/deployment-state.md`
"Inflight id record"), copied from opentidehq/specifications `fixtures/inflight/deployment/` at
31ab5d9 (deployment-state 1.23). Each file of `valid/` loads and renders back byte for byte; each file of `invalid/` fails
with the code `crates/opentide-workspace/src/state/inflight_tests.rs` lists for it (the table of
the specification's `scripts/inflight_deployment_fixtures.py`, `EXPECTED_INVALID_RECORDS`): every
one is checked under the file name that script gives it (`uuid-mismatch.json` under the `…042` name).
