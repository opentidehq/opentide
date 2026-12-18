# specifications-splunk-macros

The fixtures of `specs/platforms/splunk-macros-1.0.md` (contract `splunk.macros::1.0`, RFC 0033),
copied from opentidehq/specifications `fixtures/platforms/splunk-macros/` at 5169565
(specifications#209, draft). Each file of `valid/` and `invalid/` is the `[[macros]]` tables of a
`.opentide/configurations/platforms/splunk.toml` whose `[[tenants]]` are `tenant.toml`'s
`splunk-prod` (app `search`) and `splunk-es` (app `SplunkEnterpriseSecuritySuite`). `valid/` reads
with no finding; the first comment line of each `invalid/` file names the code it raises.
`resolution.json` holds the resolution and expansion cases, against `valid/splunk-macros.toml` and
the snapshot `snapshot/splunk-prod/` (`.opentide/catalogs/splunk/splunk-prod/`); `splunk-es` has
none. `crates/opentide-workspace/tests/specifications_splunk_macros.rs` and
`crates/opentide-analysis/tests/splunk_macros.rs` run them.
