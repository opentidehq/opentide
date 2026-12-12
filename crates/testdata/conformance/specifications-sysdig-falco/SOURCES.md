# specifications-sysdig-falco

The fixtures of `specs/platforms/sysdig-falco-1.0.md` (contract `sysdig.falco::1.0`),
copied from opentidehq/specifications `fixtures/platforms/sysdig-falco/` at d905947
(#158). `valid/` reads with no finding against the tenants `sysdig-eu3` and `sysdig-us2`;
the first comment line of each `invalid/` file names the code it raises.
`crates/opentide-workspace/tests/specifications_sysdig_falco.rs` runs them.
