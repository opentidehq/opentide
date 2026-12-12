# specifications-sysdig-falco

The fixtures of `specs/platforms/sysdig-falco-1.0.md` (contract `sysdig.falco::1.0`, rev. 3),
copied from opentidehq/specifications `fixtures/platforms/sysdig-falco/` at d905947
(#158). Each file is the `[[macros]]` and `[[lists]]` tables of a
`.opentide/configurations/platforms/sysdig.toml` (rev. 3; opentide#3560 moved them there from
1.3.0's `platforms/sysdig-falco.toml`, whose name the first comment of `valid/sysdig-falco.toml`
still carries). `valid/` reads with no finding in a `sysdig.toml` whose `[[tenants]]` are
`sysdig-eu3` and `sysdig-us2`; the first comment line of each `invalid/` file names the code it
raises. `crates/opentide-workspace/tests/specifications_sysdig_falco.rs` appends each file to
such a `sysdig.toml` and runs it.
