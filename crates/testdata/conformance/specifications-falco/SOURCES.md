# Falco definition fixtures of the opentide specifications

Copied unchanged from [opentidehq/specifications](https://github.com/opentidehq/specifications) at `7b6ed923fadd40026d164c11f5ee9a0a183f2cae`, licensed CC BY 4.0. They are the spec's synthetic examples of `falco::1.0` (`specs/objects/falco-1.0.md`, RFC 0029), not Sysdig's own macros or lists. Each invalid file's header comment names the codes it expects; `crates/opentide-workspace/tests/specifications_falco.rs` validates each in a workspace and asserts them.

| File | From | Expected |
|------|------|----------|
| `falco-list-1.0.yaml` | `fixtures/valid/` | no error |
| `falco-macro-1.0.yaml` | `fixtures/valid/` | no error |
| `falco-macro-append-1.0.yaml` | `fixtures/valid/` | no error |
| `falco-append-condition.yaml` | `fixtures/invalid/` | `falco_append_condition` |
| `falco-definition-name.yaml` | `fixtures/invalid/` | `falco_definition_name` |
| `falco-platform-key.yaml` | `fixtures/invalid/` | `falco_definition_platform` |
| `falco-platform-other.yaml` | `fixtures/invalid/` | `falco_definition_platform` |
| `falco-two-kinds.yaml` | `fixtures/invalid/` | `falco_definition_kind` |
