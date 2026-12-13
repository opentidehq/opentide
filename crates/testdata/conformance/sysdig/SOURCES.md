# Sources

Every rule in this directory is written by hand for opentide, in the shape of
a Sysdig Secure custom rule (`configurations.sysdig`, sysdig-1.1). None is
Sysdig's own rule, macro or list text. The field, event-type and source names
are those Sysdig serves for each source (`data/catalogs/sysdig/fields.toml`
records where each comes from). Copyright the opentide authors, under the
repository's licence.

| Directory | What it holds |
| --- | --- |
| `valid/` | At least one rule for each source a custom rule may name (`opentide_core::sysdig`). Each has no finding of any kind |
| `invalid/` | A deliberate fault for each source whose fields are checked against an exact list: a misspelt field, a field Sysdig does not serve, a field of another source, an operator the field's type refuses, a parse error. Each names its expected code in its first line. A misspelt macro, which a tenant could define, names the warning and suggestion it expects |

`crates/opentide-analysis/tests/sysdig_conformance.rs` checks them.
