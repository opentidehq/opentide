# Configuration schemas (test data)

`schemas/` is a snapshot of the configuration TOML schemas as the retired Python package wrote them
(`uv run python -m opentide.generation.configuration_schemas`, a command the Rust core replaced). Today's
are generated from `opentide-schema`'s configuration models:
`opentide_schema::generate::configuration::configuration_schemas()`, rendered by `render`, which is
what the language server serves.

The files here came from opentide at `615cbdc` (the `claude/friendly-bardeen-y8tdxm` branch, after CoreTIDE's `[tide]` table was dropped). Only
the tests read them (`crates/opentide-analysis/tests/configuration.rs`): they
exercise the engine's schema walker for hover and completion. The engine
bundles no configuration schema. At run time the language server generates
them from `opentide-schema` (`opentide_analysis::ConfigurationSchemas`), the
models it validates with, so these copies going stale changes nothing a user
sees. Do not edit them by hand. A test that needs a newer schema writes
`configuration_schemas()`'s documents here and updates `fuzz/src/lib.rs` (its
`schema!` list and `CONFIGURATION_FILES`);
`crates/opentide-analysis/tests/config_fuzz_regressions.rs` holds the `schema!`
list to this directory and `CONFIGURATION_FILES` to its own `FILES`.
