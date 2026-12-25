#### `opentide-lsp`
- **Three new diagnostics** ([#5137](https://github.com/opentidehq/opentide/issues/5137)). `name_unused` is a KQL `let` that nothing reads. `technique_removed` is an ATT&CK technique that was removed, with a quick fix that writes its replacement. `false_positives_empty` is a rule that names no false positive. Their levels follow `lint.toml`.
