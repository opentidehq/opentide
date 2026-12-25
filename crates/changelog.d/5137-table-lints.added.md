#### `opentide-lsp`
- **Two new diagnostics** ([#5137](https://github.com/opentidehq/opentide/issues/5137)). `name_unused` is a KQL `let` that nothing reads. `technique_removed` is an ATT&CK technique that was removed, with a quick fix that writes its replacement. Their levels follow `lint.toml`.
