#### `opentide-lsp`
- **A client with no file watcher gets `visibility.toml` changes** ([opentide#2314](https://github.com/opentidehq/opentide/issues/2314)). Closed files kept the declared datasets of the last install, so `kql_table_not_declared` stayed missing. The server now installs them again when the file's text changes.
