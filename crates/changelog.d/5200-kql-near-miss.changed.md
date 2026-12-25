#### `opentide-kql`
- **A Sentinel table that looks misspelt is a warning until the workspace declares its tables** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). `kql_table_misspelt` rejected queries that read a saved function, such as `ADOAuditLogs`. It stays an error where `visibility.toml` declares a `sentinel` log source, and for a table's name in another case.
