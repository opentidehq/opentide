#### `opentide-lsp`
- **The `METADATA` quick fix no longer writes inside a quoted source** ([#4846](https://github.com/opentidehq/opentide/issues/4846)). `esql_metadata_id`'s fix read `FROM "a\"b"` as ending at the escaped quote, and `FROM """a""""` one quote early, and put the clause inside the string. Such a source now gets the suggestion without an edit.
