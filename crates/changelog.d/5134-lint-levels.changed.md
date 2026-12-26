#### `opentide-lsp`
- **Warnings and notes follow `lint.toml`** ([#5134](https://github.com/opentidehq/opentide/issues/5134)). A diagnostic that is not an error has the level its code has in `[codes]`, `[[overrides]]` and the check's `severity`, and is gone when that is `off`. An `advisory` is published as Information and an `info` as Hint; file name and metadata notes were Information.
