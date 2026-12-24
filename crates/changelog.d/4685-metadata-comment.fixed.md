#### `opentide-core`
- **`names_tide_schema` finds the `metadata:` block when a comment follows the key** ([#4685](https://github.com/opentidehq/opentide/issues/4685)). Outside an `objects/` folder, the language server did not check a document whose block opened with `metadata: # note`.
