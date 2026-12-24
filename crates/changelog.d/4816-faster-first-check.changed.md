#### `opentide-lsp`
- **The first `workspace/diagnostic` does less work** ([#4816](https://github.com/opentidehq/opentide/issues/4816)): a file no editor has open is analysed from the workspace's own parse, for its diagnostics alone, and its path and text are read from the disk once. The findings are the same.
#### `opentide-workspace`
- **`Workspace::editor_lint` reads no object file again** ([#4816](https://github.com/opentidehq/opentide/issues/4816)): a finding is placed in the text of the parse it was made from. `validate`'s vocabulary check skips the fields an object does not write.
