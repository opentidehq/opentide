#### `opentide-lsp`
- **A change in the folder a linked `objects/` leads to is indexed** ([#4960](https://github.com/opentidehq/opentide/issues/4960)): `workspace/symbol`, references and lenses follow a `workspace/didChangeWatchedFiles` event that names the file by its real path.
