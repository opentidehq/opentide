#### `opentide-lsp`
- **`workspace/didChangeWatchedFiles` refreshes every link that leads to the file** ([opentide#2318](https://github.com/opentidehq/opentide/issues/2318)). Links to a link that was pointed elsewhere, and links whose target returns, are read again. Each event resolves the links again.
