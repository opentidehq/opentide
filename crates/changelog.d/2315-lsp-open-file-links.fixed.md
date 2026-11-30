#### `opentide-lsp`
- **`workspace/didChangeWatchedFiles` for an open file refreshes links to it** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). The event was dropped for open documents, so a symbolic link to the file, which reads the disk, kept its old findings. Links whose text changed or whose file is gone are read again.
