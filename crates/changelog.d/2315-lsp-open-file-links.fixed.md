#### `opentide-lsp`
- **`workspace/didChangeWatchedFiles` for an open object file reads the links to it again** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). The event was dropped for an open document, as the buffer stands for the file, but a link to it that is no open document reads the disk. A link whose text changed, or whose file is gone, is read again.
