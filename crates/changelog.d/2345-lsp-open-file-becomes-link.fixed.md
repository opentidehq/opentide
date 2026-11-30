#### `opentide-lsp`
- **`didChangeWatchedFiles` reads links to an open file again** ([opentide#2345](https://github.com/opentidehq/opentide/issues/2345)). A link whose file became a link, was deleted or came back is read again though its text did not change, and every open document that leads to the file the event is for is checked for the file it names now.
