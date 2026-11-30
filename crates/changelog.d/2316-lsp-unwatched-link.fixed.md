#### `opentide-lsp`
- **A client with no file watcher gets links that change** ([opentide#2316](https://github.com/opentidehq/opentide/issues/2316)). A file that stopped being a link, or a link pointed elsewhere, with the same text kept its old findings. A change of link now counts as a change of the file.
