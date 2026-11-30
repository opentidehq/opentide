#### `opentide-lsp`
- **A client with no file watcher gets changes made while the workspace loads** ([opentide#2320](https://github.com/opentidehq/opentide/issues/2320)). A file written or deleted just after start could stay unseen until the next change reported to the server. The workspace's first use now reads again each file that differs, and the configuration.
