#### `opentide-lsp`
- **No-watcher clients get changes made while the workspace loads** ([opentide#2320](https://github.com/opentidehq/opentide/issues/2320)). A file written or deleted just after start could stay unseen until the next change reported to the server. On first use the workspace reads again the configuration and each file that differs.
