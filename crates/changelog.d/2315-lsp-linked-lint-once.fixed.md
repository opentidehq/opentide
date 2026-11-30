#### `opentide-lsp`
- **A link to an object file and the file it names have lint's findings once** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). Lint reads each path of an object file under its own name and the findings are placed by the resolved file, so both paths' findings landed on it. A link's findings are left out when the file has its own.
#### `opentide-workspace`
- **`Workspace::editor_lint` names a file by its own path before a link's** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). Asked for a resolved file, it took the first entry that was the file or a link to it, so a link that sorted first stood for it.
