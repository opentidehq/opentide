#### `opentide-workspace`
- **`Workspace::editor_lint` lists a linked file's findings once** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). Findings filed under a symbolic link are dropped when the file it names is linted too, and asked for a resolved file it prefers the file's own path over a link's.
