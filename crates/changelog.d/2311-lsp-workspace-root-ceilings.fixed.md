#### `opentide-lsp`
- **`workspace_root` stops where `opentide validate` stops** ([opentide#2311](https://github.com/opentidehq/opentide/issues/2311)). It looked above `GIT_CEILING_DIRECTORIES` and above the git work tree that holds the file. It now stops at both, so `analyze` and a document outside every workspace folder get the command line's root.
