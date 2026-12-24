#### `opentide-lsp`
- **The object index reads the folders `paths.toml` names** ([#4917](https://github.com/opentidehq/opentide/issues/4917)): `workspace/diagnostic`, `workspace/symbol`, references and lenses cover the closed objects of a folder outside `objects/`, as `validate` does, and follow a change of `paths.toml`.
