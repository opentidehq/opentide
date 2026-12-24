#### `opentide-core`
- **A finding carries the dataset it says is undeclared** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). `Diagnostic` has a new public field, `undeclared`: the platform and the name a `[[logsources]]` entry would declare.
- **`PlatformId` is in `opentide_core::platform`** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). `opentide_schema::platforms` still exports it.
#### `opentide-kql`
- **`Dialect::platform` returns a `PlatformId`** instead of its text ([#4704](https://github.com/opentidehq/opentide/issues/4704)).
#### `opentide-schema`
- **`PlatformId::spec` is now `Platform::of`** ([#4704](https://github.com/opentidehq/opentide/issues/4704)).
