#### `opentide-workspace`
- **`QueryObject` holds the object's `document`, not its `source`, and owns its fields** ([#4806](https://github.com/opentidehq/opentide/issues/4806)): `QueryCheck::check` takes the objects by value, and `document.source()` is the text `source` was.
