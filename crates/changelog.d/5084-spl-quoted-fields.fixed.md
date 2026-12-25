#### `opentide-spl`
- **A field in double quotes, and extra commas in a list, parse** ([#5084](https://github.com/opentidehq/opentide/issues/5084)): `sort`, `join`, `makemv`, `regex` and `fieldformat` take `"Display Name"`, and a list of fields takes a comma before, after or twice between its fields, as Splunk does. A `SortItem` may hold a `Str`, and a `Comparison`'s field is a `NameOrString`.
