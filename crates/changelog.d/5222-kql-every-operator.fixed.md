#### `opentide-kql`
- **Every operator is read as Kusto reads it.** All short queries of each operator were put to Microsoft's parser and to ours, and the wrong verdicts are gone ([#5222](https://github.com/opentidehq/opentide/issues/5222)).
  - Accepted now: `count as Name`, `search * and "x"`, `distinct *, b`, `parse-kv ... with ()`, a hint after `take`, `limit` and `sample`, several options of `consume`, and `(a) + 1` or `(a) == b` where a table could stand.
  - Errors now: `parse-kv` without its columns, a `dynamic([...])` that ends in a comma, a `datatable` value or a parameter's default that is computed, `let f = view()` without a body, `externaldata` after a pipe, an unknown `hint.x`, and a computed `render` property.
- **`count as Name` names its column**, and `distinct *, x = 1` keeps every column and adds `x` ([#5222](https://github.com/opentidehq/opentide/issues/5222)).
