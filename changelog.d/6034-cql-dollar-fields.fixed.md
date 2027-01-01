- **CQL: fields whose names begin with `$` are no longer missing from the rows.** `join()`, `top()`, `parseJson()`,
  `neighbor()` and the aggregations of `correlate()` lost them. LogScale is asked where `match()` adds such a column, and
  for `matchAsArray()`, `readFile()`, `defineTable()`, and the links and `include` of `correlate()` with one.
  ([#6034](https://github.com/opentidehq/opentide/issues/6034))
