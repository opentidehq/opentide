- **CQL: `join()`, `top()`, `parseJson()`, `neighbor()` and the aggregations of `correlate()` give the fields whose names
  begin with `$`.** They were missing from the rows. `match()`, `matchAsArray()`, `readFile()`, `defineTable()`, and
  the links and `include` of `correlate()`, with such a column are left to LogScale.
  ([#6034](https://github.com/opentidehq/opentide/issues/6034))
