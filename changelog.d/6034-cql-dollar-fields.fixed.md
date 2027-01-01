- **CQL: `join()`, `top()` and `parseJson()` give the fields whose names begin with `$`.** They were missing from the
  rows. `match()`, `matchAsArray()`, `readFile()`, `defineTable()` and `correlate()` with such a column are left to
  LogScale. ([#6034](https://github.com/opentidehq/opentide/issues/6034))
