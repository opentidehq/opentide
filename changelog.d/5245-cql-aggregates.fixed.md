- **CrowdStrike aggregate functions keep the `$` of the names they write, and say what no page does not.**
  A `groupBy()` key or a result named `as="$s"` is the column `$s` (it was lost, or read as
  another), `selectLast()` after `@timestamp := ...` goes by the time the query set, and
  `stats([min(x), max(x)])` of no event is one empty row. A call outside what
  the pages allow (`count("")`, `groupBy(u, limit=0)`, `top(u, max=n)` without `as`,
  `percentile(n, accuracy=0.1)`) is left to the vendor as a box.
- **CrowdStrike `min()` and `max()` read a whole number exactly.** Two whole numbers that no double tells apart
  (`9007199254740992` and `9007199254740993`) are two numbers to them, as they are to `sort()`; the least or the
  greatest was the nearest double before.
