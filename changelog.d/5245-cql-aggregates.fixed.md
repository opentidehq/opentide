- **CrowdStrike aggregate functions keep the `$` of the names they write, and say what no page does not.**
  A `groupBy()` key or a result named `as="$s"` is the column `$s` (it was lost, or read as
  another), `selectLast()` after `@timestamp := ...` goes by the time the query set, and
  `stats([min(x), max(x)])` of no event is one empty row. `sankey()`, `percentage()` and a
  pipeline written where a function goes (`groupBy(u, function={...})`,
  `appendAggregation({...})`) are left to the vendor as a box, as no page says what rows they
  give; `count("")` is a box too.
