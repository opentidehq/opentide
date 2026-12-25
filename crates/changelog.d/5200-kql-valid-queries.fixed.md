#### `opentide-kql`
- **More of the queries Kusto accepts parse** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). Each form was checked against Microsoft's own parser:
  - a name that starts with a digit (`3rdPartyApp = countif(...)`)
  - `join ... where` in place of `join ... on`
  - `datatable() []`, and timespans such as `5millis` and `5micros`
- **Columns Kusto names itself are known** ([#5200](https://github.com/opentidehq/opentide/issues/5200)). `make_bag(p)` makes `bag_p`, and a function that returns several values, such as `series_decompose_anomalies(l)`, makes a column for each. They were reported as `kql_unknown_column`.
- **A function's parameter in `in (...)` is not reported as a table** ([#5200](https://github.com/opentidehq/opentide/issues/5200)).
