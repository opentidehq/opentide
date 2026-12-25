#### `opentide-cql`
- **CQL reports an array element that assigns no function call.** `[x := 1]` and `groupBy(a, function=[x := a+b])` passed, though CrowdStrike's grammar refuses them. They are now a `cql_parse_error` ([#5296](https://github.com/opentidehq/opentide/issues/5296)).
