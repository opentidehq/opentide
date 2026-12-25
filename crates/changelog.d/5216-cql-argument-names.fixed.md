#### `opentide-cql`
- **CQL takes every argument name CrowdStrike's grammar does.** `$enrich(user-name=x)`, `eval(#host = 1)`, `eval(404 = 1)` and `?{#host=*}` were reported as `cql_parse_error` ([#5216](https://github.com/opentidehq/opentide/issues/5216)).
