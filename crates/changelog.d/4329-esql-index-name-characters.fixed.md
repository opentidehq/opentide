#### `opentide-esql`
- **`FROM logs/a` is an error** ([#4329](https://github.com/opentidehq/opentide/issues/4329)). `esql_parse_error` now covers an index name in `FROM` or `TS` with a character Elasticsearch refuses. Date math names (`<logs-{now/d}>`) still pass; remote and excluded names are not checked.
