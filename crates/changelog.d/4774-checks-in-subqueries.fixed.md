#### `opentide-kql`
- **The checks read the subqueries of `fork`, `partition`, `mv-apply` and `facet`** ([#4774](https://github.com/opentidehq/opentide/issues/4774)). `kql_unknown_column`, `kql_type_mismatch`, `kql_unknown_value`, `kql_where_not_first` and `kql_join_summarize_before_project` are reported there, and `schema::Analysis::pipelines` holds a pipeline for each subquery.
- **`kql_where_not_first` is not reported after an operator that picks rows** (`take`, `limit`, `top`, `sample`, `scan`), or for a filter that calls a function of the rows' order (`prev`, `next`, `row_number`, `row_cumsum`).
#### `opentide-cql`
- **`cql_unknown_field` and `cql_event_field_near_miss` read each subquery by its own data** ([#4775](https://github.com/opentidehq/opentide/issues/4775)). The subquery of `join`, `defineTable` or `correlate` is checked by its own pins, and one of `selfJoin` by the query's as well.
#### `opentide-esql`
- **The ECS checks follow each `FORK` branch and each subquery** ([#4809](https://github.com/opentidehq/opentide/issues/4809)). A branch reads the columns before the `FORK`, and a subquery its own indices. `elastic_dataset_not_declared` reads a subquery's indices too.
- **A misspelt command in parentheses is one finding** ([#4810](https://github.com/opentidehq/opentide/issues/4810)). Its closing `)` ends the branch or the subquery, with a space before it or not, so no `esql_parse_error` follows.
- **`esql_metadata_id` is reported on the subquery that lacks `_id`** ([#4810](https://github.com/opentidehq/opentide/issues/4810)), and not where every subquery asks for it.
#### `opentide-spl`
- **`spl_unknown_command` reports a subsearch that starts with search terms** ([#4776](https://github.com/opentidehq/opentide/issues/4776)). `append [ index=main ]` is an error with the suggestion `search index`: Splunk takes the first word for a command.
