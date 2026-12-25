#### `opentide-cql`
- **A look-behind is no named group** ([#5399](https://github.com/opentidehq/opentide/issues/5399)). `type=FOO or /(?<!foo)bar/` got `cql_regex_group_under_or`, though it names no field. `(?<x>foo)` under `or` keeps its warning.

#### `opentide-lucene`
- **The advice on a range works on Carbon Black Cloud** ([#5399](https://github.com/opentidehq/opentide/issues/5399)). `lucene_kuery_syntax` advised `netconn_count:>=value`, which got `lucene_elasticsearch_only`. It now writes `netconn_count:[5 TO *]`, and `lucene_elasticsearch_only` writes the range the operator means: `[* TO 5]` for `<=5`.
- **A lower-case `not` before the first field is reported** ([#5399](https://github.com/opentidehq/opentide/issues/5399)). `not status:error` gets `lucene_lowercase_operator`, as `a:1 not b:2` does.

#### `opentide-datadog`
- **A lower-case `not` before the first field is reported** ([#5399](https://github.com/opentidehq/opentide/issues/5399)). `not status:error` gets `datadog_lowercase_operator`: Datadog searches for the word "not" and for errors, so the query never leaves an error out.
