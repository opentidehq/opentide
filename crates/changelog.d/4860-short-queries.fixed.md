#### `opentide-kql`
- **An empty set is an error**, as in Kusto: `in ()`, `in~ ()`, `has_any ()` and `has_all ()` ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
- **`top` takes one sort key.** `top 1 by a, b` is an error, and `ast::TopOperator` has `sort_item` for `sort_items` ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
#### `opentide-esql`
- **The keyword of `RENAME` and `ENRICH` is no name in it.** `as` in `RENAME`, `with` in `ENRICH`, and `on` as an `ENRICH` policy are errors, as in Elasticsearch; in backquotes the first two are names ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
#### `opentide-lucene`
- **A `~` after a wildcard term is a warning** (`lucene_fuzzy`), as after a regular expression: Lucene ignores it, whatever follows ([#4860](https://github.com/opentidehq/opentide/issues/4860)).
