#### `opentide-core`
- **API: `codes::KUERY_MIXED_OPERATORS`.** `kuery_mixed_operators` is a warning.
#### `opentide-esql`
- **The query inside `KQL("…")` and `QSTR("…")` has diagnostics, semantic tokens, hover and completion** ([#4475](https://github.com/opentidehq/opentide/issues/4475)). The string is analysed as `kuery` or `lucene`, with their codes; ranges and suggestions are mapped through its escapes. A string that is not a literal is left alone. `esql_unavailable` marks the first form of the query that 8.19's older KQL grammar does not read. `query_at(source, offset)` gives the inner query (`InnerQuery`: language, text, offset) the cursor is in, also in a string not closed yet; hover and completion there answer as for the inner language, ECS fields included.
#### `opentide-kuery`
- **`elasticsearch`: KQL as Elasticsearch's own parser reads it** ([#4475](https://github.com/opentidehq/opentide/issues/4475)), for ES|QL's `KQL()`. `analyze`, `ecs_diagnostics` and `parses` follow the grammar of Elasticsearch 9.2; `newer_grammar` lists what 8.19 reads otherwise. New code `kuery_mixed_operators`, where `and` and `or` group otherwise than in Kibana.
#### `opentide-lucene`
- **API: `Dialect::Esql { lenient }`** ([#4475](https://github.com/opentidehq/opentide/issues/4475)), the query inside ES|QL's `QSTR()`. When lenient, `QSTR()`'s default, a regexp Lucene refuses is a warning.
