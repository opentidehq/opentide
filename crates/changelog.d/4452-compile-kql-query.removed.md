#### `opentide-kql`
- **`compile_kql_query`, `Exclusion`, `LetValue` and `LetNameError` are gone** ([#4452](https://github.com/opentidehq/opentide/issues/4452)). The one KQL exclusion compiler is `opentide_compile::exclusions::compile`; `opentide_kql::filters` says whether a `raw` fragment only filters and which names a query declares.
