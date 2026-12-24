#### `opentide-lucene`
- **Lucene: a regexp with a numeric interval is checked for complexity** ([opentide#4714](https://github.com/opentidehq/opentide/issues/4714)). `/(<17-271>){1,13}/` now reports `lucene_regexp`, as Elasticsearch 8.19 and 9.x refuse it; before, any regexp holding a `<n-m>` was accepted whatever its cost.
