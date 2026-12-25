#### `opentide-esql`

- **Queries Elasticsearch accepts are no longer syntax errors**: a signed number after `:` and in a
  map (`field : -1`, `{"boost": -1}`), a quoted name and `*` in one pattern (`` KEEP `my-field`* ``),
  a quoted type, and names that are keywords only in other commands (`MV_EXPAND first`,
  `CHANGE_POINT with`). ([#5221](https://github.com/opentidehq/opentide/issues/5221))
- **Queries Elasticsearch refuses are now syntax errors**: a command's own keyword as a name
  (`FROM metadata`, `ENRICH with`, `LOOKUP JOIN as ON a`), arrays of mixed types, an `ENRICH` mode
  apart from its policy, `PROMQL` without a query, and wrong operands of `CHANGE_POINT`,
  `HIGHLIGHT`, `DENSE_VECTOR`, `MMR` and `FUSE`.
  ([#5221](https://github.com/opentidehq/opentide/issues/5221))
