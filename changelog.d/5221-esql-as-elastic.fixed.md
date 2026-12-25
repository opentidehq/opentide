- **ES|QL: `opentide validate` agrees with Elasticsearch on more queries.** `field : -1`,
  `MATCH(field, "text", {"boost": -1})`, `` KEEP `my-field`* `` and `MV_EXPAND first` no longer fail.
  `FROM metadata`, `ENRICH with`, `[1, "a"]` and `PROMQL` without a query, which Elasticsearch
  refuses, are now errors. Checked against Elastic's own parser on 925,889 short queries.
  ([#5221](https://github.com/opentidehq/opentide/issues/5221))
