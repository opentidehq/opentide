- **ES|QL: `MV_SORT`, `MV_UNION` and `MV_SLICE` of a boolean work as a condition.**
  `WHERE MV_SORT(b)` and `WHERE MV_UNION(a, b)` kept no row, and `NOT` and `CASE` of them gave null,
  because the one value that such a call gives was taken for a list. As the whole condition, or
  under `NOT` or `CASE`, they now give what Elasticsearch gives.
  ([#5961](https://github.com/opentidehq/opentide/issues/5961))
