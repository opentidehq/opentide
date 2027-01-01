- **ES|QL: `MV_UNION` with a null first takes the type of its other argument.**
  `MV_UNION(null, ip) > "10.0.0.1"` compared the address as text and kept no row, and
  `MV_UNION(null, d) / 2` of a `double` was divided as a whole number. Both now give what
  Elasticsearch gives. ([#6047](https://github.com/opentidehq/opentide/issues/6047))
