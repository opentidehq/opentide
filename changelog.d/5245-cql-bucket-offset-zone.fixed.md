- **CQL `bucket()` and `timeChart()` start spans at the boundaries of a fixed offset.** With
  a `timezone` that is no whole number of quarter hours, such as `+00:07`, a span that
  divides a quarter hour started where UTC's do.
