- **CQL `avg()` reads large whole numbers exactly wherever it stands.** In a list, in
  `groupBy()`, `bucket()`, `timeChart()` or `stats()`, it could round those above 2^53. A list of
  one `avg()`, `min()` or `max()` now means that function alone, and so leaves open whether
  `[max(field)]` gives a row for no events.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
