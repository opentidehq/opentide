- **CQL `avg()` reads large whole numbers exactly wherever it stands.** In a list, in
  `groupBy()`, `bucket()`, `timeChart()` or `stats()`, and with a `:=` name inside one,
  `avg()` could round whole numbers above 2^53 before adding them, where `avg(field)` alone
  did not. A list of one `avg()`, `min()` or `max()` is now lowered as that function alone,
  so whether `[max(field)]` or `[min(field)]` gives a row or none for no events is left
  open, as it is for the function.
