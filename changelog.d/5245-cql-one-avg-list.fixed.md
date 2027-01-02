- **CQL `[avg(field)]` reads large whole numbers as `avg(field)` does.** A list of one
  `avg()`, `min()` or `max()` is lowered as that function alone. `[avg(field)]` and
  `stats([avg(field)])` no longer round whole numbers above 2^53 before they are added.
  Whether such a `max()` or `min()` list gives a row or none for no events is now left
  open, as it is for the function alone.
