- **CQL: `match()` no longer gives the columns of any row of a key that a file repeats.** LogScale takes the
  last matching row, which the module cannot tell, so where a key has more rows than `nrows` takes, LogScale
  is asked for each added column. A file whose keys are unique gives the same answers as before.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
