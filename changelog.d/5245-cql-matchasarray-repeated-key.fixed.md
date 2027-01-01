- **CQL: `matchAsArray()` no longer fills its array with any rows of a key that has more than `nrows`.**
  LogScale takes the latest rows, which the module cannot tell, so there LogScale is asked what each field
  of the array holds. A key with at most `nrows` rows gives the same answers as before.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
