- **CQL: `match()` and a left `join()` keep a field that `parseJson()` gave.** Where an event had no row in the file or
  the subquery, a field of the JSON with the name of an included column was lost.
  ([#6088](https://github.com/opentidehq/opentide/issues/6088))
