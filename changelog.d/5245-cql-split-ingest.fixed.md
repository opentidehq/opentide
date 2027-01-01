- **CQL: `split()` keeps `@ingesttimestamp`.** The events it gives had no such field for a later stage, though
  `split()` copies every field but the array.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
