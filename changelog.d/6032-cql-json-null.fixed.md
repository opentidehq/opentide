- **CQL: `parseJson()` no longer sets a field to `null` that the JSON doesn't have.** A key with a null and a key that
  isn't there are told apart, with `handleNull=empty` too. An array of one object at the top no longer sets the fields of
  that object. ([#6032](https://github.com/opentidehq/opentide/issues/6032))
