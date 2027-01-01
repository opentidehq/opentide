- **CQL: `split()` of an array that a function made drops the array's own fields.** The events it gives no
  longer have the element fields, such as `a[0]`, that the event had beside the array, and an event kept for
  an empty array keeps its own `_index`.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
