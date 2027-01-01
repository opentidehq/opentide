- **CQL: `split()` of an array of objects gives an event for each object.** Where the query names no field of the
  elements, an event that has only `a[0].b`, `a[1].b` and so on gave one row or none. LogScale is now asked what such an
  event splits into, and one with more than 16 elements. The fields of the elements no longer stay on the rows.
  ([#6031](https://github.com/opentidehq/opentide/issues/6031))
