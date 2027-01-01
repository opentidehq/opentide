- **CQL: `split()` of an array of objects gives an event for each object.** Where the query names no field of the
  elements, an event that has only `a[0].b`, `a[1].b` and so on gave one row or none, and an array of values and objects
  only its first values. The fields of the elements no longer stay on the rows, and a second `split()` adds its place to
  `@id`. A query that shows all columns asks LogScale for the fields of the objects.
  ([#6031](https://github.com/opentidehq/opentide/issues/6031),
  [#6072](https://github.com/opentidehq/opentide/issues/6072))
