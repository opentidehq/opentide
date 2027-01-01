- **CQL: `split()` of an array of objects gives an event for each object.** Where the query names no field of the
  elements, an event that has only `a[0].b`, `a[1].b` and so on gave one row or none. The elements are now counted in
  the JSON where a `parseJson()` comes before; else LogScale is asked what such an event splits into, and one with more
  than 16 elements. The fields of the elements no longer stay on the rows, and a second `split()` adds its place to
  `@id`. ([#6031](https://github.com/opentidehq/opentide/issues/6031))
