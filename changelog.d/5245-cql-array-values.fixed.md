- **CrowdStrike `array:length()`, `concatArray()`, `array:exists()` and `beta:param()` are read as their pages have them.**
  `array:exists()` without `var` names the element after the array (it was left to the vendor), and
  `x := beta:param(parameter=p)` is the value of the parameter. `concatArray()` and `array:length()` of an array
  that the query made stop at its first gap, `array:length()` of a field that is no array is 0, and `concatArray()` reads the first 16 elements of an array of
  the event. `concatArray("a[]")`, which names no base of array fields, is left to the vendor as a box, as is
  a `from`, `to`, `prefix`, `separator` or `suffix` that is a saved search's `?p`.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
