- **CQL: `array:sort()` and `array:append()` keep the elements they do not write.** An array with a gap lost
  the elements behind it, and a long one those past the 16th. Where an array has more than 16 elements,
  `opentide explain` now says that LogScale has to be asked.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
