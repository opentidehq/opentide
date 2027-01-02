- **CQL: old elements past the 16th of `asArray` are no longer lost.** Where they may stay,
  `array:filter()` and `array:eval()` ask LogScale. They also ask where an old element is behind a
  missing one. `array:sort()` into another array asks in both cases.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
