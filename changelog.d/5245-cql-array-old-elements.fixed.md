- **CQL: old elements past the 16th of `asArray` are no longer lost.** Where they may stay,
  `array:filter()` and `array:eval()` ask LogScale, and so they do where an old element is behind a missing one, and `array:sort()` into another array asks in both cases too. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
