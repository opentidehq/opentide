- **CrowdStrike `bitfield:extractFlagsAsString()` reads a number only where it is digits that fit 64 bits.** A text just
  below that range was rounded into it and gave names. For that and any other text that is no such number, the
  box is now asked with the values of the arguments, and a `field` that is computed or a `?` parameter is not lowered as written.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
