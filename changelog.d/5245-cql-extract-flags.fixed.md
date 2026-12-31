- **CrowdStrike `bitfield:extractFlags()` reads a number only where it is digits that fit 64 bits.** A text just
  below that range was rounded into it and gave flags. It is now left to the vendor for that event, as any
  other text that is no such number, and its box is asked with the values of the arguments. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
