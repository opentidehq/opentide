- **CrowdStrike `parseTimestamp()` reads epoch times as its page has them.** For seconds, milliseconds and
  nanoseconds, a part of a millisecond is cut downwards, also before 1970, and a text that writes no number gives
  no value. A number of milliseconds with a fraction, a time beyond the 64 bits of nanoseconds and a boolean are
  left to the vendor for that event, so these formats now carry such a box. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
