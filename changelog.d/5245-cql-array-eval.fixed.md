- **CQL: `array:eval()` overwrites the array that it writes.** Elements that the array of `asArray` had
  already are gone, as the vendor's page says, and no longer may stay. Of an array of an event with more
  than 16 elements only the first 16 were computed, without a word. `opentide explain` now says that
  LogScale has to be asked for the result.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
