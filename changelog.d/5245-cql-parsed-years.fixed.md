- **CrowdStrike `parseTimestamp()` with a pattern and a `timezone` leaves a date outside 1677 to 2262 to the vendor.**
  Such a date gave no value, as a text that is no date of the pattern does. A text that is read as no time, with a
  year outside 1678 to 2261 or at no fixed number of characters from the start or the end, is now the vendor's.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
