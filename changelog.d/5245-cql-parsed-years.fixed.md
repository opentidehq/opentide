- **CrowdStrike `parseTimestamp()` with a pattern and a `timezone` leaves a date outside 1677 to 2262 to the vendor.**
  Such a date gave no value, as a text that is no date of the pattern does. A pattern whose year stands at no fixed
  number of characters from the start or the end of the text is now a box as a whole.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
