- **CQL's `parseTimestamp()` of an ISO time** asks the vendor about a text with a `T` that does
  not read as a time, and about a time before 1677 or after 2262, where it gave no value. A time
  before 1970 is now rounded down to its millisecond.
