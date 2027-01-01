- **CrowdStrike `join()` and `!join()` read a column from an earlier stage as it is.**
  A column of `include` is no longer taken for a number, a `mode=left` join whose `include` names
  `@timestamp`, `@ingesttimestamp` or `@id` keeps the event's own value where it finds no row, and a
  `!join()` after another one no longer reads the first one's mark. A call with an empty name, a
  `max` or `limit` that is not written as digits, or an `include` name that cannot be set is left to
  the vendor as a box. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
