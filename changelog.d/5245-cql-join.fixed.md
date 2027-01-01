- **CrowdStrike `join()` and `!join()` read a column from an earlier stage as it is.**
  A column of `include` is no longer taken for a number, and a `mode=left` join whose `include`
  names `@timestamp`, `@ingesttimestamp` or `@id` keeps the event's own value where it finds no
  row. `start` and `end`, also those of `defineTable()`, are read as LogScale's page on relative
  times writes them: `1month`, `1y` and `500ms` now work, and `7D`, `2Hours` or `15mins` are left
  to the vendor as a box. So are an empty name, `*` or an `include` name that cannot be set, a
  `max` or `limit` that is not written as digits, and `!join()` with `mode=left`.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
