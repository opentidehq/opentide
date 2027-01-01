- **CQL: `sum()` and the other functions of numbers no longer count `true` as 1.** A field that an event sends as the JSON
  value `true` or `false` holds that text in LogScale, which is no number. `sum()`, `avg()`, `min()`, `max()`, `range()`,
  `stdDev()`, `percentile()`, `top()`, `selectFromMax()`, `selectFromMin()`, `array:sort()`, `geohash()` and
  `geography:distance()` read it as 1 or 0. ([#6055](https://github.com/opentidehq/opentide/issues/6055))
