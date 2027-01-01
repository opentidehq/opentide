- **CrowdStrike `top()` counts exactly where its page says it does.**
  Up to 6144 values of its fields, the counts of `top()` and the values it shows are exact.
  The module allowed any estimate at any number of values. Past 6144 values the counts are
  estimates, and `top()` may show fewer values than its limit, but only values among the
  greatest. A `top()` with `sum`, `max` or `rest` is unchanged.
