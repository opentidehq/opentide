- **CrowdStrike `sort()` and `table()` read their arguments as LogScale does.**
  `reverse=true` sorts the greatest first, a field name in backticks is that field,
  two whole numbers too large for a double are told apart, and a `limit` above
  200,000 or a list of `order` or `type` that fits no field count is no longer
  guessed at.
