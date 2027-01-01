- **CrowdStrike `min()`, `max()` and `avg()` beside `sum()` in a list read numbers as they do alone.**
  In `[sum(x), max(x)]`, also as `stats([…])`, `min()` and `max()` gave the nearest double in place of an exact
  integer, and all three took a bool for a number.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
