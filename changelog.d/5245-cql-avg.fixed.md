- **CrowdStrike `avg()` in a list and in `groupBy()` reads numbers as `min()` and `max()` do.**
  `groupBy(user, function=avg(n))` and `[avg(n), max(n)]` take a whole number exactly, and a bool is no
  number to them.
