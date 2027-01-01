- **CrowdStrike `avg()` reads numbers as `min()` and `max()` do.**
  `avg(n)`, also in a list and in `groupBy()`, takes a whole number exactly, and a bool is no
  number to it.
