- **CrowdStrike `min()` and `max()` in `groupBy()` read numbers as they do alone.**
  `groupBy(user, function=[count(), max(n)])`, also with one function and no list, tells apart two
  whole numbers that no double does, and a bool is no number to it. It read the nearest double before.
