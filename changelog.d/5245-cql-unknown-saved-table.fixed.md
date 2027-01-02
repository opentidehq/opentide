- **CrowdStrike: a table name behind a saved search that the context does not have is no lookup file.** In
  `$made() | match(file="roles", field=u)`, `$made()` may define the table `roles`, so the `match()` is left to
  the vendor as a box. It read a lookup file of that name before. A name that ends in `.csv` or `.json` is still a
  file. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
