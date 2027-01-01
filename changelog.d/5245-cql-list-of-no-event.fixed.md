- **CrowdStrike: a list beside `top()` or `groupBy()` keeps its row of no event.** A list such as
  `[top(h), count()]` or `[groupBy(h), max(n)]` over no events now gives the one empty row that
  `stats()` documents, where it could give no row.
