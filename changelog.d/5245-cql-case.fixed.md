- **CrowdStrike `case` of filters and assignments keeps the events where they are.** Where each branch is
  filters and then at most one assignment, the module is one filter and one `map`, so the order a `sort()`
  left holds after it. The branches were read apart and put together again, which lost that order.
