- **A name that CrowdStrike's `defineTable(include=…)` quotes in backticks is the field itself.**
  ``include=["`role`"]`` gives the table the column `role`, which `match()` can then ask for.
- **A CrowdStrike `defineTable()` that its page does not write is a box.** An empty `name`, a
  pattern such as `include=["u*"]` and a parameter written twice were read as one reading of
  them.
