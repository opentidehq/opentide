- **A CrowdStrike field that `:=` may leave as it was is no longer taken for a number.**
  `y := a + b` keeps the old `y` of an event that has no `a`, and that may be a text, so
  `y = 9` after it is compared as LogScale compares a field.
- **`drop(@id)` and `drop(@ingesttimestamp)` leave no value**, as `drop(@timestamp)` does.
- **CrowdStrike `in()` and `cidr()` that are left to the platform write no field.** With a
  field name in backticks they were read as functions that give a value.
