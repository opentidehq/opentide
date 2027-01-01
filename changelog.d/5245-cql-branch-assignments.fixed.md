- **A CrowdStrike `case {}` or `match {}` whose branches assign several fields is one filter and one `map`.** A branch
  such as `x = "a" | y := lower(cmd) | z := "q" | w := host`, where each assignment after the first is a literal or a
  copy of a field that the branch has not set, was lowered as a case of its own with the branches united; the events it
  gives are the same, and they stay in their order.
