- **A CrowdStrike `case {}` or `match {}` whose branches assign several literals is one filter and one `map`.** A branch
  such as `x = "a" | y := 1 | z := "q"` was lowered as a case of its own with the branches united; the events it gives
  are the same.
