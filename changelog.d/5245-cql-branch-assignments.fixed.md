- **A CrowdStrike `case {}` or `match {}` whose branches assign several literals or copies
  of fields is one filter and one `map`.** A branch such as `x = "a" | y := 1 | z := host` was lowered as a case of its own with the branches united; the events it gives
  are the same.
