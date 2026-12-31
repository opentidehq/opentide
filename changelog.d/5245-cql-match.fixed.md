- **A `?name` guard of a CrowdStrike `match {}` asks for the field.** A parameter with no value is `*`, so
  `x match { ?p => y := 1 ; * => y := 2 }` gives an event without `x` the second branch; it took the first. A guard
  whose parameter has a default is read too; the whole statement was a box. A `match {}` of filters and one assignment
  a branch is one filter and one `map`.
