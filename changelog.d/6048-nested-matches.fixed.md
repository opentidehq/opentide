- **ES|QL: `MATCH` and `:` inside each other no longer take all memory.** A query such as
  `MATCH(CASE(MATCH(a, "1"), b, c), "1")` grew fourfold with each level, so `opentide explain query`
  did not end from five levels on. It now stays small.
  ([#6048](https://github.com/opentidehq/opentide/issues/6048))
