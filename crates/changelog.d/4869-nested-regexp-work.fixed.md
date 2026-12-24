#### `opentide-lucene`
- **A regular expression with nested repetitions no longer stalls the check.** `(((~(x)){4,27}){2,72}){3,35}` took half a second and some took several. The check now stops at its work budget, with the same findings ([#4869](https://github.com/opentidehq/opentide/issues/4869)).
