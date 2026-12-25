#### `opentide-falco`
- **An empty list at Falco's nesting limit is refused.** Inside 31 levels of `a and(`, Falco answers `proc.name in ()` with `parser fatal error: recursion is unbalanced`. It was accepted ([#5267](https://github.com/opentidehq/opentide/issues/5267)).
