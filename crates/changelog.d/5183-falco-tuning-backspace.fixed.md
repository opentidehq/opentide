#### `opentide-falco`
- **A backspace before or after a tuning's `and` or `or` is a blank.** Falco skips one as it does a space, so a condition appended to a rule may start with `and` and a backspace, or have one before its `and`. Both were reported as a syntax error ([#5183](https://github.com/opentidehq/opentide/issues/5183)).
