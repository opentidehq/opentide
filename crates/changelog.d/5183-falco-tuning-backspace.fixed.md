#### `opentide-falco`
- **A tuning's condition may start with a backspace.** Falco skips one as it does a space, so a condition appended to a rule that starts with a backspace before its `and` or `or` loads. It was reported as a syntax error ([#5183](https://github.com/opentidehq/opentide/issues/5183)).
