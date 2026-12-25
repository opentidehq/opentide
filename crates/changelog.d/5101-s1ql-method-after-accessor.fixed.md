#### `opentide-s1ql`
- **A method follows any operand it touches in a rule body, as in a hunt.** `resources[*].name.len() > 40` was `s1ql_parse_error` ("an empty group"), and `tags[*].contains('x')` was read as a field and a group. The tree has a `METHOD_CALL` for them, and for `(a + b).len()` and `array_get(tags, 0).name` ([#5101](https://github.com/opentidehq/opentide/issues/5101)).
