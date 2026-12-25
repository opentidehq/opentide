#### `opentide-s1ql`
- **A second comparison operator is a syntax error wherever it stands.** `x and a = 1 = 2`, `x a = 1 = 2` and `a in ('b') + 1` had no error, in a rule and in a hunt, where `a = 1 = 2` was `s1ql_parse_error` ([#5073](https://github.com/opentidehq/opentide/issues/5073)).
