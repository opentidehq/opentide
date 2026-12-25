#### `opentide-spl`
- **A negation is read as Splunk reads it.** `not (a=1)` negates in any case of the word, and `NOT(a=1)`, whose parenthesis touches it, is a `FUNCTION_CALL`, reported as `spl_unknown_function`. After a negated comparison only `AND`, `OR` and `XOR` go on: `NOT a=1=2` is `spl_parse_error`. ([#5227](https://github.com/opentidehq/opentide/issues/5227))
