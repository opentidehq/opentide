#### `opentide-eql`
- **`regex::string_value` refuses the `\u{…}` escapes `check_string` reports** ([#2670](https://github.com/opentidehq/opentide/issues/2670)). It took one digit, a leading `+`, more than eight digits and a missing `}`, so `eql_regex` warnings ran on a string that also failed with `eql_parse_error`; it now takes `\u{` and 2 to 8 hex digits and `}`, as the check does.
