#### `opentide-eql`
- **`analyze` reports a `\u{…}` escape that is no Unicode scalar value as `eql_parse_error`** ([#2591](https://github.com/opentidehq/opentide/issues/2591)). A surrogate or a value past `10FFFF` passed the string check, which only counted the digits, while the decoder gave the string no value, so its `eql_regex` checks never ran. Elasticsearch refuses both.
#### `opentide-esql`
- **An invalid escape of a multi-byte character is one `esql_parse_error` on the whole character** ([#2591](https://github.com/opentidehq/opentide/issues/2591)). The message printed the character's first byte (`\Ã` for `\é`) and the range ended inside it.
