#### `opentide-datadog`
- **`@` completion reads a quoted `source:` value with the lexer's phrase scan** ([#3152](https://github.com/opentidehq/opentide/issues/3152)). The value ends where `scan::phrase_end` (on the toolkit's quote kernel) ends it, so a backslash takes the byte after it: `"a\"b"` is `a\"b`, not `a\`.
