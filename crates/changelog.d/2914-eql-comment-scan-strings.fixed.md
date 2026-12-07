#### `opentide-eql`
- **`lexical::prepare` scans strings with the lexer's own scan and rules** ([#2914](https://github.com/opentidehq/opentide/issues/2914)). Its `quoted_end` was an unproved second scan, and it differed from the lexer in two ways: a backslash took a line feed, and an unclosed string stopped the walk. It is now `opentide_parse::quoted_body` under `lexer::DOUBLE` or `lexer::SINGLE`, and the walk reads on after an unclosed quote, as the lexer does. A `"""` string that does not close on its line falls back to a `"` string.

The lexer's `"` and `'` scans are now the toolkit's `quote_end` under the same rules. Their proved bound is unchanged at 21 bytes per byte.
