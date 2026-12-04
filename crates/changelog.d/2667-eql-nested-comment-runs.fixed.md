#### `opentide-eql`
- **`lexical::prepare` reads nested block comments with the lexer's fuelled `es_comment_end`** ([#2667](https://github.com/opentidehq/opentide/issues/2667)). Its own copy of the scanner had no fuel, so a run of nested openers cost the square of the source's length (4x the steps for 2x the input); the two copies are now one, with one budget for the source.
