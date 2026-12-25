#### `opentide-spl`
- **SPL's lexer keeps an escaped punctuation character in its word.** A parenthesis, a bracket, a `|`, a
  comma, `=`, `<`, `>` or `!` after an odd run of backslashes ends no search word, as in Splunk.
  ([#5099](https://github.com/opentidehq/opentide/issues/5099))
