#### `opentide-spl`
- **SPL's lexer keeps an escaped backtick in its word.** A backtick after an odd run of backslashes
  neither opens a macro nor ends its arguments, unless it starts a run of three (a comment).
  ([#5020](https://github.com/opentidehq/opentide/issues/5020))
