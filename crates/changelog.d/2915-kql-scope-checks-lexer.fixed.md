#### `opentide-kql`
- **`perf`'s scope checks tokenize with `lexer::lex_kql`** ([#2915](https://github.com/opentidehq/opentide/issues/2915)). Its `tokenize` and `end_quoted` were an unproved second tokenizer, and it disagreed with the lexer on four inputs:
  - verbatim strings (`@"a""b"`);
  - a backslash before a line feed;
  - `/* */`;
  - fences.

  Now it maps the lexer's lexemes: trivia is dropped, any other token is kept in its place (`Kind::Other`), and a quoted name counts as a string. The lexer's quoted string is the toolkit's `quoted_body` under KQL's rule. `quoted_end` now requires a quote that is not `\`; its callers pass `"` or `'`.
