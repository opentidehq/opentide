#### `opentide-kql`
- **A real literal may end in its dot (`1.`, `1.e3`)** ([opentide#3464](https://github.com/opentidehq/opentide/issues/3464)). The lexer's `Number` needed a digit after the dot, so `1.` lexed as `1` and `.`, a `kql_parse_error`; Kusto reads `1.`, `1.e3` and `2.E-1` as reals.
  - `Number` now takes `[0-9]+(\.[0-9]*)?` with its exponent.
  - A number that runs into a range's `..` (`between (1..10)`, graph-match's `*1..3`) is read as one `1..` lexeme, since logos cannot look past the dot. The post-pass (`fix_spans`, proved by Verus to keep the lexemes tiling the source) then cuts it into `NUMBER` and `DOT_DOT`, as before.
  - `.5` and `1.0e` are still errors, as in Kusto.
  - New oracle probe: `real_trailing_dot.kql`.
