#### `opentide-esql`
- **The diagnostics agree with Elasticsearch on more queries.** A function's name in
  backquotes (`` `abs`(x) ``), a `LIKE` pattern in parentheses (`x LIKE ("a*"::keyword)`),
  `FILLNULL -1 ON x` and `FILLNULL DEFAULT ON x` no longer fail. `LIMIT 1.5`, `SAMPLE 2`, `MMR` with
  a `LIMIT` of 0, a parameter in `METADATA`, a number with a sign in a `SET`, and a `SET` with no
  query after it, which Elasticsearch refuses, are now errors. In `PROMQL`, a parenthesis or a `|` in a single-quoted
  string or a comment no longer ends the query (`PROMQL rate(a{b='('}[5m])`).
  ([#5359](https://github.com/opentidehq/opentide/issues/5359))
