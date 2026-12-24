#### `opentide-yaral`
- **A `/` after an operand is a division** ([#4665](https://github.com/opentidehq/opentide/issues/4665)): `$risk_score = 100 / 2 // half the score` was refused, and `$e.a / 2 + $e.b / 3` misread, because outside parentheses everything up to the next `/` of the line was read as a regular expression.
