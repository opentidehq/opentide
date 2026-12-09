#### `opentide-eql`
- **Deeply nested EQL queries no longer slow hover and analysis.** A query with a long chain of `not`, unary signs or nested calls took time quadratic in its depth, about 530,000 steps at the parser's limit; it now takes time proportional to its length ([#2792](https://github.com/opentidehq/opentide/issues/2792)).
