#### `opentide-eql`
- **Hover and analysis of a deeply nested EQL query take linear work.** A chain of `not`, unary signs or nested calls made them quadratic in the depth, about 530,000 steps at the parser's limit ([#2792](https://github.com/opentidehq/opentide/issues/2792)).
