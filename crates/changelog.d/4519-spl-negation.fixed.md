#### `opentide-spl`
- **A negation takes the whole comparison** ([#4519](https://github.com/opentidehq/opentide/issues/4519)): the tree of `where NOT a = 2`, also with `not` or `!`, is the negation of `a = 2`, as Splunk reads it. It was `NOT a`, compared with 2.
