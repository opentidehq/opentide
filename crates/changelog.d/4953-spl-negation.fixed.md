#### `opentide-spl`
- **A negation takes the whole comparison** ([#4953](https://github.com/opentidehq/opentide/issues/4953)): the tree of `where NOT a = 2`, also with `not` or `!`, is the negation of `a = 2`, as Splunk reads it. It was `NOT a`, compared with 2.
- **`where !(…)` and `mvexpand "field"` parse** ([#4953](https://github.com/opentidehq/opentide/issues/4953)): a `!` directly after `where` negates, and the field of `mvexpand` may be in quotes. Both were syntax errors.
