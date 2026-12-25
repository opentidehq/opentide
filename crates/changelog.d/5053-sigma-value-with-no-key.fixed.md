#### `opentide-sigma`
- **A line at the column of a colon with no key before it is no text of the value** ([#5053](https://github.com/opentidehq/opentide/issues/5053)). After `: |`, a comment was read as the value's text, and a finding on the document covered it.
