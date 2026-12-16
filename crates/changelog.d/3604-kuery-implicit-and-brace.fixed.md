#### `opentide-kuery`
- **The "no implicit `and`" syntax error no longer reads a brace into a value** ([#3604](https://github.com/opentidehq/opentide/issues/3604)). For `(a:1}or b:2)` it said `1}or b` is read as one value. Kibana never reads `{` or `}` into a value, so the error now points at the brace.
