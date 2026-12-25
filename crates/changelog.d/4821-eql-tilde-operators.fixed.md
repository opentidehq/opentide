#### `opentide-eql`
- **`in~(…)`, `like~(…)` and `regex~(…)` with nothing before them are syntax errors**, as in Elasticsearch ([#4821](https://github.com/opentidehq/opentide/issues/4821)). They were read as calls and reported as unknown functions.
