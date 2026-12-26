#### `opentide-kql`
- **`search *` may stand right before a `}`**, as in Kusto: `let f = () { search * }; f()` was an error ([#5432](https://github.com/opentidehq/opentide/issues/5432)).
