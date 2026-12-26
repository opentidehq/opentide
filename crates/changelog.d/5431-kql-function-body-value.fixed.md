#### `opentide-kql`
- **A function is no value of a function's body**, as in Kusto: `let f = () { () { 1 } }; f()` and `let f = () { view() { T } }; f()` were accepted. One `kql_parse_error` says to name the function first ([#5431](https://github.com/opentidehq/opentide/issues/5431)).
- **A `view()` that ends a body is a call**, as in Kusto: `let f = () { view() }; f()` and `{ view() | take 1 }` were errors ([#5431](https://github.com/opentidehq/opentide/issues/5431)).
