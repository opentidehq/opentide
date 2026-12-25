#### `opentide-kql`

- **A comparison may compare another**, as in Kusto: `where Account has "x" == true` and `where a > 4 == false` were errors. `==`, `in` and `between` bind last, then `<` and its kind, each once ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
- **String operators bind tighter than arithmetic**, as in Kusto: `a has b + c` is read as `(a has b) + c`, and `a has b + c has d` is no longer an error ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
- **A misplaced `*` is an error**, as in Kusto: `where 1 + * == 2` and `where -* has "x"` were accepted ([#5346](https://github.com/opentidehq/opentide/issues/5346)).
