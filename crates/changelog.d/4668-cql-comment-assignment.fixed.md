#### `opentide-cql`
- **A comment after a blank may stand between a field and `:=`** ([#4668](https://github.com/opentidehq/opentide/issues/4668)): `[404 /* c */ := max(y)]` and `a=1 b /* c */ := 2` were refused with `cql_parse_error`.
