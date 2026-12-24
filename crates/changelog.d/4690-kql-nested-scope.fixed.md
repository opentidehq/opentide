#### `opentide-kql`
- **The scope checks read every tabular expression** ([#4690](https://github.com/opentidehq/opentide/issues/4690)): `search *` and `union *` in a `let`, a `join`, a `union` or a function get `kql_rule_search_star` and `kql_rule_union_star` in a Sentinel rule, and `kql_unscoped_search` and `kql_unscoped_union` elsewhere.
