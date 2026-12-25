#### `opentide-spl`
- **The list of an expression's `IN` is an `ExprList`** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): it holds expressions between commas (`x IN (lower(a), -1)`), and `BinExpr::expr_lists` returns it in place of `BinExpr::value_lists`. A search's `IN` keeps its `ValueList`.
