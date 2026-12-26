#### `opentide-kql`
- **The parser refuses what Microsoft's refuses** ([#5513](https://github.com/opentidehq/opentide/issues/5513)):
  - `print`, `union`, `range`, `search` or `find` on the right of a `join` or `lookup` without parentheses;
  - `*1d`, `kind*` and `*long` as a column or table pattern;
  - a keyword as an option's value (`union withsource=where`), and an option `externaldata` does not have;
  - a `hint.*` that `mv-expand`, `mv-apply` and `make-series` do not know;
  - a table's type in `parse`, and in `render` a signed title or a computed value (`xmin=(1)`).
