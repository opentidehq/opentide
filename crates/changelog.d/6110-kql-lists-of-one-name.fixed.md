#### `opentide-kql`
- **The columns after `mv-expand` or `mv-apply` of two lists of one name are the ones Kusto gives** ([#6110](https://github.com/opentidehq/opentide/issues/6110)). The later list's column is `x1`, `x2`, …, so a later `| where x1 > 0` is no longer reported as an unknown column.
