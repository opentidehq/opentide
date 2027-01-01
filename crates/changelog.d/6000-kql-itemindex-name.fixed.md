#### `opentide-kql`
- **The columns after `mv-expand with_itemindex` are the ones Kusto gives** ([#6000](https://github.com/opentidehq/opentide/issues/6000)). The number's column comes after the expanded lists. Where its name is taken it is `k1`, `k2`, …, so a later `| where k1 > 0` is no longer reported as an unknown column.
