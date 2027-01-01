#### `opentide-kql`
- **A `join` or `lookup` names the right side's columns past the names of both sides.** Beside `k, a`, the right side's `k, a, a1` are now `k1, a2, a1`, as Kusto gives them, where the schema had `k1, a1, a11`: a correct use of `a2` is no longer reported as an unknown column ([#5963](https://github.com/opentidehq/opentide/issues/5963)).

#### `opentide-lower`
- **A KQL `join` or `lookup` gives no two columns one name.** Beside `k, a`, the right side's `a` and `a1` both became `a1`; they are `a2` and `a1` now ([#5963](https://github.com/opentidehq/opentide/issues/5963)).
