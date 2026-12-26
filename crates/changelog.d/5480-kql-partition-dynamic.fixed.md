#### `opentide-kql`
- **KQL: `partition` refuses a `dynamic` list that never opens** ([#5480](https://github.com/opentidehq/opentide/issues/5480)). `T | partition by k in dynamic x 5) (take 1)` was accepted, and Kusto refuses it.
