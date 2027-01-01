#### `opentide-mir`

- **An `expand` of several columns goes by `missing` where one of them is missing** ([#6022](https://github.com/opentidehq/opentide/issues/6022)). Where no column gives an element, `missing` now decides if one or more of the columns is missing, and `empty` only if each is an empty list. `opentide-lower` writes KQL's `mv-expand` with `missing: keep`, so a null list beside an empty one keeps its row, as Kusto does.
