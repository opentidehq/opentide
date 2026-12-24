#### `opentide-analysis`
- **`tide::extract_injections` finds a query in every YAML spelling of its key** ([#4720](https://github.com/opentidehq/opentide/issues/4720)). For a file that loads, a query's text is the loaded value and its place comes from the loader's marks; the line reader is left for files that do not load. A tab after the colon, a space between a quoted key and its colon, an anchor or tag on the key, `? query`, a flow mapping and an alias no longer hide the query.
  - `InjectedQuery::is_placed` is false for a loaded query that does not read back in place: it is analysed, and its findings are on its key
  - API: `ScalarPlace` gains the public field `flow`, so a struct literal of it needs one more field
