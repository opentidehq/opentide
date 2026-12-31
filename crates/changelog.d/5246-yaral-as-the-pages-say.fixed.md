#### `opentide-lower`
- **A YARA-L query is lowered as Google's pages say in these cases** ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
  - An entity of the graph is bounded only by the ends of `metadata.interval` that it has, from its start and before its end. `yaral:interval_edges` is no open value any more.
  - An aggregate of an argument that reads several events that may be absent leaves out a row only where all of them are.
  - A `group` in a sliding window has no `$pivot` key, only the bounds of the window.
  - The `group` of a query with `match` has `missing_key` of `drop`. That of a rule without `match`, by the ids of its events, keeps `same`.
  - The join of two variables of events, or of detections, tests that they are two, under the open value `yaral:same_event`.
  - The rows of `detection.` are in each hop window that their `time_window` overlaps, and in the other windows by the open value `yaral:detection_windows`.
  - `window.median` and `window.range` give floats, of whole numbers too: `2.0`, where they gave `2`.
  - The order of `window.last` has a missing value first, so it is not the last.
