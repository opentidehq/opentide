#### `opentide-lower`
- **SPL: `stats count()` is no longer read as `stats count`** ([#5244](https://github.com/opentidehq/opentide/issues/5244)): Splunk reads `count()` as `count(*)`, a column for each field, and refuses it with `as`. The stage is now a box that Splunk answers, where a count of the rows was given.
