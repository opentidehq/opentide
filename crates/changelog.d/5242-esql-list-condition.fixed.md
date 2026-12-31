#### `opentide-lower`
- **ES|QL: a list of one truth value is that value as a condition** ([#5242](https://github.com/opentidehq/opentide/issues/5242)). `WHERE [true]` keeps the rows, as Elasticsearch 9.5.6 does; the module held no row.
