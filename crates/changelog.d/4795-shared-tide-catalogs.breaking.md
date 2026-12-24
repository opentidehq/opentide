#### `opentide-highlight`
- **Tide fields are `TideFieldRef`, not `&'static TideField`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)). `tide_field_at`, `tide_fields_of`, `tide_children` and `load_tide_fields` return it. It derefs to a `TideField` and keeps its catalog alive, so a catalog nothing uses is freed: write `&field` where a `&TideField` is wanted, and clone what outlives the field. `tide_catalog_version` returns a `String`, and `tide_schema_root` a `(String, TideSchemaRoot)`.
#### `opentide-analysis`
- **`catalog_version` returns a `String`, not a `&'static str`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)). Call `.as_str()` on it where a `&str` is wanted.
