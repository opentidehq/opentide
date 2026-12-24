#### `opentide-highlight`
- **API: Tide fields are handed out as `TideFieldRef`, not `&'static TideField`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): it reads as a `TideField` and keeps its catalog alive, so a catalog nothing uses is freed. `installed_tide_fields` holds the installed one. `tide_catalog_version` and `tide_schema_root` return owned values.
#### `opentide-analysis`
- **API: `catalog_version` returns a `String`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)).
#### `opentide-lsp`
- **Roots with the same configuration share one field catalog** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): a workspace of several folders generates it once.
