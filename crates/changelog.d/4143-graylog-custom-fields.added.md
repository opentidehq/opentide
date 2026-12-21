#### `opentide-core`
- **`DeclaredDatasets` keeps the columns of `graylog` log sources** ([#4143](https://github.com/opentidehq/opentide/issues/4143)). `declared_fields(system)` lists the fields a system's log sources declare and `declares_field(system, name)` asks for one by exact, case-sensitive name. `DatasetKind` is unchanged: Graylog still has no dataset-name opt-in and no `*_dataset_not_declared` code. The new `datasets::FIELDS_ONLY_SYSTEMS` lists the systems (`graylog`) whose log sources declare fields only, and `DeclaredDatasets::is_empty()` now also counts their log sources.
#### `opentide-schema`
- **`graylog` is in `COLUMN_TYPES`** ([#4143](https://github.com/opentidehq/opentide/issues/4143)), so `columns` on a `graylog` log source of `visibility.toml` validates. Its types are `boolean`, `byte`, `date`, `double`, `float`, `geo_point`, `integer`, `ip`, `keyword`, `long`, `short` and `text`.
#### `opentide-lucene`
- **The Graylog dialect knows the fields `visibility.toml` declares** ([#4143](https://github.com/opentidehq/opentide/issues/4143)). A field declared on any `graylog` log source is a field of the site.
  - `graylog_schema_field` skips a declared name. Matching is exact and case-sensitive, so a declared `Source_IP` leaves a near miss on `source_ip` reported.
  - `graylog_analyzed_field` follows the declared type: `text` is analysed, any other type is not, even where the schema types that name as `text`. `message` and `full_message` stay analysed.
  - `hover_dialect` shows a declared field as declared (type, log source, description) in place of a schema field of the same name; `completions_dialect` offers it with the detail `<type> (visibility.toml)` and without duplicating the schema field.
  - When several log sources declare one name, the first in file order wins (type, description). The lookups are internal to the crate: this adds no public item to `opentide-lucene`.
