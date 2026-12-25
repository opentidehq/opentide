#### `opentide-lsp`
- **Completion of an exclusion's `field`** ([#5132](https://github.com/opentidehq/opentide/issues/5132)). `textDocument/completion` offers the columns of the query's result on a Sentinel, Defender or Elastic `esql` rule, and the ECS fields on an Elastic rule that reads ECS indices only, where they are known.

#### `opentide-workspace`
- **API:** `opentide_workspace::exclusions::offered_fields` and `Workspace::offered_exclusion_fields` list the fields a block's exclusions can be on where the filter lands.

#### `opentide-schema`
- **API: `opentide_schema::objects::platform::exclusion::is_field_name`** says whether a condition of a platform's block may be on a name.
