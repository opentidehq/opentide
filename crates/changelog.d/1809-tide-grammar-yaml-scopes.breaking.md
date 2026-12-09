#### `opentide-highlight`
- **The Tide YAML grammar's scopes are those of a YAML file** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). `generate_tm_language` for `TideYaml` emits new scopes for the ones 1.0.0 shipped, so an editor or theme that keys on the old ones no longer matches, and the `tide.property` capture's `tm` in `highlights/spec.toml` changes with them (HighlightSpec 0.3.4).
  - A key: `variable.other.property.tide` is now `entity.name.tag.yaml.tide` (the `tide.property` capture's `tm`).
  - A plain value: `string.unquoted.plain.tide` is now `string.unquoted.plain.out.yaml.tide`.
  - The text of a block scalar: `string.unquoted.block.tide` is now `string.unquoted.block.yaml.tide`.
  - A quoted value: `string.quoted.opentide` is now `string.quoted.opentide string.unquoted.plain.out.yaml.tide`.
  - An enumeration member: `variable.other.enummember.tide` is now `variable.other.enummember.tide support.constant.enum.tide`.
