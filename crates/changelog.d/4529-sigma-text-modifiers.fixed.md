#### `opentide-sigma`
- **A modifier that takes a string refuses every other value** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `sigma_modifier_combination` covers a number, a boolean or null under `contains`, `startswith`, `endswith`, `windash`, `cased`, `expand`, `base64`, `base64offset`, the UTF-16 encodings and `cidr`, as it did for `re` and `fieldref`.
