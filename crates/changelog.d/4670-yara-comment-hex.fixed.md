#### `opentide-yara`
- **A comment around a hex string's `=` keeps `yara_hex_string`** ([#4670](https://github.com/opentidehq/opentide/issues/4670)): a fault in `$h = /* c */ { … }` was reported as `yara_parse_error`. A comment in `xor( /* c */ 300)` or beside a rule wildcard no longer changes the finding either.
