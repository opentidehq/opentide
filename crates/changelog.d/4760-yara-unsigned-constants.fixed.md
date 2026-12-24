#### `opentide-yara`
- **Constants are folded as YARA-X types them** ([#4760](https://github.com/opentidehq/opentide/issues/4760)). A number above `9223372036854775807` is unsigned, and so is what is computed from it: conditions such as `(0xFFFFFFFFFFFFFFFF & 1) - 2 < 0` now report `yara_number_out_of_range`, as YARA-X refuses them.
  - `+`, `-` and `*` report an overflow only when the result does not fit, so `9223372036854775807 + 1 + -1` is accepted.
  - A computed offset or quantifier above `9223372036854775807` reports `yara_number_out_of_range`.
