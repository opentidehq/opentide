#### `opentide-sigma`
- **The errors sigma-1.0 1.6 requires are reported** ([#4489](https://github.com/opentidehq/opentide/issues/4489)). `sigma_invalid_cidr` covers host bits set. `sigma_attribute_type` covers `.inf`, `.nan` and a float that overflows (in a correlation's `condition` too), a `related` entry without `id` or `type`, a filter's `condition` that is a list, and an empty `condition` list. `sigma_missing_attribute` covers a `logsource` that names no `category`, `product` or `service`.
- **A syntax error at the end of a document belongs to that document** ([#4489](https://github.com/opentidehq/opentide/issues/4489)). An unclosed flow collection or an unfinished condition before a `---` was reported at the marker and counted against the next document, whose checks did not run.
- **A scalar tagged `!!str` is a string** ([#4489](https://github.com/opentidehq/opentide/issues/4489)), as PyYAML reads it. A quoted `timespan` (`'5m'`) is read as a plain one is.
#### `opentide-yara`
- **`yara_x_only_syntax` names the profile's engines** ([#4489](https://github.com/opentidehq/opentide/issues/4489)): YARA 4.5, 4.3 or 4.2 for HarfangLab, libyara for Bitdefender.
