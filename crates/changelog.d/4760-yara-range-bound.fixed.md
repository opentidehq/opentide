#### `opentide-yara`
- **A negative upper bound of a range is an error whatever the lower one is** ([#4760](https://github.com/opentidehq/opentide/issues/4760)): `$a in (filesize..-1)` is now a `yara_number_out_of_range`, as in YARA-X.
