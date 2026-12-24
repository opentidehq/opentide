#### `opentide-yara`
- **A right shift of a negative number by 64 or more is 0** ([#4760](https://github.com/opentidehq/opentide/issues/4760)): `(-1 >> 64) == 0` was reported as always false, and it is always true in YARA-X and libyara.
