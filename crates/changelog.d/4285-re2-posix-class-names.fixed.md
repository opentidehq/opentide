#### `opentide-core`
- **`re2::rewrite` refuses every POSIX class name RE2 lacks** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): for a dialect that refuses, `[[:Alpha:]]`, `[[:FOO:]]` and `[[:a1:]]` are now `Refusal::PosixClass`, as RE2 refuses them; before, only an all-lower-case name was.
#### `opentide-yaral`
- **`yaral_regex` reports `[[:Alpha:]]`** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): a POSIX class name RE2 lacks is refused whatever its letters (`invalid character class range: [:Alpha:]`).
#### `opentide-exabeam`
- **`exabeam_regex` reports `[[:Alpha:]]`** ([#4285](https://github.com/opentidehq/opentide/issues/4285)): a POSIX class name RE2 lacks is refused whatever its letters (`[:Alpha:] is not an RE2 character class`).
