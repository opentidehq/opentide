#### `opentide-core`
- **API: `re2::Re2Scripts` is public** ([#4299](https://github.com/opentidehq/opentide/issues/4299)): RE2's own 163 script names as a `Scripts` host for `re2::read`, exact and case-sensitive (`Latin`, not `Latn` or `latin`).
#### `opentide-sigma`
- **`sigma_invalid_regex` reports a script name RE2 lacks** ([#4299](https://github.com/opentidehq/opentide/issues/4299)): Sigma's reader asks RE2's list (`re2::Re2Scripts`) instead of `regex`, so `\p{Latn}`, `\p{Olditalic}`, `\p{N_Ko}` and `\p{Garay}`, negated or not, are refused in RE2's words (`invalid character class range: \p{Latn}`).
