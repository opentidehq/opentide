#### `opentide`
- **`HarfangLabSigmaSelection` has a `group` field** ([#4204](https://github.com/opentidehq/opentide/issues/4204); harfanglab-1.0 1.14). It is an `Option<String>`, the selection's OR group. A struct literal of `HarfangLabSigmaSelection` needs `group: None` for an entry without one; reading the struct is unchanged.
