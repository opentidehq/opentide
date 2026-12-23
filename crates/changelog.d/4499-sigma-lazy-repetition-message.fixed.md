#### `opentide-core`
- **`re2::read`'s `Fault::NoArgument` spans the lazy `?`** ([#4499](https://github.com/opentidehq/opentide/issues/4499)): for a `*?`, `+?` or `??` with nothing to repeat, the span is the whole operator, the text RE2's message quotes, as it already was for `{2}?`.
#### `opentide-sigma`
- **`sigma_invalid_regex` quotes a lazy operator whole** ([#4499](https://github.com/opentidehq/opentide/issues/4499)): `(*?a)` is `no argument for repetition operator: *?`, not `*`.
