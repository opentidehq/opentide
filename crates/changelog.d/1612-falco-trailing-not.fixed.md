#### `opentide-falco`
- **Falco's tree reads a `not` with nothing after it as a macro** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). As in libsinsp, `not` is the keyword only with a blank or a `(` right after it; `a and not` and `(a and not)` name a macro called `not`, so the highlighting and `tree_has_error` no longer report an error on them.
