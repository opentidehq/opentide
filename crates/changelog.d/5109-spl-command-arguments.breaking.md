#### `opentide-spl`
- **`HeadCommand::number()` is removed** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): `head` takes a condition too, so `HeadCommand::exprs()` returns its arguments, a number among them. `HeadCommand::command_options()` returns `limit=`, `null=` and `keeplast=`.
