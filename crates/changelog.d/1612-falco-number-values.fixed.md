#### `opentide-falco`
- **Falco's tree refuses a number operator's value that is not one number** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). After `<`, `<=`, `>` and `>=` the tree takes one number or a transformer, as libsinsp does: `test.num < +`, `<= 0aB00AB`, `< 5abc`, `< 1e5` and `< "5"` are errors in the highlighting and in `tree_has_error`.
