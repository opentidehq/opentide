#### `opentide-falco`
- **Falco's tree reads a word operator only with a blank after it** ([opentide#1612](https://github.com/opentidehq/opentide/issues/1612)). `contains'x'`, `icontains'bla'`, `contains/bin` and a `contains` at the end of the text are errors in the highlighting and in `tree_has_error`, as libsinsp refuses them; `=x` still reads.
