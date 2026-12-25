#### `opentide-falco`
- **A quoted string that holds a NUL character is a syntax error.** Falco reads a string to the first NUL, so it never finds the closing quote and refuses to load the rule. `len("\0") = 1`, with a real NUL, was accepted ([#5266](https://github.com/opentidehq/opentide/issues/5266)).
