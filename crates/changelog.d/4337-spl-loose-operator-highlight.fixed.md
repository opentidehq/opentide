#### `opentide-spl`
- **`=<`, `=>`, `<>` and `!~` in a search are highlighted as operators** ([#4337](https://github.com/opentidehq/opentide/issues/4337)). `highlight` returned no token for the four, while `=` and `==` were `operator`. `spl_search_operator` still reports them as before.
