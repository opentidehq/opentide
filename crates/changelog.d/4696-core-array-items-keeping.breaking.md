#### `opentide-core`
- **`catalog::array_items_keeping` is gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). opentide never called it, and the facade (`opentide`) never exported it. `catalog::array_items` reads an array's items as before.
