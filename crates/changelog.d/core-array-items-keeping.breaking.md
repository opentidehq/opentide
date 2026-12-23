#### `opentide-core`
- **`catalog::array_items_keeping` is gone.** opentide never called it, and the facade (`opentide`) never exported it. `catalog::array_items` reads an array's items as before.
