#### `opentide-lucene`
- **`ecs_type_mismatch` reads the value after a range operator** ([#4475](https://github.com/opentidehq/opentide/issues/4475)). `event.duration:>=5` was an error, as if `>=5` were the value.
