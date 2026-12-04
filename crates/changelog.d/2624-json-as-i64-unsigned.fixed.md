#### `opentide-core`
- **`Json::as_i64` reads a whole number held as `Json::UInt` when it fits** ([#2624](https://github.com/opentidehq/opentide/issues/2624)). `Json::UInt(5).as_i64()` was `None`, though 5 fits an `i64`; it is now `Some(5)`, and `None` only above `i64::MAX`.
