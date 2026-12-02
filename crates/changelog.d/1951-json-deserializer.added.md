#### `opentide-core`
- **A `Json` value is a serde `Deserializer`** ([opentide#1951](https://github.com/opentidehq/opentide/issues/1951)). `&Json` implements `Deserializer` and `IntoDeserializer`, and `Json::deserialize_as::<T>()` reads a typed value from one already parsed, as `serde_json::from_slice` reads it from its text, without writing the text out. `opentide::connectors::Json` is this type.
  - a whole number above `u64::MAX` is a float, as the parser gives it, so an `i128` or `u128` field given one is refused
