#### `opentide-sigma`
- **`sigma_comparison_decimal` under the HarfangLab dialect** ([#4220](https://github.com/opentidehq/opentide/issues/4220)). A decimal value with `gt`, `gte`, `lt` or `lte` is an error under `Dialect::HarfangLab`, whose tenant refuses it; the standard dialect is unchanged.
