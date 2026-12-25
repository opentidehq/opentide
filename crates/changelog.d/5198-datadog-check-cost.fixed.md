#### `opentide-datadog`
- **Checking and colouring a Datadog query costs 6% fewer instructions** ([#5198](https://github.com/opentidehq/opentide/issues/5198)), and 8% fewer allocations, on Datadog's 2,895 published queries. The findings are the same.

#### `opentide-parse`
- **A parser makes room for its events at once** ([#5198](https://github.com/opentidehq/opentide/issues/5198)), from the number of tokens, instead of growing the list as it goes.
