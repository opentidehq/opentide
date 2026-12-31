- **CrowdStrike `parseInt()` reads every number that 63 bits hold.** 16 hexadecimal digits below
  `8000000000000000` were given no value (`cql:parse_int_range`). In base 10, digits past 64 bits are the
  nearest double, and a text that starts with `0x` or `16#` is left to the vendor as a box, as are `0X` in
  any base, a prefix before digits of another base than 16, and a `radix` or `endian` that is not written in
  the query. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
