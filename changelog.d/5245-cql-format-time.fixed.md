- **CrowdStrike `formatTime()` is read as its page has it.** A number with a fraction or beyond the times of
  64 bits is left to the vendor for that event, so a `formatTime()` now always carries such a box. `%C`, `%l` and
  `%c` are read, `locale=en_US`, `en_GB` and `US` are English (another `en_` locale is left to the vendor), and
  `unit` is taken only as written (`seconds`, not `Seconds`). ([#5245](https://github.com/opentidehq/opentide/issues/5245))
