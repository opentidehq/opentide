- **CQL: `format()` writes `%d`, `%i`, `%x` and `%X` as CrowdStrike's page says.**
  `%,05d` pads the grouped digits with zeros and `h` writes 32 bits, where both were a box.
  `%0d` without a width, `%lx` after another number, and a fraction or a number that the
  length does not hold under `%d` are left to the vendor, where a value was given or the
  fraction was written as missing. A format that is a saved search's parameter, `?p`, is its
  default or `*`.
  The box for such a number is asked with the whole row, so a `parseJson()` before a `%d` or
  `%x` is now left to the vendor too. ([#5245](https://github.com/opentidehq/opentide/issues/5245))
