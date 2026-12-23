#### `opentide-sigma`
- **A value pySigma cannot load or compare is an error** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `sigma_attribute_type` covers three more kinds of value.
  - In a search: an unquoted date or time, a number past the largest float in any base, and `!!binary` data.
  - Anywhere in the document: a date the calendar does not have (`2024-13-45`), `0b_` and `0x_`, a tag PyYAML's safe loader does not know (`!foo`), and one that does not fit its value (`!!int x`).
  - A standard tag types its scalar, quoted or not: `!!int '5'` is a number, `!!float '.inf'` an infinity.
- **A tag or an anchor on the first key of a mapping that has its own is the key's** ([#4529](https://github.com/opentidehq/opentide/issues/4529)). `x: &a` with `&b k: v` under it no longer makes the mapping's second key a `sigma_parse_error`.
