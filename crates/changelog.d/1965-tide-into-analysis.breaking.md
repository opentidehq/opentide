#### `opentide-analysis`
- **`opentide-tide` is now `opentide_analysis::tide`** ([opentide#1965](https://github.com/opentidehq/opentide/issues/1965), ADR 0016). The crate gets no release from this one: its code is a module of `opentide-analysis`, with the same items under the same names. Both crates were internal, with no stability promise; the `opentide` crate is the supported API.
  - `opentide-analysis` now depends on `opentide-schema` and `opentide-dataset` whatever its features; its `queries` feature no longer switches `opentide-schema` on
  - `opentide_analysis::engines` and the other items `opentide-analysis` re-exported are unchanged
