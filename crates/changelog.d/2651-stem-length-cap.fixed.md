#### `opentide-workspace`
- **`slugify` and `expected_stem` cut a stem to `MAX_STEM_BYTES`** ([#2651](https://github.com/opentidehq/opentide/issues/2651)). A name over 255 bytes gave a stem no filesystem accepts; the stem is now at most 244 UTF-8 bytes, cut on a char boundary and trimmed again, so with `.debug.yaml` it fits a file name. Proved for every name.
