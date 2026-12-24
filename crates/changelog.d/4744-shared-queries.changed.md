#### `opentide-analysis`
- **A query many entries name by an alias is read and analysed once** ([#4744](https://github.com/opentidehq/opentide/issues/4744)). Each entry held its own copy of the text and its map, and ran the engine again, so a small file could take gigabytes of memory. Entries that name one scalar now share its text, and those of one language and platform its engine result; each is still reported as a query of its own.
  - API: `InjectedQuery`'s `inner`, `host_map` and `escapes` are `Arc<str>`, `Arc<[usize]>` and `Arc<[ByteSpan]>` (were `String` and `Vec`)
