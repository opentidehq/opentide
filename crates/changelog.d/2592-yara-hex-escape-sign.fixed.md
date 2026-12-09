#### `opentide-yara`
- **A regular expression's `\x` escape takes two hex digits, never a sign** ([#2592](https://github.com/opentidehq/opentide/issues/2592)). It was decoded with `u8::from_str_radix`, which takes a leading `+`, so `/\x+F/` read as the byte `0x0F` and passed; it is now `yara_regexp`, "illegal escape sequence".
#### `opentide-kuery`
- **The ECS checks read `\uXXXX` only with four hex digits** ([#2592](https://github.com/opentidehq/opentide/issues/2592)). `\u+041` was read as `A` for the same reason; it now keeps its text, as any other escape that is not one.
