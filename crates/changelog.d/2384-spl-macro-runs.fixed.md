#### `opentide-spl`
- **Checking an SPL search with a long run of macros no longer stalls** ([#2384](https://github.com/opentidehq/opentide/issues/2384)). A search made of many backtick macros with no space between them (`` `x``x``x`… ``) took seconds at 24 KB and grew with the square of the size, because each macro measured the rest of the text. Each macro now reads its own length.
