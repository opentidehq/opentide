#### `opentide-core`
- **`offset_to_position`, `position_to_offset`, `LineIndex` and `CharLines` end a line at `\n`, `\r\n` or a lone `\r`** ([#2849](https://github.com/opentidehq/opentide/issues/2849)). LSP 3.17's end-of-line sequences: a CRLF line's range ends before its `\r`, a column past a line is the end of its content, and the offset between a `\r` and its `\n` reads as the end of its line. The scans and the line table are proved against `text::line_break_len`, the line reader's break.
- **`text::line_bounds` and `text::line_offset`** give each line of a text as proved `(start, content end)` byte ranges, and the byte of a column on one.
#### `opentide-lsp`
- **`didChange` ranges and every answer read lines as LSP 3.17 does** ([#2849](https://github.com/opentidehq/opentide/issues/2849)). A lone `\r` ends a line and `\r\n` is one break, so a position the server answers names the place the client reads.
