#### `opentide-spl`

- **SPL: numbers are read as Splunk reads them.** `1e5`, `1.5e-3`, `1.` and `.5e3` in `eval` and `where` are no longer `spl_parse_error`. ([#5291](https://github.com/opentidehq/opentide/issues/5291))
- **SPL: more of what Splunk refuses is reported**: a number that is none or too large (`1.2.3`, `1e`, `1e309`), a point that joins right after a number (`5.b`: write `5 . b`), and, in an expression, a name with a `:` (`a:b`: write `'a:b'`) or with a number after a point that is none (`b.5.c`). ([#5291](https://github.com/opentidehq/opentide/issues/5291))
- **In an expression `number` is one token with its point and exponent** (`1.5e-3`, and a malformed `1.2.3`), and a `Number` node may end in a `.` (`1.`): read the value from the node's text. ([#5291](https://github.com/opentidehq/opentide/issues/5291))
