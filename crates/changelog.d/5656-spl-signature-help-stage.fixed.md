#### `opentide-spl`
- **SPL: signature help, hover and completion find the command as the parser does** ([#5656](https://github.com/opentidehq/opentide/issues/5656)): after a `"` that never closes, a `|` starts a new stage, so help there is its command's and not that of a call left open before it. An escaped `\|`, `\(` or `\"`, and a `|` or a parenthesis in a `'` string, are text.
