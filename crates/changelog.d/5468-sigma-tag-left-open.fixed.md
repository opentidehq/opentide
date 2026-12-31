#### `opentide-sigma`
- **A tag left open (`!<` with no `>`) ends with its line** ([#5468](https://github.com/opentidehq/opentide/issues/5468)). It took in the line break, so the next line was not read as a line of its own, and a rule got other findings with LF line endings than with CRLF.
