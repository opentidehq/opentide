#### `opentide-spl`
- **SPL's lexer follows Splunk 10.6.1.** White space is ASCII's six characters. A comment ends at the
  first three backticks. A macro call takes spaces and tabs before its name and before its closing
  backtick. A backslash in a string takes a line feed. An `EvalCommand` may hold an expression that
  starts with a macro, which `EvalCommand::exprs` returns.
  ([#5018](https://github.com/opentidehq/opentide/issues/5018))
