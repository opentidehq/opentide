#### `opentide-esql`
- **`FILLNULL` and `SAMPLE` values are an `ast::SignedConstant`.** `ast::FillNullCommand::value` and `ast::SampleCommand::probability` return it, because both may have a sign; its `Constant` variant holds what they returned before ([#5359](https://github.com/opentidehq/opentide/issues/5359)). New beside it:
  - `FillNullCommand::default_token`, the `DEFAULT` of `FILLNULL DEFAULT`
  - `FunctionCall::quoted_identifier`, a function's name in backquotes
  - `MmrCommand::unary_expressions`, a value with a sign
  - the `SyntaxKind::DEFAULT_KW` variant
