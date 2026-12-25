#### `opentide-esql`
- **`ast::FillNullCommand::value` and `ast::SampleCommand::probability` return a
  `SignedConstant`.** Both may have a sign. `SignedConstant::Constant` holds what they returned before, and `default_token` is the
  `DEFAULT` of `FILLNULL DEFAULT`. `ast::FunctionCall::quoted_identifier` is a name in backquotes.
  ([#5359](https://github.com/opentidehq/opentide/issues/5359))
