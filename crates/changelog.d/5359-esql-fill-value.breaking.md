#### `opentide-esql`
- **`ast::FillNullCommand::value` returns a `FillValue`.** The value of `FILLNULL`
  may have a sign. `FillValue::Constant` holds what it returned before, and `default_token` is the
  `DEFAULT` of `FILLNULL DEFAULT`. `ast::FunctionCall::quoted_identifier` is a name in backquotes.
  ([#5359](https://github.com/opentidehq/opentide/issues/5359))
