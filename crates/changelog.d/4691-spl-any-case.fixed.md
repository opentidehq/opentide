#### `opentide-spl`
- **Commands, expression operators and options are read in any case** ([#4691](https://github.com/opentidehq/opentide/issues/4691)): `WHERE`, `And`, `in`, `Like`, `KEEPEVENTS=` and `DATAMODEL=` parse as their usual spelling does. `xor` is an operator, with the precedence of `or` (`SyntaxKind::XOR_KW`).
