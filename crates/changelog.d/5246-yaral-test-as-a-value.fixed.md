#### `opentide-lower`
- **A YARA-L test used as a value is `true` or `false`, never no value.** Where the vendor's answer for a part of the test is no value, `not f($e.principal.port)` in an outcome had none either; the test does not hold then, so it is `false` ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
