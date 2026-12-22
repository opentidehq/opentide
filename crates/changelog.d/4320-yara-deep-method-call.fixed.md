#### `opentide-yara`
- **A call in the access nested after an index resolves its object there** ([#4320](https://github.com/opentidehq/opentide/issues/4320)): yara-x-parser makes such a call a `FuncCall` with an object, which the checker walked as an expression of its own; the object is now resolved on the value the access has reached, and the call on it.
