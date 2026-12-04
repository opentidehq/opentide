#### `opentide-parse`
- **`Parser::at` and `Parser::eat` no longer panic on a kind past `TokenSet::CAPACITY`** ([#2588](https://github.com/opentidehq/opentide/issues/2588)). They built a one-kind `TokenSet`, which panicked for a node kind numbered 512 or more; such a kind is now compared with the current token and never recorded as expected.
