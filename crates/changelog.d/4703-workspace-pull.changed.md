#### `opentide-lsp`
- **The first `workspace/diagnostic` analyses closed files on every core** ([#4703](https://github.com/opentidehq/opentide/issues/4703)), for a client that watches files. The findings are the same.
- **A repeated `workspace/diagnostic` is answered from the last answer** ([#4703](https://github.com/opentidehq/opentide/issues/4703)): while nothing changed and the client sends the same `previousResultIds`, the server sends the bytes it kept.
