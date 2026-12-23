#### `opentide-lsp`
- **YARA-L and Exabeam fields complete as fields** ([#4636](https://github.com/opentidehq/opentide/issues/4636)). `textDocument/completion` gave them the kind Text. Variables (YARA-L, Falco) and constants (Falco, Sigma, CQL) have their kinds too.
