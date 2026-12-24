#### `opentide-lsp`
- **The quick fix that declares a dataset no longer reads its name from the message** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). A name with a quote in it was cut short. A finding's `data` now has `undeclared`, with the platform and the name.
