#### `opentide-lsp`
- **A rename checks the rules that share the platform's name** ([#4707](https://github.com/opentidehq/opentide/issues/4707)): typing the name Graylog, Exabeam or Google SecOps gives a rule no longer checks every object of the workspace, only the rules with that name before or after the key and those that refer to it.
#### `opentide-workspace`
- **API: `Invalidation::crossed` replaces `cross_changed`** ([#4707](https://github.com/opentidehq/opentide/issues/4707)): a `Crossed` that says which other files' checks an edit reaches, `Nothing`, `Files` or `Everything`, where the boolean said only that it reached some.
