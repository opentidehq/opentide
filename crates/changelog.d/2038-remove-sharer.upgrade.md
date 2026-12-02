#### `opentide`
- If a Rust platform plugin implements `Platform` and overrides `sharer()` or `state_migrator()`, delete the override and any `impl` of `Sharer` or `StateMigrator`.
