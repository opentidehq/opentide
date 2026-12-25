#### Across crates
- **The browser module is 5% smaller** ([#5120](https://github.com/opentidehq/opentide/pull/5120), [#5328](https://github.com/opentidehq/opentide/issues/5328)): 7.1 MB compressed instead of 7.4 MB. The crates that a check of a query hardly runs are built for size (`[profile.wasm-web]`). Checking a query takes the same time, and an edit of a whole rule file 0.14 ms longer.
