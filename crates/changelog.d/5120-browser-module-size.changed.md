#### Across crates
- **The browser module is 16% smaller** ([#5120](https://github.com/opentidehq/opentide/pull/5120)): 14.2 MB instead of 16.8 MB, 6.2 MB compressed instead of 7.4 MB. It is built for size (`[profile.wasm-web]`), like the WASI modules. Checking a workspace takes the same time; an edit's diagnostics take about 4 ms longer.
