#### `opentide-lsp`
- **Falco macros and lists are read from `platforms/sysdig.toml`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). Diagnostics, semantic tokens, tenant completion and hover now apply to the top-level `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, at their place in that file, open or closed. `platforms/sysdig-falco.toml` is no longer read: open or closed, it gets one `sysdig_falco_file_moved` at its start.
#### `opentide-workspace`
- **`sysdig_falco::FILE` is `platforms/sysdig.toml`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). `sysdig_falco::read` reads the entries from the platform file and, while `sysdig_falco::MOVED_FILE` exists, adds the issue `sysdig_falco_file_moved`; `Issue::file` names the file an issue is about.
#### `opentide-schema`
- **`configuration::checks::FALCO_FILE_STEM` and `FALCO_FILE_KEY` are `MOVED_FALCO_FILE_STEM` and `MOVED_FALCO_FILE_KEY`** ([opentide#3560](https://github.com/opentidehq/opentide/issues/3560)). The Sysdig configuration model takes `macros` and `lists`, and `text_issues` and `file_issues` report the moved file with `MOVED_FALCO_FILE_MESSAGE`.
