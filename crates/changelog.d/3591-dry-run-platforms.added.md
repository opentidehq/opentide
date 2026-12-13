#### `opentide-compile`
- **`opentide_compile::dry_run::Request::platforms` and `Request::narrowed_to`: a plan narrowed to several platforms** ([#3591](https://github.com/opentidehq/opentide/issues/3591)). `platforms` names more platforms beside `platform`; the plan covers their union, and every platform when both are empty. `narrowed_to` lists them, each once.
