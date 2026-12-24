# opentide-syntax (deprecated)

**This crate is deprecated since 24 December 2026 and is no longer maintained.** Use the [`opentide`](https://crates.io/crates/opentide) crate instead.

It held the tree-sitter grammars that parsed opentide's query languages, up to version 0.16.1. opentide now parses them with Rust parsers of its own, and the `opentide` crate brings them.

This last version has no code. The earlier versions get no more fixes. They will be yanked when opentide 2.0.0 is released: a project whose `Cargo.lock` already names one will still build, and no new project will be able to add one.

Licence: [EUPL-1.2](https://github.com/opentidehq/opentide/blob/development/LICENSE).
