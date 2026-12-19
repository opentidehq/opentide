# Sources

Everything in this directory comes from
[opentidehq/specifications](https://github.com/opentidehq/specifications),
`fixtures/languages/sigma/` (language-sigma 1.0), licensed under the Creative Commons
Attribution 4.0 International License (<https://creativecommons.org/licenses/by/4.0/>).
Copyright the opentide authors.

| File here | Upstream |
| --- | --- |
| `valid/<name>.<dialect>.sigma` | `fixtures/languages/sigma/valid/`: each clean under the dialect its name ends in |
| `invalid/<code>.<dialect>[.warning].sigma` | `fixtures/languages/sigma/invalid/`: each reports exactly `<code>` under `<dialect>`, as a warning when the name says `.warning` |

The files are unchanged. `crates/opentide-sigma/tests/conformance.rs` runs them.
