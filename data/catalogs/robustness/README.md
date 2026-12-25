# The evasion lints' lists

Which names stand in for each other, for the lints that say "this query names one of them and not the
others". The spec is [`evasion.md`](https://github.com/opentidehq/specifications/blob/main/specs/evasion.md),
"The lists". [`robustness.rs`](../../../crates/opentide-analysis/src/robustness.rs) reads the files.

| File | What it holds |
|---|---|
| `programs.toml` | Programs that are one thing under several names, start each other, or do the same job |
| `operations.toml` | Audit events with the same effect |
| `places.toml` | Folders, registry keys, file types and addresses that belong together |
| `spellings.toml` | The ways to write one option or command |
| `fields.toml` | Who writes each field, what it holds and on which system; the system of each log source |

## A set (`programs`, `operations`, `places`)

| Key | Meaning |
|---|---|
| `name` | What the set is, as a finding says it. One name once on each system |
| `system` | `windows`, `linux`, `macos` or `any`. An operation has a `log` instead |
| `kind` | In `places.toml`: `extension`, `path`, `registry`, `address` or `port` |
| `relation` | `same` (one thing under several names), `swap` (one replaces the other), `starts` (one starts the other), `link` (one is a link to the other), `job` (they do the same job) |
| `level` | `lookup`: never a finding, only an answer to a question |
| `names` | How many of the members a query names before it counts as meant for the set. A lookup has none |
| `code` | `alternative_missing` where the set gives that finding |
| `core` | The members a query should not leave out |
| `also` | Members worth knowing that are no finding of their own |
| `sources` | The pages that show it |
| `note` | What a reader needs besides |

## Change a row

1. **Have a source whose licence allows the use**: the maker's own documentation, or MITRE ATT&CK where the
   maker has none. LOLBAS, GTFOBins and LOOBins are GPL-3.0: link to them in documentation, never copy from
   them and never cite them here. Other people's rule repositories say what rules list, not what a program
   does, so they are no source either.
2. **Say why** in [`changes.toml`](../../../crates/testdata/robustness/changes.toml) when the row now differs
   from Appendix A of RFC 0044, the lists' first content.
3. **Run `cargo xtask robustness check`.**

A set that people allow more often than they fix moves to `level = "lookup"`.

## Keep them current

`cargo xtask robustness sync` compares the lists with their sources: PowerShell's options and aliases, the
operations in the AWS SDK, and the Sysinternals downloads. It also reads the public rules of Elastic, Sigma,
Microsoft Sentinel and Splunk, for the names that ten rules or more list together and no set holds. With
`--write` it writes what is new. Decide on each new pair: put the names in a set, with a source, or leave the
pair in [`mined.toml`](../../../crates/testdata/robustness/mined.toml), so that nobody is asked again.
