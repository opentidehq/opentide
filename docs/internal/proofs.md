---
title: Proofs
description: What the workspace proves with Verus, how it runs, and the trusted base every proof rests on.
---

# Proofs

The workspace proves parts of its foundation with [Verus](https://github.com/verus-lang/verus):
for every input, not the inputs a test tried. The epic is
[#2587](https://github.com/opentidehq/opentide/issues/2587); how a proof is scoped, written and
reviewed is the [`verus`](../../.agents/skills/verus/SKILL.md) skill. This page lists what is
proved and what each proof takes on trust.

## Running it

| What | Where |
|------|-------|
| The Verus release, its SHA-256, the Rust release it runs on, the `vstd` it published, the crates it proves | [`xtask/verus.toml`](../../xtask/verus.toml), the one place that names them |
| Install it (the release's prebuilt zip, as Verus's `INSTALL.md` describes) | `export PATH="$(scripts/verus-install.sh):$PATH"` ([`scripts/verus-install.sh`](../../scripts/verus-install.sh)) |
| Prove every listed crate | `cargo xtask verify` (`-p <crate>` for one; `--check` checks the pin alone) |
| CI | the `verify` job of `ci.yml`, under `PR gate`, when a verified crate, a workspace crate below one, the pin or the command changes, and on every push ([`.github/AGENTS.md`](../../.github/AGENTS.md)) |

`cargo xtask verify` first checks that the pin and the workspace agree: the root `Cargo.toml`
pins the `vstd` of that release exactly, `Cargo.lock` holds it and its `verus_builtin*`, and the
crates the pin lists are exactly the ones with `[package.metadata.verus] verify = true`. Then it
runs `cargo verus verify` on each, in the target directory's `verus/`: Verus compiles with its own
Rust release, whose artefacts a normal build cannot use.

A normal build (`cargo build`, the wheel, the WebAssembly targets) erases every `spec` and `proof`
function, contract and ghost statement: what ships is the plain Rust. It still compiles `vstd` and
the `verus!` macro (`verus_builtin_macros`, `verus_syn`), all MIT or MIT/Apache-2.0.

**Upgrading Verus** is a change of its own: a release whose `vstd` is on crates.io (the release
that published it, not a later commit: Verus refuses a `vstd` of another commit), its SHA-256 and
Rust release in the pin, the `vstd` line in the root `Cargo.toml`, `Cargo.lock`, then every proof
re-run and whatever the new `vstd` renamed fixed.

## What is proved

| Crate | Module | Contract |
|-------|--------|----------|
| `opentide-parse` | `token_set` | A `TokenKind` is below `CAPACITY` (a type invariant; `TokenKind::new` is `None` for any other kind); `TokenSet`'s view is the kinds whose bit is set; `of` is the set of a list exactly when every kind fits, and `with`, `union`, `contains` and `is_empty` are insert, union, membership and emptiness of that view. None of them can panic ([#2588](https://github.com/opentidehq/opentide/issues/2588)) |
| `opentide-schema` | `platforms` | The registry: `PLATFORMS` has `COUNT` rows, row `i` holds the identifier `PlatformId::ALL[i]` is written for, and no two rows share one (the `exec const`'s contract: a row moved, added or removed without the enum fails verification); `ALL` holds every variant at its own position; `spec` and `as_str` read the variant's row without a panic; `parse` gives `p` exactly for `p`'s identifier, so `parse(p.as_str()) == Some(p)`; `is_canonical_decimal` accepts exactly `0` or a digit `1`-`9` then ASCII digits; `shape_problem` is `None` exactly for an id in its platform's shape; `state_platforms` is the rows whose `ExternalId` is not `None`, in order ([#2613](https://github.com/opentidehq/opentide/issues/2613)) |
| `opentide-schema` | `objects::platform::window`, `exabeam`, `google_secops`, `google_secops::yaral`, `microsoft_defender`, `sentinel_one` | The windows: `positive_count` accepts exactly ASCII digits without a leading zero, and gives their value saturated at `u64::MAX` and whether it fits; Exabeam's `duration`, `delay_minutes` and windows, Google SecOps' `duration_seconds` and YARA-L's `window_minutes` accept exactly a positive count and a unit, and are the true value or `u64::MAX`; the minutes ordered Exabeam sequences need are the saturating sum of their windows and the steps between them, monotone in each window and in the steps; Defender's `Duration::parse` accepts exactly `NRT` or a positive count within `u64` and `H` or `D`, and `hours` is exact or `None`; SentinelOne's count is read as `i64` reads it, and a window is never of zero or fewer minutes nor an overflow. None can panic or overflow ([#2649](https://github.com/opentidehq/opentide/issues/2649)) |
| `opentide-schema` | `from_node`, `objects::platform` | The alias-bomb budgets: a `Budget` never has more than `BUDGET` units spent and has none left once stopped (a type invariant); the work spent never decreases; `tick` says `Work` exactly while units are left, spending exactly one, and `StopNow` once, at the first tick past the budget; `absorb` keeps the more spent of two budgets, so a trial (a copy, ticked, absorbed before the next copy) never gives work back. So a conversion reads at most `BUDGET` children: `Context::child` is the one way a conversion converts a child, and it runs the child's conversion only on a `Work`. Through it: a list's items (`Vec`), a mapping's entries, each key read with its value (`string_map`, `objects::checks`' references, `configuration::models`' visibility columns), a model's fields (`Fields::field`, which the derive calls) and `objects::checks`' vocabulary lists. That no conversion converts a child but through it is a contract on the conversions, which Verus does not check: `a_conversion_reads_at_most_the_budget_of_children` counts the reads of a tree of aliases through lists, mappings and union trials. Read without a unit, and why that is bounded: a union's trials, `Option` and `Box` convert the node itself, not a child (a trial's work is the caller's, by `absorb`); `Fields`' scans of a model's own keys (each field's lookup, and `finish`'s pass over the keys no field took) are linear in the keys written; a model's `before` and `after` hooks (`#[from_node(before = ...)]` on a struct), a field's `before` hook and its `with` function read the node they are given (its keys, the shape or text of its children) and convert a child only through the conversions above, and the platform blocks' checks walk a block only after `within_budget`. Since #2625 a model's field present is a unit too (before, only list items, mapping entries and errors were): a document costs 1.5 to 4 times what it did, the largest of the test corpora (`crates/testdata`, `tests`) 239 units of 100 000 where it took 94, and a long list of models reaches the budget with far fewer items (a `visibility.toml` of 20 000 log sources of three fields took 40 001 units and now takes 100 002, refused with `Limit`; the line is near 20 000 such log sources, where it was near 50 000). `walk_within` (the walk `within_budget` runs) returns after at most `budget + 1` pops whatever the tree of aliases, and says the tree fits only after at most `budget`: its loop `decreases remaining`. The walks over a whole node tree have a visit budget: a `Visits` never has more nodes entered than its limit (a type invariant), and the count never decreases; `enter` says yes exactly while one is left, counting exactly one, and no once the limit is reached, counting nothing. The walks (`configuration::repr::node`, `AsData`'s `Serialize` in `objects::any`, `configuration::merge::to_json`, `migration::vocab_scope::scalars`) enter a node only on a yes and, on a no, enter no further sibling and stop their ancestors, so each enters at most its limit of nodes (the contract on the walks, which Verus does not check; each module's `a_walk_past_its_budget_stops_at_the_budget` walks a tree of aliases past a small limit and counts the nodes entered). Past the limit, `repr::node` writes `...` where it stopped, `AsData` returns a serializer error, `to_json` writes `null` there and ends the collections that hold it, and `scalars` returns the scalars found so far. The limit is the tree's `Node::expansion_bound` (opentide-core), at least every node a walk from it can meet: for a loaded document the loader's cap, `MAX_EXPANDED_NODES` nodes or `EXPANSION_FACTOR` times the nodes written if that is more (#1927; proved in #2611), so no document the loader accepts is cut short; for a tree built by hand, its nodes plus the bounds of the subtrees grafted into it. Not budgeted: opentide-core's own walks (`Node::same_value`, `Node`'s `PartialEq` and `Debug`), which meet the expanded tree within the loader's cap ([#2625](https://github.com/opentidehq/opentide/issues/2625)) |
| `opentide-schema` | `vocab::version`, `revisions::id`, `vocab::document`, `pins`, `migration` | Versions and migration: `Version` orders by number, major then minor (`1.10` after `1.9`; its `Ord` meets `cmp_spec`, the order of `key`); `parse_version` reads exactly a number, or a number, `.` and a number, ASCII digits within `u32`, and reads back every version as `Display` writes it: `write_version` writes exactly `written(v)` and `lemma_round_trip` proves `parsed(written(v)) == Some(v)`; `parse_number` (`Version::from_str` and `SchemaId::parse`'s numbers) reads exactly ASCII digits within `u32`; `Version::admits` (`Entry::active_at`) is `added ≤ pin < removed`; `Version::newest` (`PinTable::newest`) is the greatest version, `None` for none. `TideObject::step` moves forward: the next revision is of the same family, at a later version, one step nearer the newest; `walk_to` (`migrate_to`) and `into_newest` end (`decreases` the steps left), and `Ok(o)` is of the object's family at the target's version; `chain` (`path`) is every version of the family within the range, each once, in strictly ascending order ([#2650](https://github.com/opentidehq/opentide/issues/2650)) |
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| A platform's id pattern is matched by the `regex` crate (`matches_whole`), named in the proofs by the uninterpreted `whole_match(pattern, text)` and not modelled | the logic is `regex`'s, out of Verus's reach; the contract assumes only that the match is a function of the pattern and the text (the patterns are compiled once, and the tests compile and match every row's) | `#[verifier::external_body]` on `matches_whole` in `crates/opentide-schema/src/platforms.rs` |
| `Node`'s `Children` impl (`push_children`) | it reads `Value`, out of Verus's reach; `walk_within`'s bound counts the pops whatever it pushes, so the contract assumes only that it returns | `impl Children for Node` in `crates/opentide-schema/src/objects/platform/mod.rs` |
| `Version`'s `Display` passes the bytes `write_version` wrote to `str::from_utf8` and `Formatter::write_str` | the standard library's: ASCII digits and a `.` are UTF-8, and the formatter writes the text it is given; `versions_read_back_from_what_they_write` checks the result against `{}` | `impl fmt::Display for Version` in `crates/opentide-schema/src/vocab/version.rs` |
| The object models (`RuleV1_0`, `RuleV1_1`, `ThreatVectorV1_0`, `ObjectiveV1_0`) are opaque, and `rule::1.0`'s step to `rule::1.1` (`rule_v1_1`, the `From` impl) returns | a step's contract is about the revision, which the `TideObject` variant names; the models' fields are out of the proofs' reach, so the field moves of the `From` step are trusted to return and claimed to do nothing more | `#[verifier::external_type_specification]` in `crates/opentide-schema/src/revisions/dispatch.rs`, `#[verifier::external_body]` on `rule_v1_1` in `crates/opentide-schema/src/migration.rs` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof
but the ones this table lists. A proof that needs one adds its row here, with its reason, in the
same pull request.
