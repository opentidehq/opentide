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
| `opentide-schema` | `from_node`, `objects::platform` | The alias-bomb budgets: a `Budget` never has more than `BUDGET` units spent and has none left once stopped (a type invariant); the work spent never decreases; `tick` says `Work` exactly while units are left, spending exactly one, and `StopNow` once, at the first tick past the budget; `absorb` keeps the more spent of two budgets, so a trial (a copy, ticked, absorbed before the next copy) never gives work back. So a conversion reads at most `BUDGET` children: `Context::child` is the one way a conversion reaches a child (a list's item, a mapping's entry, a model's field: `Vec`, `string_map`, `Fields::field`, which the derive calls, and `objects::checks`' lists), and it runs the child's conversion only on a `Work` (the contract on its callers: no conversion converts a child but through it; `a_conversion_reads_at_most_the_budget_of_children` counts the reads of a tree of aliases through lists, mappings and union trials). Not through it: a model's `before`/`after` hooks and `with` functions, which read their own node's tree (the platform blocks' checks walk it only after `within_budget`), and `Fields`' scans of a model's own keys. `walk_within` (the walk `within_budget` runs) returns after at most `budget + 1` pops whatever the tree of aliases, and says the tree fits only after at most `budget`: its loop `decreases remaining`. The other walks over a node tree (`repr::node`, `AsData`'s `Serialize`, `merge::to_json`) visit each node of the expanded tree once, so they are linear in its size, and the loader refuses a document that expands past `MAX_EXPANDED_NODES` nodes, or `EXPANSION_FACTOR` times the nodes written if that is more (opentide-core, #1927; proved in #2611) ([#2625](https://github.com/opentidehq/opentide/issues/2625)) |
| `opentide-schema` | `vocab::version`, `revisions::id`, `vocab::document`, `pins`, `migration` | Versions and migration: `Version` orders by number, major then minor (`1.10` after `1.9`; its `Ord` meets `cmp_spec`, the order of `key`); `parse_version` reads exactly a number, or a number, `.` and a number, ASCII digits within `u32`, and reads back every version as `Display` writes it: `write_version` writes exactly `written(v)` and `lemma_round_trip` proves `parsed(written(v)) == Some(v)`; `parse_number` (`Version::from_str` and `SchemaId::parse`'s numbers) reads exactly ASCII digits within `u32`; `Version::admits` (`Entry::active_at`) is `added ≤ pin < removed`; `Version::newest` (`PinTable::newest`) is the greatest version, `None` for none. `TideObject::step` moves forward: the next revision is of the same family, at a later version, one step nearer the newest; `walk_to` (`migrate_to`) and `into_newest` end (`decreases` the steps left), and `Ok(o)` is of the object's family at the target's version; `chain` (`path`) is every version of the family within the range, each once, in strictly ascending order ([#2650](https://github.com/opentidehq/opentide/issues/2650)) |
| `opentide-schema`, `opentide-compile` | `objects::platform::splunk`, `splunk` | Splunk's schedules and lookbacks: `whole_count` reads exactly ASCII digits within `i64` (as `str::parse` reads digits); `lookback_minutes` is exactly `lookback_spec`, the count times its unit's minutes (`m` 1, `h` 60, `d` 1440) when it fits an `i64`, else why not, and validation (`check_lookback`) and deploy (`splunk_timerange`) both read a lookback through `lookback_parts` and it, so they accept the same lookbacks (deploy at a tenant without `allow_skew` or `schedule_offset`, whose minutes are written as they are; the empty lookback deploy leaves out); `earliest_minutes` is the stretched minutes plus the offset, `Ok` only at 0 or more, so `splunk_timerange` writes only `-<N>m@m` with `N >= 0`; `cron_step` is `Ok` only for a positive whole count, the cron's step; `minute_and_hour` is FNV-1a's hash of the bytes (`fnv1a`, a left fold) modulo 1440 as a minute under 60 and an hour under 24. None can panic or overflow. The float step of a skew (`stretch`) is plain Rust, outside the proof: it returns the minutes as they are without a skew ([#2654](https://github.com/opentidehq/opentide/issues/2654)) |
| `opentide-compile` | `strategy`, `plan` | The deploy gates: `deploys` is `deploys_spec` (a `PREVIEW` run deploys `PREVIEW` and `UNIVERSAL` rules, a `RELEASE` run `RELEASE` and `UNIVERSAL` ones and retires `DISABLEMENT` and `DELETION` ones, nothing else acts); `tenant_skip_reason` is `None` exactly when the block selects the tenant (`selects`: it lists the tenant, or lists none and the tenant is not `manual`); `Tenant::accepts` and `takes` hold exactly when the tenant accepts one of the run's strategies that deploys the rule (any, under `--wide`); `reaching` (`rule_tenants`) is exactly the tenants the block selects and that take the rule, each once, in order; `route` (the deploy's `targets`) gives each planned rule exactly those tenants, each once, or none when the index holds no rule or its status maps to no strategy, and lists every rule that reaches none in `unrouted`, in order, once, so no rule is dropped; `action_of` (`action`) is `delete` exactly under `DELETION` and `disable` exactly under `DISABLEMENT`; `bulk` names exactly the tenants with more than `limit` changes (`changes_on`), each once, with its count, and none at `limit` 0 ([#2618](https://github.com/opentidehq/opentide/issues/2618)) |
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
| opentide-schema's `StatusStrategy` is a plain enum of six variants | the deploy gates read a rule's and a run's strategy by its variants; Verus checks the declaration matches opentide-schema's | `#[verifier::external_type_specification]` (`ExStatusStrategy`) in `crates/opentide-compile/src/strategy.rs` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof
but the ones this table lists. A proof that needs one adds its row here, with its reason, in the
same pull request.
