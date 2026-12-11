---
title: Modifiers, typed
description: What the legacy `[[modifiers]]` engine kept from Python, which of it was unsound, and the typed, validated, read-once engine that replaced it.
---

# Modifiers, typed

**Status:** implemented 2026-12-04 ([#2672](https://github.com/opentidehq/opentide/issues/2672)); the legacy syntax is refused, with no migration command. **Trigger:** the Verus epic ([#2587](https://github.com/opentidehq/opentide/issues/2587)) set the modifier engine aside because "the spec is the Python quirk it keeps". No Python quirk outlives the migration. The engine gets a spec of its own, and that spec is what this page holds.

## What ran before

This section and the next describe `development` at `d2ee102`, before #2672.

`crates/opentide-compile/src/modifiers.rs` (498 lines) applied a platform's `[[modifiers]]` to a rule's platform block, once per (rule, tenant), on every path that sends or previews a rule: `deploy` (through `validate_live::batches`), the dry run (`preview::sent_to`, nine platforms) and `validate query --live`.

**A second engine runs on Splunk.** `splunk.rs::apply_modifiers` reads the same `[[modifiers]]` again for the saved search's flat `savedsearches.conf` keys (`dispatch.*`, `alert.*`, `allowed_actions`), which the generic engine skips because they are not model roots. It has its own condition logic, a "defaults fill gaps, others override" precedence, and no operators. So one table is read by two engines with two meanings.

Both engines read the modifiers as **untyped JSON**. The schema crate already has a typed model, `opentide_schema::configuration::models::Modifier`, with `deny_unknown_fields` on the conditions. But only `validate` and the language server run that model, and its `modifications` is `BTreeMap<String, NodeRef>`, so nothing in it is checked. So two readers interpret one table, and they can drift apart.

The pipeline for each modification, per (rule, tenant):

1. `flatten_mapping`: nested tables are spread into dotted keys. Plain values come first, then nested ones, so a later key wins over document order.
2. A string equal to `"NONE"` or `"NULL"` becomes `null`.
3. A string containing `::` *anywhere* is split with `split("::")`. Only the first two parts are kept, as `operator` and `operand`.
4. `unroll`: the dotted key goes back to nested objects, keeping Python's "a segment equal to the last one holds the value itself" behaviour.
5. If the first root of the unrolled object is not one of the model's `FIELDS`, the edit is **silently dropped**.
6. `deep_update` merges, cloning each touched subtree.

## Defects, reproduced

Each row was run against `apply` (or, for D0, Splunk's `apply_modifiers`) on `development` at `d2ee102`.

**D0, live on Splunk deploys.** `conditions = {status = ["STAGING"], tenants = ["core"]}` applies to a **PRODUCTION** rule sent to `core`. Splunk's engine sets `matched` from `status`, then *overwrites* it with the `tenants` result, and `flags` overwrites both. The same goes for `default = true` beside `status` (it applies to every status). This is the bug `CHANGELOG.md` records as fixed for the generic engine ("`tenants` replaced the `status` result"); the Splunk copy kept it. The corpus fixture (`tests/golden/payloads/corpus/.opentide/configurations/platforms/splunk.toml`) never combines two conditions, so `payload_corpus.rs` does not see it.

| # | Modification | Block before | Result | Why |
|---|---|---|---|---|
| D1 | `query = "FROM logs \| EVAL y = x::long"` (Elastic) | no `query` | `query = "long"` | Any `::` is an operator. ES\|QL casts use `::`. |
| D2 | `query = "suffix:: \| EVAL z = y::double"` | `query = "FROM a"` | `"FROM a \| EVAL z = y"` | `split("::")` keeps two parts, so the operand is **truncated** and the query sent is wrong. |
| D3 | `query = "replace::x"` | `query = "q"` / absent | `"replace::x"` / `"x"` | An unknown operator is a literal when the key exists, and an operand when it does not. |
| D4 | `query = "NONE"` | `query = "q"` | `query = null` | A magic string, so a literal `NONE` or `NULL` cannot be written. |
| D5 | `qeury = "x"`, or CrowdStrike/SentinelOne `alert.title` | — | nothing | An unknown root is dropped silently. The commented examples shipped in `src/opentide/data/configurations/platforms/{crowdstrike,sentinel_one}.toml` use `alert.*`, which those blocks do not have. |
| D6 | `scheduling.x.scheduling = "1h"` | — | two roots, `{x: {scheduling}, scheduling}`. Only `x` is checked, so the whole edit is dropped (it would be applied to both roots for a plugin) | The `unroll` quirk. Repeated segments are legal model paths (`a.b.a`). |
| D7 | `scheduling.frequency = "prefix::P"` | `frequency = 5` | `"P5"` | Prefix or suffix on a non-string turns it into a string. The block then fails at compile time, per tenant, during the deploy. |
| D8 | `scheduling = "prefix::x"` | `scheduling = {frequency = "1h"}` | `scheduling = "x"` | Prefix on a mapping replaces the mapping. |
| D9 | `scheduling = {}` | — | nothing | An empty table spreads to no key, so it cannot be written. |
| D10 | `{scheduling = {frequency = "A"}, "scheduling.frequency" = "B"}` | — | `"A"` | Two spellings of one path collide, and the winner is set by flatten order, not by the file. |
| D11 | `conditions = {default = true, tenants = ["prod"]}` | — | `default` ignored | A dead field is accepted. |
| D12 | `conditions = {status = ["STAGNG"]}`, `tenants = ["lba"]` | — | never applies | No check against `deployment.toml`'s statuses or the file's `[[tenants]]`. |
| D13 | `status`, `enabled`, `tenants`, `schema` as modification roots | — | applied | A modifier can rewrite the fields that route and gate the rule itself, after its conditions were read. |
| D14 | Any value | — | type never checked against the model before compile | `validate` checks rule files, not (rule, tenant) blocks after modification. A field check such as a duration or an ATT&CK id is skipped by `typed::read_block`'s serde fallback. Python reloaded the modified rule through its model (`load_rule_from_dict`) and failed on it, so the port lost this check. |
| D15 | The same key on Splunk | — | applied by both engines, or by one, depending on whether it is a model root | Two engines, two condition semantics, two precedences (see D0). |
| D16 | HarfangLab template `global_state = "alert"` | — | nothing | Not a field of `HarfangLabConfig`. Neither are CrowdStrike's or SentinelOne's `alert.*` (D5). Three of the fourteen shipped examples are dead. |

`tests/fixtures/deployment/modifier_flatten_expected.json` (pandas recordings, #747) is referenced by nothing since the Python tests were retired. It records Python's quirks as expected output, for example `prefix::Lab ` on a null field gives `"Lab "`, and `"details": "prefix::Lab "` on a mapping raises `ValidationError`. It was evidence for this page, not a spec, and is deleted.

The user docs never defined the syntax. Nothing in `docs/` mentions `prefix::`, `suffix::`, `NONE`, dotted keys or the conditions; the only description is the commented examples in the templates and the schema's `"Rule values to set, keyed by dotted platform field path"`. So no documented contract pinned the legacy form. The typed form is now documented in `docs/usage/configuration.md#modifiers`.

Performance on the deploy path, per (rule, tenant):

- `typed_roots` allocates a vector.
- Each modifier runs three `deploy::strings` vectors, `flatten_mapping` (a clone of every value), `unroll` (more clones) and `deep_update` (a clone of every touched subtree).
- `rule.clone()` deep-copies the whole rule JSON even when no modifier applies.
- None of this depends on the rule except the condition check, yet all of it is recomputed per pair.

## The spec

A modifier is a guarded list of **edits** to a platform block. Everything below is decided when the configuration is loaded. Nothing is decided per rule except whether the guard holds.

**Guard (`conditions`).** Each set condition is a non-empty list, and every set condition must hold:

- `status`: the block's `status` is in the list. Each item must be a status `deployment.toml` defines.
- `tenants`: the tenant is in the list. Each item must name one of the file's `[[tenants]]`.
- `flags`: the block's `flags` share at least one item with the list.

`default = true` alone means always. `default` beside another condition is an error (D11). A guard with nothing set and no `default` is an error, because it never applies.

**Edit paths.** An edit's path is a sequence of keys that must resolve in the platform block's model: through mapping fields, to a field. It is resolved against the block's schema once, at load. An unknown key is an error naming the nearest field (D5). Repeated segments are just segments (D6). Two edits of one modifier on the same path, or on a path and its prefix, are an error (D10). The identity, routing and gate fields (`status`, `enabled`, `flags`, `tenants`, `schema`/`platform_schema`, `contributors`, `name`) are not editable (D13). A plugin's platform has no model here: its paths are checked only for shape, which is stated, not silent.

**Operations.** Each is explicit. No string is ever parsed for an operator (D1–D4):

| Operation | Target | Effect |
|---|---|---|
| `set` | any field | The value replaces the field. A table sets nested fields; it never replaces the mapping. An empty table writes `{}` (D9). The value is type-checked against the field at load (D14). |
| `unset` | an optional field | The field is removed (it reads as its default). |
| `fill` | any field | Like `set`, but only where the block leaves the field unset. This replaces Splunk's "a `default` modifier fills gaps" with an explicit operation, available on every platform. |
| `prefix`, `suffix` | a string field | The operand is prepended or appended. An absent or `null` field reads as `""`. A non-string target is a load error (D7, D8). |

**Splunk's flat keys.** A `savedsearches.conf` key is a path under the block's `advanced` table (`advanced."dispatch.latest_time"`), which already exists for exactly these keys. `allowed_actions` becomes an edit of the block's `actions`. Splunk's engine is deleted; there is one engine.

Within one modifier, edits apply in file order. Modifiers apply in file order. A later modifier sees an earlier one's result.

**After applying.** `validate` runs the platform block's model, field checks included, over every (rule, tenant) block a deploy would send. So a combination that is only invalid together (a `set` and the rule's own value) is reported before the deploy, with the modifier and the tenant named.

## Syntax

The legacy surface (`modifications` with `prefix::` and `NONE` strings) is the quirk, so it does not survive in-band. The form:

```toml
[[modifiers]]
name = "staging"
conditions = { status = ["STAGING"] }

[modifiers.set]
alert.severity = "Informational"   # TOML's own dotted keys: a path, not a string to split

[modifiers.prefix]
alert.title = "Staging "

[modifiers.unset]
template = true
```

- `modifications` is refused with a finding (`code: modifier_legacy_syntax`) whose message gives the rewrite: `set` for a value, `prefix` or `suffix` for a marked one, `unset` (`<key> = true`) for `NONE` or `NULL`, and on Splunk `advanced."<key>"` for a `savedsearches.conf` key and `actions.allowed` for `allowed_actions`. Every command that reads the file refuses it: `validate` and the language server report it, and `deploy`, its dry run and `validate query --live` stop on it.
- There is no `opentide migrate modifiers`. Few workspaces use modifiers, and the rewrite needs a choice the legacy form never recorded (on Splunk, whether a key fills a gap or overrides; whether a key belongs to a field or to `advanced`), so the message states the rule and the author writes it once.

The alternative was to keep `modifications` and parse its strings strictly. That keeps the ambiguity (a literal `NONE`, a literal value starting `prefix::`) as part of the spec forever, so it is rejected.

## Engine shape

```rust
// opentide_schema::configuration::modifiers: the one reader.
pub struct Modifier { pub name: Option<String>, pub guard: Guard, pub edits: Vec<Edit> }
pub enum Guard { Always, When { status: Option<Vec<String>>, tenants: Option<Vec<String>>, flags: Option<Vec<String>> } }
pub struct Edit { pub path: Vec<String>, pub op: Op }   // path resolved against the block's model
pub enum Op { Set(Json), Fill(Json), Unset, Prefix(String), Suffix(String) }

/// The file's `modifiers`, checked against the platform's block model, the
/// deployment statuses and the file's tenants; a modifier with a fault is a
/// finding and is left out.
pub fn read(modifiers: &Json, scope: Scope<'_>) -> (Vec<Modifier>, Vec<Finding>);
/// The edits applied in place; the paths a prefix or suffix found holding
/// something other than text, which the caller reports.
pub fn apply(block: &mut Object, edits: &[Edit]) -> Vec<Vec<String>>;

// opentide_compile::modifiers: the deploy's side.
pub struct Modifiers(Vec<Modifier>);
pub fn rule_for_tenant<'r>(modifiers: &Modifiers, platform: &PlatformKey, rule: &'r Rule, tenant: &str)
    -> Result<Cow<'r, Rule>, CompileError>;
```

- **One reader.** `validate` and the language server (`configuration::checks::modifier_issues`) and the compile configuration (`opentide_compile::config`, which turns the first error into a `ConfigError` carrying its code) call the same `read`, so they report the same faults. The schema crate's `models::Modifier` is the file's JSON Schema for editors; its tables are read by `read`, not by serde.
- **The path resolver lives in `opentide-schema`.** It walks each block model's schemars schema once (`properties`, `$ref`, `anyOf`/`oneOf` without `null`, `additionalProperties` for a map such as Splunk's `advanced`) and caches it per platform.
- **Apply in place.** Walk the path, then set, fill, remove or concatenate. There is no flatten, unroll or merge clone. `rule_for_tenant` returns `Cow::Borrowed` when no edit applies, so a rule no modifier reaches is never copied.
- **Node sync from edits.** `sync_node` rebuilds the rule's node along the edited block.
- **No panics, no `unwrap`.** Every failure is a `Finding` at load or a `CompileError` naming the field.
- **Splunk's own engine is gone.** `splunk.rs::apply_modifiers` is deleted; `allowed_actions` is the block's `actions.allowed`, and every Splunk compile path takes the modified rule, as the other platforms do (`preview::compile_tenant` included).
- **After applying (D14).** `opentide-workspace`'s `validate::modified` reads each rule's block as each tenant of an enabled platform receives it (a `manual` tenant only when the block names it), through the rule's model, and reports what the model refuses there and not in the rule as written (`modifier_invalid_block`). Tenants that receive the same modifiers share one read.

## Proof

- **Spec tests, one per row of D0 to D16** (`crates/opentide-schema/src/configuration/modifiers/tests.rs`, `crates/opentide-compile/src/modifiers.rs`, `crates/opentide-compile/src/config/tests.rs`). D0 is `the_guard_holds_when_every_condition_holds`: one `Guard::holds` decides for every platform, Splunk included.
- **Every bundled template's example is valid.** `every_bundled_templates_modifier_example_is_valid` uncomments each platform file's `[[modifiers]]` example and reads it, so a dead example (D5, D16) cannot ship again.
- **Per-tenant validation.** `validate::modified`'s tests: a modifier valid alone that breaks a valid rule on one tenant (a Sentinel `frequency` beside the rule's shorter `lookback`), tenants sharing one finding, a `manual` tenant left out, and silence when the block stays valid or no guard holds.
- **The compile corpus.** `payload_corpus.rs` compiles every Splunk tenant write through `compile_tenant`, modifiers applied, against opentide 0.23.0's recording: every key and value is the recording's; only the order of a saved search's settings differs (`[[rewrite]] splunk_settings_unordered`).
- **Property tests.** proptest over random paths and edits (`modifiers/tests.rs`).
- **Proved (#3401).** Each edit `apply` makes is `configuration::modifiers::edit::apply_edit`, verified with Verus (`cargo xtask verify -p opentide-schema`, [proofs.md](proofs.md)). For every block and every non-empty path: `set` reads back its value; `fill` writes only where the field is absent or null; `prefix` and `suffix` add their exact text to a text or an absent field, and refuse (changing nothing) anything else; `unset` leaves the field absent; an edit that changes nothing leaves the block as it was; and every path apart from the edited one (they differ at some step) reads the same before and after. The edit cannot reach outside its path.
- **The deploy plan's cost (#3401).** `crates/opentide-compile/benches/modifiers.rs`: 1 000 Sentinel rules × 10 tenants × 5 modifiers (a set, a prefix, a fill, a suffix for three tenants, an unset on flagged rules, a set guarded by status and tenants) through `rule_for_tenant`, counted by `cargo xtask throughput` under `[modifiers]` in `tests/bench/instructions.toml` (instructions within 1%, allocator calls within 2). Wall time: `cargo bench -p opentide-compile --bench modifiers` (about 42 ms for the 10 000 pairs on a developer machine).

## Plan

Done in #2672:

0. **D0.** Splunk's conditions all have to hold.
1. **Model and load-time checks.** `modifiers::read`, the path resolver, the guard checks and `modifier_legacy_syntax` / `modifier_invalid`.
2. **One engine.** `Modifiers` and `rule_for_tenant` over the typed edits; `flatten_mapping`, `unroll`, `deep_update`, `flattened` and Splunk's `apply_modifiers` deleted; callers on `Cow`; the pandas fixture deleted.
3. **Templates, docs and the breaking changelog.** No migration command: the refusal names the rewrite.
4. **Per-tenant validation (D14).** `modifier_invalid_block`.

Done in #3401:

5. **The deploy-plan benchmark** and its budget (`[modifiers]`).
6. **The proof of `apply`**, moved from "set aside" to a verified module of #2587.

Left: nothing.
