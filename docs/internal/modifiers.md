---
title: Modifiers, typed
description: What the legacy `[[modifiers]]` engine keeps from Python, which of it is unsound, and the typed, validated, compiled-once engine that replaces it.
---

# Modifiers, typed

**Status:** proposed 2026-12-04. **Trigger:** the Verus epic ([#2587](https://github.com/opentidehq/opentide/issues/2587)) set the modifier engine aside because "the spec is the Python quirk it keeps". No Python quirk outlives the migration. The engine gets a spec of its own, and that spec is what this page holds.

## What runs today

`crates/opentide-compile/src/modifiers.rs` (498 lines) applies a platform's `[[modifiers]]` to a rule's platform block, once per (rule, tenant), on every path that sends or previews a rule: `deploy` (through `validate_live::batches`), the dry run (`preview::sent_to`, nine platforms) and `validate query --live`.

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

`tests/fixtures/deployment/modifier_flatten_expected.json` (pandas recordings, #747) is referenced by nothing since the Python tests were retired. It records Python's quirks as expected output, for example `prefix::Lab ` on a null field gives `"Lab "`, and `"details": "prefix::Lab "` on a mapping raises `ValidationError`. It is evidence for this page, not a spec, and goes with step 2.

The user docs never define the syntax. Nothing in `docs/` mentions `prefix::`, `suffix::`, `NONE`, dotted keys or the conditions; the only description is the commented examples in the templates and the schema's `"Rule values to set, keyed by dotted platform field path"`. So no documented contract pins the legacy form.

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

The legacy surface (`modifications` with `prefix::` and `NONE` strings) is the quirk, so it does not survive in-band. The proposed form:

```toml
[[modifiers]]
name = "staging"
conditions = { status = ["STAGING"] }

[modifiers.set]
alert.severity = "Informational"   # TOML's own dotted keys: a path, not a string to split

[modifiers.prefix]
alert.title = "Staging "

[modifiers.unset]
paths = ["template"]
```

- `modifications` is refused with a finding (`code: modifier_legacy_syntax`) whose `help` gives the exact rewrite.
- `opentide migrate modifiers [--apply]` performs that rewrite with `toml_edit`, keeping comments. It is a dry run by default, as `migrate vocab-scope` is:
  - a leading `prefix::` or `suffix::` moves the value to `prefix` or `suffix`, with the operand kept whole;
  - `NONE` and `NULL` become `unset`;
  - on Splunk, a key that is not a model root moves under `advanced`, `allowed_actions` moves to `actions`, and a `default = true` modifier's values become `fill`;
  - anything else goes to `set`.
- Any value it cannot place is reported, never guessed. Examples: an operator that is not `prefix` or `suffix`, a root the model lacks, or a colliding path.

The alternative is to keep `modifications` and parse its strings strictly. That keeps the ambiguity (a literal `NONE`, a literal value starting `prefix::`) as part of the spec forever, so it is rejected here.

## Engine shape

```rust
/// A platform's modifiers, compiled once when the configuration loads.
pub struct Modifiers { platform: PlatformKey, rules: Box<[Modifier]> }

struct Modifier { name: Option<Box<str>>, guard: Guard, edits: Box<[Edit]> }

enum Guard {
    Always,
    When { status: Option<Box<[Box<str>]>>, tenants: Option<Box<[Box<str>]>>, flags: Option<Box<[Box<str>]>> },
}

struct Edit { path: FieldPath, op: Op }          // path resolved against the model
struct FieldPath(Box<[Box<str>]>);              // non-empty
enum Op { Set(Json), Fill(Json), Unset, Prefix(Box<str>), Suffix(Box<str>) }

impl Modifiers {
    /// The model's `[[modifiers]]` checked against the platform's block model,
    /// the deployment statuses and the file's tenants; every fault is a finding.
    pub fn compile(platform: &PlatformKey, model: &[models::Modifier], cx: &LoadContext)
        -> Result<Self, Vec<Finding>>;
    /// `rule` as sent to `tenant`: borrowed when no edit applies.
    pub fn apply<'r>(&self, rule: &'r Rule, tenant: &str) -> Cow<'r, Rule>;
}
```

- **One reader.** `config.rs` stops storing `Vec<Json>`. It deserialises the schema crate's `Modifier` (extended with `set`, `prefix`, `suffix` and `unset`) and compiles it. `validate`, the language server and the engine then report the same faults from the same code.
- **The path resolver lives in `opentide-schema`.** It walks the block model's schemars schema (`properties`, `$ref`, `anyOf` of `null`). That gives `resolve(platform, path) -> FieldKind` for both the load check and the language server's completion inside `[modifiers.set]`. It is a layer-legal dependency.
- **Apply in place.** Walk the path, then set, remove or concatenate. There is no flatten, unroll or merge clone. `Cow::Borrowed` covers the common case of no matching guard. A guard's `tenants` set is checked first, so a tenant whose modifiers are all scoped elsewhere costs one lookup per rule.
- **Node sync from edits.** `sync_node` rebuilds along the edited paths, not along a top-level diff of the two JSON blocks.
- **No panics, no `unwrap`.** Every failure is a `Finding` at load or a `CompileError` naming the modifier and the tenant.

## Proof

- **Spec tests, one per row of D0 to D16.** Each fails on `d2ee102` and passes after.
- **Property tests (proptest).** For random paths over a model and random edits:
  - `apply` touches only the edited paths, so every other node is equal and keeps its position;
  - `set` then reading back gives the value;
  - `prefix` and `suffix` are `operand + s` and `s + operand`, unmodified, for any string, including any containing `::`;
  - `apply` with no matching guard returns `Cow::Borrowed`.
- **Migration round trip.** `migrate modifiers` over every legacy form in the corpus gives a file whose compiled `Modifiers` equals what the legacy engine did, wherever the legacy engine was sound (D-rows excluded and listed).
- **Snapshots.** A `deploy --dry-run --json` case on `tests/golden/payloads/corpus` with a modifier per operation, and a `validate --json` case for each refusal code.
- **Verus.** With a closed `Op` and a resolved `FieldPath`, `apply` has an exact spec: the post-state equals the pre-state with each path's value replaced as the table above says. That is the row #2587 set aside, now in scope.
- **Benchmark.** `cargo xtask bench` gets a deploy-plan case of 1 000 rules × 10 tenants × 5 modifiers, with a budget in `tests/bench/`.

## Plan

One PR per step. Each step is green on its own.

0. **Hotfix D0 now.** Splunk's `apply_modifiers` uses the generic `applies` (every set condition must hold), with a regression test for the STAGING-on-PRODUCTION case. This is a one-function `fix` PR with a changelog fragment, independent of the redesign.
1. **Model and load-time checks.** Add `set`, `prefix`, `suffix` and `unset` to the schema crate's `Modifier`. Add the path resolver and the guard checks (D5, D6, D10–D13) as `validate` and language-server findings. Add `modifier_legacy_syntax`.
2. **`Modifiers::compile` and `apply`.** The new engine reads the typed model. `modifiers.rs` loses `flatten_mapping`, `unroll`, `deep_update` and `flattened`; `splunk.rs` loses `apply_modifiers`. The orphaned pandas fixture is deleted. Callers move to `Cow`. Add the spec and property tests.
3. **`opentide migrate modifiers`.** Add the command with its docs (`docs/cli/migrate.md`). Fix the bundled templates, including the dead CrowdStrike and SentinelOne `alert.*` and HarfangLab `global_state` examples. Add the changelog fragment under Breaking, with the Upgrade step `opentide migrate modifiers --apply`.
4. **Per-tenant validation (D14).** `validate` checks each (rule, tenant) block that modifiers change.
5. **Benchmark and Verus.** Add the benchmark budget. Move the engine from "set aside" to a proof target in #2587.

Docs to change alongside the steps: `docs/cli/deploy.md` (dry-run bodies), `docs/sdk/configuration.md`, `docs/usage/concepts/platforms.md`, and a companion PR on opentidehq/skills if a platform skill shows `modifications`.
