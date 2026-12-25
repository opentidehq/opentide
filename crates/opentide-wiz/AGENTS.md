# opentide-wiz — agent guide

The decisions of the Wiz Defend platform (`platform::wiz::1.0`): validation of a rule's
`filters` and what deploy decides before it calls Wiz. The contract is
opentidehq/specifications, `specs/platforms/wiz-1.0.md`; its Verification section requires
every executable function that decides to be proved in Verus, with no `assume`, `admit`,
`external_body` or `unsafe`.

| File | What |
|------|------|
| `src/filter.rs` | V4: the typed check of a filter tree (an arena) against the catalogue; `check` returns exactly the findings `problems` defines, none an error exactly when `valid` holds |
| `src/time.rs` | RFC 3339 `date-time`, for the date filters |
| `src/marker.rs` | V1: `opentide: <uuid>`, building the description and finding the marker line |
| `src/staging.rs` | V2: create, adopt, duplicated or lookup failed, from one full listing |
| `src/exclusion.rs` | V3: `cidr` on `actor.IP` as the guarded `or` in a top-level `and` |
| `src/transport.rs` | JSON in and out, the finding's path and nearest name: no decision |
| `data/catalogue.json`, `build.rs`, `src/catalog.rs` | The filter catalogue, a copy of the specifications' fixture (its digest is pinned in `tests/decisions.rs`), compiled in pre-parsed |

V5 (the request body) and V6 (drift) are not here yet. The finding codes are
`filter::Code`; they move into `opentide_core::codes` when a command reports them.

## Place

foundation, tier 2: depends on opentide-core, -dataset and -spec.

## Do not

- Edit `data/catalogue.json` by hand: it is generated from Wiz's provider (#5172).
- Put a decision in `transport.rs`.
- Weaken a contract to make a proof pass: each `spec fn` writes down a sentence of the spec.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions: the [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.

## Test

```bash
cargo nextest run --profile fast -p opentide-wiz
cargo xtask verify -p opentide-wiz
```
