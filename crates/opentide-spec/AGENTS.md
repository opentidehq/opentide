# opentide-spec — agent guide

The ghost specifications and lemmas the workspace's Verus proofs share (#2588): `utf8_len` and
`utf16_len` over `Seq<char>`, splices, sorted disjoint spans, and the lemmas that relate them.
A proof elsewhere states its contract in these terms, so two crates' contracts about one text
compose. How proofs are written, run and reviewed: [`.agents/skills/verus/SKILL.md`](../../.agents/skills/verus/SKILL.md)
and [`docs/internal/proofs.md`](../../docs/internal/proofs.md).

## Place

specification, the bottom layer, below every other crate: depends only on `vstd`
(`xtask/layers.toml`), so any crate's proof can use it, a parser's included, without depending on
`opentide-core`.

## Invariants

- Ghost code only (`spec` and `proof` functions inside `verus!`): a normal build erases all of it
  and the crate compiles to nothing. An `exec` function belongs in the crate whose code it is.
- A definition here is the meaning a contract relies on: change one only with every proof that
  uses it re-verified, and say what it now means in its doc comment.
- A lemma two crates need lives here; a lemma one module needs stays in that module.

## Test

```bash
cargo xtask verify -p opentide-spec
cargo clippy -p opentide-spec --all-targets -- -D warnings
```
