# opentide-mir — agent guide

The detection MIR (#4515, epic #4526), the one language every detection query lowers to, from
[`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md). How proofs are
written, run and reviewed: [`.agents/skills/verus/SKILL.md`](../../.agents/skills/verus/SKILL.md).

## Place

foundation, tier 1: depends on `opentide-semantics` (what it is proved against), `opentide-spec` and
`opentide-real` (what it takes as given), and `vstd`. No other dependency: a crate that is not proved
would be a hole in this one.

## Where things are

| Module | Holds |
| --- | --- |
| `json` | a JSON value with its places, and the value of the formal definition it stands for |
| `read` | the JSON reader: `read_text`, `DEEPEST` |

## Invariants

- Every function has a contract and is proved. No `assume`, `admit`, `external_body`, `external` or
  `assume_specification`, and no file left out, with or without a reason ("In full").
- A function whose proof is not done does not merge.
- What a function must give is said in the words of `opentide-semantics`. When the definition is
  wrong or silent, `specs/mir.md` changes first.
- A definition that a proof unfolds too often gets an `opaque` name of its own and lemmas about it
  (`valued`, `itemed`, `numbered` in `read`).

## Test

```bash
cargo xtask verify -p opentide-mir
cargo test -p opentide-mir
```
