# opentide-semantics — agent guide

What a detection query means: the formal definition of the detection MIR (#4515, epic #4526),
[`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md), written as
Verus `spec` functions. The crate `opentide-mir` (#4515), which comes next, is proved against it, and other specifications state their
theorems with its names. How proofs are written, run and reviewed:
[`.agents/skills/verus/SKILL.md`](../../.agents/skills/verus/SKILL.md).

## Place

specification, the bottom layer, beside `opentide-spec`: depends only on `vstd`
(`xtask/layers.toml`). It stays so: a definition that used an implementation's code could change
with it.

## Where things are

| Module | Holds |
| --- | --- |
| `alert` | the entry: `meaning`, `rows`, `runs`, `eval_term`, `eval_pred`, and the alert level |
| `meaning`, `nodes`, `sequence`, `aggregate`, `keys` | what a plan, predicate and term give |
| `function`, `test`, `number`, `text`, `value`, `truth` | the functions, tests and values |
| `exact` | roots, logarithms, powers and angles: which fractions are below a number and above it (`Told`), and the double that one of each round to, `real_function` |
| `powers`, `turns`, `one_double`, `apart` | the theorem that no fraction below such a number is above it, so that two doubles never come of one (`lemma_rounds_once`): powers of real and of complex numbers near 1, and how rounding keeps order |
| `unicode`, `breaks` | what characters are to Unicode, named and not defined, since its tables are data; letter case by them; and the word boundaries of UAX #29, rule by rule |
| `digest`, `coded`, `zone`, `dated` | digests (RFC 1321, FIPS 180-4); coded texts and charsets; the clocks of a zone, from its TZif file (RFC 9636); dates in a format |
| `env` | traces, environments, runs, scopes, and what stops a row or a run |
| `module`, `words` | a module, with every default filled in |
| `part`, `given`, `formed` | the parts of a module: `position`, `well_formed` (every name a term reads is given), `admits`, `extends` |
| `spent`, `unfilled`, `strict` | the theorem that an empty position is strict: `position_is_strict` (M7) |
| `each`, `backed`, `filled`, `brought`, `provenance` | the sources whose events may stand behind a plan's rows, `provenance`, and the theorem that no others do, `provenance_is_right` (M5) |
| `missing` | what happens to a filter's row when a tested value is missing, `missing_in_place`, and the theorem that it does, `missing_in_place_is_right` (M8) |
| `demand`, `lineage` | which columns a part asks of a row, `asks`; what a plan asks of its inputs, `need`, and so of its sources, `agree` (M6) |
| `equation`, `reading`, `near`, `depends`, `smaller` | the proof that a plan gives the same in two runs whose sources agree: one equation for each node, its terms, and the induction |
| `heeds`, `owned`, `kept_columns`, `merged_near`, `nodes_near`, `groups_near`, `windows_near`, `joins_near` | what the induction rests on: a term reads only the columns it asks for, and each node gives the same, in some columns, from tables that are the same in what `need` says |
| `sources`, `alerts_near`, `alerts_alike` | the same from a trace to its alerts: what a plan asks of the events of a source, `asks_source`; what each part of a rule makes of rows that are near; and `module_asks`, with the theorem that two traces that agree on it have the same `meaning` (`lemma_reads`) |
| `followed` | what a plan asks of its sources one step at a time, so that a program finds it by going through each plan once |
| `traced` | `lineage`, `decides` and `reads` as sets of what is taken of each source, and M6 of them (`reads_is_right`, `reads_is_all`, `lineage_is_right`, `decides_is_right`) |
| `grammar`, `json`, `form`, `canonical`, `ordered` | the JSON a text writes, the module it is, its canonical form and the order of names in it |
| `defaults`, `address`, `explained` | defaults that are words, addresses as text, and whether a module says why its values are open |
| `written`, `kept`, `still`, `alike`, `records`, `same` and the `same_*` modules | the theorems of the JSON form: what is written reads back (M2), a canonical form is its own and means the same module (M4) |
| `lazy` | what a pattern of texts, `.*?` and `(.*?)` finds first: the split of the text whose parts are each as short as can be, from the left |
| `shifted`, `anchors`, `same_case` | the reader of RE2's syntax read from a place on is read as the text behind it is (`shifted`); a match of `^(?:p)` starts at 0, a match of `(?:p)$` ends at the end of the text (`anchors`); `(?i)p` under `exact` is `p` under `simple`, and `\A` is `^` where `m` is not a flag (`same_case`) |
| `spelled`, `stood` | what an evaluator is proved with: a term made of several parts as an equation over them, and that tied keys are one |
| `algebra` | the facts every proof shares, cited by path (`kleene::lemma_push(..)`), never glob-imported: Kleene's tables (`algebra::kleene`: of none, one, two, a part more, lists joined, flattened or reordered, De Morgan, `settle`, `decided`, and the `Option<bool>` copy `answer`); what a test gives (`algebra::tests`: a negated test, a test of n values as `any` or `all` of n one-value tests, a comparison with its sides swapped); predicates that give the same at every place (`algebra::preds`: `equal_pred`, congruence, De Morgan, `not` twice, a negated or settled test); `algebra::seqs`: filters, takes, flattens, counts and `each_row` of any `Seq<A>`; `algebra::values`: `one`, `listed`, `as_keys`, `two_to`, `as_text`; later orders and stage composition; the rewrite rules of RFC 0040's e-graph. Ghost code only, nothing trusted |

## Invariants

- Specifications and lemmas only: no `exec` function, `assume`, `admit` or `external_body`.
- `specs/mir.md` decides. Each definition quotes the sentences it writes down; where the text is
  wrong or silent, change the text first, with a fixture, and then the definition.
- What a term, a predicate and a plan give (`meaning`), the nodes and `sequence`, `test`, `call` and
  `column` are `#[verifier::opaque_outside_module]`: a proof elsewhere names with `reveal(..)` each
  one it opens. Don't leave them open and `hide(..)` them instead: each `hide` of a proof makes it
  dearer, and the lists of 30 this crate had cost a proof 10 to 30 s. A proof about a plan node
  starts from its equation in `equation`, not from `table`.
- What is data or belongs to another crate (Unicode's tables, a zone's file, how a double is read) is
  `uninterp`, and its doc comment says what it stands for. Everything else is defined.

## Test

```bash
cargo xtask verify -p opentide-semantics
cargo clippy -p opentide-semantics --all-targets -- -D warnings
```
