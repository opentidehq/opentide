# opentide-mir — agent guide

The detection MIR (#4515, epic #4526), the one language every detection query lowers to, from
[`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md). How proofs are
written, run and reviewed: [`.agents/skills/verus/SKILL.md`](../../.agents/skills/verus/SKILL.md).

## Place

foundation, tier 1: depends on `opentide-semantics` (what it is proved against), `opentide-spec`,
`opentide-real`, `opentide-unicode` and `opentide-zones` (what it takes as given), and `vstd`. No other
dependency: a crate that is not proved would be a hole in this one.

## Where things are

| Module | Holds |
| --- | --- |
| `json` | a JSON value with its places, and the value of the formal definition it stands for |
| `read` | the JSON reader: `read_text`, `DEEPEST` |
| `module`, `value`, `words` | the types of a module; the words of options are `opentide-semantics`'s own types |
| `view` | what each type is to the formal definition (`plan_of`, `term_of`, `chosen`, `named`) |
| `moment`, `address`, `constant` | durations, times, addresses, and the value of a constant |
| `shape` | what every part is read with: `find`, `Problem`, and the macros `must!`, `may!`, `or!`, `keys_of!`, `list!`, `choice!`, `by_name!` |
| `form`, `alert`, `whole` | terms, predicates and plans; the alert; the module, from its JSON |
| `placed` | the JSON value that each part of a part is read from, so that a problem is placed at its own part |
| `checked` | `Checked`, a well-formed module with the JSON that writes it: `read` (M1), `Checked::of` for a JSON value made in Rust, `Checked::write` (M2) |
| `write` | the text of a JSON value |
| `canonical` | the canonical form of a JSON value; `Checked::canonical_text` writes it (M4) |
| `explained` | whether each open value and each bound says why it is there |
| `part`, `walk`, `tall` | the parts a part holds, every part under a root with the way to it, and why that ends |
| `opened`, `open` | the open values of a part, the alert level and the bounds |
| `rules`, `well` | the rules of each kind of part |
| `gathered`, `gather` | every part of a module, and what is asked of all of them |
| `heights`, `order` | no plan refers to itself: the plans in an order, each after those it names |
| `names`, `free` | whether a name is given where it stands, and the names each plan still needs |
| `position` | what a part stands under on each way to it from `main`: `position` (M7; that an empty one is strict is `opentide_semantics::strict`) |
| `provenance` | the `source` and `alerts` nodes whose events may stand behind a plan's rows: `provenance` (M5; that no others do is `opentide_semantics::provenance`) |
| `missing` | whether a filter's row stays, goes or depends on other tests when a tested value is missing: `missing_in_place` (M8; that it does is `opentide_semantics::missing`) |
| `reads` | what a module reads of its sources, `reads`, what decides its alerts, `decides`, and where a column of `main` comes from, `lineage` (M6; that nothing else matters is `opentide_semantics::traced`) |
| `asked`, `demand` | columns as a list the code can hold (some, or every one but some), and what a part asks of a row and a node of each of its inputs |
| `indexed` | a list's names in order, so that one is found by halving, and a list without its repeats |
| `going`, `steps`, `lineage`, `settled` | the walk that finds it: through each plan once, those that refer to others first, with all that is asked of a plan there when its turn comes |
| `double`, `stand` | how doubles, whole numbers and any two values stand, exactly: `stand`, `same_key` (that two tied keys are one is `opentide_semantics::stood`) |
| `keyed` | the keys of a row from the values of its key terms: `keys_of` |
| `as_text`, `numeral` | a value as text: `as_text`; the number a value is or its text writes |
| `big`, `nearest`, `ratio` | whole numbers of any size; the double nearest to a fraction of them, computed and proved, not taken from the processor; numbers as exact fractions, and how those round |
| `real`, `bounds`, `root`, `exponents`, `angles` | roots, logarithms, powers and angles: two fractions around the exact value, `Bounds`, computed to more and more bits until both round to one double, `settled` |
| `circle`, `arcs` | the point at an angle, `spot`, by squaring one near 1; an angle from its point or its slope, `sought`, guessed and then checked with `spot` |
| `limit`, `logs` | e to a power, `e_to`, between two powers of numbers near 1; a logarithm, `log_of`, guessed and then checked with `e_to` |
| `price` | the steps such a call takes, measured; `bounds::closer` adds those of each further try |
| `arithmetic` | `arithmetic` (add, subtract, multiply) and `divide`, of numbers, times and durations |
| `leftover`, `remains` | what a division leaves, of numbers of any size; `modulo` and `bin` |
| `cast` | a value as another type |
| `zone`, `dates`, `dated` | the clocks of a zone, read from its TZif file: `Clocks`, `clock_of`; dates on them, `date_diff` and `date_part`; dates in a format, `format_time` and `parse_time` |
| `parsed` | a text read as the JSON of a value: `parse`, for `parse_json` |
| `printed` | numbers in a base, a width and so many decimals |
| `digest`, `decoded` | `hash`; base 64, hexadecimal and URL coding, and bytes as text in a charset |
| `members` | a value's elements and names: `get`, `entries`, lists put together or side by side, the first, the least |
| `sums`, `lists` | sums and means, exact in any order; order, repeats, extremes and slices of lists |
| `texts`, `wording` | lengths, parts, joins, splits and replacements of characters, and the functions of values on them |
| `sized` | whole numbers from others: `absolute`, `floor`, `ceil`, `round`, `power` of whole numbers, `bits` |
| `spelled` | the characters, digits and parts of a text, whether it is written as a number, and the days of the calendar, open to `opentide-lower`'s `texts`: names of `read`, `numeral` and `moment` |
| `unicode` | what a character is in Unicode's tables, and the letter case of texts |
| `worded` | texts cut into words by each tokenizer the specification names or a module defines, and the parts a `word` test asks for: `Cut`, `Tokenizer`, `all_words` |
| `matching` | texts that start with, end with or contain another, or match a pattern with wildcards, in time that grows with the text's length times the pattern's |
| `tree`, `built`, `facts`, `perl`, `groups`, `lucene`, `pattern` | regular expressions as they are read: a pattern's parts in one list, each behind those it is made of; the dialects that descend from Perl's, and Lucene's; whole, `needed` |
| `place`, `leads`, `matches`, `captures` | where they match: `^`, `$`, `\b` and the others; the first wanted outcome of a pattern from a place, `search`, with what is known to lead nowhere (`leads/memory.rs`, `leads/alike.rs`); the matches one behind the other; `replace` and `capture`, `find_matches` |
| `compared`, `tested` | one value with one other: `compare`; a whole test, its options taken: `test` |
| `check` | all of it together: `check`, `Fault` (M3) |
| `evaluate` | what a module means over a trace, in an environment: `evaluate`, `RaisedAlert` (M9) |
| `unread` | the patterns a module writes, each read before the run: one that is not read is refused, also where no row reaches it |
| `given`, `option`, `picks` | the environment as it is given: `Environment`, `Given` (with the module it is given for), and `Lacks`, what a module asks of it that it does not say (`asked`); options taken; the order the engine picks |
| `scope`, `family`, `rows` | what a term can read; and the statement every part below is proved by: what is computed here agrees with the definition in every world and scope that these are |
| `held` | that what a function reads is a part of the module, which is well formed: `all_held`, and lemmas for each kind of part that open it, and give the open values it has (`lemma_opens`). This is why `Lacks::Module` is never the answer |
| `terms`, `columns`, `taken`, `called`, `converted` | terms and predicates; what a term reads of a row; the options of a test; calls, those of digests, decodings and dates in a format in `converted` |
| `boxed` | what the environment answers for a box |
| `table`, `source`, `grouping`, `by_key`, `by_order`, `ordered`, `standing`, `chosen` | tables, and their rows by key, in order, or picked |
| `items`, `aggregated`, `aggregates`, `deviation` | aggregates: what they read, in which order, and what they give |
| `plans` | the table of a plan; each kind of node has the modules below |
| `simple`, `spread` | `filter`, `map`, `expand` and the others that read row by row |
| `group`, `some_groups` · `keep` · `fill`, `grid` · `apply` · `path`, `chained` | the node each is named for |
| `join`, `sides`, `merging` | `join` |
| `window`, `windowed`, `parted`, `framed`, `apart` · `session`, `sessions` · `scan`, `stirred` | the nodes that read a partition in order |
| `sequence`, `told`, `entered`, `turns`, `among`, `hunt`, `fits`, `every`, `waiting`, `occurred` | `sequence`: what it is told, the rows of its steps, that each row is among those with a turn, all occurrences, and the state machine of `pending` |
| `schedule`, `readers`, `units` | when a rule runs and what each run reads; the rows of a run as alerts |
| `alike`, `consumed`, `fresh`, `opening`, `suppressed`, `cap`, `ranked`, `guard`, `hours`, `shown` | the parts of the alert level, one each |
| `past`, `raising`, `history` | what a rule remembers between runs, what one run raises, and all runs |

## Invariants

- Every function has a contract and is proved. No `assume`, `admit`, `external_body`, `external` or
  `assume_specification`, and no file left out, with or without a reason ("In full").
- A function whose proof is not done does not merge.
- What a function must give is said in the words of `opentide-semantics`. When the definition is
  wrong or silent, `specs/mir.md` changes first.
- A definition that a proof unfolds too often gets an `opaque` name of its own and lemmas about it
  (`valued`, `itemed`, `numbered` in `read`). The definitions of `opentide_semantics::form` that
  read one part are `opaque`: only the function of the same name here reveals one, and the others
  use its contract.
- A default whose type is part of the recursion (`Reach`, a list of terms) comes from a function
  with a contract (`whole_run`, `no_terms`): written in place, its view is not unfolded.

- A proof over the whole module goes by a lemma that `hide`s what it does not need, and a loop by a
  small function of its own: `check`'s functions run into the solver's limit otherwise.

- A root, a logarithm or an angle is guessed freely and its bounds are checked: only the check is
  proved, and nothing is taken from the processor. That the loop over more bits ends is not proved, so
  past `MOST_BITS` the answer is `Lacks::Budget`. No argument is known that needs them. A zone that the database does not have is
  `Lacks::Zone`, and a regular expression that is not read `Lacks::Pattern`: the specification refuses
  one that is written wrong, and one that engines of the dialect read differently.
- A search for a regular expression takes a step of the budget for every eight states it tries. One
  that tries many states for the length of its text (`after_of`) remembers from then on what led
  nowhere, by what is left to do and the place. What it keeps takes no steps, and has room of its own
  beside the bytes that may be held (`MOST_REMEMBERED`), so it never takes an answer away. A
  pattern with a back reference or with no choice remembers nothing, a search inside another only its
  own, and a memory that saves nothing from many places, or that has no room, is given up: these can
  try more than the budget has, and then the evaluation says so. No answer depends on when it remembers
  (`leads/memory.rs`'s tests compare with it on from the first state).

## Test

```bash
cargo xtask verify -p opentide-mir
cargo test -p opentide-mir   # with the specification's fixtures, crates/testdata/conformance/specifications-mir
```

`tests/differential.rs` compares `evaluate` with the specification's reference evaluator (#4516):
`tests/differential/fixed.jsonl` in pull requests, thousands of fresh modules of
`differential/generate.py` in the nightly. A new node, function or option goes into the generator,
and its census list; then write the fixed set again (the test's header has the commands). A
nightly failure prints the seed, the smallest case that differs and the command that runs it. A
difference is listed in `KNOWN` only where the reference is wrong, the text is silent or the engine's
fix has its own issue, with a smallest case in `differential/known.jsonl` and a narrow predicate.
