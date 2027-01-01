# opentide-lower — agent guide

Lowering (#4517, epic #4526): a detection query, as its language's parser reads it, becomes a module
of the detection MIR. What a module means is
[`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md); how one is
read and checked is [`opentide-mir`](../opentide-mir/AGENTS.md).

## Place

domain, tier 0: above every query engine, below `opentide-analysis` and `opentide-compile`. I/O-free:
schemas and definitions are given to it, never fetched.

## Where things are

| Module | Holds |
| --- | --- |
| `form` | a builder for every node, term, test and aggregate; a constructor asks for each key the specification requires |
| `made` | ghost only: what the JSON that `form` writes is read as, in the words a language's proof uses |
| `told` | ghost only: what a predicate tells of a row, the lemmas a language's proof is made of |
| `told::algebra` | ghost only: the bridge from `opentide_semantics::algebra` to `tells`, `comes_to`, `gives` and `kept`: predicates that give the same tell the same, one part through `all_of`/`any_of`/`in_order`, the rows kept (none, equal tests, either order, some, a row more, the two halves of a `case`), and a `Choose` of n cases |
| `told::exact` | ghost only: which outcomes a predicate may have, for a bare `not` and for a box that can stop its row |
| `told::many` | ghost only: what is one of several nobody chooses between, every match in a text, and a box that reads the whole event |
| `told::outcomes` | ghost only: the values a term may have, where a box or the vendor leaves more than one open |
| `told::fields` | ghost only: a test whose options a language leaves open, every match of a pattern, and the words of a row as one text |
| `told::lookup` | ghost only: a scalar that counts the rows of a reference, or those a predicate passes |
| `called` | calls of the functions that languages share (letter case, length, last part, join, a list's elements), each with the value it has, proved |
| `cast` | a value as a number, a text or a time, and the whole units of a time or a duration, each with the value it has, proved |
| `placed` | predicates and terms each at its place, and the connectives of two truth values, proved |
| `clock` | ghost only: a time or a duration that a module writes is read back as the same |
| `texts` | what the texts of a query are read as, proved, one definition for every language of Elasticsearch: numbers, dates and moves of `now`, addresses and networks, versions, words, and Lucene's lenient reading |
| `indexed` | ghost only: what Elasticsearch finds for a literal beside a field, for Kibana KQL, Lucene and EQL |
| `lucene` | Lucene, for Elasticsearch, Graylog and Carbon Black: `meaning` (ghost) is what a query means, `tree` reads its lists of clauses, `mod` and `carbon_black` lower each clause |
| `pattern` | a pattern with `*` as a test of a whole value, proved |
| `glob` | the same with `*` and `?`, in any letter case, proved |
| `words` | the text of every option's word; the words are `opentide-semantics`'s own types |
| `profile` | a language's profile, read from TOML: the ten answers, the open values, and a row for each operator and function, whose expression is JSON with holes; `profile_of` is what its text says, and reading it is proved to give that |
| `fill` | the holes of a row's expression, filled, proved: each argument stands where the row asks for it (`filling`), or a large one is written once (`once`) |
| `alert` | the alert level a rule's block says, and its columns: `meaning` (ghost) is what a module's has to be for it, `written` writes the JSON, proved |
| `session` | one lowering at work: named plans, places, expansions, and what the query's tree says must be kept |
| `unread` | a part whose regular expression a module does not read becomes a box, and nothing else changes: which parts, and what each box says, proved |
| `seal` | the last step, proved: no module leaves the crate unless it keeps the query |

A language is a module of its own on these (`kql` is the first, #4518; `spl`, #4519), with its data
in `data/catalogs/<language>/mir/`.

`sigma` (#4521) lowers a file, not one query: its rules, the correlations over them and the filters
for them, with the rules of other files from its `Context`. It reads the plain
`opentide_sigma::rule`, never the tree, and expands a search where a condition names it. Sigma has no
engine, so what its specification leaves to a product is an open value, and pySigma answers where the
specification is silent.

`s1ql` lowers a rule body and a hunt (PowerQuery) from plain data alone: `opentide_s1ql::reading`'s
tree of an expression and `opentide_s1ql::hunt::Hunt` of a hunt's source and commands. A name arrives
there as what it stands for where it is written, a field of the event or a column a command made.
Expressions go through one proved lowering (`s1ql/filter.rs` and its neighbours, against
`s1ql/meaning.rs`). `s1ql/powerquery/` makes a hunt's commands into plans, against
`s1ql/powerquery/meaning.rs`: `filter`, `columns`, `let`, `sort`, `limit`, `parse`, `lookup`,
`dataset` and what reads the whole table are proved, the others and a whole hunt are not yet
(#5731). Only `s1ql/outline.rs` reads the parser's tree, to tell the session what a query has.

## How to lower a language

1. Write the profile before the code: the ten answers, then a row for every entry of the language's
   catalogue. A row says what it rests on: `documented` (a page), `measured` (the vendor's engine was
   asked, and what it answered) or `open`. A function that is one expression has no Rust.
2. Before anything is made, tell the session from the tree alone what the query has:
   `Session::connective` for every `and`, `or` and `not`, `Session::stage` for every stage. Never
   write this from the lowering's own result: it is what the result is held to.
3. Give each part its place: `Term::at(session.place(span), session.via())`. What stands for a name
   is made between `Session::enter` and `Session::leave`.
4. A stage or a call that is not lowered is a box: `Why::Unsupported` where this crate does not do it,
   `Unresolved` where nobody gave its definition, `Closed` where no one can compute it. A value the
   vendor does not state is an open one, from `Profile::unknown`. Never guess either.
5. What changes no alert (a `render`, a sort nothing reads) is left out with `Session::leave_out`,
   which says why.
6. `Session::finish` seals it. `Lowered::gave_up` is a bug here, never the query's: a test over a
   corpus of real queries holds it to none. A stage that no module says, such as one that sets a
   column twice, becomes a box there (`Lowered::mended`), if its nodes have a place. No real query
   has one either.

## How a language is tested

`tests/languages/` has a file for each, and `tests/common/` what all are held to:

- `census`: the profile answers the ten questions, and every entry of the catalogue has a row or is
  excused with a reason; every row is a well-formed part of a module.
- `cases`: `tests/cases/<language>.json` has queries, a log for each and the rows it gives, which the
  specification's reference evaluator and `opentide_mir::evaluate` find too. An open value that a case
  does not answer has to give the same rows for each candidate. `<language>__evaluated.snap` counts
  the cases that `evaluate` can't answer yet, by what it lacks: those run on the reference only, and a
  change that raises a count needs a reason. No module says what order its engine picks, so a case
  whose rows depend on a pick is wrong: use `any_order` for a list, and a query that leaves one row to
  keep for a limit without a sort. Write a case where a wrong lowering would give other rows:
  a missing field, the other letter case, a second value, a tie, an edge. `says` is what the rows
  rest on: `measured`, `documented` or `hand`.
- `corpus`: every query of the corpora lowers, also cut short. The snapshot counts the boxes and open
  values by name.

`INSTA_UPDATE=always cargo test -p opentide-lower --test languages <language>` records the snapshots;
read the modules in them.

`<language>__rules.snap` counts the same for Elastic's public rules. Only the nightly compares it, so
a pull request that changes what Kibana KQL, Lucene, EQL or ES|QL lower to stays green and the night
fails. Record it in that pull request, with a checkout of `elastic/detection-rules` at the commit
`.github/workflows/nightly.yml` pins:
`OPENTIDE_DETECTION_RULES=<checkout> INSTA_UPDATE=always cargo test -p opentide-lower --test languages -- --ignored`.

## Rules

- Total: no query makes a lowering panic, and every query that parses has a module.
- `seal` is proved with no `assume`; its index, `Guide::of`, is trusted for nothing. It claims nothing
  of how a draft was made: that is for the contracts of `form` and each language's proof (#5237).
- A constructor's contract reads one way: *if* the definition reads its JSON as `p`, then `p` is what
  its name says of its parts (`made::says`). That it is read at all is `seal`'s. A change to a
  constructor changes its contract, and a new one has one.
- A plan node says which members it writes (`made::nodes::is_node`), and `made::nodes` has a lemma for
  each kind that turns them into the plan the definition reads (`lemma_group_says`, …). Its conditions
  are the names of keys, so the proof that calls it takes them letter by letter (`letters!`).
- A lowering writes a query's regular expression as it is and ends with `Session::finish_boxing`, which
  makes a box of the part where the pattern is not read (`specs/mir.md`, "Regular expressions") and
  names the pattern in `Lowered::unread`. A theorem about the whole module holds where the module is
  as drafted (`Lowered::as_drafted`), and as it stands where `unread` is empty; else it is of the
  plans with those parts as boxes (`unread::boxed_all`).
- A row's lowering has the contract of `Row::fill`: its expression with the arguments in its holes, or
  one large argument written once, as the element of a list of one (`fill::once`). A language's proof
  that uses a row states what the row means of any argument, and so covers both.
- A language's proof (#5237) says that its predicate is true exactly when the query's meaning holds
  (`told::true_when`), of every row and environment. The meaning is `spec` functions over the
  language's plain tree, in a file of its own. It is written from the profile's answers and never from
  the lowering, whose functions it does not name. Each function that makes a predicate or a term has
  the contract. It is total: a predicate that stops its row or its run meets none, so a language with a
  box that can stop says in its meaning what then happens. `told` has lemmas for `all`, `any`, `some`,
  `settle` and `not` of it, `present` and `not` of it, `truth`, an open predicate, the usual test
  (`lemma_tests_tell`), the functions `get`, `type_of`, `add` and `subtract`, and a box that fails as `missing` (`lemma_asks_worth`,
  under `admits`). The others (`every`, `choose`, …) are added by the language that needs
  them first. `true_when` takes false and unknown as one: under a bare `not`, in a language with
  three truth values, or with a box that can stop, say which outcomes there may be
  (`told::exact::may_be`). `lemma_settled` is how the two relate.
- `kuery` is the example to follow: `kuery/meaning.rs` is the meaning, and `lower` has the
  theorem of a whole query, from its text down to the events its module gives. Keep nothing but the
  parser outside that function: what stands around a theorem can be wrong and no proof says so.
- What cannot be proved is `#[verus_verify(external_body)]`. It claims nothing, or only that its answer is
  the one an `uninterp spec fn` names, which the meaning names too. It has a unit test, and is
  listed in [`docs/internal/proofs.md`](../../docs/internal/proofs.md).
- An option the vendor sets is written with who set it (`From::Default`, `From::Engine`).
