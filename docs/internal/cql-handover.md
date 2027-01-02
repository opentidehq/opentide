# CQL's proof: handover of 2 January 2027, 11:15 UTC

Work on [#5245](https://github.com/opentidehq/opentide/issues/5245) was stopped here. All of it is
on `origin`. This file is for whoever goes on: delete it before the branch is merged.

## What is merged

#6202 (joins), #6208, #6185, #6186 and #6225.

## What is open

| Branch | State |
|---|---|
| `claude/cql-group-eighteen`, [#6274](https://github.com/opentidehq/opentide/pull/6274), draft, 84876371bb | Reviewed in two rounds, nothing of it blocks (the second round was of f44e8748a7). CQL tests pass. **Not mergeable yet:** CI is red in two of 25 proof parts, below. It fixes #6276. The review is not posted on the pull request |
| `claude/cql-group-nineteen`, no pull request | #6274 and the next group: `array:sort()` of texts into itself, `parseCsv()`'s frame, the rows of a query's table, the order of rows across stages, `timezone=` of `bucket()`. CQL tests pass (106). Each part was proved on its own branch. **The joined branch was never proved, linted or reviewed** |
| `claude/cql-arrays`, `claude/cql-parsed`, `claude/cql-aggregates`, `claude/cql-selfjoin`, `claude/cql-whole` | Each is the branch above and a last commit `wip(cql)`, **saved as it stood: not compiled, not proved** |

The `wip` commits hold: `array:sort()` into another array (arrays); the value of `parseCsv()`
without quotes (parsed); `bucket(span=X)` with `count()` (aggregates); `match()` with named columns
and `nrows` (selfjoin); `bitfield:extractFlagsAsArray()` and a table behind an unknown saved search
(whole). Before its `wip` commit, `claude/cql-aggregates` and `claude/cql-selfjoin` each have one
commit that changes a meaning and has had no review: 2c3b7d6f8f (the empty spans of `bucket()` are
those of the search's interval) and cae4ccef70 (which rows `match()` takes of more than `nrows` is
LogScale's).

## To get #6274 merged

1. Proofs 11/25: `applied_chosen` in `kql/tabular/applied.rs` runs past the solver's limit. The
   branch does not change what it does. It only grows the crate. `spinoff_prover` was not enough: split it.
2. Proofs 4/25: Verus itself panicked (`rust_verify/src/verifier.rs:2238`) at an assertion about
   `cql::flow::json_terms::blank_said`, and named no proof. The cause was not found.
   The run before, `lemma_member_value` in `cql/steps/calls/json_read.rs` ran out in this part. It has
   `spinoff_prover` since.
3. The proofs that got `spinoff_prover` in the last commit were not proved locally: the run said nothing
   of them ("Verus did not say that it proved"). The other 23 parts of CI passed.
4. Post the review, mark it ready, and say so on #5237.

## What is left for the whole proof

- What `cql/steps/calls/pending/*.rs` still trusts: the other forms of `array:sort()`, `split()`
  of an array held as fields, `array:filter()` and `array:eval()` into fields, `reduceAll()`; quoted
  texts of `parseCsv()`, `parseJson()` with an order kept, the rest of `kvParse()`; `bucket()`,
  `timeChart()`, `top()` with `rest=`, `sum=` or `max=`, `selectFromMax(@timestamp)`;
  `match()` with named columns in `cidr` or `glob` or with `nrows`, without `include`, and after a
  `sort()`; `matchAsArray()`; the branches of `case` and `match`; sequences; `correlate()`.
- The pieces of the whole-query theorem, in order, are in the plan below.

## Learned

- A proof must hold at a limit of 10 locally, better 6: CI's context is much larger. Split a lemma
  that needs more. A heavy one gets `#[verifier::spinoff_prover]`, or for code
  `#[verus_verify(spinoff_prover)]` above `#[verus_spec]`.
- An open value of `profile.toml` has one answer for a run. It may pick a reading, and never be a
  value that differs by event (#6276).
- For each changed meaning, try a wrong plan against it. Both reviews found meanings that a wrong
  plan met.
- Every `pub` field of a ghost struct needs a comment, links to ghost items fail `cargo doc`, and
  `verusfmt` runs after the last edit.

---

## The plan: the whole-query theorem of CQL: what there is, what is missing, in which order

**State on 2 January, 09:40 UTC** (branch `claude/cql-whole`, not pushed): W, F, D, T1, T2, T2b, A and O are done. `signed` and `boxed_as` are gone, and `box_call` no longer requires `pending_holds`. Next: G, then T3.

Branch `claude/cql-whole`, 2027-01-02. Paths are relative to crates/opentide-lower/src/cql/.

### 1. The statement (`whole.rs`, in the repo, proved under `pending_holds`)

```rust
pub open spec fn answers(m: means::Module, query: Text) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& exists|stages: Seq<Stage>, cols: Layout| #[trigger]
        reads_chain(step_means(query, 0), first_layout(), read_as(query).steps@, stages, cols)
            && gives_result(m, query, stages, cols)
}
// gives_result: for every world w and scope at with w.module == m && runs(w),
//   table(w, m.plans["main"], at) is Ok(rows) and result_of(ground(w), query, stages, cols, rows)
// result_of: every row is sound, and in SOME order the rows are events that
//   one_after_another(searched(query, first_layout()), stages) may give.
// lower(): r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> answers(it.module@, query@)
```

- **Assumed of a run** (`runs`): `admits(module, env)`; `flow::vendors` (an answer is a value LogScale's fields can hold); `logged_fields` (a field holds one string, times fit 64 bits); `text_files` (a cell of a file is one text); `left >= number of plans`. No premise about the query, and none that names a witness.
- **A box stage**: `stages[i]` may be `left_open(name, ..)`: what follows are the rows that LogScale answered to a box of that name. It is never "anything".
- **Order**: the rows are right in some order. What a later stage reads of an order is inside the stages (`firsts`, `in_any_order`), and `order_kept` says that it is not forgotten before. `head()` and `tail()` read no order of the rows: they go by `@timestamp`.
- **Unread parts** (`Lowered::unread`), a mended or given-up module: nothing is said, as in ES|QL, KQL and PowerQuery.
- `stages` is chosen once for the module, not for each run.

**Not vacuous**: `lemma_some_run` gives, for every module and every list of logged events, a run that `runs` takes with exactly these events.

**Wrong lowerings refused**: (1) an event lost or doubled (`lemma_as_many`, proved for the empty pipeline); (2) a filter left out (`lemma_a_filter_is_kept`: each row is an event the filter holds of); (3) a cut left out (`lemma_a_cut_is_kept`: `head(n)` gives at most n). Also (4) a box left out: `lemma_a_box_is_not_nothing` (boxes_said.rs), from before.
**Wrong lowerings NOT refused today**, each with its piece: any stage as a box of any name (B); `kvParse()`, `parseJson()`, `split()` with a field left out, since `read_later` is uninterpreted (R); anything for `groupBy(u, function={count()})`, `sankey()`, `percentage()`, since `unread_means` is uninterpreted (U).

### 2. The map, from the top down

| Function | Contract today | State |
|---|---|---|
| `lower` (mod.rs) | `answers`, requires `pending_holds` | proved 2 Jan |
| `parsed` (mod.rs) | gives `read_as(query)` | edge: the parser. Stays |
| `profiled`, `called`, `outlined`, `files_read`, `all_texts`, `Saved::of_query`, `Kept::none`, `reads_stamp_fields`, `tables_left` | no claim | edges: std, rowan, `RefCell`. Stay |
| `Lowerer::new` | query, depth 0 | proved 2 Jan |
| `Lowerer::answered` (whole.rs, was `read_query`), `tail`, `all_unread` | `answers` | proved 2 Jan |
| `Session::finish_boxing`, `finish` | `module_says`, `once`, and now `each_its_name` | proved. The names come from the form (`is_plain`: no member twice), so no step has to keep them apart. KQL, SPL and PowerQuery thread that through each function and could drop it |
| `first_flow`, `eased`, `keep_event`, `step`, `stages`, `pipeline`, `name` (steps/chain.rs) | proved | `step` and below under `pending_holds` |
| `saved_entry` (saved.rs) | proved over `expansion` | |

Trusted or uninterpreted outside steps/calls/pending:

| Where | What | Verdict |
|---|---|---|
| mod.rs `read_written`; `read_as` | the reading of a text | edge, stays (one row in proofs.md). `parsed` and it are the same call |
| saved.rs `expansion`; `saved_search` | the text and stages of the context's search | edge for the lookup; `substitute` can be proved (piece S) |
| saved.rs `saved_name`, `Saved`; chain.rs `nests_deep`, `numbered`, `reads_ahead`, `changes_rows`, `searched_later`; keeps.rs `reads_only`; steps/boxes.rs `stage_text`, `shaped`, `aggregate_call`; call text `because`; transform.rs `:97` | no claim | stay. `reads_ahead` needs none once O is in |
| wide.rs `set`, `all_read`, `read_by_name`, `may_keep`, `closes` | no claim | stay |
| wide.rs `later_columns`; `named::read_later` | every name read later is listed | ours, no edge. Piece R |
| place.rs `source`; `source_at` | the text of a place | edge (`str::get`), stays |
| times.rs `zone_of`; `zone_named` | LogScale's table of zones | edge (vendor), stays |
| transform.rs `order_column`; steps/fields.rs `bit_number`, `width_number` | `format!`, `str::parse` | edges (library), stay |
| call.rs `names_a_field`; steps/calls.rs catalogue functions; `takes_field`, `field_parameter`, `takes_as`, `default_output`, `input_parameter`, `written_alike` | the catalogue is asked of the same call | edge (data), stays |
| steps/calls.rs `cloned_call`, `cloned_arg` | derived `Clone` | edge, stays |
| steps/boxes.rs `signed`, steps/calls.rs `boxed_as` | no argument of a box stops | ours. Piece A |
| values.rs `other_worth`; fields.rs `flags_array` | pending | ours. Pieces V, G (`fixed_part` is proved) |
| `aggregates::unread_means` | nothing | ours. Piece U |
| `steps::pending_holds` | | goes last, piece Z |

values.rs, holding.rs, asks.rs, among.rs, expr.rs, the numbers and the times only *require* `pending_holds`, because of `other_worth`.

### 3. A contract that was false (fixed on 2 January: such a stage is a box)

`join_other` (pending/joins.rs) claims `join_means` or a box. For these queries neither holds, so `pending_holds` stands for something false and the theorem would be about nothing if it were proved as it is:

1. `defineTable(.., name="roles", ..) | $s()` with `s` = `match(file="roles", ..)`: the module reads the table, the meaning (`defined_table(text of s, name)` is none) a lookup file.
2. `$s() | match(file="roles", ..)` with `s` = `defineTable(.., name="roles", ..) | y=1`: the same the other way round.
3. `defineTable(.. "roles" ..) | match(file="roles", ..) | defineTable(.. "roles" ..)`: the module reads the first table, the meaning takes the last.

No page says what LogScale does in 1 and 2 ("within the primary query"), nor in 3. Decided and done: the stage that reads such a name is a box (`table_named` in named_tables.rs: a table only where the ONE stage of this text that defines the name made the table the lowering has; a file only where no stage of any text before defined the name). Found on the way, and boxes too: (4) a `match()` before the `defineTable()` of its name read a lookup file; (5) a name whose table a saved search of tables alone defines (that search is a box) read a lookup file; (6) two texts that each define and read one name shared one plan name.

### 4. The pieces

Each is a commit or a small pull request. Difficulty: 1 (an hour) to 5 (several days of a worker).

| # | Piece | Files | Needs | Difficulty | Can start |
|---|---|---|---|---|---|
| W | statement, `answered`, `lower`, `Lowerer::new` | whole.rs, mod.rs, session.rs, made.rs | | done | done |
| D | decide and fix section 3 | named_tables.rs, join.rs `table_rows`, `all_columns`, saved.rs `shadow_tables` | | done | done |
| T1 | the invariant of the tables, by `plans()` (section 5) | `flow/tables.rs`, `kept_tables.rs`, `sure()` in mod.rs | | done | done |
| T2 | a name that a stage reads gives the rows that its `defineTable()` says, or a file's, or nothing (`rows_named`) | named_tables.rs, kept_tables.rs, flow/tables.rs | D, T1 | done | done |
| T2b | `$tables() \| match(file="roles")`: a stage reads a table that a called saved search defined before it, and a search of `defineTable()` stages alone is lowered as what it is. The pages recommend it ("define them using the defineTable() function within a saved query"). `defined_table` gives `Defined { query, call, within }`; two definitions of one name, `match()` before its table and `defineTable(..) \| $use()` stay boxes | saved.rs, named_tables.rs, kept_tables.rs, stages/read/joins.rs | | done | done |
| T3 | `match()` and `readFile()` over any `Rows`, not a file alone: `joined_*`, `gathers`, `file_rows` generalised | flow/joins_*.rs, steps/calls/{matched,included,read_files,unmatched}.rs | T2, and the workers of `match()` done | 4 | |
| O | the order is not forgotten before it is read (section 6) | stages/read/kept_order.rs, steps/chain.rs, steps/calls.rs, saved.rs, whole.rs | | done | done |
| B | a box has the name of its call: `is_box(s)` becomes `boxes(s, name)`; for `case`, `match`, `[..]`, saved searches the stage's own name | stages/read/calls.rs, chain.rs, the entries | the pending calls | 2, wide (60 contracts, one line each) | late, with Z |
| R | `read_later` gets a meaning: the names in the stages behind, by a walk of the tree; `later_columns` is checked against that walk | stages/named.rs, wide.rs | | 5 | now |
| R' | or: `read_later` stays trusted, listed in proofs.md as OURS and not as an edge, and the theorem's text says so | docs | | 1 | now |
| U | `unread_means`: readings for a pipeline in braces as a function, `sankey()`, `percentage()`; then `None` is `is_box` | stages/read/aggregates.rs, steps/folds.rs, groups.rs | `aggregate_rest` taken over | 4 | |
| S | `substitute` puts each parameter's text where it stands, and nothing else changes: `fill` of `opentide_core::text` | saved.rs | | 2 | now |
| A | no argument of a box stops, `signature_box` proved (`calm.rs`; design: section 9) | call.rs, read.rs, place.rs | | done | done |
| F | `fixed_part` | steps/widths.rs | | done | done |
| G | `flags_array` (`bitfield:extractFlagsAsArray()`) | fields.rs, flow/flags.rs | | 3 | now |
| V | `other_worth`: which functions are left in `function_value`, each taken over or a box | values.rs | | 3, by function | now |
| Z | remove `pending_holds`: delete the `requires` lines (about 185 in 50 files) and the spec, its row in proofs.md, and the sentence "Under a condition" | all | every piece above but B, R', S | 1, mechanical | last |
| P | count, as `spl::untold` does, how many cases and corpus queries have no box and no piece that the theorem leaves open | tests/ | W | 1 | now |

In parallel now: G, S, V (by function), P, and R or R'. Order of the rest: T2, T3; O after `top()`; U after the aggregates; B; Z.

### 5. The invariant on `self.tables`

Three ways:

1. A conjunct `tables_kept(final(self), old(self))` in every contract: 61 contracts say `has_all(..plans())` and 102 say `plans() ==`, in 53 files. Each proof carries one more fact.
2. Lower a table again where it is read. No invariant, but a table read twice is two plans, and existing plans change.
3. **Recommended: put it in what `plans()` takes for granted.** `plans()` is closed and every contract already compares it. Let
   `plans() = Names { given: given_if(tables_fit(self.tables@, of)), ..of }` with `of = names_of(named, alone)` and
   `given_if(ok) = if ok { the given of names_of } else { |g| false }`.
   `has_all(after, before)` has `after.given == before.given`, so a function that says nothing of the tables already says that it kept them fit (one lemma: the two givens differ, by `lemma_some_flow_is_met`). A function that leaves `named`, `alone` and `tables` alone proves it by congruence, as today. Contracts that change: none. Proofs that change: the two `self.tables.insert` in tables.rs, `table_rows`, and where a plan gets a name under proof (`eased` twice, self_filtered.rs once, and the calls still to be proved), by one lemma: `tables_fit(t, a) && has_all(b, a) ==> tables_fit(t, b)`.

`tables_fit(tables, of)`: for each name, the entry has a ghost `Told { query, call, depth, rows, names }`; `has_all(of, names)`; its plan (or, once it was read, the plan under `table::<name>` in `of`) gives in `names` tables whose rows, read by the columns of `include`, are `rows`; and `defined_says(query, call, depth, rows)`.

To tie the entry to the meaning at the reader: find the last `defineTable()` of the name as `defines_table` does (`read_written`, contract `read_as`) and compare it with a clone of the call in the entry. That needs `same_call(a, b) -> r ==> *a == *b`, trusted as `cloned_call` is; `Call` derives `PartialEq` and holds no float. The query's text and the depth are compared at run time. A reader at another depth than the definition (a `match()` in a subquery) is not covered: `named_rows` asks for the reading at the reader's depth, and more depth reads less. There the table is lowered again at the reader's depth under a name of its own, or the meaning takes the definition's depth, which needs another measure for its recursion.

**Done**: `flow/tables.rs` has `gives_rows(plan, names, rows)` (the plan gives, in every run, rows that `rows` allows, read by their columns), `Told` (call, text, depth, rows, names, plan), `holds_told(told, of)` and `lemma_told_still` (it stays where more plans get a name). `Table` carries a ghost `told`, and `Table::fits(names)` is asserted in `define_usual` before the table is kept.

**Second half, written**:

1. `kept_tables.rs`: `Tables`, a list of names and tables with verified `contains_key`, `get`, `insert` and `taken` (takes the plan out). Only `into_all` is trusted (it sorts by name, so that the outline stays as it was, and claims nothing); `table_made` is proved now, and `tables_left` is gone. `contains_key(&String)` has its old signature, so the files of `match()` do not change.
2. `Tables::fit(of)` (`entry_fits`): a table with a plan has a `Told` that holds in `of`, and it is of that plan; one whose plan was read has it under `table::<name>` in `of`; one of which neither plan nor columns are known says nothing. `lemma_still_fit`: it stays where more plans get a name.
3. `plans()` grants nothing unless the lowering is `sure()`. Not `given_if(fit)` alone, as written above: that could turn from false to true when a table is replaced or a plan gets a name, and `has_all` needs `given` to stay equal. So `Lowerer` has a ghost `kept: bool`; `sure() = kept && tables.fit(..)`, and each place that changes the names or the tables sets `kept = sure()` of before. Once it is false it stays false. There are six: `eased` (two), self_filtered.rs, the two `insert`s, `named_table` and `all_unread`. **Who adds such a place** (a `self.s.plan(..)` under proof): after the call, `self.kept@ = first.sure(); lemma_still_sure(first, *self);`.
4. At the end (`lemma_all_granted` in whole.rs): a lowering starts without a table, so it is sure; `has_all` to the end and `lemma_some_flow_is_met` make the end sure too. So a stage that broke a table could not keep its contract.

**T1 is closed**: every module that speaks of `plans()` is proved with the new one. Run them in tens, with CI's limit (`--rlimit 30 --seeds 0`): 60 or more at once took more memory than there is. At `--rlimit 10` four lemmas of two modules fail that do not speak of `plans()` and were not changed (`among.rs` `lemma_contains`, `lemma_regex`; `arrays/gap.rs` `lemma_slice_from`, `lemma_part_of_column`).

**T2 is closed.** `rows_named(name, columns, at)` gives a plan and a `bool`. Where the query defines the name, the plan `gives_defined(plan, plans, one, depth)`: in every granted run it gives rows `r` with `defined_says(one.query, one.call, depth, r)`, which is what `named_rows` asks of a name that is defined. Where it does not, the plan is a reference to the file (`is_reference`). The `bool` says whether `depth` is the reader's own depth plus `one.within`, the depth that `named_rows` reads the call at. It is false for a `match()` inside a subquery of a table made outside it: `named_rows` at the reader's depth is another formula there (a deeper one, which may be a box where the made one is not). T3 has to take that into account: either `table_rows` refuses such a table (a box: a loss), or a lemma says that a statement read at less depth is one that the deeper one allows, or `named_rows` takes the depth of the definition (the right one: a table is read where it is defined). The last is the shortest. `same_call` is trusted (the derived comparison of `Call`).

### 6. The order

`sort_means` and `aggregate_means` (`top`) have `exists|lost: bool|`, and nothing tied `lost` to the later stages. Only `accumulate()`, `neighbor()`, `partition()` and the sliding windows read the order of the rows: `head()` and `tail()` go by `@timestamp` (functions-head), and `session()` too. So what this section said before, that a forgotten `sort(a)` before `head(1)` is a gap, was wrong.

**O is closed**, and no contract on `Layout` changed: a second chain beside `reads_chain` (`chain_keeps_order` in stages/read/kept_order.rs) goes through the same stages with two flags each, whether the order is forgotten before the stage and whether behind it. `sort`, `table`, `top`, `head`, `tail`: forgotten behind it, or a box, or the stage in the exact form `in_any_order(false, ..)`. A function that reads the order: not forgotten before it, or a box. Every stage: what was forgotten stays so, unless it gives rows of its own (`gives_own`). `steps/chain.rs` sets the flag again after each stage that does not (`stays_lost`), and `answers` in whole.rs asks for such a chain that starts at "not forgotten". Left: the stages of a subquery of a join (`inner_steps`), of a branch and of a function of `groupBy()`.

The order in which the result's own rows are shown is not in the definition of a module, and the theorem says so.

### 7. What the other languages taught

- PowerQuery's `hunts` has no premise that names a witness; SPL's `ready` and KQL's `covers_tabular` are conditions of the run or the query, each with an example that meets it and a count of the corpus it is of. CQL has no condition on the query: what is not read is a box or `unread_means`.
- `once` is taken from `finish_boxing` (`m.once == alone().to_set()`), never assumed.
- Left out of the other whole-query theorems: as-drafted false, `unread`, `large`, `guessed`. CQL fills neither `large` nor `guessed`.
- KQL keeps `wrong_plans.rs`: small proofs that a wrong plan does not meet the contract. `whole.rs` has three; each new meaning should add one.

### 8. Worth knowing

- 22 functions have `exec_allows_no_decreases_clause`: the theorem is of a lowering that ends. The tree is at most 64 deep (`opentide_cql::reading::DEEPEST`), so termination is a proof of its own, not in these pieces.
- `include="*"` is `Include::All` to the meaning and a field named `*` to `names_given`: `define_usual` refuses it by itself now, which `names_written` did without saying so.
- The meaning of `parseFixedWidth()` now says what it does of a text whose length is no 64-bit number: no column is set (the contract of `fixed_part` was false there, as no term can count it).
- In whole.rs and in flow/tables.rs every `hide(..)` made the small lemmas run past the limit; without any they take 1.5 M together.

### 9. A, the design

"Asked of sound rows" is not enough, as the first draft of this plan had it: a box that answers all at once (`BoxRows::Any`) has its arguments asked at the place of the stage, whose row is any row (`flows` is over every `at`). So no argument may stop in any row. That is true, and nearly proved already:

- `calm(t: Term)`, opaque: for all `w`, `s` there is a `v` with `worth(w, t, s, v)`. (`gives` says that the term is `Ok(v)`.) One lemma: `calm` of every argument ==> `never_stop` (by `lemma_each`, as in `lemma_a_text`; here arguments with a name count too, `argument_says`).
- In read.rs `column_of_row`, `millis_of`, `missing_value` and `number_value` have contracts for every `q` with `q.row == s.row`, so they are calm without new work. `element_of`: `lemma_get_worth` takes any value of the list. An element (`Term::element`): `term` of it is `Ok` always. So `read` gets one more `ensures calm(r.0)`, and `told`, `told_of_event`, `told_of_around` in place.rs the same of each argument but the row.
- `signature_box` is then a loop over `call.args` and over `value.elements()` (which claims nothing), with `Term::call("list", ..)` (`Function::List`, told/called.rs line 2242 does the same), `compared::number` (proved, for every `w` and `s`) and `Term::text`. `implied` uses closures: a small function that claims nothing says which parameter and default, and the rest is proved. `Signature::of` and `Boxed::new` say `r.args == args` already.
- Then `signed` (steps/boxes.rs) and `boxed_as` (steps/calls.rs) are proved by their bodies, and both lines of `pending_holds` go. The modules to prove again: read, place, call, flow::boxes, steps::boxes, steps::calls, and the callers of `read` (one more fact, opaque to them).
