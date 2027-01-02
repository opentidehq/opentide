# When a proof fails or runs past its limit

For a proof whose statement is right and that Verus still refuses. What it says Verus takes
or refuses was tried on the release of `xtask/verus.toml`; after an upgrade, try it again.

## Repairing a failed proof

**What a repair may change:** ghost code inside the proof, and new lemmas. Nothing else. Stop and say
so when the proof needs one of these:

- another `requires`, `ensures` or definition: that is a change of what is claimed (section 4 of
  [the skill](../SKILL.md)), and another reader's work
- another body of the shipped function: a contract that fails on right-looking code is often a bug.
  File it and fix it on its own first
- an `assume`, an `admit` or an `external_body`, or a higher `rlimit` in place of a cheaper proof

Report the smallest step that fails, what you tried, and which fact or contract is missing. This is
the whole answer expected of a subagent that is stuck. A proof that "works" on a weaker contract is not.

**One failure at a time.** Take the first error, not the last: the others often follow from it. Run
with `--expand-errors` to see which conjunct failed (after the `--` of the `cargo verus` commands in
section 3 of [the skill](../SKILL.md): `cargo xtask verify` takes no option of Verus. For `opentide-lower`
add `--rlimit 30`, as it does). Put `assume(fact)` before the failing line to test
whether `fact` is what is missing. If the proof then passes, prove `fact` and take the `assume` out.

| It says | What is usually missing |
|---------|-------------------------|
| precondition not satisfied | the fact holds, but the solver does not see it: `assert` each conjunct of the `requires` before the call |
| postcondition not satisfied | a step in between, or a callee whose `ensures` says too little. In a function with a loop, what the invariant leaves out at the exit |
| invariant not satisfied before loop | the invariant is too strong for the first values |
| invariant not satisfied at end of loop body | an `assert` after the update that ties the new prefix to the old one: `s.take(i + 1).drop_last() == s.take(i)` |
| an assertion in a loop that holds above it | a loop sees only its invariants and not the function's `requires`: repeat what the body needs |
| possible arithmetic underflow/overflow | a bound of each operand, in the invariant too. Two variables multiplied need `by (nonlinear_arith)` even when both are bounded |
| a recursive definition at a small value, `sum(3) == 6` | the solver opens one level: `reveal_with_fuel(sum, 4)`, or `by (compute_only)` |

## Equal sequences, sets and maps

Two collections with the same elements are not yet equal to the solver: something has to ask it to
compare them (`=~=`). Verus reads `==` as `=~=` in some places only, and nothing says so when it does not.
**When you mean "by elements", write `=~=`.** The table says why a proof with `==` fails.

| Where `==` stands | Compared by elements |
|-------------------|----------------------|
| `assert`, `ensures`, `invariant`; also right of `==>`, under `forall`, inside `Some(..)` | yes, but for the next two rows |
| one side is the `@` of a `Ghost` or a `Tracked`, or behind a `&` or a `Box`, and the other a plain `Seq` | **no**, in an `assert` or `ensures` either: write `=~=` |
| the elements are collections too (`Seq<Seq<_>>`, a `Map` of `Seq`) | only the outer level, with `=~=` as well: write `=~~=`, or show the elements equal first |
| the body of a `spec fn` that the contract calls | **no**: write `=~=` there |
| a callee's `requires` | **no**: write `=~=` there, or `assert(a == b)` before the call |
| the condition of an `if`, a side of `<==>`, under `!`, a `let` | **no**: write `=~=` |
| an argument, `f(a) == f(b)` | **no**: `assert(a == b)` first |
| a field of a struct or an enum of ours | **no**: `assert` the fields equal first, or put `#[verifier::ext_equal]` on the type |

## Quantifiers and triggers

A `forall` is used only where a term of its trigger's shape stands in the proof.

- **Known and not used:** write the trigger's term, such as `assert(g(s[1]))`.
- **An `exists` to show:** write it at the witness, `assert(g(i, i + 1))`. One to use:
  `let j = choose|j| g(i, j);`.
- **A `forall` to show that needs a lemma for each element:**
  `assert forall|i: int| 0 <= i < n implies p(i) by { lemma_p(i); }`.
- **Choose a trigger that the goals hold anyway.** `s[i]` matches more often than `even(s[i])`: it is
  found sooner, and it costs more when a proof has many sequences.
- **A `#[trigger]` covers the whole expression after it:** `(#[trigger] of[i]).name` marks `of[i]`. One
  behind a `&` is lost (`f(&#[trigger] s[k])`), and so is one on a term without the bound variable:
  write `#![trigger s[k]]` after the binder.
- **Not taken as the whole trigger:** a constructor (`Value::Str(s)`, `Some(i)`). Mark the call around
  it: `#[trigger] f(Value::Str(s))`. A `seq![..]` of two or more is refused inside a call too: name the
  value, as an argument or with `if let`.
- **`'if' cannot be used in patterns`,** from the solver, names no file. It dropped a trigger that holds
  a value bound by an `if`, a `match` or an arm `A(x) | B(x)`, and the quantifier may never be used.
  Put the quantifier in a `spec fn` of its own that takes the value, or write two arms.

## The solver that fits the fact

| Fact | Write |
|------|-------|
| bits, shifts, masks, a cast that cuts | `by (bit_vector)` |
| a product of two variables | `by (nonlinear_arith)`; where it is slow or fails now and then, a lemma of `vstd::arithmetic` |
| a closed term: a table, a constant, a recursion at a number | `by (compute_only)` |
| it cannot be otherwise | `vstd::assert_by_contradiction!(!s.contains(x), { .. })` |

**None of the first three sees the proof around it**, only the types' ranges. Give `bit_vector` and
`nonlinear_arith` what they need: `assert(x & 7 == x) by (bit_vector) requires x < 8;`. `compute_only`
takes no `requires`: write the values into the term. `by (integer_ring)` is not in the release we pin.

Look in the pinned `vstd` before you write a lemma about sequences, sets, maps or arithmetic:
`rg -n "proof fn \w*mod" ~/.cargo/registry/src/*/vstd-*/arithmetic` (`seq_lib.rs`, `set_lib.rs` and
`map_lib.rs` beside it).

## A proof that is long, or passes now and then

- **Keep a fact where it is used.** What is shown inside `assert(goal) by { .. }` is gone after the
  brace, except `goal`. Prefer it to a lemma for what one place needs. A lemma is for induction, or for
  a fact that two places use.
- **Close what the proof does not open:** `#[verifier::opaque]` on a large definition and `reveal` in
  the one `by` block that reads it, or `hide(f)` at the head of a proof that only passes `f` on.
- **Split a proof** that shows two things of the same values.
- **Try other seeds** before you call a slow proof done: `--smt-option smt.random_seed=7`, given
  like `--expand-errors`. One that fails on some seed can fail in CI one day, in a change that never touched it.
- **A new module can tip an unrelated loop past its rlimit.** `#[verifier::spinoff_prover]` on the
  loop fixes it.
- **A `Vec` used as a stack** (the open folds in `opentide-lsp`'s `blocks.rs` `fold_ends`): vstd's
  `push` and `pop` specs are enough. The stack's own invariant is a plain `forall` over its
  entries (`open@[k] < j`), and `pop` carries it from vstd's spec. A vector written in place with
  `set` (`blocks.rs`'s `ends`) is different: state its invariant through a helper `spec fn`
  (`end_ok(i, end, n)` under a `forall`) rather than an inline `match` in the trigger, and carry it
  across the `set` with a short frame proof (`assert forall|i| ... by { if i != top { ... } }`).
- **`Set::new`** builds a finite set and returns an `Option`; a predicate over a whole type is an
  `ISet`.

## Do not strip a finished proof

An `assert` that Verus does not ask for can still be what keeps the proof from failing another day. In
`opentide-lower`'s `yaral::dates`, 44 of 63 plain assertions could go and every proof still passed.
With another seed, `lemma_days_before`, which had lost seven of them, failed on two seeds of four. With
its assertions it passed on all four. `cql::terms` without 13 of its 14 passed on all four, with 29 M of
solver work on average where it took 20 M before.

- **Tidy only what you wrote,** before the review: failed attempts, a `let` or a lemma that nothing
  reads any more, an assertion that repeats the line above. Then try other seeds, as above.
- **Keep** the steps a reader follows, each `assert(false)`, and each assertion that stands for a
  trigger.
- **The solver's work is no measure of one small change.** It is the same on every run for the same
  text, but another seed alone took `yaral::dates` from 21 M to 35 M.
