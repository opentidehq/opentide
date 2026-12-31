# When a proof fails or runs past its limit

What has helped the solver in this workspace, for a proof whose statement is right. A release of Verus
can make any of these due in a proof that nobody touched.

- **A token `n` ahead is at `pos + n`**, and the solver does not always see that `pos + 0` is `pos`:
  a branch on `on(p, 0, ..)` that fails or runs long may need `assert(p@.pos + 0 == p@.pos)` first
  (`opentide-datadog`'s `modifier_at`, `opentide-spl`'s `members`).
- **Name the parts of a proof's tuple one by one** when they are numbers another lemma is about
  (`let x = n as real; let y = v as real;`, not `let (x, y) = (n as real, v as real)`): the solver can
  lose what a part is, and a later precondition then fails though each of its clauses holds
  (`opentide-mir`'s `lemma_some_above`).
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
- **Close what the proof does not open.** `hide(f)` at the head of a proof that only passes `f`'s
  result on: `opentide-lower`'s `nullif_of_a_list_and_a_value` went from over 120 M to 2 M.
  Not a function of the recursion that the proof reveals: its body names that function by its fuel, and
  hidden, the two are never seen to be one (`lemma_computed_lone`: 4 M without a `hide`, over 30 M
  with one). Put the `reveal` in a lemma of its own instead.
- **Split a proof** that shows two things of the same values: each half has only its own facts to read
  (`opentide-lower`'s `lemma_found_places` and `lemma_found_sorted`).
