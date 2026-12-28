//! A sequence of which a wanted step has no rows: it has no occurrence, by
//! any `pick`.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::filled::are_rows;
use crate::keys::*;
use crate::sequence::*;
#[cfg(verus_keep_ghost)]
use crate::spent::{each_is_there, none, nothing_for_each};
use crate::value::*;
use crate::words::*;

verus! {

/// Whether the wanted slot `c` is of a step without rows.
pub open spec fn unfilled(x: Search, c: int) -> bool {
    &&& 0 <= c < x.wanted.len()
    &&& x.tables[x.slots[x.wanted[c]].step].len() == 0
}

/// No occurrence is found by listing them all.
proof fn lemma_every(x: Search, found: Found, c: int)
    requires
        unfilled(x, c),
        found.len() <= c,
    ensures
        none(every(x, found)),
    decreases c - found.len(),
{
    broadcast use nothing_for_each;

    if found.len() < c {
        let rows = x.tables[x.slots[x.wanted[found.len() as int]].step];
        assert forall|i: int| 0 <= i < rows.len() implies none(
            every(x, found.push(#[trigger] rows[i])),
        ) by {
            lemma_every(x, found.push(rows[i]), c);
        }
    }
}

/// Whether none waits at the slot `c` or past it.
spec fn short_of(waiting: Waiting, c: int) -> bool {
    forall|at: (Shared, int)| #[trigger] waiting.contains_key(at) ==> at.1 < c
}

/// A row moves none past the slot.
proof fn lemma_fed(x: Search, waiting: Waiting, row: Entry, n: nat, c: int)
    requires
        unfilled(x, c),
        short_of(waiting, c),
        n <= x.wanted.len(),
    ensures
        fed(x, waiting, row, n) matches Ok((after, done)) ==> short_of(after, c) && done.len() == 0,
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let from = (row.key, i - 1);
        lemma_fed(x, waiting, row, i as nat, c);
        if i < c {
            let found = if i == 0 {
                Seq::empty()
            } else {
                waiting[from]
            };
            if let Some(other) = at_slot(x, row, i) {
                let moved = waiting.remove(from).insert((other.key, i), found.push(other));
                assert(short_of(moved, c));
                lemma_fed(x, moved, other, i as nat, c);
                lemma_fed(x, waiting, other, i as nat, c);
            }
        } else if i == c {
            assert(at_slot(x, row, i) is None);
        } else {
            assert(!waiting.contains_key(from));
        }
    }
}

/// No occurrence is found by reading the rows once, in order.
proof fn lemma_pending(x: Search, rows: Seq<Entry>, c: int)
    requires
        unfilled(x, c),
    ensures
        pending(x, rows) matches Ok((waiting, done)) ==> short_of(waiting, c) && done.len() == 0,
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_pending(x, rows.drop_last(), c);
        if let Ok((waiting, _)) = pending(x, rows.drop_last()) {
            lemma_fed(x, waiting, rows.last(), x.wanted.len(), c);
        }
    }
}

/// A step that stands at least once has a slot.
proof fn lemma_slot(s: SequenceOf, n: nat, k: int) -> (at: int)
    requires
        0 <= k < n <= s.steps.len(),
        s.steps.len() == s.times.len(),
        !s.steps[k].forbid,
        s.times[k] > 0,
    ensures
        0 <= at < slots(s, n).len(),
        slots(s, n)[at] == (Slot { step: k, forbid: false }),
    decreases n,
{
    let i = n - 1;
    let before = slots(s, i as nat);
    if k == i {
        before.len() as int
    } else {
        lemma_slot(s, i as nat, k)
    }
}

/// The slot is among the wanted.
proof fn lemma_wanted(of: Seq<Slot>, at: int) -> (c: int)
    requires
        0 <= at < of.len(),
        !of[at].forbid,
    ensures
        ({
            let wanted = Seq::new(of.len(), |i: int| i).filter(|i: int| !of[i].forbid);
            0 <= c < wanted.len() && wanted[c] == at
        }),
{
    let all = Seq::new(of.len(), |i: int| i);
    let p = |i: int| !of[i].forbid;
    assert(all[at] == at);
    all.lemma_filter_contains(p, at);
    choose|c: int| 0 <= c < all.filter(p).len() && all.filter(p)[c] == at
}

/// An order of no rows has none.
proof fn lemma_no_rows(e: Env, x: Search, tables: Seq<Seq<Entry>>, k: int)
    requires
        are_rows(e, x, tables),
        0 <= k < tables.len(),
        tables[k].len() == 0,
    ensures
        x.tables[k].len() == 0,
{
}

/// Without rows of a wanted step, a sequence gives none.
#[verifier::spinoff_prover]
pub proof fn nothing_in_sequence(e: Env, s: SequenceOf, run: Run, at: Scope, k: int)
    requires
        0 <= k < s.steps.len(),
        s.steps.len() == s.times.len(),
        !s.steps[k].forbid,
        s.times[k] > 0,
        s.steps[k].table.len() == 0,
    ensures
        none(sequence(e, s, run, at)),
{
    hide(every);
    hide(pending);
    hide(slots);
    hide(output);
    hide(once_each);
    hide(once_by_key);
    hide(copies);
    reveal(sequence);
    broadcast use each_is_there;

    let f = |i: int| entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat));
    if let Ok(tables) = each(s.steps.len(), f) {
        assert(f(k) == Ok::<_, Stop>(tables[k]));
        assert(tables[k].len() == 0);
        let of = slots(s, s.steps.len());
        let slot = lemma_slot(s, s.steps.len(), k);
        let c = lemma_wanted(of, slot);
        assert forall|x: Search|
            x.slots == of && are_rows(e, x, tables) && x.wanted == Seq::new(
                of.len(),
                |i: int| i,
            ).filter(|i: int| !of[i].forbid) implies none(#[trigger] every(x, Seq::empty())) by {
            lemma_no_rows(e, x, tables, k);
            lemma_every(x, Seq::empty(), c);
        }
        assert forall|x: Search, rows: Seq<Entry>|
            x.slots == of && are_rows(e, x, tables) && x.wanted == Seq::new(
                of.len(),
                |i: int| i,
            ).filter(|i: int| !of[i].forbid) implies (#[trigger] pending(x, rows) matches Ok(
            (_, done),
        ) ==> done.len() == 0) by {
            lemma_no_rows(e, x, tables, k);
            lemma_pending(x, rows, c);
        }
    }
}

} // verus!
