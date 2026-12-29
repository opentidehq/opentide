//! The wanted slots of the node are the steps with an event of the meaning, one for one, and its
//! forbidden slots are the missing events.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence, Term};
use opentide_semantics::sequence::{Search, SequenceOf, Slot, slots, wanted_before};
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

use crate::eql::meaning::sequences::{
    all_terms, expanded, is_timed, positive, positives_before, row_of, steps, times,
};
use crate::eql::meaning::steps::{
    Log, asks_same, has_required, is_carried, is_event_of, is_of_asked, is_of_step, is_required,
    key_values, keys_at, meets_asked, meets_carried,
};
use crate::eql::mirrors::{is_read_at_all, mirrors, rows_before, stages};
use crate::told::pending::{Readings, is_waiting, wanted_of};
use crate::told::there;

verus! {

/// The step of the node that a wanted slot is of.
pub open spec fn stage_of(s: SequenceOf, w: int) -> int {
    slots(s, s.steps.len())[wanted_of(s)[w]].step
}

/// Whether two steps ask the same of an event: they may differ in where they stand and in `runs`.
pub open spec fn is_alike(a: Term, b: Term) -> bool {
    &&& a.events == b.events
    &&& a.by == b.by
    &&& a.missing == b.missing
}

/// Whether the slots of the node are those of the query's steps.
spec fn is_laid(q: Sequence, s: SequenceOf) -> bool {
    &&& s.steps.len() == stages(q).len()
    &&& s.times.len() == stages(q).len()
    &&& forall|n: int|
        0 <= n < stages(q).len() ==> (#[trigger] s.steps[n]).forbid == stages(q)[n].missing
    &&& forall|n: int|
        0 <= n < stages(q).len() && !stages(q)[n].missing ==> #[trigger] s.times[n] == times(
            stages(q)[n],
        )
}

proof fn lemma_laid(log: Log, q: Sequence, s: SequenceOf, r: Readings)
    requires
        mirrors(log, q, s, r),
    ensures
        is_laid(q, s),
{
    assert forall|n: int| 0 <= n < stages(q).len() implies (#[trigger] s.steps[n]).forbid == stages(
        q,
    )[n].missing by {}
    assert forall|n: int|
        0 <= n < stages(q).len() && !stages(q)[n].missing implies #[trigger] s.times[n] == times(
        stages(q)[n],
    ) by {
        assert(s.steps[n].forbid == stages(q)[n].missing);
    }
}

// ---- the steps written out ----
/// The steps with an event.
spec fn with_event() -> spec_fn(Term) -> bool {
    |term: Term| !term.missing
}

/// The steps before step `n`, written out, end with step `n - 1` as often as it runs.
proof fn lemma_expanded_take(terms: Seq<Term>, n: int)
    requires
        0 < n <= terms.len(),
    ensures
        expanded(terms.take(n)) == expanded(terms.take(n - 1)) + Seq::new(
            times(terms[n - 1]),
            |i: int| terms[n - 1],
        ),
{
    assert(terms.take(n).drop_last() =~= terms.take(n - 1));
    assert(terms.take(n).last() == terms[n - 1]);
}

/// Those before an earlier step stand first.
proof fn lemma_expanded_prefix(terms: Seq<Term>, m: int, n: int)
    requires
        0 <= m <= n <= terms.len(),
    ensures
        expanded(terms.take(m)).len() <= expanded(terms.take(n)).len(),
        expanded(terms.take(n)).take(expanded(terms.take(m)).len() as int) == expanded(
            terms.take(m),
        ),
    decreases n - m,
{
    let few = expanded(terms.take(m));
    if m == n {
        assert(few.take(few.len() as int) =~= few);
    } else {
        lemma_expanded_prefix(terms, m, n - 1);
        lemma_expanded_take(terms, n);
        assert(expanded(terms.take(n)).take(few.len() as int) =~= expanded(terms.take(n - 1)).take(
            few.len() as int,
        ));
    }
}

/// Each step is in them, first where those before it end.
pub(in crate::eql) proof fn lemma_expanded_has(terms: Seq<Term>, n: int)
    requires
        0 <= n < terms.len(),
    ensures
        expanded(terms.take(n)).len() < expanded(terms.take(n + 1)).len() <= expanded(terms).len(),
        expanded(terms)[expanded(terms.take(n)).len() as int] == terms[n],
{
    let at = expanded(terms.take(n)).len() as int;
    lemma_expanded_take(terms, n + 1);
    lemma_expanded_prefix(terms, n + 1, terms.len() as int);
    assert(terms.take(terms.len() as int) =~= terms);
    let next = expanded(terms.take(n + 1));
    assert(next[at] == terms[n]);
    assert(expanded(terms).take(next.len() as int)[at] == next[at]);
}

/// And each of them is one of the steps.
proof fn lemma_expanded_at(terms: Seq<Term>, at: int) -> (n: int)
    requires
        0 <= at < expanded(terms).len(),
    ensures
        0 <= n < terms.len(),
        expanded(terms.take(n)).len() <= at < expanded(terms.take(n + 1)).len(),
        expanded(terms)[at] == terms[n],
    decreases terms.len(),
{
    assert(terms.take(terms.len() as int) =~= terms);
    let front = terms.drop_last();
    let m = terms.len() - 1;
    assert(terms.take(m) =~= front);
    lemma_expanded_take(terms, m + 1);
    if at < expanded(front).len() {
        let n = lemma_expanded_at(front, at);
        assert(front.take(n) =~= terms.take(n));
        assert(front.take(n + 1) =~= terms.take(n + 1));
        n
    } else {
        m
    }
}

/// Steps that run once stand as they are.
proof fn lemma_expanded_once(terms: Seq<Term>, one: Term, k: nat)
    requires
        times(one) == 1,
    ensures
        expanded(terms + Seq::new(k, |i: int| one)) == expanded(terms) + Seq::new(k, |i: int| one),
    decreases k,
{
    let all = terms + Seq::new(k, |i: int| one);
    if k == 0 {
        assert(all =~= terms);
        assert(expanded(terms) + Seq::new(k, |i: int| one) =~= expanded(terms));
    } else {
        let less = (k - 1) as nat;
        lemma_expanded_once(terms, one, less);
        assert(all.drop_last() =~= terms + Seq::new(less, |i: int| one));
        assert(all.last() == one);
        assert(expanded(all) =~= expanded(terms) + Seq::new(k, |i: int| one));
    }
}

/// The meaning's steps are the node's steps, written out.
proof fn lemma_steps_are(q: Sequence)
    ensures
        steps(q).len() == expanded(stages(q)).len(),
        forall|i: int|
            0 <= i < steps(q).len() ==> is_alike(#[trigger] steps(q)[i], expanded(stages(q))[i]),
        q.until is Some ==> all_terms(q) == steps(q).push(q.until->0),
        q.until is None ==> all_terms(q) == steps(q),
{
    if let Some(until) = q.until {
        let terms = q.terms@;
        let k = (times(until) - 1) as nat;
        let copy = Term { runs: None, ..until };
        assert(stages(q) =~= terms + Seq::new(k, |i: int| copy));
        lemma_expanded_once(terms, copy, k);
        assert(terms.push(until).drop_last() =~= terms);
        assert(all_terms(q) =~= expanded(terms) + Seq::new(times(until), |i: int| until));
        assert(steps(q) =~= expanded(terms) + Seq::new(k, |i: int| until));
        assert(all_terms(q) =~= steps(q).push(until));
    }
}

/// Of steps that ask the same one by one, those with an event do.
proof fn lemma_filter_alike(a: Seq<Term>, b: Seq<Term>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> is_alike(#[trigger] a[i], b[i]),
    ensures
        a.filter(with_event()).len() == b.filter(with_event()).len(),
        forall|i: int|
            0 <= i < a.filter(with_event()).len() ==> is_alike(
                #[trigger] a.filter(with_event())[i],
                b.filter(with_event())[i],
            ),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies is_alike(#[trigger] x[i], y[i]) by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        lemma_filter_alike(x, y);
        assert(is_alike(a[a.len() - 1], b[a.len() - 1]));
    }
}

/// Of one step over and over, all have an event or none.
proof fn lemma_filter_copies(one: Term, k: nat)
    ensures
        Seq::new(k, |i: int| one).filter(with_event()) == if one.missing {
            Seq::<Term>::empty()
        } else {
            Seq::new(k, |i: int| one)
        },
    decreases k,
{
    reveal(Seq::filter);
    let all = Seq::new(k, |i: int| one);
    if k > 0 {
        let less = (k - 1) as nat;
        lemma_filter_copies(one, less);
        assert(all.drop_last() =~= Seq::new(less, |i: int| one));
        assert(Seq::new(less, |i: int| one).push(one) =~= all);
    }
    assert(all.filter(with_event()) =~= if one.missing {
        Seq::<Term>::empty()
    } else {
        all
    });
}

// ---- the steps that have rows ----
/// The steps of the node that have rows among the first `n`, each as often as it has rows.
spec fn rowed(q: Sequence, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 || n > stages(q).len() {
        Seq::empty()
    } else {
        rowed(q, (n - 1) as nat) + if stages(q)[n - 1].missing {
            Seq::empty()
        } else {
            Seq::new(times(stages(q)[n - 1]), |i: int| n - 1)
        }
    }
}

/// They are as many as the rows before step `n`, each a step with an event.
proof fn lemma_rowed(q: Sequence, n: nat)
    requires
        n <= stages(q).len(),
    ensures
        rowed(q, n).len() == rows_before(q, n as int),
        forall|w: int|
            0 <= w < rowed(q, n).len() ==> 0 <= #[trigger] rowed(q, n)[w] < n && !stages(q)[rowed(
                q,
                n,
            )[w]].missing,
    decreases n,
{
    if n > 0 {
        lemma_rowed(q, (n - 1) as nat);
    }
}

/// The steps with an event of those before step `n`, written out, are those.
proof fn lemma_rowed_terms(q: Sequence, n: nat)
    requires
        n <= stages(q).len(),
    ensures
        expanded(stages(q).take(n as int)).filter(with_event()) == rowed(q, n).map_values(
            |i: int| stages(q)[i],
        ),
    decreases n,
{
    let all = stages(q);
    if n == 0 {
        reveal(Seq::filter);
        assert(all.take(0) =~= Seq::<Term>::empty());
        assert(expanded(all.take(0)).filter(with_event()) =~= rowed(q, n).map_values(
            |i: int| stages(q)[i],
        ));
    } else {
        let m = (n - 1) as nat;
        lemma_rowed_terms(q, m);
        lemma_expanded_take(all, n as int);
        let one = all[n - 1];
        let block = Seq::new(times(one), |i: int| one);
        Seq::filter_distributes_over_add(expanded(all.take(m as int)), block, with_event());
        lemma_filter_copies(one, times(one));
        assert(expanded(all.take(n as int)).filter(with_event()) =~= rowed(q, n).map_values(
            |i: int| stages(q)[i],
        ));
    }
}

// ---- the slots ----
/// The slots of a list that a row fills, as numbers of the list.
spec fn wanted_in(l: Seq<Slot>) -> Seq<int> {
    Seq::new(l.len(), |i: int| i).filter(|i: int| !l[i].forbid)
}

proof fn lemma_filter_agree(of: Seq<int>, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> p(#[trigger] of[i]) == q(of[i]),
    ensures
        of.filter(p) == of.filter(q),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let front = of.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies p(#[trigger] front[i]) == q(
            front[i],
        ) by {
            assert(front[i] == of[i]);
        }
        lemma_filter_agree(front, p, q);
        assert(p(of[of.len() - 1]) == q(of[of.len() - 1]));
    }
}

/// One more slot.
proof fn lemma_wanted_push(l: Seq<Slot>, one: Slot)
    ensures
        wanted_in(l.push(one)) == if one.forbid {
            wanted_in(l)
        } else {
            wanted_in(l).push(l.len() as int)
        },
{
    reveal(Seq::filter);
    let more = l.push(one);
    let numbers = Seq::new(more.len(), |i: int| i);
    let p = |i: int| !more[i].forbid;
    let q = |i: int| !l[i].forbid;
    let few = Seq::new(l.len(), |i: int| i);
    assert(numbers.drop_last() =~= few);
    assert(numbers.last() == l.len());
    lemma_filter_agree(few, p, q);
}

/// Each wanted number is one of a slot that is not forbidden, and they go up.
proof fn lemma_wanted_in(l: Seq<Slot>)
    ensures
        forall|w: int|
            0 <= w < wanted_in(l).len() ==> 0 <= #[trigger] wanted_in(l)[w] < l.len()
                && !l[wanted_in(l)[w]].forbid,
        forall|a: int, b: int|
            0 <= a < b < wanted_in(l).len() ==> #[trigger] wanted_in(l)[a] < #[trigger] wanted_in(
                l,
            )[b],
    decreases l.len(),
{
    if l.len() == 0 {
        reveal(Seq::filter);
        assert(wanted_in(l).len() == 0);
    } else {
        let front = l.drop_last();
        lemma_wanted_in(front);
        lemma_wanted_push(front, l.last());
        assert(front.push(l.last()) =~= l);
        let (few, all) = (wanted_in(front), wanted_in(l));
        assert forall|w: int| 0 <= w < all.len() implies 0 <= #[trigger] all[w] < l.len()
            && !l[all[w]].forbid by {
            if w < few.len() {
                assert(all[w] == few[w]);
                assert(l[few[w]] == front[few[w]]);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < all.len() implies #[trigger] all[a]
            < #[trigger] all[b] by {
            assert(all[a] == few[a]);
            if b < few.len() {
                assert(all[b] == few[b]);
            }
        }
    }
}

/// The wanted numbers of the first slots stand first, and the rest are of later slots.
proof fn lemma_wanted_take(l: Seq<Slot>, m: int)
    requires
        0 <= m <= l.len(),
    ensures
        wanted_in(l.take(m)).len() <= wanted_in(l).len(),
        forall|w: int| 0 <= w < wanted_in(l.take(m)).len() ==> #[trigger] wanted_in(l)[w] < m,
        forall|w: int|
            wanted_in(l.take(m)).len() <= w < wanted_in(l).len() ==> #[trigger] wanted_in(l)[w]
                >= m,
    decreases l.len() - m,
{
    lemma_wanted_in(l.take(m));
    if m == l.len() {
        assert(l.take(m) =~= l);
    } else {
        let front = l.drop_last();
        assert(front.take(m) =~= l.take(m));
        lemma_wanted_take(front, m);
        lemma_wanted_push(front, l.last());
        assert(front.push(l.last()) =~= l);
        let (few, all) = (wanted_in(front), wanted_in(l));
        let early = wanted_in(l.take(m));
        assert forall|w: int| 0 <= w < early.len() implies #[trigger] all[w] < m by {
            assert(all[w] == few[w]);
        }
        assert forall|w: int| early.len() <= w < all.len() implies #[trigger] all[w] >= m by {
            if w < few.len() {
                assert(all[w] == few[w]);
            }
        }
    }
}

/// The steps of the wanted slots of a list.
spec fn wanted_steps(l: Seq<Slot>) -> Seq<int> {
    wanted_in(l).map_values(|i: int| l[i].step)
}

/// Slots of one step add its number as often as they are, where a row fills them.
proof fn lemma_wanted_block(l: Seq<Slot>, k: nat, one: Slot)
    ensures
        wanted_steps(l + Seq::new(k, |i: int| one)) == wanted_steps(l) + if one.forbid {
            Seq::<int>::empty()
        } else {
            Seq::new(k, |i: int| one.step)
        },
    decreases k,
{
    let all = l + Seq::new(k, |i: int| one);
    if k == 0 {
        assert(all =~= l);
        assert(wanted_steps(all) =~= wanted_steps(l) + Seq::new(k, |i: int| one.step));
        assert(wanted_steps(all) =~= wanted_steps(l) + Seq::<int>::empty());
    } else {
        let less = (k - 1) as nat;
        let few = l + Seq::new(less, |i: int| one);
        lemma_wanted_block(l, less, one);
        assert(few.push(one) =~= all);
        lemma_wanted_push(few, one);
        lemma_wanted_in(few);
        assert forall|w: int| 0 <= w < wanted_in(few).len() implies all[#[trigger] wanted_in(
            few,
        )[w]] == few[wanted_in(few)[w]] by {}
        if one.forbid {
            assert(wanted_steps(all) =~= wanted_steps(few));
            assert(wanted_steps(all) =~= wanted_steps(l) + Seq::<int>::empty());
        } else {
            assert(all[few.len() as int] == one);
            assert(wanted_steps(all) =~= wanted_steps(few).push(one.step));
            assert(wanted_steps(all) =~= wanted_steps(l) + Seq::new(k, |i: int| one.step));
        }
    }
}

/// The slots of the first `n` steps: those of the first `n - 1` and then the step's own.
proof fn lemma_slots_step(q: Sequence, s: SequenceOf, n: nat)
    requires
        is_laid(q, s),
        0 < n <= stages(q).len(),
    ensures
        slots(s, n) == slots(s, (n - 1) as nat) + Seq::new(
            if stages(q)[n - 1].missing {
                1
            } else {
                times(stages(q)[n - 1])
            },
            |i: int| Slot { step: n - 1, forbid: stages(q)[n - 1].missing },
        ),
{
    let count = if stages(q)[n - 1].missing {
        1
    } else {
        times(stages(q)[n - 1])
    };
    assert(s.steps[n - 1].forbid == stages(q)[n - 1].missing);
    if !stages(q)[n - 1].missing {
        assert(s.times[n - 1] == times(stages(q)[n - 1]));
    }
    assert(slots(s, n) =~= slots(s, (n - 1) as nat) + Seq::new(
        count,
        |i: int| Slot { step: n - 1, forbid: stages(q)[n - 1].missing },
    ));
}

/// The wanted slots are those of the steps that have rows.
proof fn lemma_slot_steps(q: Sequence, s: SequenceOf, n: nat)
    requires
        is_laid(q, s),
        n <= stages(q).len(),
    ensures
        wanted_steps(slots(s, n)) == rowed(q, n),
    decreases n,
{
    if n == 0 {
        reveal(Seq::filter);
        assert(wanted_steps(slots(s, n)) =~= rowed(q, n));
    } else {
        let m = (n - 1) as nat;
        lemma_slot_steps(q, s, m);
        lemma_slots_step(q, s, n);
        let missing = stages(q)[n - 1].missing;
        let count = if missing {
            1
        } else {
            times(stages(q)[n - 1])
        };
        lemma_wanted_block(slots(s, m), count, Slot { step: n - 1, forbid: missing });
        assert(wanted_steps(slots(s, n)) =~= rowed(q, n));
    }
}

/// The slots of the first steps stand first.
proof fn lemma_slots_prefix(q: Sequence, s: SequenceOf, m: nat, n: nat)
    requires
        is_laid(q, s),
        m <= n <= stages(q).len(),
    ensures
        slots(s, m).len() <= slots(s, n).len(),
        slots(s, n).take(slots(s, m).len() as int) == slots(s, m),
    decreases n - m,
{
    let few = slots(s, m);
    if m == n {
        assert(few.take(few.len() as int) =~= few);
    } else {
        let less = (n - 1) as nat;
        lemma_slots_prefix(q, s, m, less);
        lemma_slots_step(q, s, n);
        assert(slots(s, n).take(few.len() as int) =~= slots(s, less).take(few.len() as int));
    }
}

/// Each slot is one of the slots of its step, and forbidden as the step is missing.
proof fn lemma_slot(q: Sequence, s: SequenceOf, n: nat, slot: int)
    requires
        is_laid(q, s),
        n <= stages(q).len(),
        0 <= slot < slots(s, n).len(),
    ensures
        ({
            let step = slots(s, n)[slot].step;
            &&& 0 <= step < n
            &&& slots(s, n)[slot].forbid == stages(q)[step].missing
            &&& slots(s, step as nat).len() <= slot < slots(s, (step + 1) as nat).len()
        }),
    decreases n,
{
    if n == 0 {
        assert(slots(s, n).len() == 0);
    } else {
        let less = (n - 1) as nat;
        lemma_slots_step(q, s, n);
        if slot < slots(s, less).len() {
            lemma_slot(q, s, less, slot);
            assert(slots(s, n)[slot] == slots(s, less)[slot]);
        }
    }
}

/// Where the last wanted number below a slot is, the numbers going up.
proof fn lemma_wanted_before(x: Search, slot: int, below: int, n: nat)
    requires
        0 <= below <= n <= x.wanted.len(),
        forall|w: int| 0 <= w < below ==> #[trigger] x.wanted[w] < slot,
        forall|w: int| below <= w < x.wanted.len() ==> #[trigger] x.wanted[w] >= slot,
    ensures
        wanted_before(x, slot, n) == below - 1,
    decreases n,
{
    if n > below {
        assert(x.wanted[n - 1] >= slot);
        lemma_wanted_before(x, slot, below, (n - 1) as nat);
    } else if n > 0 {
        assert(x.wanted[n - 1] < slot);
    }
}

/// The slot of a missing step, and how many wanted slots are before it.
proof fn lemma_forbidden_at(q: Sequence, s: SequenceOf, x: Search, n: int) -> (slot: int)
    requires
        is_laid(q, s),
        x.wanted == wanted_of(s),
        0 <= n < stages(q).len(),
        stages(q)[n].missing,
    ensures
        slot == slots(s, n as nat).len(),
        0 <= slot < slots(s, s.steps.len()).len(),
        slots(s, s.steps.len())[slot] == (Slot { step: n, forbid: true }),
        wanted_before(x, slot, x.wanted.len()) + 1 == rows_before(q, n),
{
    let few = slots(s, n as nat);
    let slot = few.len() as int;
    let all = slots(s, s.steps.len());
    lemma_slots_step(q, s, (n + 1) as nat);
    let next = slots(s, (n + 1) as nat);
    assert(next[slot] == (Slot { step: n, forbid: true }));
    lemma_slots_prefix(q, s, (n + 1) as nat, s.steps.len());
    assert(all.take(next.len() as int)[slot] == all[slot]);
    lemma_slots_prefix(q, s, n as nat, s.steps.len());
    lemma_wanted_take(all, slot);
    lemma_slot_steps(q, s, n as nat);
    lemma_rowed(q, n as nat);
    assert(wanted_steps(few).len() == wanted_in(few).len());
    assert(wanted_of(s) == wanted_in(all));
    lemma_wanted_before(x, slot, rows_before(q, n), x.wanted.len());
    slot
}

/// Before a copy of a missing step stand the rows of the steps before it.
proof fn lemma_before_missing(q: Sequence, n: int, at: int)
    requires
        0 <= n < stages(q).len(),
        stages(q)[n].missing,
        expanded(stages(q).take(n)).len() <= at < expanded(stages(q).take(n + 1)).len(),
    ensures
        positives_before(q, at) == rows_before(q, n),
{
    let all = stages(q);
    let out = expanded(all);
    let early = expanded(all.take(n));
    let one = all[n];
    lemma_steps_are(q);
    lemma_expanded_take(all, n + 1);
    lemma_expanded_prefix(all, n + 1, all.len() as int);
    assert(all.take(all.len() as int) =~= all);
    let next = expanded(all.take(n + 1));
    let k = (at - early.len()) as nat;
    let block = Seq::new(k, |i: int| one);
    assert forall|i: int| 0 <= i < at implies #[trigger] out[i] == (early + block)[i] by {
        assert(out.take(next.len() as int)[i] == next[i]);
    }
    assert(out.take(at) =~= early + block);
    let taken = steps(q).take(at);
    assert forall|i: int| 0 <= i < at implies is_alike(#[trigger] taken[i], out.take(at)[i]) by {
        assert(taken[i] == steps(q)[i]);
    }
    lemma_filter_alike(taken, out.take(at));
    Seq::filter_distributes_over_add(early, block, with_event());
    lemma_filter_copies(one, k);
    lemma_rowed_terms(q, n as nat);
    lemma_rowed(q, n as nat);
    assert(early.filter(with_event()) + Seq::<Term>::empty() =~= early.filter(with_event()));
}

// ---- the lemmas of the machine ----
/// Steps that ask the same are events of the same.
pub proof fn lemma_event_alike(log: Log, q: Sequence, a: Term, b: Term, row: Record)
    requires
        is_alike(a, b),
    ensures
        is_event_of(log, q.by@, a, row) == is_event_of(log, q.by@, b, row),
{
    if is_event_of(log, q.by@, a, row) {
        lemma_event_over(log, q, a, b, row);
    }
    if is_event_of(log, q.by@, b, row) {
        lemma_event_over(log, q, b, a, row);
    }
}

proof fn lemma_event_over(log: Log, q: Sequence, a: Term, b: Term, row: Record)
    requires
        is_alike(a, b),
        is_event_of(log, q.by@, a, row),
    ensures
        is_event_of(log, q.by@, b, row),
{
    let by = q.by@;
    assert(keys_at(by, a) == keys_at(by, b));
    assert forall|i: int| 0 <= i < keys_at(by, b).len() implies key_values(
        log,
        #[trigger] keys_at(by, b)[i],
        row,
    ).len() > 0 by {
        assert(key_values(log, keys_at(by, a)[i], row).len() > 0);
    }
}

/// An event that is read is timed and is one that a step of the meaning, or its `until`, asks for.
pub proof fn lemma_read_is_asked(log: Log, q: Sequence, i: int) -> (m: int)
    requires
        is_read_at_all(log, q, i),
    ensures
        is_timed(log, i),
        0 <= m < all_terms(q).len(),
        is_event_of(log, q.by@, all_terms(q)[m], row_of(log, i)),
{
    lemma_steps_are(q);
    let row = row_of(log, i);
    if exists|n: int, key: Seq<opentide_semantics::value::Key>|
        0 <= n < stages(q).len() && #[trigger] crate::eql::mirrors::is_read_by(log, q, n, i, key) {
        let (n, key) = choose|n: int, key: Seq<opentide_semantics::value::Key>|
            0 <= n < stages(q).len() && #[trigger] crate::eql::mirrors::is_read_by(
                log,
                q,
                n,
                i,
                key,
            );
        assert(is_event_of(log, q.by@, stages(q)[n], row));
        lemma_expanded_has(stages(q), n);
        let m = expanded(stages(q).take(n)).len() as int;
        assert(is_alike(steps(q)[m], expanded(stages(q))[m]));
        lemma_event_alike(log, q, steps(q)[m], stages(q)[n], row);
        assert(all_terms(q)[m] == steps(q)[m]);
        m
    } else {
        let until = q.until->0;
        assert(all_terms(q).last() == until);
        all_terms(q).len() - 1
    }
}

/// The wanted slots are the steps with an event, in their order.
pub proof fn lemma_positive(log: Log, q: Sequence, s: SequenceOf, r: Readings)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
    ensures
        wanted_of(s).len() == positive(q).len(),
        forall|w: int|
            #![trigger stage_of(s, w)]
            #![trigger positive(q)[w]]
            0 <= w < positive(q).len() ==> {
                &&& 0 <= stage_of(s, w) < stages(q).len()
                &&& !stages(q)[stage_of(s, w)].missing
                &&& is_alike(positive(q)[w], stages(q)[stage_of(s, w)])
            },
{
    let all = stages(q);
    let n = all.len();
    lemma_laid(log, q, s, r);
    lemma_steps_are(q);
    lemma_filter_alike(steps(q), expanded(all));
    assert(positive(q) == steps(q).filter(with_event()));
    lemma_rowed_terms(q, n);
    assert(all.take(n as int) =~= all);
    lemma_slot_steps(q, s, n);
    lemma_rowed(q, n);
    let full = slots(s, n);
    assert(wanted_of(s) == wanted_in(full));
    assert(wanted_steps(full).len() == wanted_of(s).len());
    assert forall|w: int|
        #![trigger stage_of(s, w)]
        #![trigger positive(q)[w]]
        0 <= w < positive(q).len() implies {
        &&& 0 <= stage_of(s, w) < all.len()
        &&& !all[stage_of(s, w)].missing
        &&& is_alike(positive(q)[w], all[stage_of(s, w)])
    } by {
        assert(wanted_steps(full)[w] == stage_of(s, w));
        assert(rowed(q, n)[w] == stage_of(s, w));
        assert(expanded(all).filter(with_event())[w] == all[rowed(q, n)[w]]);
        assert(is_alike(steps(q).filter(with_event())[w], expanded(all).filter(with_event())[w]));
    }
}

/// Whether each step of `a` with an event asks what one of `b` asks.
spec fn is_covered(a: Seq<Term>, b: Seq<Term>) -> bool {
    forall|j: int|
        0 <= j < a.len() && !(#[trigger] a[j]).missing ==> exists|k: int|
            0 <= k < b.len() && is_alike(a[j], #[trigger] b[k])
}

/// A key that the steps of `b` need, those of `a` need.
proof fn lemma_required_alike(q: Sequence, a: Seq<Term>, b: Seq<Term>, place: int)
    requires
        is_covered(b, a),
        is_required(q.by@, b, place),
    ensures
        is_required(q.by@, a, place),
{
    let by = q.by@;
    let j = choose|j: int|
        0 <= j < b.len() && !(#[trigger] b[j]).missing && 0 <= place < keys_at(by, b[j]).len() && (
        keys_at(by, b[j])[place].field matches Some(field) && !field.optional);
    let k = choose|k: int| 0 <= k < a.len() && is_alike(b[j], #[trigger] a[k]);
    assert(keys_at(by, a[k]) == keys_at(by, b[j]));
}

/// So an event with the keys that `a` needs has those that `b` needs.
proof fn lemma_has_required_alike(
    log: Log,
    q: Sequence,
    a: Seq<Term>,
    n: int,
    b: Seq<Term>,
    m: int,
    row: Record,
)
    requires
        0 <= n < a.len(),
        0 <= m < b.len(),
        is_alike(a[n], b[m]),
        is_covered(b, a),
        has_required(log, q.by@, a, a[n], row),
    ensures
        has_required(log, q.by@, b, b[m], row),
{
    let by = q.by@;
    assert(keys_at(by, a[n]) == keys_at(by, b[m]));
    assert forall|i: int| 0 <= i < keys_at(by, b[m]).len() && is_required(by, b, i) implies exists|
        v: Value,
    |
        there(v) && #[trigger] key_values(log, keys_at(by, b[m])[i], row).contains(v) by {
        lemma_required_alike(q, a, b, i);
        let v = choose|v: Value|
            there(v) && #[trigger] key_values(log, keys_at(by, a[n])[i], row).contains(v);
        assert(key_values(log, keys_at(by, b[m])[i], row).contains(v));
    }
}

/// What a step with an event of `b` asks of the others, the one of `a` asks.
proof fn lemma_meets_alike(
    log: Log,
    q: Sequence,
    a: Seq<Term>,
    n: int,
    b: Seq<Term>,
    m: int,
    j: int,
    k: int,
    i: int,
    row: Record,
)
    requires
        0 <= n < a.len(),
        0 <= m < b.len(),
        is_alike(a[n], b[m]),
        is_covered(a, b),
        0 <= j < b.len(),
        0 <= k < a.len(),
        is_alike(b[j], a[k]),
        meets_asked(log, q.by@, a, n, k, i, row),
    ensures
        meets_asked(log, q.by@, b, m, j, i, row),
{
    let by = q.by@;
    if exists|own: int| #[trigger] asks_same(by, a[n], own, a[k], i) {
        let own = choose|own: int| #[trigger] asks_same(by, a[n], own, a[k], i);
        assert(asks_same(by, b[m], own, b[j], i));
    } else {
        assert(meets_carried(log, by, b[j], i, b[m], row));
    }
}

/// What makes an event one of a step is the step and what the steps with an event ask.
proof fn lemma_of_alike(
    log: Log,
    q: Sequence,
    a: Seq<Term>,
    n: int,
    b: Seq<Term>,
    m: int,
    row: Record,
)
    requires
        0 <= n < a.len(),
        0 <= m < b.len(),
        is_alike(a[n], b[m]),
        !a[n].missing,
        is_covered(a, b),
        is_covered(b, a),
        is_of_step(log, q.by@, a, n, row),
    ensures
        is_of_step(log, q.by@, b, m, row),
{
    hide(is_event_of);
    hide(has_required);
    hide(is_of_asked);
    hide(meets_asked);
    hide(is_carried);
    let by = q.by@;
    lemma_event_alike(log, q, a[n], b[m], row);
    lemma_has_required_alike(log, q, a, n, b, m, row);
    assert forall|j: int| 0 <= j < b.len() && !b[j].missing implies is_of_asked(
        log,
        by,
        #[trigger] b[j],
        b[m],
        row,
    ) by {
        let k = choose|k: int| 0 <= k < a.len() && is_alike(b[j], #[trigger] a[k]);
        assert(is_of_asked(log, by, a[k], a[n], row));
        lemma_asked_alike(log, q, a[k], a[n], b[j], b[m], row);
    }
    assert forall|j: int, i: int|
        0 <= j < b.len() && !b[j].missing && is_carried(by, b[j], i) implies #[trigger] meets_asked(
        log,
        by,
        b,
        m,
        j,
        i,
        row,
    ) by {
        let k = choose|k: int| 0 <= k < a.len() && is_alike(b[j], #[trigger] a[k]);
        lemma_carried_alike(q, b[j], a[k], i);
        assert(meets_asked(log, by, a, n, k, i, row));
        lemma_meets_alike(log, q, a, n, b, m, j, k, i, row);
    }
}

proof fn lemma_asked_alike(
    log: Log,
    q: Sequence,
    from: Term,
    to: Term,
    other: Term,
    other_to: Term,
    row: Record,
)
    requires
        is_alike(other, from),
        is_alike(to, other_to),
        is_of_asked(log, q.by@, from, to, row),
    ensures
        is_of_asked(log, q.by@, other, other_to, row),
{
    let by = q.by@;
    assert(keys_at(by, other) == keys_at(by, from));
    assert(keys_at(by, other_to) == keys_at(by, to));
}

proof fn lemma_carried_alike(q: Sequence, a: Term, b: Term, i: int)
    requires
        is_alike(a, b),
    ensures
        is_carried(q.by@, a, i) == is_carried(q.by@, b, i),
{
    assert(keys_at(q.by@, a) == keys_at(q.by@, b));
}

/// An event is one of the step of a wanted slot as it is one of the meaning's step there.
pub proof fn lemma_of_step(log: Log, q: Sequence, s: SequenceOf, r: Readings, w: int, row: Record)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        0 <= w < positive(q).len(),
    ensures
        is_of_step(log, q.by@, positive(q), w, row) == is_of_step(
            log,
            q.by@,
            stages(q),
            stage_of(s, w),
            row,
        ),
{
    hide(is_of_step);
    let (few, all) = (positive(q), stages(q));
    lemma_positive(log, q, s, r);
    let m = stage_of(s, w);
    assert(is_alike(few[w], all[m]));
    lemma_covered(log, q, s, r);
    if is_of_step(log, q.by@, few, w, row) {
        lemma_of_alike(log, q, few, w, all, m, row);
    }
    if is_of_step(log, q.by@, all, m, row) {
        lemma_of_alike(log, q, all, m, few, w, row);
    }
}

/// The steps with an event of the meaning and of the node ask the same.
proof fn lemma_covered(log: Log, q: Sequence, s: SequenceOf, r: Readings)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
    ensures
        is_covered(positive(q), stages(q)),
        is_covered(stages(q), positive(q)),
{
    let (few, all) = (positive(q), stages(q));
    assert forall|j: int| 0 <= j < few.len() && !(#[trigger] few[j]).missing implies exists|k: int|
        0 <= k < all.len() && is_alike(few[j], #[trigger] all[k]) by {
        lemma_meaning_covered(log, q, s, r, j);
    }
    assert forall|j: int| 0 <= j < all.len() && !(#[trigger] all[j]).missing implies exists|k: int|
        0 <= k < few.len() && is_alike(all[j], #[trigger] few[k]) by {
        lemma_node_covered(q, j);
    }
}

proof fn lemma_meaning_covered(log: Log, q: Sequence, s: SequenceOf, r: Readings, j: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        0 <= j < positive(q).len(),
    ensures
        exists|k: int|
            0 <= k < stages(q).len() && is_alike(positive(q)[j], #[trigger] stages(q)[k]),
{
    lemma_positive(log, q, s, r);
    let k = stage_of(s, j);
    assert(is_alike(positive(q)[j], stages(q)[k]));
}

proof fn lemma_node_covered(q: Sequence, j: int)
    requires
        0 <= j < stages(q).len(),
        !stages(q)[j].missing,
    ensures
        exists|k: int|
            0 <= k < positive(q).len() && is_alike(stages(q)[j], #[trigger] positive(q)[k]),
{
    let all = stages(q);
    lemma_steps_are(q);
    lemma_expanded_has(all, j);
    let at = expanded(all.take(j)).len() as int;
    let term = steps(q)[at];
    assert(is_alike(term, expanded(all)[at]));
    assert(is_alike(all[j], term));
    assert(with_event()(term));
    steps(q).lemma_filter_contains(with_event(), at);
    assert(positive(q) == steps(q).filter(with_event()));
    let k = choose|k: int| 0 <= k < positive(q).len() && positive(q)[k] == term;
    assert(is_alike(all[j], positive(q)[k]));
}

/// The steps with an event of the meaning are those of the node's that have one.
pub(in crate::eql) proof fn lemma_positive_steps(q: Sequence)
    ensures
        forall|m: int|
            0 <= m < positive(q).len() ==> exists|n: int|
                0 <= n < stages(q).len() && !stages(q)[n].missing && is_alike(
                    #[trigger] positive(q)[m],
                    #[trigger] stages(q)[n],
                ),
        forall|n: int|
            0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing ==> exists|m: int|
                0 <= m < positive(q).len() && is_alike(#[trigger] positive(q)[m], stages(q)[n]),
{
    let all = stages(q);
    lemma_steps_are(q);
    assert(positive(q) == steps(q).filter(with_event()));
    assert forall|m: int| 0 <= m < positive(q).len() implies exists|n: int|
        0 <= n < all.len() && !all[n].missing && is_alike(
            #[trigger] positive(q)[m],
            #[trigger] all[n],
        ) by {
        let one = positive(q)[m];
        steps(q).lemma_filter_pred(with_event(), m);
        steps(q).lemma_filter_contains_rev(with_event(), one);
        assert(positive(q).contains(one));
        let i = choose|i: int| 0 <= i < steps(q).len() && steps(q)[i] == one;
        assert(is_alike(steps(q)[i], expanded(all)[i]));
        let n = lemma_expanded_at(all, i);
        assert(is_alike(positive(q)[m], all[n]));
    }
    assert forall|n: int| 0 <= n < all.len() && !(#[trigger] all[n]).missing implies exists|m: int|
        0 <= m < positive(q).len() && is_alike(#[trigger] positive(q)[m], all[n]) by {
        lemma_expanded_has(all, n);
        let i = expanded(all.take(n)).len() as int;
        assert(is_alike(steps(q)[i], expanded(all)[i]));
        let one = steps(q)[i];
        assert(with_event()(one));
        steps(q).lemma_filter_contains(with_event(), i);
        assert(positive(q).contains(one));
        let m = choose|m: int| 0 <= m < positive(q).len() && positive(q)[m] == one;
        assert(is_alike(positive(q)[m], all[n]));
    }
}

/// Where the meaning has a step with an event, so has the node.
pub(in crate::eql) proof fn lemma_some_present(q: Sequence)
    requires
        positive(q).len() > 0,
    ensures
        exists|n: int| 0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing,
{
    let all = stages(q);
    lemma_steps_are(q);
    let one = positive(q)[0];
    assert(positive(q) == steps(q).filter(with_event()));
    steps(q).lemma_filter_pred(with_event(), 0);
    steps(q).lemma_filter_contains_rev(with_event(), one);
    assert(positive(q).contains(one));
    let m = choose|m: int| 0 <= m < steps(q).len() && steps(q)[m] == one;
    assert(is_alike(steps(q)[m], expanded(all)[m]));
    let n = lemma_expanded_at(all, m);
    assert(!all[n].missing);
}

/// The first step of the meaning is the first of the node's.
pub(in crate::eql) proof fn lemma_head(q: Sequence)
    requires
        stages(q).len() > 0,
    ensures
        steps(q).len() > 0,
        is_alike(steps(q)[0], stages(q)[0]),
{
    let all = stages(q);
    lemma_steps_are(q);
    lemma_expanded_has(all, 0);
    assert(all.take(0) =~= Seq::<Term>::empty());
    assert(expanded(all.take(0)).len() == 0);
    assert(is_alike(steps(q)[0], expanded(all)[0]));
}

/// The first step of the meaning asks what the first of the node's does, where that has an
/// event.
pub(in crate::eql) proof fn lemma_first_step(log: Log, q: Sequence, row: Record)
    requires
        stages(q).len() > 0,
        !stages(q)[0].missing,
    ensures
        positive(q).len() > 0,
        is_of_step(log, q.by@, positive(q), 0, row) == is_of_step(log, q.by@, stages(q), 0, row),
        all_terms(q).len() > 0,
        is_alike(all_terms(q)[0], stages(q)[0]),
{
    hide(is_of_step);
    let (few, all) = (positive(q), stages(q));
    lemma_steps_are(q);
    lemma_head(q);
    lemma_filter_first(steps(q), with_event());
    assert(few == steps(q).filter(with_event()));
    assert(is_alike(few[0], all[0]));
    assert(is_covered(few, all)) by {
        assert forall|j: int| 0 <= j < few.len() && !(#[trigger] few[j]).missing implies exists|
            k: int,
        |
            0 <= k < all.len() && is_alike(few[j], #[trigger] all[k]) by {
            steps(q).lemma_filter_contains_rev(with_event(), few[j]);
            assert(few.contains(few[j]));
            let m = choose|m: int| 0 <= m < steps(q).len() && steps(q)[m] == few[j];
            assert(is_alike(steps(q)[m], expanded(all)[m]));
            let n = lemma_expanded_at(all, m);
            assert(is_alike(few[j], all[n]));
        }
    }
    assert(is_covered(all, few)) by {
        assert forall|j: int| 0 <= j < all.len() && !(#[trigger] all[j]).missing implies exists|
            k: int,
        |
            0 <= k < few.len() && is_alike(all[j], #[trigger] few[k]) by {
            lemma_node_covered(q, j);
        }
    }
    if is_of_step(log, q.by@, few, 0, row) {
        lemma_of_alike(log, q, few, 0, all, 0, row);
    }
    if is_of_step(log, q.by@, all, 0, row) {
        lemma_of_alike(log, q, all, 0, few, 0, row);
    }
}

/// A first item that a filter keeps stays first.
proof fn lemma_filter_first(of: Seq<Term>, keep: spec_fn(Term) -> bool)
    requires
        of.len() > 0,
        keep(of[0]),
    ensures
        of.filter(keep).len() > 0,
        of.filter(keep)[0] == of[0],
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 1 {
        let rest = of.drop_last();
        assert(rest[0] == of[0]);
        lemma_filter_first(rest, keep);
    } else {
        assert(of.drop_last() =~= Seq::<Term>::empty());
        assert(of.last() == of[0]);
        assert(of.drop_last().filter(keep) =~= Seq::<Term>::empty());
    }
}

/// Each forbidden slot is a missing event of the meaning, at the same place among the rows.
pub proof fn lemma_forbidden_slot(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    slot: int,
) -> (at: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        x.wanted == wanted_of(s),
        0 <= slot < slots(s, s.steps.len()).len(),
        slots(s, s.steps.len())[slot].forbid,
    ensures
        0 <= slots(s, s.steps.len())[slot].step < stages(q).len(),
        stages(q)[slots(s, s.steps.len())[slot].step].missing,
        0 <= at < steps(q).len(),
        is_alike(steps(q)[at], stages(q)[slots(s, s.steps.len())[slot].step]),
        positives_before(q, at) == rows_before(q, slots(s, s.steps.len())[slot].step),
        wanted_before(x, slot, x.wanted.len()) + 1 == positives_before(q, at),
{
    lemma_laid(log, q, s, r);
    lemma_slot(q, s, s.steps.len(), slot);
    let n = slots(s, s.steps.len())[slot].step;
    lemma_steps_are(q);
    lemma_expanded_has(stages(q), n);
    let at = expanded(stages(q).take(n)).len() as int;
    assert(is_alike(steps(q)[at], expanded(stages(q))[at]));
    lemma_before_missing(q, n, at);
    lemma_slots_step(q, s, (n + 1) as nat);
    let other = lemma_forbidden_at(q, s, x, n);
    assert(other == slot);
    at
}

/// And each missing event of the meaning is a forbidden slot.
pub proof fn lemma_missing_step(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    at: int,
) -> (slot: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        x.wanted == wanted_of(s),
        0 <= at < steps(q).len(),
        steps(q)[at].missing,
    ensures
        0 <= slot < slots(s, s.steps.len()).len(),
        slots(s, s.steps.len())[slot].forbid,
        0 <= slots(s, s.steps.len())[slot].step < stages(q).len(),
        is_alike(steps(q)[at], stages(q)[slots(s, s.steps.len())[slot].step]),
        positives_before(q, at) == rows_before(q, slots(s, s.steps.len())[slot].step),
        wanted_before(x, slot, x.wanted.len()) + 1 == positives_before(q, at),
{
    lemma_laid(log, q, s, r);
    lemma_steps_are(q);
    assert(is_alike(steps(q)[at], expanded(stages(q))[at]));
    let n = lemma_expanded_at(stages(q), at);
    lemma_before_missing(q, n, at);
    lemma_forbidden_at(q, s, x, n)
}

} // verus!
