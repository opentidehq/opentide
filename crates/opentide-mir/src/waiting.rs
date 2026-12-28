//! What a state machine finds that reads the rows of a `sequence` once, in
//! order (specs/mir.md, "Sequences", `pending`).

#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::plan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Entry, Found, Shared, Waiting, first_of};

#[cfg(verus_keep_ghost)]
use crate::every::{all_whole, founds_of, lemma_extending, to_founds};
use crate::every::{copied, with_one};
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::fits::{allowed, fits};
#[cfg(verus_keep_ghost)]
use crate::fits::{is_ready, search};
use crate::given::Ended;
use crate::hunt::{Hunt, Met, extends, one_key};
#[cfg(verus_keep_ghost)]
use crate::hunt::{all_met, found_of, is_met, is_sound, met_of, plain};
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, plan_of};

verus! {

/// Under which key, and at which step, rows wait: at that of the last of
/// them, each key having the same for all.
pub open(crate) spec fn waits_at(found: Vec<Met>) -> (Shared, int) {
    (met_of(found@.last()).key, found@.len() - 1)
}

/// Whether these are all that wait.
pub open(crate) spec fn are_waiting(h: Hunt, of: Seq<Vec<Met>>, all: Waiting) -> bool {
    &&& forall|j: int|
        0 <= j < of.len() ==> {
            let one = #[trigger] of[j];
            &&& one@.len() > 0
            &&& all_met(h, one@)
            &&& all.contains_key(waits_at(one))
            &&& all[waits_at(one)] == found_of(one@)
        }
    &&& forall|i: int, j: int|
        0 <= i < of.len() && 0 <= j < of.len() && i != j ==> waits_at(#[trigger] of[i]) != waits_at(
            #[trigger] of[j],
        )
    &&& forall|k: (Shared, int)| #[trigger]
        all.contains_key(k) ==> exists|j: int| 0 <= j < of.len() && waits_at(#[trigger] of[j]) == k
}

/// What a row does, with what earlier ones have output first.
spec fn after(done: Seq<Found>, more: Fate<(Waiting, Seq<Found>)>) -> Fate<(Waiting, Seq<Found>)> {
    match more {
        Ok((waiting, more)) => Ok((waiting, done + more)),
        Err(stop) => Err(stop),
    }
}

/// Without the one with this number.
proof fn lemma_without(h: Hunt, of: Seq<Vec<Met>>, all: Waiting, i: int)
    requires
        are_waiting(h, of, all),
        0 <= i < of.len(),
    ensures
        are_waiting(h, of.remove(i), all.remove(waits_at(of[i]))),
{
    let less = of.remove(i);
    let was = |j: int|
        if j < i {
            j
        } else {
            j + 1
        };
    assert forall|j: int| 0 <= j < less.len() implies #[trigger] less[j] == of[was(j)] by {}
    assert forall|k: (Shared, int)| #[trigger]
        all.remove(waits_at(of[i])).contains_key(k) implies exists|j: int|
        0 <= j < less.len() && waits_at(#[trigger] less[j]) == k by {
        let j = choose|j: int| 0 <= j < of.len() && waits_at(#[trigger] of[j]) == k;
        let now = if j < i {
            j
        } else {
            j - 1
        };
        assert(less[now] == of[j]);
    }
}

/// With one more, where none waits like it.
proof fn lemma_with(h: Hunt, of: Seq<Vec<Met>>, all: Waiting, one: Vec<Met>)
    requires
        are_waiting(h, of, all),
        !all.contains_key(waits_at(one)),
        one@.len() > 0,
        all_met(h, one@),
    ensures
        are_waiting(h, of.push(one), all.insert(waits_at(one), found_of(one@))),
{
    let more = of.push(one);
    let now = all.insert(waits_at(one), found_of(one@));
    assert forall|j: int| 0 <= j < more.len() implies {
        let one = #[trigger] more[j];
        &&& one@.len() > 0
        &&& all_met(h, one@)
        &&& now.contains_key(waits_at(one))
        &&& now[waits_at(one)] == found_of(one@)
    } by {
        if j < of.len() {
            assert(more[j] == of[j]);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < more.len() && 0 <= j < more.len() && i != j implies waits_at(#[trigger] more[i])
        != waits_at(#[trigger] more[j]) by {
        if i < of.len() {
            assert(more[i] == of[i]);
        }
        if j < of.len() {
            assert(more[j] == of[j]);
        }
    }
    assert forall|k: (Shared, int)| #[trigger] now.contains_key(k) implies exists|j: int|
        0 <= j < more.len() && waits_at(#[trigger] more[j]) == k by {
        if k == waits_at(one) {
            assert(more[of.len() as int] == one);
        } else {
            assert(all.contains_key(k));
            let j = choose|j: int| 0 <= j < of.len() && waits_at(#[trigger] of[j]) == k;
            assert(more[j] == of[j]);
        }
    }
}

} // verus!

/// The number of the one that waits with so many rows under a row's key.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Waiting>,
    requires
        are_waiting(*h, waiting@, all),
        is_met(*h, row),
    ensures
        match r {
            Some(i) => i < waiting@.len() && waits_at(waiting@[i as int]) == (met_of(row).key, many - 1),
            None => !all.contains_key((met_of(row).key, many - 1)),
        },
)]
fn waits(h: &Hunt<'_>, waiting: &Vec<Vec<Met<'_>>>, row: Met<'_>, many: usize) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= waiting@.len(),
            are_waiting(*h, waiting@, all),
            is_met(*h, row),
            forall|j: int| 0 <= j < i ==> waits_at(#[trigger] waiting@[j]) != (met_of(row).key, many - 1),
        decreases waiting@.len() - i,
    ))]
    while i < waiting.len() {
        let one = &waiting[i];
        if one.len() == many && one_key(h, one[one.len() - 1], row) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Takes the one away that waits with so many rows under a row's key.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with
        Ghost(all): Ghost<Waiting>,
    requires
        are_waiting(*h, old(waiting)@, all),
        is_met(*h, row),
    ensures
        are_waiting(*h, final(waiting)@, all.remove((met_of(row).key, many - 1))),
)]
fn no_longer(h: &Hunt<'_>, waiting: &mut Vec<Vec<Met<'_>>>, row: Met<'_>, many: usize) {
    proof_with! { Ghost(all) }
    let there = waits(h, waiting, row, many);
    proof! {
        match there {
            Some(i) => lemma_without(*h, waiting@, all, i as int),
            None => assert(all.remove((met_of(row).key, many - 1)) =~= all),
        }
    }
    if let Some(i) = there {
        waiting.remove(i);
    }
}

/// A row under its key as some rows have it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_met(*h, rows@),
        is_met(*h, row),
    ensures
        match r {
            Some(one) => is_met(*h, one) && first_of(found_of(rows@), met_of(row)) == Some(met_of(one)),
            None => first_of(found_of(rows@), met_of(row)) is None,
        },
)]
fn as_in<'a>(h: &Hunt<'a>, rows: &Vec<Met<'a>>, row: Met<'a>) -> Option<Met<'a>> {
    let mut n: usize = 0;
    proof_decl! { let ghost all = found_of(rows@); }
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= rows@.len(),
            all_met(*h, rows@),
            is_met(*h, row),
            all == found_of(rows@),
            first_of(all.skip(n as int), met_of(row)) == first_of(all, met_of(row)),
        decreases rows@.len() - n,
    ))]
    while n < rows.len() {
        let one = rows[n];
        proof! {
            assert(all.skip(n as int)[0] == met_of(one));
            assert(all.skip(n as int).skip(1) =~= all.skip(n + 1));
        }
        if one.turn == row.turn && one_key(h, one, row) {
            return Some(one);
        }
        n += 1;
    }
    None
}

verus! {

/// What a row does at one slot, before it is read at those below.
#[verifier::opaque]
spec fn at_one(h: Hunt, p: Plan, waiting: Waiting, row: Entry, i: int, f: World, s: Sees) -> Fate<
    (Waiting, Entry, Seq<Found>),
> {
    let x = search(h, p, f, s);
    let from = (row.key, i - 1);
    let found = if i == 0 {
        Some(Seq::empty())
    } else if waiting.contains_key(from) {
        Some(waiting[from])
    } else {
        None
    };
    match (formal::at_slot(x, row, i), found) {
        (Some(row), Some(found)) if formal::extends(x, found, row) => match formal::fits(
            x,
            x.slots[x.wanted[i]].step,
            row,
            found,
        ) {
            Err(stop) => Err(stop),
            Ok(false) => Ok((waiting, row, Seq::empty())),
            Ok(true) => {
                let grown = found.push(row);
                if i + 1 == x.wanted.len() {
                    match formal::allowed(x, grown) {
                        Err(stop) => Err(stop),
                        Ok(out) => Ok(
                            (
                                waiting.remove(from),
                                row,
                                if out {
                                    seq![grown]
                                } else {
                                    Seq::empty()
                                },
                            ),
                        ),
                    }
                } else {
                    Ok((waiting.remove(from).insert((row.key, i), grown), row, Seq::empty()))
                }
            },
        },
        _ => Ok((waiting, row, Seq::empty())),
    }
}

/// One slot after the other.
#[verifier::spinoff_prover]
proof fn lemma_fed(h: Hunt, p: Plan, waiting: Waiting, row: Entry, n: nat, f: World, s: Sees)
    requires
        0 < n <= h.wanted@.len(),
    ensures
        formal::fed(search(h, p, f, s), waiting, row, n) == match at_one(
            h,
            p,
            waiting,
            row,
            n - 1,
            f,
            s,
        ) {
            Err(stop) => Err(stop),
            Ok((moved, row, done)) => after(
                done,
                formal::fed(search(h, p, f, s), moved, row, (n - 1) as nat),
            ),
        },
{
    reveal(at_one);
    let x = search(h, p, f, s);
    assert(x.wanted.len() == h.wanted@.len());
    formal::lemma_first_of(x.tables[x.slots[x.wanted[n - 1]].step], row);
    assert forall|a: Seq<Found>| #[trigger] (Seq::<Found>::empty() + a) == a by {
        assert(Seq::<Found>::empty() + a =~= a);
    }
}

} // verus!

verus! {

/// Whether this is what a row does at one slot, in every world.
spec fn does_one(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    row: Met,
    i: int,
    now: Waiting,
    r: (Met, Vec<Vec<Met>>),
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] at_one(h, p, was, met_of(row), i, f, s) == Ok::<
            _,
            Stop,
        >((now, met_of(r.0), founds_of(r.1@)))
}

/// Whether this is what a row does at the first `n` slots, with what it did
/// before.
spec fn does_all(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    row: Entry,
    n: nat,
    now: Waiting,
    done: Seq<Found>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] formal::fed(search(h, p, f, s), was, row, n) == Ok::<
            _,
            Stop,
        >((now, done))
}

/// Whether this is what the first `n` rows read leave and output.
spec fn does_read(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    rows: Seq<Entry>,
    now: Waiting,
    done: Seq<Found>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] formal::pending(search(h, p, f, s), rows) == Ok::<
            _,
            Stop,
        >((now, done))
}

/// The row that can go to a slot, and those that wait for it.
spec fn can_go(h: Hunt, waiting: Waiting, row: Entry, i: int) -> Option<(Entry, Found)> {
    let step = h.slots@[h.wanted@[i] as int].step as int;
    let from = (row.key, i - 1);
    let found = if i == 0 {
        Some(Seq::empty())
    } else if waiting.contains_key(from) {
        Some(waiting[from])
    } else {
        None
    };
    match (first_of(found_of(h.tables@[step]@), row), found) {
        (Some(row), Some(found)) if formal::extends(plain(h), found, row) => Some((row, found)),
        _ => None,
    }
}

/// What becomes of those that waited when a row that passes goes to them.
#[verifier::opaque]
spec fn moved_on(
    h: Hunt,
    p: Plan,
    waiting: Waiting,
    i: int,
    there: Entry,
    found: Found,
    f: World,
    s: Sees,
) -> Fate<(Waiting, Seq<Found>)> {
    let grown = found.push(there);
    let less = waiting.remove((there.key, i - 1));
    if i + 1 == h.wanted@.len() {
        match formal::allowed(search(h, p, f, s), grown) {
            Err(stop) => Err(stop),
            Ok(true) => Ok((less, seq![grown])),
            Ok(false) => Ok((less, Seq::empty())),
        }
    } else {
        Ok((less.insert((there.key, i), grown), Seq::empty()))
    }
}

/// What such a row does.
spec fn one_done(
    h: Hunt,
    p: Plan,
    waiting: Waiting,
    i: int,
    there: Entry,
    found: Found,
    f: World,
    s: Sees,
) -> Fate<(Waiting, Entry, Seq<Found>)> {
    match formal::fits(
        search(h, p, f, s),
        h.slots@[h.wanted@[i] as int].step as int,
        there,
        found,
    ) {
        Err(stop) => Err(stop),
        Ok(false) => Ok((waiting, there, Seq::empty())),
        Ok(true) => match moved_on(h, p, waiting, i, there, found, f, s) {
            Err(stop) => Err(stop),
            Ok((now, done)) => Ok((now, there, done)),
        },
    }
}

/// That is what a row does at a slot.
#[verifier::spinoff_prover]
proof fn lemma_at_one(
    w: Here,
    h: Hunt,
    p: Plan,
    waiting: Waiting,
    row: Met,
    i: int,
    f: World,
    s: Sees,
)
    requires
        is_ready(w, h, p),
        suits(w, f),
        0 <= i < h.wanted@.len(),
        can_go(h, waiting, met_of(row), i) matches Some(there) ==> there.1.len() == i,
        i > 0 && waiting.contains_key((met_of(row).key, i - 1)) ==> waiting[(
            met_of(row).key,
            i - 1,
        )].len() == i,
    ensures
        at_one(h, p, waiting, met_of(row), i, f, s) == match can_go(h, waiting, met_of(row), i) {
            None => Ok((waiting, met_of(row), Seq::empty())),
            Some((there, found)) => one_done(h, p, waiting, i, there, found, f, s),
        },
{
    reveal(at_one);
    reveal(moved_on);
    let x = search(h, p, f, s);
    let step = h.slots@[h.wanted@[i] as int].step as int;
    let rows = h.tables@[step]@;
    assert(x.wanted.len() == h.wanted@.len());
    assert(x.wanted[i] == h.wanted@[i]);
    assert(x.slots[h.wanted@[i] as int].step == step);
    assert(x.tables[step] == found_of(rows));
    formal::lemma_first_of(found_of(rows), met_of(row));
    if let Some(there) = first_of(found_of(rows), met_of(row)) {
        let k = choose|k: int|
            0 <= k < found_of(rows).len() && #[trigger] found_of(rows)[k] == there;
        assert(there == met_of(rows[k]));
        let found = if i == 0 {
            Seq::empty()
        } else {
            waiting[(met_of(row).key, i - 1)]
        };
        if i == 0 || waiting.contains_key((met_of(row).key, i - 1)) {
            lemma_extending(w, h, p, found, rows[k], f, s);
        }
    }
}

/// What the first slots read did, and what the others do with it.
#[verifier::opaque]
spec fn so_far(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    row: Entry,
    now: Waiting,
    own: Entry,
    n: nat,
    done: Seq<Found>,
) -> bool {
    forall|f: World, s: Sees| #[trigger]
        is_here(w, at, f, s) ==> formal::fed(search(h, p, f, s), was, row, h.wanted@.len())
            == after(done, formal::fed(search(h, p, f, s), now, own, n))
}

/// One slot more.
#[verifier::spinoff_prover]
proof fn lemma_so_far(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    row: Entry,
    now: Waiting,
    own: Met,
    n: nat,
    done: Seq<Found>,
    then: Waiting,
    r: (Met, Vec<Vec<Met>>),
)
    requires
        0 < n <= h.wanted@.len(),
        so_far(w, h, p, at, was, row, now, met_of(own), n, done),
        does_one(w, h, p, at, now, own, n - 1, then, r),
    ensures
        so_far(w, h, p, at, was, row, then, met_of(r.0), (n - 1) as nat, done + founds_of(r.1@)),
{
    reveal(so_far);
    let more = founds_of(r.1@);
    assert forall|a: Seq<Found>| #[trigger] (done + (more + a)) == (done + more) + a by {
        assert(done + (more + a) =~= (done + more) + a);
    }
    assert forall|f: World, s: Sees| #[trigger] is_here(w, at, f, s) implies formal::fed(
        search(h, p, f, s),
        was,
        row,
        h.wanted@.len(),
    ) == after(done + more, formal::fed(search(h, p, f, s), then, met_of(r.0), (n - 1) as nat)) by {
        lemma_fed(h, p, now, met_of(own), n, f, s);
        assert(at_one(h, p, now, met_of(own), n - 1, f, s) is Ok);
    }
}

/// A slot that stops stops them all.
#[verifier::spinoff_prover]
proof fn lemma_so_far_stops(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    row: Entry,
    now: Waiting,
    own: Entry,
    n: nat,
    done: Seq<Found>,
    why: Ended,
)
    requires
        0 < n <= h.wanted@.len(),
        so_far(w, h, p, at, was, row, now, own, n, done),
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Err(why),
                #[trigger] at_one(h, p, now, own, n - 1, f, s),
            ),
    ensures
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                Err(why),
                #[trigger] formal::fed(search(h, p, f, s), was, row, h.wanted@.len()),
            ),
{
    reveal(so_far);
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        Err(why),
        #[trigger] formal::fed(search(h, p, f, s), was, row, h.wanted@.len()),
    ) by {
        lemma_fed(h, p, now, own, n, f, s);
        assert(agrees(w, Err(why), at_one(h, p, now, own, n - 1, f, s)));
    }
}

/// What a state machine outputs, without what still waits.
pub open(crate) spec fn output_of(r: Fate<(Waiting, Seq<Found>)>) -> Fate<Seq<Found>> {
    match r {
        Ok((_, found)) => Ok(found),
        Err(stop) => Err(stop),
    }
}

/// Those that are whole and more of them.
proof fn lemma_both_whole(h: Hunt, a: Seq<Vec<Met>>, b: Seq<Vec<Met>>)
    requires
        all_whole(h, a),
        all_whole(h, b),
    ensures
        all_whole(h, a + b),
        founds_of(a + b) == founds_of(a) + founds_of(b),
{
    let both = a + b;
    assert(founds_of(both) =~= founds_of(a) + founds_of(b));
    assert forall|k: int| 0 <= k < both.len() implies {
        let found = (#[trigger] both[k])@;
        found.len() == h.wanted@.len() && found.len() > 0 && all_met(h, found)
    } by {
        if k < a.len() {
            assert(both[k] == a[k]);
        } else {
            assert(both[k] == b[k - a.len()]);
        }
    }
}

/// Where the first rows stop, all of them do.
proof fn lemma_read_stops(x: formal::Search, rows: Seq<Entry>, k: int)
    requires
        0 <= k <= rows.len(),
        formal::pending(x, rows.take(k)) is Err,
    ensures
        formal::pending(x, rows) == formal::pending(x, rows.take(k)),
    decreases rows.len(),
{
    if k == rows.len() {
        assert(rows.take(k) =~= rows);
    } else {
        assert(rows.drop_last().take(k) =~= rows.take(k));
        lemma_read_stops(x, rows.drop_last(), k);
    }
}

} // verus!

/// The row that can go to a slot, and those that wait for it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Waiting>,
    requires
        is_sound(*h),
        i < h.wanted@.len(),
        are_waiting(*h, waiting@, all),
        is_met(*h, row),
    ensures
        match r {
            Some(r) => can_go(*h, all, met_of(row), i as int) == Some((met_of(r.0), found_of(r.1@)))
                && is_met(*h, r.0) && met_of(r.0).key == met_of(row).key && all_met(*h, r.1@)
                && r.1@.len() == i,
            None => can_go(*h, all, met_of(row), i as int) is None,
        },
        i > 0 && all.contains_key((met_of(row).key, i - 1)) ==> all[(met_of(row).key, i - 1)].len() == i,
)]
fn goes<'a>(
    h: &Hunt<'a>,
    waiting: &Vec<Vec<Met<'a>>>,
    row: Met<'a>,
    i: usize,
) -> Option<(Met<'a>, Vec<Met<'a>>)> {
    let step = h.slots[h.wanted[i]].step;
    let found = if i == 0 {
        Vec::new()
    } else {
        proof_with! { Ghost(all) }
        let earlier = waits(h, waiting, row, i);
        copied(&waiting[earlier?])
    };
    proof! {
        formal::lemma_first_of(found_of(h.tables@[step as int]@), met_of(row));
        if i == 0 {
            assert(found_of(found@) =~= Seq::empty());
        }
    }
    let there = as_in(h, &h.tables[step], row)?;
    if extends(h, &found, there) {
        Some((there, found))
    } else {
        None
    }
}

verus! {

/// Whether this is what becomes of those that waited, in every world.
spec fn does_move(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    was: Waiting,
    i: int,
    of: (Entry, Found),
    now: Waiting,
    done: Seq<Found>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> #[trigger] moved_on(h, p, was, i, of.0, of.1, f, s) == Ok::<
            _,
            Stop,
        >((now, done))
}

} // verus!

/// Moves those that waited on by a row that passes: what that completes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Waiting>,
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        i < h.wanted@.len(),
        are_waiting(*h, old(waiting)@, all),
        is_met(*h, of.0),
        all_met(*h, of.1@),
        of.1@.len() == i,
    ensures
        match r {
            Ok(r) => all_whole(*h, r@) && exists|now: Waiting| #[trigger]
                are_waiting(*h, final(waiting)@, now) && does_move(
                    *w,
                    *h,
                    *p,
                    at,
                    all,
                    i as int,
                    (met_of(of.0), found_of(of.1@)),
                    now,
                    founds_of(r@),
                ),
            Err(why) => forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
                *w,
                Err(why),
                #[trigger] moved_on(*h, *p, all, i as int, met_of(of.0), found_of(of.1@), f, s),
            ),
        },
    decreases w.left, *p, 4nat,
)]
fn moves<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    waiting: &mut Vec<Vec<Met<'a>>>,
    of: (Met<'a>, &Vec<Met<'a>>),
    i: usize,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let (there, found) = of;
    let mut done: Vec<Vec<Met<'a>>> = Vec::new();
    proof_decl! {
        let ghost own = met_of(there);
        let ghost less = all.remove((own.key, i - 1));
    }
    proof! {
        reveal(moved_on);
        assert(founds_of(done@) =~= Seq::empty());
    }
    let grown = with_one(h, found, there);
    proof_with! { Ghost(all) }
    no_longer(h, waiting, there, i);
    if i == h.wanted.len() - 1 {
        if allowed(w, h, p, &grown, at)? {
            done.push(grown);
            proof! { assert(founds_of(done@) =~= seq![found_of(found@).push(own)]); }
        }
        proof! {
            assert(does_move(
                *w, *h, *p, at, all, i as int, (own, found_of(found@)), less, founds_of(done@)));
        }
        return Ok(done);
    }
    proof_with! { Ghost(less) }
    no_longer(h, waiting, there, i + 1);
    proof! {
        assert(found_of(grown@).last() == met_of(grown@.last()));
        assert(waits_at(grown) == (own.key, i as int));
        lemma_with(*h, waiting@, less.remove((own.key, i as int)), grown);
        assert(less.remove((own.key, i as int)).insert((own.key, i as int), found_of(grown@))
            =~= less.insert((own.key, i as int), found_of(grown@)));
    }
    proof_decl! { let ghost now = less.insert((own.key, i as int), found_of(grown@)); }
    waiting.push(grown);
    proof! {
        assert(does_move(
            *w, *h, *p, at, all, i as int, (own, found_of(found@)), now, founds_of(done@)));
    }
    Ok(done)
}

/// What a row does at one slot: the row as the slots below read it, and what
/// it completes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Waiting>,
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        i < h.wanted@.len(),
        are_waiting(*h, old(waiting)@, all),
        is_met(*h, row),
    ensures
        match r {
            Ok(r) => is_met(*h, r.0) && all_whole(*h, r.1@) && exists|now: Waiting| #[trigger]
                are_waiting(*h, final(waiting)@, now) && does_one(*w, *h, *p, at, all, row, i as int, now, r),
            Err(why) => forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
                *w,
                Err(why),
                #[trigger] at_one(*h, *p, all, met_of(row), i as int, f, s),
            ),
        },
    decreases w.left, *p, 5nat,
)]
fn reads_one<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    waiting: &mut Vec<Vec<Met<'a>>>,
    row: Met<'a>,
    i: usize,
    at: Scope<'_>,
) -> Result<(Met<'a>, Vec<Vec<Met<'a>>>), Ended> {
    let done: Vec<Vec<Met<'a>>> = Vec::new();
    let step = h.slots[h.wanted[i]].step;
    proof_decl! { let ghost own = met_of(row); }
    proof! { assert(founds_of(done@) =~= Seq::empty()); }
    proof_with! { Ghost(all) }
    let going = goes(h, waiting, row, i);
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies suits(*w, f) by {}
    }
    let Some((there, found)) = going else {
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] at_one(
                *h,
                *p,
                all,
                own,
                i as int,
                f,
                s,
            ) == Ok::<_, Stop>((all, own, founds_of(done@))) by {
                lemma_at_one(*w, *h, *p, all, row, i as int, f, s);
            }
            assert(does_one(*w, *h, *p, at, all, row, i as int, all, (row, done)));
        }
        return Ok((row, done));
    };
    let fit = fits(w, h, p, step, there, &found, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] at_one(
            *h,
            *p,
            all,
            own,
            i as int,
            f,
            s,
        ) == one_done(*h, *p, all, i as int, met_of(there), found_of(found@), f, s) by {
            lemma_at_one(*w, *h, *p, all, row, i as int, f, s);
        }
    }
    if !fit? {
        proof! { assert(does_one(*w, *h, *p, at, all, row, i as int, all, (there, done))); }
        return Ok((there, done));
    }
    proof_with! { Ghost(all) }
    let moved = moves(w, h, p, waiting, (there, &found), i, at);
    match moved {
        Ok(done) => {
            proof! {
                let now = choose|now: Waiting| #[trigger] are_waiting(*h, waiting@, now)
                    && does_move(*w, *h, *p, at, all, i as int, (met_of(there), found_of(found@)), now, founds_of(done@));
                assert(does_one(*w, *h, *p, at, all, row, i as int, now, (there, done)));
            }
            Ok((there, done))
        }
        Err(why) => Err(why),
    }
}

/// What one row does "for the steps from the last to the first": what it
/// completes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Waiting>,
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        are_waiting(*h, old(waiting)@, all),
        is_met(*h, row),
    ensures
        match r {
            Ok(r) => all_whole(*h, r@) && exists|now: Waiting| #[trigger]
                are_waiting(*h, final(waiting)@, now) && does_all(
                    *w,
                    *h,
                    *p,
                    at,
                    all,
                    met_of(row),
                    h.wanted@.len(),
                    now,
                    founds_of(r@),
                ),
            Err(why) => forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
                *w,
                Err(why),
                #[trigger] formal::fed(search(*h, *p, f, s), all, met_of(row), h.wanted@.len()),
            ),
        },
    decreases w.left, *p, 6nat,
)]
fn reads<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    waiting: &mut Vec<Vec<Met<'a>>>,
    row: Met<'a>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let mut n = h.wanted.len();
    let mut own = row;
    let mut out: Vec<Vec<Met<'a>>> = Vec::new();
    proof_decl! { let ghost mut now = all; }
    proof! {
        reveal(so_far);
        assert(founds_of(out@) =~= Seq::empty());
        assert forall|a: Seq<Found>| #[trigger] (Seq::<Found>::empty() + a) == a by {
            assert(Seq::<Found>::empty() + a =~= a);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            n <= h.wanted@.len(),
            is_ready(*w, *h, *p),
            is_met(*h, own),
            are_waiting(*h, waiting@, now),
            all_whole(*h, out@),
            so_far(*w, *h, *p, at, all, met_of(row), now, met_of(own), n as nat, founds_of(out@)),
        decreases n,
    ))]
    while n > 0 {
        proof_with! { Ghost(now) }
        let made = reads_one(w, h, p, waiting, own, n - 1, at);
        let (there, mut done) = match made {
            Ok(made) => made,
            Err(why) => {
                proof! {
                    lemma_so_far_stops(
                        *w, *h, *p, at, all, met_of(row), now, met_of(own), n as nat,
                        founds_of(out@), why);
                }
                return Err(why);
            }
        };
        proof! {
            let then = choose|then: Waiting| #[trigger] are_waiting(*h, waiting@, then)
                && does_one(*w, *h, *p, at, now, own, n - 1, then, (there, done));
            lemma_so_far(
                *w, *h, *p, at, all, met_of(row), now, own, n as nat, founds_of(out@), then,
                (there, done));
            lemma_both_whole(*h, out@, done@);
            now = then;
        }
        out.append(&mut done);
        own = there;
        n -= 1;
    }
    proof! {
        reveal(so_far);
        assert(founds_of(out@) + Seq::<Found>::empty() =~= founds_of(out@));
        assert(does_all(*w, *h, *p, at, all, met_of(row), h.wanted@.len(), now, founds_of(out@)));
    }
    Ok(out)
}

/// "`pending`: what a state machine finds that reads rows once, in order."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        all_met(*h, rows@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            output_of(#[trigger] formal::pending(search(*h, *p, f, s), found_of(rows@))),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 7nat,
)]
pub(crate) fn pending<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    rows: &Vec<Met<'a>>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    // Unfolded, the plan and the module would cost this loop its limit.
    verus_exec_expr! { { hide(plan_of); hide(module_of); } };
    let mut waiting: Vec<Vec<Met<'a>>> = Vec::new();
    let mut out: Vec<Vec<Met<'a>>> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = found_of(rows@);
        let ghost mut now: Waiting = Map::empty();
    }
    proof! {
        assert(founds_of(out@) =~= Seq::empty());
        assert(all.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            is_ready(*w, *h, *p),
            all_met(*h, rows@),
            all == found_of(rows@),
            are_waiting(*h, waiting@, now),
            all_whole(*h, out@),
            does_read(*w, *h, *p, at, all.take(i as int), now, founds_of(out@)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        w.budget.spend(
            (waiting.len() as u64)
                .saturating_add(1)
                .saturating_mul(h.wanted.len() as u64)
                / 8,
        )?;
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == met_of(rows@[i as int]));
        }
        proof_with! { Ghost(now) }
        let made = reads(w, h, p, &mut waiting, rows[i], at);
        proof! {
            assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies formal::pending(
                search(*h, *p, f, s),
                all.take(i + 1),
            ) == after(
                founds_of(out@),
                formal::fed(search(*h, *p, f, s), now, met_of(rows@[i as int]), h.wanted@.len()),
            ) by {
                let x = search(*h, *p, f, s);
                assert(x.wanted.len() == h.wanted@.len());
                assert(formal::pending(x, all.take(i as int)) is Ok);
            }
        }
        match made {
            Ok(mut done) => {
                proof_decl! {
                    let ghost then = choose|then: Waiting| #[trigger] are_waiting(*h, waiting@, then)
                        && does_all(
                            *w, *h, *p, at, now, met_of(rows@[i as int]), h.wanted@.len(), then,
                            founds_of(done@));
                }
                proof! {
                    let both = out@ + done@;
                    assert(founds_of(both) =~= founds_of(out@) + founds_of(done@));
                    assert forall|k: int| 0 <= k < both.len() implies {
                        let found = (#[trigger] both[k])@;
                        found.len() == h.wanted@.len() && found.len() > 0 && all_met(*h, found)
                    } by {
                        if k < out@.len() {
                            assert(both[k] == out@[k]);
                        } else {
                            assert(both[k] == done@[k - out@.len()]);
                        }
                    }
                    assert(does_read(*w, *h, *p, at, all.take(i + 1), then, founds_of(both)));
                    now = then;
                }
                out.append(&mut done);
            }
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err::<Seq<Found>, Ended>(why),
                        output_of(#[trigger] formal::pending(search(*h, *p, f, s), all)),
                    ) by {
                        let x = search(*h, *p, f, s);
                        if formal::pending(x, all.take(i + 1)) is Err {
                            lemma_read_stops(x, all, i + 1);
                        }
                    }
                }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}
