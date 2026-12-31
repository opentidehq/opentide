//! After one place more the two machines still keep step: what waits, and what is finished.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Shared};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::advance::{advances, is_advanced, is_grown};
use super::keys::is_key_of;
use super::moved::before_of;
use super::rank::lemma_stands;
use super::slots::lemma_positive;
use super::state::{is_begun, is_doomed, tracks, tracks_found};
use super::step::{lemma_cut_off, lemma_read_later, lemma_row_event};
use super::{at_of, event_of, events_of, is_set};
use crate::eql::meaning::sequences::{
    Machine, first_start, holds, is_last_start, is_one_moment, is_start, is_until, positive,
    promoted, started, stepped,
};
use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::{has_tied_starts, is_told, mirrors};
use crate::told::pending::{Held, Readings, all_of, each_before, none_there, stands_whole};

verus! {

/// What a stage gets at a place is begun after that place, with a first event of the first
/// step.
proof fn lemma_grown_begun(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    stage: Found,
    n: int,
    w: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, waiting, n),
        advances(log, q, rank, values, held, n, w),
        is_grown(log, x, rank, k, stage, held, n, w),
    ensures
        stage.len() == w + 1,
        is_begun(log, x, rank, k, stage, n + 1),
        is_start(log, q, event_of(log, stage[0])),
        w == 0 ==> at_of(log, rank, stage[0]) == n,
        w > 0 ==> stage[0] == held[w - 1][0],
        at_of(log, rank, stage[0]) <= n,
        at_of(log, rank, stage.last()) == n,
        events_of(log, stage) == events_of(log, before_of(held, w)->0).push(rank[n]),
{
    let prior = before_of(held, w)->0;
    let row = stage.last();
    if w > 0 {
        assert(held.contains_key(w - 1));
        assert(prior == held[w - 1]);
        let last = prior[prior.len() - 1];
        assert(all_of(x).contains(prior[prior.len() - 1]));
        lemma_stands(log, q, s, r, x, rank, last, row);
        assert forall|i: int, j: int|
            #![trigger stage[i], stage[j]]
            0 <= i && j == i + 1 && j < stage.len() implies opentide_semantics::sequence::before(
            x,
            x.seq.ties,
            stage[i],
            stage[j],
        ) by {
            assert(stage[i] == prior[i]);
            if j < prior.len() {
                assert(stage[j] == prior[j]);
            } else {
                assert(stage[j] == row);
                assert(stage[i] == last);
            }
        }
        assert(stage[0] == prior[0]);
        assert(all_of(x).contains(prior[0]));
    } else {
        assert(prior.len() == 0);
        assert(stage[0] == row);
        assert(holds(log, q, 0, rank[n], values));
    }
    assert forall|m: int| 0 <= m < stage.len() implies {
        &&& all_of(x).contains(#[trigger] stage[m])
        &&& stage[m].key == k
        &&& at_of(log, rank, stage[m]) < n + 1
    } by {
        if m < prior.len() {
            assert(stage[m] == prior[m]);
        } else {
            assert(stage[m] == row);
        }
    }
    assert(events_of(log, stage) =~= events_of(log, prior).push(rank[n]));
}

/// What waits at a stage after one place more.
#[verifier::spinoff_prover]
proof fn lemma_entry(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        after.contains_key(j),
    ensures
        0 <= j < positive(q).len() - 1,
        after[j].len() == j + 1,
        is_begun(log, x, rank, k, after[j], n + 1),
        is_start(log, q, event_of(log, after[j][0])),
        at_of(log, rank, after[j][0]) <= n,
        at_of(log, rank, after[j][0]) == if !advances(log, q, rank, values, held, n, j) {
            at_of(log, rank, held[j][0])
        } else if j == 0 {
            n
        } else {
            at_of(log, rank, held[j - 1][0])
        },
{
    if advances(log, q, rank, values, held, n, j) {
        assert(is_grown(log, x, rank, k, gets(j), held, n, j));
        lemma_grown_begun(log, q, s, r, x, rank, values, k, held, waiting, gets(j), n, j);
    } else {
        assert(held.contains_key(j));
    }
}

/// A higher stage still began before a lower one.
#[verifier::spinoff_prover]
proof fn lemma_order(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    i: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        i < j,
        after.contains_key(i),
        after.contains_key(j),
    ensures
        at_of(log, rank, after[j][0]) < at_of(log, rank, after[i][0]),
{
    hide(tracks);
    hide(is_advanced);
    let from_i = lemma_from(
        log,
        q,
        s,
        r,
        x,
        rank,
        values,
        k,
        held,
        done,
        after,
        done_after,
        gets,
        waiting,
        n,
        i,
    );
    let from_j = lemma_from(
        log,
        q,
        s,
        r,
        x,
        rank,
        values,
        k,
        held,
        done,
        after,
        done_after,
        gets,
        waiting,
        n,
        j,
    );
    assert(from_i < from_j);
    lemma_held_apart(log, q, x, rank, values, k, held, waiting, n, from_i, from_j);
}

/// Where what waits at a stage after a place waited before, with when it began: at that place
/// where it waited nowhere.
#[verifier::spinoff_prover]
proof fn lemma_from(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    j: int,
) -> (from: int)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        after.contains_key(j),
    ensures
        from == if advances(log, q, rank, values, held, n, j) {
            j - 1
        } else {
            j
        },
        from == j ==> !advances(log, q, rank, values, held, n, j + 1),
        from >= -1,
        from >= 0 ==> held.contains_key(from),
        at_of(log, rank, after[j][0]) == began(log, rank, held, n, from),
{
    lemma_entry(
        log,
        q,
        s,
        r,
        x,
        rank,
        values,
        k,
        held,
        done,
        after,
        done_after,
        gets,
        waiting,
        n,
        j,
    );
    lemma_waited(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n, j)
}

/// When what waits at a stage began, and a place where that is no stage.
spec fn began(log: Log, rank: Seq<int>, held: Held, n: int, from: int) -> int {
    if from >= 0 {
        at_of(log, rank, held[from][0])
    } else {
        n
    }
}

/// What waited higher began before what waited lower, or before the place.
#[verifier::spinoff_prover]
proof fn lemma_held_apart(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    i: int,
    j: int,
)
    requires
        tracks(log, q, x, rank, values, k, held, waiting, n),
        -1 <= i < j,
        i >= 0 ==> held.contains_key(i),
        held.contains_key(j),
    ensures
        began(log, rank, held, n, j) < began(log, rank, held, n, i),
{
    if i >= 0 {
        lemma_held_order(log, q, x, rank, values, k, held, waiting, n, i, j);
    } else {
        lemma_held_before(log, q, x, rank, values, k, held, waiting, n, j);
    }
}

/// The stage that what waits at one after a place waited at before: the same, or the one below
/// where the place takes it on, which leaves that one empty. Below the first there is none.
#[verifier::spinoff_prover]
proof fn lemma_waited(
    log: Log,
    q: Sequence,
    x: Search,
    r: Readings,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    n: int,
    j: int,
) -> (from: int)
    requires
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        after.contains_key(j),
        0 <= j,
    ensures
        from == if advances(log, q, rank, values, held, n, j) {
            j - 1
        } else {
            j
        },
        from >= 0 ==> held.contains_key(from),
        from == j ==> !advances(log, q, rank, values, held, n, j + 1),
{
    if advances(log, q, rank, values, held, n, j) {
        j - 1
    } else {
        j
    }
}

/// What waited higher began before what waited lower.
#[verifier::spinoff_prover]
proof fn lemma_held_order(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    i: int,
    j: int,
)
    requires
        tracks(log, q, x, rank, values, k, held, waiting, n),
        i < j,
        held.contains_key(i),
        held.contains_key(j),
    ensures
        at_of(log, rank, held[j][0]) < at_of(log, rank, held[i][0]),
{
}

/// What waited began before the place.
#[verifier::spinoff_prover]
proof fn lemma_held_before(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    j: int,
)
    requires
        tracks(log, q, x, rank, values, k, held, waiting, n),
        held.contains_key(j),
    ensures
        at_of(log, rank, held[j][0]) < n,
{
    assert(is_begun(log, x, rank, k, held[j], n));
    assert(all_of(x).contains(held[j][0]));
}

/// Until the place after an `until` of the key or a later one, rows are doomed by it too.
proof fn lemma_doomed_next(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    found: Found,
    n: int,
)
    ensures
        is_doomed(log, q, rank, values, found, n + 1) <==> is_doomed(log, q, rank, values, found, n)
            || (at_of(log, rank, found[0]) <= n && is_until(log, q, rank, values, n)),
{
    if is_doomed(log, q, rank, values, found, n + 1) {
        let u = choose|u: int|
            at_of(log, rank, found[0]) <= u < n + 1 && #[trigger] is_until(log, q, rank, values, u);
        if u < n {
            assert(is_doomed(log, q, rank, values, found, n));
        }
    }
    if is_doomed(log, q, rank, values, found, n) {
        let u = choose|u: int|
            at_of(log, rank, found[0]) <= u < n && #[trigger] is_until(log, q, rank, values, u);
        assert(is_doomed(log, q, rank, values, found, n + 1));
    }
}

/// The meaning starts a sequence at each event of the first step that no `until` takes.
proof fn lemma_started(log: Log, q: Sequence, rank: Seq<int>, values: Seq<Value>, n: int)
    requires
        crate::eql::meaning::sequences::is_rank(log, rank),
        !has_tied_starts(log, q),
        0 <= n < rank.len(),
        !is_until(log, q, rank, values, n),
    ensures
        started(log, q, rank, values, n) == if holds(log, q, 0, rank[n], values) {
            Some(rank[n])
        } else {
            None::<int>
        },
{
    if holds(log, q, 0, rank[n], values) {
        assert forall|y: int|
            0 <= y < rank.len() && y != n && holds(
                log,
                q,
                0,
                #[trigger] rank[y],
                values,
            ) implies !is_one_moment(log, rank[n], rank[y]) && !is_one_moment(
            log,
            rank[y],
            rank[n],
        ) by {
            assert(is_start(log, q, rank[y]) && is_start(log, q, rank[n]));
            if y < n {
                super::step::lemma_starts_apart(log, q, rank, y, n);
            } else {
                super::step::lemma_starts_apart(log, q, rank, n, y);
            }
        }
        assert(is_last_start(log, q, rank, values, n));
        lemma_first_start(log, q, rank, values, n, 0);
        assert forall|u: int| n <= u <= n implies !#[trigger] is_until(
            log,
            q,
            rank,
            values,
            u,
        ) by {}
    }
}

/// Where no earlier event of the first step is of its moment, a start is the first of it.
proof fn lemma_first_start(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    n: int,
    from: int,
)
    requires
        0 <= from <= n < rank.len(),
        forall|y: int|
            0 <= y < n && holds(log, q, 0, #[trigger] rank[y], values) ==> !is_one_moment(
                log,
                rank[y],
                rank[n],
            ),
    ensures
        first_start(log, q, rank, values, n, from) == n,
    decreases n - from,
{
    if from < n {
        lemma_first_start(log, q, rank, values, n, from + 1);
    }
}

/// The meaning takes what waits a stage on where the node does, unless an `until` has passed
/// it.
proof fn lemma_promoted(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    w: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, waiting, n),
        1 <= w < positive(q).len(),
    ensures
        promoted(log, q, rank, values, waiting, w, n) == if advances(
            log,
            q,
            rank,
            values,
            held,
            n,
            w,
        ) && !is_doomed(log, q, rank, values, held[w - 1], n) {
            Some(events_of(log, held[w - 1]).push(rank[n]))
        } else {
            None::<Seq<int>>
        },
{
    let below = waiting[w - 1];
    if held.contains_key(w - 1) {
        let found = held[w - 1];
        assert(is_begun(log, x, rank, k, found, n));
        assert(all_of(x).contains(found[0]));
        lemma_row_event(log, q, s, r, x, rank, found[0]);
        lemma_read_later(log, q, rank, at_of(log, rank, found[0]), n);
        assert(events_of(log, found)[0] == event_of(log, found[0]));
    }
}

/// What waits keeps step after one place more.
pub proof fn lemma_waits(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
    ensures
        tracks(
            log,
            q,
            x,
            rank,
            values,
            k,
            after,
            stepped(log, q, rank, values, machine, n).waiting,
            n + 1,
        ),
{
    let next = stepped(log, q, rank, values, machine, n).waiting;
    assert(next.len() == machine.waiting.len());
    assert forall|j: int| #[trigger] after.contains_key(j) implies {
        &&& 0 <= j < positive(q).len() - 1
        &&& after[j].len() == j + 1
        &&& is_begun(log, x, rank, k, after[j], n + 1)
        &&& is_start(log, q, event_of(log, after[j][0]))
    } by {
        lemma_entry(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine.waiting,
            n,
            j,
        );
    }
    assert forall|j: int| 0 <= j < next.len() implies match #[trigger] next[j] {
        Some(events) => after.contains_key(j) && events == events_of(log, after[j]) && !is_doomed(
            log,
            q,
            rank,
            values,
            after[j],
            n + 1,
        ),
        None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
    } by {
        lemma_stage(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            n,
            j,
        );
    }
    assert forall|i: int, j: int|
        i < j && #[trigger] after.contains_key(i) && #[trigger] after.contains_key(j) implies at_of(
        log,
        rank,
        after[j][0],
    ) < at_of(log, rank, after[i][0]) by {
        lemma_order(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine.waiting,
            n,
            i,
            j,
        );
    }
}

/// One stage of what waits keeps step after one place more.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_stage(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < machine.waiting.len(),
    ensures
        match stepped(log, q, rank, values, machine, n).waiting[j] {
            Some(events) => after.contains_key(j) && events == events_of(log, after[j])
                && !is_doomed(log, q, rank, values, after[j], n + 1),
            None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
        },
{
    if is_until(log, q, rank, values, n) {
        if after.contains_key(j) {
            lemma_entry(
                log,
                q,
                s,
                r,
                x,
                rank,
                values,
                k,
                held,
                done,
                after,
                done_after,
                gets,
                machine.waiting,
                n,
                j,
            );
            lemma_doomed_next(log, q, rank, values, after[j], n);
        }
        assert(stepped(log, q, rank, values, machine, n).waiting[j] is None);
    } else if advances(log, q, rank, values, held, n, j) {
        lemma_stage_taken(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            n,
            j,
        );
    } else {
        lemma_stage_kept(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            n,
            j,
        );
    }
}

/// The same where rows go on to the stage.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_stage_taken(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < machine.waiting.len(),
        !is_until(log, q, rank, values, n),
        advances(log, q, rank, values, held, n, j),
    ensures
        match stepped(log, q, rank, values, machine, n).waiting[j] {
            Some(events) => after.contains_key(j) && events == events_of(log, after[j])
                && !is_doomed(log, q, rank, values, after[j], n + 1),
            None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
        },
{
    if j == 0 {
        lemma_first_taken(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            n,
            j,
        );
    } else {
        lemma_later_taken(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            n,
            j,
        );
    }
}

/// The first stage takes the row alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_first_taken(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < machine.waiting.len(),
        !is_until(log, q, rank, values, n),
        advances(log, q, rank, values, held, n, j),
        j == 0,
    ensures
        match stepped(log, q, rank, values, machine, n).waiting[j] {
            Some(events) => after.contains_key(j) && events == events_of(log, after[j])
                && !is_doomed(log, q, rank, values, after[j], n + 1),
            None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
        },
{
    let next = stepped(log, q, rank, values, machine, n).waiting[j];
    reveal(is_told);
    lemma_started(log, q, rank, values, n);
    assert(after.contains_key(j));
    assert(after[j] == gets(j));
    assert(is_grown(log, x, rank, k, gets(j), held, n, j));
    lemma_grown_begun(log, q, s, r, x, rank, values, k, held, machine.waiting, gets(j), n, j);
    lemma_doomed_next(log, q, rank, values, after[j], n);
    assert(before_of(held, j)->0.len() == 0);
    assert(events_of(log, gets(j)) =~= seq![rank[n]]);
    assert(!is_doomed(log, q, rank, values, after[j], n));
    assert(next == Some(events_of(log, after[j])));
}

/// The same of a log that the node is told as the meaning has it.
proof fn lemma_started_told(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    n: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        !is_until(log, q, rank, values, n),
    ensures
        started(log, q, rank, values, n) == if holds(log, q, 0, rank[n], values) {
            Some(rank[n])
        } else {
            None::<int>
        },
{
    reveal(is_told);
    lemma_started(log, q, rank, values, n);
}

/// What waits at one stage after a place, of what waited there and what the place gives.
proof fn lemma_stage_after(
    log: Log,
    q: Sequence,
    x: Search,
    r: Readings,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    n: int,
    j: int,
)
    requires
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < positive(q).len() - 1,
    ensures
        if advances(log, q, rank, values, held, n, j) {
            after.contains_key(j) && after[j] == gets(j) && is_grown(
                log,
                x,
                rank,
                k,
                gets(j),
                held,
                n,
                j,
            )
        } else if advances(log, q, rank, values, held, n, j + 1) {
            !after.contains_key(j) && held.contains_key(j)
        } else {
            (after.contains_key(j) <==> held.contains_key(j)) && (held.contains_key(j) ==> after[j]
                == held[j])
        },
{
    assert(j + 1 - 1 == j);
    assert(after.contains_key(j) || !after.contains_key(j));
    assert(held.contains_key(j) || !held.contains_key(j));
    if advances(log, q, rank, values, held, n, j) {
        assert(after.contains_key(j));
        assert(after[j] == gets(j));
        assert(is_grown(log, x, rank, k, gets(j), held, n, j));
    } else if advances(log, q, rank, values, held, n, j + 1) {
        assert(!after.contains_key(j));
    } else {
        assert(after.contains_key(j) <==> held.contains_key(j));
    }
}

/// What waited at one stage before a place, and that it began before what waited below it.
proof fn lemma_stage_before(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    j: int,
)
    requires
        tracks(log, q, x, rank, values, k, held, waiting, n),
        0 <= j < waiting.len(),
    ensures
        waiting.len() == positive(q).len() - 1,
        match waiting[j] {
            Some(events) => held.contains_key(j) && events == events_of(log, held[j]) && !is_doomed(
                log,
                q,
                rank,
                values,
                held[j],
                n,
            ),
            None => held.contains_key(j) ==> is_doomed(log, q, rank, values, held[j], n),
        },
        held.contains_key(j) && held.contains_key(j - 1) ==> at_of(log, rank, held[j][0]) < at_of(
            log,
            rank,
            held[j - 1][0],
        ),
{
}

/// A later stage takes the row after those of the one before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_later_taken(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < machine.waiting.len(),
        !is_until(log, q, rank, values, n),
        advances(log, q, rank, values, held, n, j),
        j > 0,
    ensures
        match stepped(log, q, rank, values, machine, n).waiting[j] {
            Some(events) => after.contains_key(j) && events == events_of(log, after[j])
                && !is_doomed(log, q, rank, values, after[j], n + 1),
            None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
        },
{
    hide(tracks);
    hide(is_advanced);
    hide(is_set);
    hide(is_doomed);
    hide(is_grown);
    let waiting = machine.waiting;
    let next = stepped(log, q, rank, values, machine, n).waiting[j];
    lemma_stage_before(log, q, x, rank, values, k, held, waiting, n, j);
    lemma_stage_after(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n, j);
    lemma_promoted(log, q, s, r, x, rank, values, k, held, waiting, n, j);
    lemma_grown_begun(log, q, s, r, x, rank, values, k, held, waiting, gets(j), n, j);
    lemma_doomed_next(log, q, rank, values, after[j], n);
    assert(after[j][0] == held[j - 1][0]);
    lemma_doomed_alike(log, q, rank, values, after[j], held[j - 1], n);
    if !is_doomed(log, q, rank, values, held[j - 1], n) {
        assert(next == Some(events_of(log, after[j])));
    } else {
        lemma_promoted(log, q, s, r, x, rank, values, k, held, waiting, n, j + 1);
        if waiting[j] is Some {
            lemma_doomed_below(log, q, rank, values, held[j - 1], held[j], n);
        }
    }
}

/// Rows that begin with the same one are passed by the same `until`.
proof fn lemma_doomed_alike(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    a: Found,
    b: Found,
    n: int,
)
    requires
        a[0] == b[0],
    ensures
        is_doomed(log, q, rank, values, a, n) == is_doomed(log, q, rank, values, b, n),
{
}

/// The same where none do.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_stage_kept(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    n: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, k, held, machine.waiting, n),
        is_advanced(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n),
        0 <= j < machine.waiting.len(),
        !is_until(log, q, rank, values, n),
        !advances(log, q, rank, values, held, n, j),
    ensures
        match stepped(log, q, rank, values, machine, n).waiting[j] {
            Some(events) => after.contains_key(j) && events == events_of(log, after[j])
                && !is_doomed(log, q, rank, values, after[j], n + 1),
            None => after.contains_key(j) ==> is_doomed(log, q, rank, values, after[j], n + 1),
        },
{
    hide(tracks);
    hide(is_advanced);
    hide(is_set);
    hide(is_doomed);
    hide(is_grown);
    let waiting = machine.waiting;
    let next = stepped(log, q, rank, values, machine, n).waiting[j];
    lemma_stage_before(log, q, x, rank, values, k, held, waiting, n, j);
    lemma_stage_after(log, q, x, r, rank, values, k, held, done, after, done_after, gets, n, j);
    if j == 0 {
        lemma_started_told(log, q, s, r, x, rank, values, n);
    } else {
        lemma_promoted(log, q, s, r, x, rank, values, k, held, waiting, n, j);
    }
    lemma_promoted(log, q, s, r, x, rank, values, k, held, waiting, n, j + 1);
    if after.contains_key(j) {
        lemma_doomed_next(log, q, rank, values, after[j], n);
    }
    if !advances(log, q, rank, values, held, n, j + 1) {
        assert(next == waiting[j]);
    }
}

/// An `until` that has passed rows has passed those that began before them.
proof fn lemma_doomed_below(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    later: Found,
    earlier: Found,
    n: int,
)
    requires
        at_of(log, rank, earlier[0]) < at_of(log, rank, later[0]),
    ensures
        is_doomed(log, q, rank, values, later, n) ==> is_doomed(log, q, rank, values, earlier, n),
{
    if is_doomed(log, q, rank, values, later, n) {
        let u = choose|u: int|
            at_of(log, rank, later[0]) <= u < n && #[trigger] is_until(log, q, rank, values, u);
        assert(at_of(log, rank, earlier[0]) <= u);
    }
}

/// What is finished keeps step after one place more.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_finished(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    held: Held,
    done: Seq<Found>,
    after: Held,
    done_after: Seq<Found>,
    gets: spec_fn(int) -> Found,
    machine: Machine,
    ended: Seq<Found>,
    n: int,
) -> (more: Seq<Found>)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        0 <= n < rank.len(),
        tracks(log, q, x, rank, values, Shared::Is(key), held, machine.waiting, n),
        tracks_found(log, q, x, r, rank, Shared::Is(key), ended, done, machine.found, n),
        is_advanced(
            log,
            q,
            x,
            r,
            rank,
            values,
            Shared::Is(key),
            held,
            done,
            after,
            done_after,
            gets,
            n,
        ),
    ensures
        tracks_found(
            log,
            q,
            x,
            r,
            rank,
            Shared::Is(key),
            more,
            done_after,
            stepped(log, q, rank, values, machine, n).found,
            n + 1,
        ),
{
    let k = Shared::Is(key);
    lemma_positive(log, q, s, r);
    let count = positive(q).len();
    assert(!crate::eql::meaning::sequences::is_refused(log, q));
    assert(count > 0);
    let last = count - 1;
    let up = advances(log, q, rank, values, held, n, last);
    let cut = count > 1 && is_doomed(log, q, rank, values, held[count - 2], n);
    let found = stepped(log, q, rank, values, machine, n).found;
    let none = |f: Found| none_there(x, r, f, x.slots.len());
    if count > 1 {
        lemma_promoted(log, q, s, r, x, rank, values, k, held, machine.waiting, n, last);
    }
    let stage = gets(last);
    if up {
        assert(is_grown(log, x, rank, k, stage, held, n, last));
        lemma_grown_begun(log, q, s, r, x, rank, values, k, held, machine.waiting, stage, n, last);
        lemma_cut_off(log, q, s, r, x, rank, key, values, stage);
        if count > 1 {
            assert(stage[0] == held[count - 2][0]);
        }
        assert(opentide_semantics::sequence::cut_off(x, stage) <==> cut);
        assert(stands_whole(x, r, stage) <==> !cut && none(stage));
    }
    if up && !cut {
        let more = ended.push(stage);
        assert(found == machine.found.push(events_of(log, stage))) by {
            if count == 1 {
                assert(before_of(held, last)->0.len() == 0);
                assert(events_of(log, stage) =~= seq![rank[n]]);
            }
        }
        assert(found =~= more.map_values(|f: Found| events_of(log, f)));
        lemma_filter_push(ended, none, stage);
        assert(done_after == more.filter(none));
        lemma_longer(log, q, x, r, rank, k, ended, stage, n);
        more
    } else {
        assert(found == machine.found);
        assert(done_after == done);
        assert forall|a: int| 0 <= a < ended.len() implies is_begun(
            log,
            x,
            rank,
            k,
            #[trigger] ended[a],
            n + 1,
        ) by {
            assert(ended[a].len() == count);
        }
        ended
    }
}

/// A filter of one more keeps what it did, and the new one if it passes.
proof fn lemma_filter_push<T>(of: Seq<T>, keep: spec_fn(T) -> bool, one: T)
    ensures
        of.push(one).filter(keep) == if keep(one) {
            of.filter(keep).push(one)
        } else {
            of.filter(keep)
        },
{
    reveal(Seq::filter);
    assert(of.push(one).drop_last() == of);
}

/// What ends at a place comes after what ended before it.
proof fn lemma_longer(
    log: Log,
    q: Sequence,
    x: Search,
    r: Readings,
    rank: Seq<int>,
    k: Shared,
    ended: Seq<Found>,
    stage: Found,
    n: int,
)
    requires
        stage.len() == positive(q).len(),
        is_begun(log, x, rank, k, stage, n + 1),
        at_of(log, rank, stage.last()) == n,
        forall|a: int|
            0 <= a < ended.len() ==> (#[trigger] ended[a]).len() == positive(q).len() && is_begun(
                log,
                x,
                rank,
                k,
                ended[a],
                n,
            ),
        forall|a: int, b: int|
            0 <= a < b < ended.len() ==> at_of(log, rank, (#[trigger] ended[a]).last()) < at_of(
                log,
                rank,
                (#[trigger] ended[b]).last(),
            ),
    ensures
        forall|a: int|
            0 <= a < ended.push(stage).len() ==> (#[trigger] ended.push(stage)[a]).len()
                == positive(q).len() && is_begun(log, x, rank, k, ended.push(stage)[a], n + 1),
        forall|a: int, b: int|
            0 <= a < b < ended.push(stage).len() ==> at_of(
                log,
                rank,
                (#[trigger] ended.push(stage)[a]).last(),
            ) < at_of(log, rank, (#[trigger] ended.push(stage)[b]).last()),
{
    let more = ended.push(stage);
    assert forall|a: int| 0 <= a < more.len() implies (#[trigger] more[a]).len() == positive(
        q,
    ).len() && is_begun(log, x, rank, k, more[a], n + 1) by {
        if a < ended.len() {
            assert(more[a] == ended[a]);
            assert(ended[a].len() == positive(q).len());
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies at_of(
        log,
        rank,
        (#[trigger] more[a]).last(),
    ) < at_of(log, rank, (#[trigger] more[b]).last()) by {
        assert(more[a] == ended[a]);
        if b < ended.len() {
            assert(more[b] == ended[b]);
        } else {
            let found = ended[a];
            assert(is_begun(log, x, rank, k, found, n));
            assert(all_of(x).contains(found[found.len() - 1]));
        }
    }
}

} // verus!
