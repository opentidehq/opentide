//! What the event at one place does to what the two machines hold of a key.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Shared, at_slot, turn};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::keys::is_key_of;
use super::moved::{before_of, grown, lemma_moved, takes};
use super::slots::lemma_positive;
use super::state::{lemma_one_place_more, rows_to, tracks};
use super::step::{
    in_span, lemma_extends, lemma_holds_has_row, lemma_passes, lemma_row_event, lemma_slot_holds,
};
use super::{at_of, event_of, is_set, stands_as};
use crate::eql::meaning::sequences::{holds, positive};
use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::{is_told, mirrors};
use crate::told::pending::{
    Held, Readings, all_of, each_before, gone_through, is_ranked, lemma_read_in_order, moved,
    of_key, read_in_order, stands_whole,
};

verus! {

/// Whether the event at a place takes what waits below the stage `w` on to it.
pub open spec fn advances(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    held: Held,
    n: int,
    w: int,
) -> bool {
    &&& 0 <= w < positive(q).len()
    &&& holds(log, q, w, rank[n], values)
    &&& w > 0 ==> held.contains_key(w - 1) && in_span(log, q, held[w - 1][0], rank[n])
}

/// Whether what a stage gets at a place is what waited below it and a row of the key at that
/// place.
pub open spec fn is_grown(
    log: Log,
    x: Search,
    rank: Seq<int>,
    k: Shared,
    stage: Found,
    held: Held,
    n: int,
    w: int,
) -> bool {
    &&& before_of(held, w) is Some
    &&& stage == before_of(held, w)->0.push(stage.last())
    &&& all_of(x).contains(stage.last())
    &&& stage.last().key == k
    &&& at_of(log, rank, stage.last()) == n
    &&& event_of(log, stage.last()) == rank[n]
}

/// What waits and what has ended for the node after one place more: `after` and `done_after`,
/// where `gets` is what each stage that the event takes there gets.
pub open spec fn is_advanced(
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
) -> bool {
    let count = positive(q).len();
    &&& forall|j: int| #[trigger]
        after.contains_key(j) <==> if advances(log, q, rank, values, held, n, j) {
            j < count - 1
        } else if advances(log, q, rank, values, held, n, j + 1) {
            false
        } else {
            held.contains_key(j)
        }
    &&& forall|j: int| #[trigger]
        after.contains_key(j) ==> after[j] == if advances(log, q, rank, values, held, n, j) {
            gets(j)
        } else {
            held[j]
        }
    &&& forall|w: int|
        advances(log, q, rank, values, held, n, w) ==> is_grown(
            log,
            x,
            rank,
            k,
            #[trigger] gets(w),
            held,
            n,
            w,
        )
    &&& done_after == if advances(log, q, rank, values, held, n, count - 1) && stands_whole(
        x,
        r,
        gets(count - 1),
    ) {
        done.push(gets(count - 1))
    } else {
        done
    }
}

/// The stages that the node takes a row of the key to are those that its event advances.
proof fn lemma_takes(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    row: Entry,
    w: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        all_of(x).contains(row),
        row.key == Shared::Is(key),
        tracks(log, q, x, rank, values, Shared::Is(key), held, waiting, at_of(log, rank, row)),
    ensures
        takes(x, r, held, row, w) <==> advances(
            log,
            q,
            rank,
            values,
            held,
            at_of(log, rank, row),
            w,
        ),
        takes(x, r, held, row, w) ==> is_grown(
            log,
            x,
            rank,
            Shared::Is(key),
            grown(x, held, row, w),
            held,
            at_of(log, rank, row),
            w,
        ),
{
    lemma_positive(log, q, s, r);
    let n = at_of(log, rank, row);
    if 0 <= w < positive(q).len() {
        lemma_slot_holds(log, q, s, r, x, rank, key, values, row, w);
        if at_slot(x, row, w) is Some && before_of(held, w) is Some {
            let own = at_slot(x, row, w)->0;
            let found = before_of(held, w)->0;
            assert forall|m: int| 0 <= m < found.len() implies all_of(x).contains(
                #[trigger] found[m],
            ) && found[m].key == Shared::Is(key) && at_of(log, rank, found[m]) < n by {
                assert(held.contains_key(w - 1));
            }
            lemma_passes(log, q, s, r, x, rank, found, own, w);
            if w > 0 {
                assert(held.contains_key(w - 1));
                lemma_extends(log, q, s, r, x, rank, found, own);
            } else {
                assert(found.len() == 0);
                assert(opentide_semantics::sequence::extends(x, found, own));
            }
            let stage = grown(x, held, row, w);
            assert(stage == found.push(own));
            assert(stage.last() == own);
        }
    }
}

/// The node after one place more: it has read the row of the key at that place, if there is
/// one, which takes each stage that the event of the place advances.
pub proof fn lemma_advanced(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
) -> (gets: spec_fn(int) -> Found)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        0 <= n < rank.len(),
        tracks(
            log,
            q,
            x,
            rank,
            values,
            Shared::Is(key),
            gone_through(x, r, rows_to(log, x, rank, Shared::Is(key), n)).0,
            waiting,
            n,
        ),
    ensures
        ({
            let before = gone_through(x, r, rows_to(log, x, rank, Shared::Is(key), n));
            let after = gone_through(x, r, rows_to(log, x, rank, Shared::Is(key), n + 1));
            is_advanced(
                log,
                q,
                x,
                r,
                rank,
                values,
                Shared::Is(key),
                before.0,
                before.1,
                after.0,
                after.1,
                gets,
                n,
            )
        }),
{
    let k = Shared::Is(key);
    let rows = of_key(read_in_order(x), k);
    let (held, done) = gone_through(x, r, rows_to(log, x, rank, k, n));
    lemma_positive(log, q, s, r);
    lemma_rows_go_up(log, q, s, r, x, rank, k);
    let at = |row: Entry| at_of(log, rank, row);
    lemma_one_place_more(rows, at, n);
    assert(rows.filter(|e: Entry| at(e) < n) == rows_to(log, x, rank, k, n)) by {
        assert((|e: Entry| at(e) < n) =~= (|row: Entry| at_of(log, rank, row) < n));
    }
    assert(rows.filter(|e: Entry| at(e) < n + 1) == rows_to(log, x, rank, k, n + 1)) by {
        assert((|e: Entry| at(e) < n + 1) =~= (|row: Entry| at_of(log, rank, row) < n + 1));
    }
    let count = positive(q).len();
    if exists|row: Entry| #[trigger] rows.contains(row) && at_of(log, rank, row) == n {
        let row = choose|row: Entry| #[trigger] rows.contains(row) && at_of(log, rank, row) == n;
        assert(at(row) == n);
        let before = rows_to(log, x, rank, k, n);
        let after = rows_to(log, x, rank, k, n + 1);
        assert(after == before.push(row));
        assert(after.drop_last() == before);
        assert(after.last() == row);
        assert(gone_through(x, r, after).0 == moved(x, r, held, row, x.wanted.len()).0);
        assert(gone_through(x, r, after).1 == done + moved(x, r, held, row, x.wanted.len()).1);
        lemma_read_row_of(log, q, s, r, x, rank, k, row);
        lemma_moved(x, r, held, row, x.wanted.len());
        assert forall|w: int| #[trigger]
            takes(x, r, held, row, w) == advances(log, q, rank, values, held, n, w) by {
            lemma_takes(log, q, s, r, x, rank, key, values, held, waiting, row, w);
        }
        let gets = |w: int| grown(x, held, row, w);
        assert forall|w: int| advances(log, q, rank, values, held, n, w) implies is_grown(
            log,
            x,
            rank,
            k,
            #[trigger] gets(w),
            held,
            n,
            w,
        ) by {
            lemma_takes(log, q, s, r, x, rank, key, values, held, waiting, row, w);
        }
        assert(done + seq![gets(count - 1)] =~= done.push(gets(count - 1)));
        assert(done + Seq::<Found>::empty() =~= done);
        gets
    } else {
        assert(rows_to(log, x, rank, k, n + 1) == rows_to(log, x, rank, k, n));
        assert forall|w: int| !#[trigger] advances(log, q, rank, values, held, n, w) by {
            if advances(log, q, rank, values, held, n, w) {
                let row = lemma_holds_has_row(log, q, s, r, x, rank, key, values, w, n);
                assert(rows.contains(row));
            }
        }
        |w: int| Seq::<Entry>::empty()
    }
}

/// A row that is read for a key is a row of the search.
proof fn lemma_read_row_of(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    k: Shared,
    row: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        of_key(read_in_order(x), k).contains(row),
    ensures
        all_of(x).contains(row),
        row.key == k,
{
    super::state::lemma_read_row(log, q, s, r, x, rank, k, row);
}

/// The rows of a key stand at places that go up.
#[verifier::spinoff_prover]
proof fn lemma_rows_go_up(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    k: Shared,
)
    requires
        is_set(log, q, s, r, x, rank),
    ensures
        forall|i: int, j: int|
            0 <= i < j < of_key(read_in_order(x), k).len() ==> at_of(
                log,
                rank,
                #[trigger] of_key(read_in_order(x), k)[i],
            ) < at_of(log, rank, #[trigger] of_key(read_in_order(x), k)[j]),
{
    hide(stands_as);
    hide(mirrors);
    hide(is_told);
    let rows = of_key(read_in_order(x), k);
    lemma_read_in_order(x);
    assert(is_ranked(x));
    assert forall|i: int, j: int| 0 <= i < j < rows.len() implies at_of(
        log,
        rank,
        #[trigger] rows[i],
    ) < at_of(log, rank, #[trigger] rows[j]) by {
        assert(rows.contains(rows[i]) && rows.contains(rows[j]));
        lemma_read_row_of(log, q, s, r, x, rank, k, rows[i]);
        lemma_read_row_of(log, q, s, r, x, rank, k, rows[j]);
        let (a, b) = (rows[i], rows[j]);
        assert(turn(x.broken, a.who) < turn(x.broken, b.who));
        lemma_turn_place(log, x, rank, a, b);
    }
}

/// A row with an earlier turn stands at an earlier place.
proof fn lemma_turn_place(log: Log, x: Search, rank: Seq<int>, a: Entry, b: Entry)
    requires
        stands_as(log, x, rank),
        all_of(x).contains(a),
        all_of(x).contains(b),
        turn(x.broken, a.who) < turn(x.broken, b.who),
    ensures
        at_of(log, rank, a) < at_of(log, rank, b),
{
}

} // verus!
