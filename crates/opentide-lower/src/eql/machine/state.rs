//! Key by key, the machine of the node keeps step with the machine of the meaning.
//!
//! The two differ in three ways. An `until` empties what waits in the meaning, while the node goes
//! on and drops the whole occurrence at the end: so the node may hold a stage that the meaning no
//! longer has, one that an `until` has passed since its first row. The node rules out what is
//! missing as an occurrence ends, the meaning at the end of all. And the node reads the rows of
//! one key, the meaning every event.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Shared};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::keys::is_key_of;
use super::{at_of, events_of, is_set};
use crate::eql::meaning::sequences::{is_until, positive, run};
use crate::eql::meaning::steps::Log;
use crate::told::pending::{
    Held, Readings, all_of, each_before, gone_through, none_there, of_key, read_in_order,
};

verus! {

/// The rows of a key that the node has read when the meaning has read the first `n` places.
pub open spec fn rows_to(log: Log, x: Search, rank: Seq<int>, k: Shared, n: int) -> Seq<Entry> {
    of_key(read_in_order(x), k).filter(|row: Entry| at_of(log, rank, row) < n)
}

/// Whether an `until` of the key stands from the first of some rows to before the place `n`.
pub open spec fn is_doomed(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    found: Found,
    n: int,
) -> bool {
    exists|u: int|
        at_of(log, rank, found[0]) <= u < n && #[trigger] is_until(log, q, rank, values, u)
}

/// Whether some rows are an occurrence of a key as far as it goes: rows of the key, of events
/// before the place `n`, each before the next.
pub open spec fn is_begun(
    log: Log,
    x: Search,
    rank: Seq<int>,
    k: Shared,
    found: Found,
    n: int,
) -> bool {
    &&& found.len() > 0
    &&& each_before(x, found)
    &&& forall|m: int|
        0 <= m < found.len() ==> {
            &&& all_of(x).contains(#[trigger] found[m])
            &&& found[m].key == k
            &&& at_of(log, rank, found[m]) < n
        }
}

/// What waits, after `n` places. At each stage but the last: what the meaning holds, the node
/// holds; and what the node holds is what the meaning holds, or an `until` has passed it and the
/// meaning holds nothing there. A higher stage began before a lower one, so what an `until` has
/// passed never stands above what it has not.
pub open spec fn tracks(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
) -> bool {
    &&& waiting.len() == positive(q).len() - 1
    &&& forall|j: int| #[trigger]
        held.contains_key(j) ==> {
            &&& 0 <= j < positive(q).len() - 1
            &&& held[j].len() == j + 1
            &&& is_begun(log, x, rank, k, held[j], n)
        }
    &&& forall|j: int|
        0 <= j < waiting.len() ==> match #[trigger] waiting[j] {
            Some(events) => held.contains_key(j) && events == events_of(log, held[j]) && !is_doomed(
                log,
                q,
                rank,
                values,
                held[j],
                n,
            ),
            None => held.contains_key(j) ==> is_doomed(log, q, rank, values, held[j], n),
        }
    &&& forall|i: int, j: int|
        i < j && #[trigger] held.contains_key(i) && #[trigger] held.contains_key(j) ==> at_of(
            log,
            rank,
            held[j][0],
        ) < at_of(log, rank, held[i][0])
}

/// What is finished, after `n` places: `ended` are the occurrences that no `until` cuts. The
/// meaning has found all of them, and the node those that no missing event rules out.
pub open spec fn tracks_found(
    log: Log,
    q: Sequence,
    x: Search,
    r: Readings,
    rank: Seq<int>,
    k: Shared,
    ended: Seq<Found>,
    done: Seq<Found>,
    found: Seq<Seq<int>>,
    n: int,
) -> bool {
    &&& found == ended.map_values(|f: Found| events_of(log, f))
    &&& done == ended.filter(|f: Found| none_there(x, r, f, x.slots.len()))
    &&& forall|a: int|
        0 <= a < ended.len() ==> (#[trigger] ended[a]).len() == positive(q).len() && is_begun(
            log,
            x,
            rank,
            k,
            ended[a],
            n,
        )
    &&& forall|a: int, b: int|
        0 <= a < b < ended.len() ==> at_of(log, rank, (#[trigger] ended[a]).last()) < at_of(
            log,
            rank,
            (#[trigger] ended[b]).last(),
        )
}

/// The two machines after `n` places.
pub proof fn lemma_run(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    n: nat,
) -> (ended: Seq<Found>)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        n <= rank.len(),
    ensures
        ({
            let (held, done) = gone_through(x, r, rows_to(log, x, rank, Shared::Is(key), n as int));
            let machine = run(log, q, rank, values, n);
            &&& tracks(log, q, x, rank, values, Shared::Is(key), held, machine.waiting, n as int)
            &&& tracks_found(
                log,
                q,
                x,
                r,
                rank,
                Shared::Is(key),
                ended,
                done,
                machine.found,
                n as int,
            )
        }),
{
    admit();
    Seq::empty()
}

/// After all places the node has read all rows of the key.
pub proof fn lemma_rows_to_all(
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
        rows_to(log, x, rank, k, rank.len() as int) == of_key(read_in_order(x), k),
{
    admit();
}

} // verus!
