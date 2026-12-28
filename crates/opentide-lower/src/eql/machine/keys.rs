//! A key of the node is the values of one key of the meaning: no other values are that key.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use crate::eql::meaning::sequences::{is_timed, row_of};
use crate::eql::meaning::steps::{Log, has_values, is_event_of, is_of_step, keys_at};
use crate::eql::mirrors::{
    has_place, is_first_start, is_read_by, is_read_by_until, joins_unlike, stages,
};

verus! {

/// Whether these are the values of a key: they are that key to a module, and an event has them
/// under a step or `until`.
pub open spec fn is_key_of(log: Log, q: Sequence, key: Seq<Joined>, values: Seq<Value>) -> bool {
    &&& as_keys(values) == key
    &&& exists|n: int, i: int| #[trigger] has_place(log, q, n, i, values)
}

/// A step reads an event under a key when the event is one of the step's with the values of that
/// key.
pub proof fn lemma_key_of_step(
    log: Log,
    q: Sequence,
    key: Seq<Joined>,
    values: Seq<Value>,
    n: int,
    i: int,
)
    requires
        !joins_unlike(log, q),
        is_key_of(log, q, key, values),
        0 <= n < stages(q).len(),
        0 <= i < log.events.len(),
    ensures
        is_read_by(log, q, n, i, key) <==> is_timed(log, i) && is_of_step(
            log,
            q.by@,
            stages(q),
            n,
            row_of(log, i),
        ) && has_values(log, keys_at(q.by@, stages(q)[n]), row_of(log, i), values),
{
    admit();
}

/// The same for `until`.
pub proof fn lemma_key_of_until(log: Log, q: Sequence, key: Seq<Joined>, values: Seq<Value>, i: int)
    requires
        !joins_unlike(log, q),
        is_key_of(log, q, key, values),
        q.until is Some,
        0 <= i < log.events.len(),
    ensures
        is_read_by_until(log, q, q.until->0, i, key) <==> is_timed(log, i) && is_event_of(
            log,
            q.by@,
            q.until->0,
            row_of(log, i),
        ) && has_values(log, keys_at(q.by@, q.until->0), row_of(log, i), values) && !is_first_start(
            log,
            q,
            i,
        ),
{
    admit();
}

} // verus!
