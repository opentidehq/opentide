//! What a `sample` finds.
//!
//! "one event per filter", all with the same join keys, in any order of time. What
//! Elastic's pages do not say was measured against Elasticsearch 9.5.6.
//!
//! `finds` is one sample for each key, before the request's `size`. A sample takes no
//! pipe. What Elasticsearch refuses, and what is left out, have their own names below:
//! nothing is claimed of those.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::sequences::Occurrence;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::steps::{
    Log, has_key, is_lost_or, is_of_step, is_rewritten, key_value, keys_at,
};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Key as Written, Sample};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text};
use vstd::prelude::*;

verus! {

/// Whether event `i` is one of step `n` under the key. "Samples" join by equal values;
/// measured: across field types too (a `long` 1 is a `double` 1.0 here).
pub open spec fn holds(log: Log, sample: Sample, n: int, i: int, key: Seq<Key>) -> bool {
    &&& 0 <= n < sample.terms@.len()
    &&& 0 <= i < log.events.len()
    &&& is_of_step(log, sample.by@, sample.terms@, n, log.events[i].row)
    &&& has_key(log, keys_at(sample.by@, sample.terms@[n]), log.events[i].row, key)
}

/// Whether the event has a value in a field that the step joins by.
pub open spec fn is_fetched(log: Log, sample: Sample, n: int, row: Record, name: Text) -> bool {
    let keys = keys_at(sample.by@, sample.terms@[n]);
    exists|c: int|
        0 <= c < keys.len() && ((#[trigger] keys[c]).field matches Some(field) && field.name@
            == name) && there(key_value(log, keys[c], row))
}

/// Whether steps `m` and `n` may take the events `i` and `j`. "a single event can't
/// match more than one filter". Measured: that holds only where both steps read the
/// same key fields of it. `[..] by k [..] by k2` takes one event twice.
pub open spec fn may_both(log: Log, sample: Sample, m: int, i: int, n: int, j: int) -> bool {
    i != j || exists|name: Text|
        #[trigger] is_fetched(log, sample, m, log.events[i].row, name) != is_fetched(
            log,
            sample,
            n,
            log.events[i].row,
            name,
        )
}

/// Whether these events, one for each step in order, are a sample of the key.
pub open spec fn is_sample(log: Log, sample: Sample, key: Seq<Key>, events: Seq<int>) -> bool {
    &&& events.len() == sample.terms@.len()
    &&& forall|n: int| 0 <= n < events.len() ==> holds(log, sample, n, #[trigger] events[n], key)
    &&& forall|m: int, n: int|
        0 <= m < n < events.len() ==> may_both(
            log,
            sample,
            m,
            #[trigger] events[m],
            n,
            #[trigger] events[n],
        )
}

/// Whether `found` may be what Elasticsearch answers: one sample for each key that has
/// one ("By default ... only one sample per combination of join keys"), in no order.
/// Which events of a key it takes hangs on their order in the shard: any may be it.
pub open spec fn finds(log: Log, sample: Sample, found: Seq<Occurrence>) -> bool {
    &&& forall|a: int|
        0 <= a < found.len() ==> is_sample(
            log,
            sample,
            (#[trigger] found[a]).key,
            found[a].events,
        )
    &&& forall|a: int, b: int|
        0 <= a < b < found.len() ==> (#[trigger] found[a]).key != (#[trigger] found[b]).key
    &&& forall|key: Seq<Key>, events: Seq<int>|
        #[trigger] is_sample(log, sample, key, events) ==> exists|a: int|
            0 <= a < found.len() && (#[trigger] found[a]).key == key
}

// What Elasticsearch refuses.
/// Whether a step names one field twice among its keys.
pub open spec fn names_twice(keys: Seq<Written>) -> bool {
    exists|a: int, b: int|
        0 <= a < b < keys.len() && ((#[trigger] keys[a]).field matches Some(first) && (
        #[trigger] keys[b]).field matches Some(second) && first.name@ == second.name@)
}

/// What Elasticsearch refuses whatever the events. Measured, by its errors: "at least
/// one join key", "a minimum of 2 queries", "more than 5 queries", "Inconsistent number
/// of join keys", "Unsupported join key", "Join keys must be used only once", and
/// `with runs` and missing events, which only a sequence has. A key that no index has
/// is refused too: the mapping is not known here.
pub open spec fn is_refused(sample: Sample) -> bool {
    let terms = sample.terms@;
    ||| terms.len() < 2
    ||| terms.len() > 5
    ||| exists|i: int|
        0 <= i < sample.by@.len() && (#[trigger] sample.by@[i]).field is None
    ||| exists|n: int, i: int|
        0 <= n < terms.len() && 0 <= i < terms[n].by@.len() && (
        #[trigger] terms[n].by@[i]).field is None
    ||| exists|n: int|
        0 <= n < terms.len() && {
            let keys = keys_at(sample.by@, #[trigger] terms[n]);
            ||| keys.len() == 0
            ||| keys.len() != keys_at(sample.by@, terms[0]).len()
            ||| names_twice(keys)
            ||| terms[n].runs is Some
            ||| terms[n].missing
        }
}

/// The keys Elasticsearch has after it has asked steps 0 to `n`: every key of an event
/// of step `n` that has one of the keys had before.
pub open spec fn is_reached(log: Log, sample: Sample, n: int, key: Seq<Key>) -> bool
    decreases n,
{
    exists|i: int|
        {
            &&& #[trigger] holds(log, sample, n, i, key)
            &&& n > 0 ==> exists|before: Seq<Key>|
                holds(log, sample, n, i, before) && #[trigger] is_reached(
                    log,
                    sample,
                    n - 1,
                    before,
                )
        }
}

/// What Elasticsearch refuses for these events: it then asks every step for every key
/// it has reached, and fails where one has no event of one ("\"matches\" is null").
/// Events with several values of a key can bring that about.
pub open spec fn is_refused_keys(log: Log, sample: Sample) -> bool {
    exists|key: Seq<Key>|
        #[trigger] is_reached(log, sample, sample.terms@.len() - 1, key) && exists|n: int|
            0 <= n < sample.terms@.len() && #[trigger] has_none(log, sample, n, key)
}

/// Whether step `n` has no event of the key.
pub open spec fn has_none(log: Log, sample: Sample, n: int, key: Seq<Key>) -> bool {
    forall|i: int| !#[trigger] holds(log, sample, n, i, key)
}

// What is left out, by name.
/// A step whose condition Elasticsearch's optimizer may change (`steps`).
pub open spec fn is_optimized(query: Text, sample: Sample) -> bool {
    exists|n: int|
        0 <= n < sample.terms@.len() && (is_lost_or(#[trigger] sample.terms@[n]) || is_rewritten(
            query,
            sample.by@,
            sample.terms@[n],
        ))
}

/// A step finds 1,000 events or more, the request's `fetch_size`: Elasticsearch then
/// reads in pages, and no comparison was made past one.
pub open spec fn is_paged(log: Log, sample: Sample) -> bool {
    exists|n: int| 0 <= n < sample.terms@.len() && #[trigger] found_by(log, sample, n) >= 1000
}

/// How many events step `n` finds.
pub open spec fn found_by(log: Log, sample: Sample, n: int) -> nat {
    Seq::new(log.events.len(), |i: int| i).filter(
        |i: int| is_of_step(log, sample.by@, sample.terms@, n, log.events[i].row),
    ).len()
}

} // verus!
