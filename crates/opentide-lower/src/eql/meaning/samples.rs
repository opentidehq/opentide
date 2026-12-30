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
    Log, has_key, is_lost_or, is_of_step, is_rewritten, key_value, key_values, keys_at,
};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Key as Written, Sample};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value};
use vstd::prelude::*;

verus! {

/// Whether event `i` is one of step `n` under the key. "Samples" join by equal values.
/// Elasticsearch carries each key of a step to the next as a `term` query on that step's
/// field, so the next field's type reads it: this is so where the fields of one place are
/// of one type, or `long` and `double` (a `long` 1 is a `double` 1.0, measured). Others are
/// left out by name (`is_retyped`, `is_untyped`, `is_signed_zero`).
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
    i != j || exists|name: Text| #[trigger]
        is_fetched(log, sample, m, log.events[i].row, name) != is_fetched(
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
        0 <= a < found.len() ==> is_sample(log, sample, (#[trigger] found[a]).key, found[a].events)
    &&& forall|a: int, b: int|
        0 <= a < b < found.len() ==> (#[trigger] found[a]).key != (#[trigger] found[b]).key
    &&& forall|key: Seq<Key>, events: Seq<int>| #[trigger]
        is_sample(log, sample, key, events) ==> exists|a: int|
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
/// `with runs` and missing events, which only a sequence has. What the mapping makes
/// Elasticsearch refuse of a key is left out below (`is_untyped`): the mapping is not
/// known here.
pub open spec fn is_refused(sample: Sample) -> bool {
    let terms = sample.terms@;
    ||| terms.len() < 2
    ||| terms.len() > 5
    ||| exists|i: int| 0 <= i < sample.by@.len() && (#[trigger] sample.by@[i]).field is None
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
    exists|key: Seq<Key>| #[trigger]
        is_reached(log, sample, sample.terms@.len() - 1, key) && exists|n: int|
            0 <= n < sample.terms@.len() && #[trigger] has_none(log, sample, n, key)
}

/// Whether step `n` has no event of the key.
pub open spec fn has_none(log: Log, sample: Sample, n: int, key: Seq<Key>) -> bool {
    forall|i: int| !#[trigger] holds(log, sample, n, i, key)
}

// What is left out, by name.
/// A step whose condition Elasticsearch's optimizer may change (`steps`).
pub open spec fn is_optimized(sample: Sample) -> bool {
    exists|n: int|
        0 <= n < sample.terms@.len() && (is_lost_or(#[trigger] sample.terms@[n]) || is_rewritten(
            sample.by@,
            sample.terms@[n],
        ))
}

/// A step has 1,000 keys or more, the request's `fetch_size`: Elasticsearch then asks
/// for a step's keys in pages of that many (a composite aggregation by the key fields),
/// and for each page anew of the steps after it, so one key can be found again. It pages
/// by keys, not by events. Measured: an event of the first step with 1,001 values of the
/// key and one of the second with the first and the last of them gives each of those two
/// keys twice; with 1,000 values, once each; 40 values of one key by 30 of another in one
/// event, each key twice; 1,500 events of the first step with one key, one sample.
pub open spec fn is_paged(log: Log, sample: Sample) -> bool {
    exists|n: int| 0 <= n < sample.terms@.len() && !fits_page(#[trigger] keys_of(log, sample, n))
}

/// Whether some keys are fewer than a page holds.
pub open spec fn fits_page(keys: ISet<Seq<Key>>) -> bool {
    keys.finite() && keys.len() < 1000
}

/// The keys of the events of step `n`.
pub open spec fn keys_of(log: Log, sample: Sample, n: int) -> ISet<Seq<Key>> {
    ISet::new(|key: Seq<Key>| exists|i: int| holds(log, sample, n, i, key))
}

// What the mapping makes of a key. It is not known here.
/// The types that the indices of the run give a field, by their names in the mapping
/// (`keyword`, `long`), one for each index that has the field: none where no index has
/// it. Nothing is said of what this is.
pub uninterp spec fn types_of(log: Log, name: Text) -> Set<Text>;

/// The types whose keys were measured to join as `holds` says, each with itself: by an
/// equal value as the index holds it, and nothing else. Not `date_nanos`, whose key
/// Elasticsearch carries to the millisecond, nor `text`.
pub open spec fn is_key_type(t: Text) -> bool {
    seq![
        "keyword"@,
        "constant_keyword"@,
        "wildcard"@,
        "version"@,
        "ip"@,
        "boolean"@,
        "date"@,
        "long"@,
        "integer"@,
        "short"@,
        "double"@,
        "float"@,
        "half_float"@,
        "scaled_float"@,
    ].contains(t)
}

/// Whether the field a step joins by in place `p` has the one type `t` in every index
/// that has it.
pub open spec fn is_of_type(log: Log, sample: Sample, n: int, p: int, t: Text) -> bool {
    &&& 0 <= n < sample.terms@.len()
    &&& 0 <= p < keys_at(sample.by@, sample.terms@[n]).len()
    &&& keys_at(sample.by@, sample.terms@[n])[p].field matches Some(field) && types_of(
        log,
        field.name@,
    ) == set![t]
}

/// Whether a key's field has one type of `is_key_type` in every index that has it, or,
/// with `?`, is in no index (its key is then "none", measured).
pub open spec fn is_typed(log: Log, key: Written) -> bool {
    key.field matches Some(field) && {
        ||| exists|t: Text| #[trigger] is_key_type(t) && types_of(log, field.name@) == set![t]
        ||| field.optional && types_of(log, field.name@) == Set::<Text>::empty()
    }
}

/// A key whose field `is_typed` does not speak of. Measured: Elasticsearch refuses a key
/// without `?` that no index has ("Unknown column"), a `text` key with no `keyword` field
/// ("No keyword/multi-field defined exact matches"), and a field that two indices give
/// two types (`long` and `integer`, `long` and `double`, `date` and `date_nanos`: "mapped
/// as [2] incompatible types"). It joins a `text` key by its `keyword` field, `keyword`
/// in one index with `wildcard` in another, and two `date_nanos` one nanosecond apart
/// (it carries the millisecond). Not modelled.
pub open spec fn is_untyped(log: Log, sample: Sample) -> bool {
    exists|n: int, p: int|
        0 <= n < sample.terms@.len() && 0 <= p < keys_at(sample.by@, sample.terms@[n]).len()
            && !is_typed(log, #[trigger] keys_at(sample.by@, sample.terms@[n])[p])
}

/// Whether two types of one place join as `holds` says: one type, or `long` and `double`.
pub open spec fn joins_alike(a: Text, b: Text) -> bool {
    a == b || (a == "long"@ && b == "double"@) || (a == "double"@ && b == "long"@)
}

/// Keys whose fields differ in type from step to step, other than `long` and `double`, or
/// a `long` beyond 2^53 in size where another step's field in that place is a `double`.
/// Measured: Elasticsearch joins what `holds` does not, `keyword` "1" with `long` 1 either
/// way, a `keyword` with an `ip` or a `boolean`, a `date` with a `long` (its milliseconds),
/// and fails where the next field cannot read a key: `keyword` "x" to a `long`, "01" to an
/// `ip` or a `boolean` (400), `double` 0.1 to a `float`, `long` 16777217 to a `float`,
/// `long` 2^53 + 1 to a `double` ("\"matches\" is null"). Of `long` and `double` it joins
/// 1 and 1.0, 0 and 0.0, and 2^53 + 2 either way, and not 1 and 1.5, nor 1e19 and 1.
/// Not modelled.
pub open spec fn is_retyped(log: Log, sample: Sample) -> bool {
    ||| exists|m: int, n: int, p: int, a: Text, b: Text| #[trigger]
        is_of_type(log, sample, m, p, a) && #[trigger] is_of_type(log, sample, n, p, b)
            && !joins_alike(a, b)
    ||| exists|m: int, n: int, p: int, i: int, v: int|
        {
            &&& #[trigger] is_of_type(log, sample, m, p, "long"@)
            &&& #[trigger] is_of_type(log, sample, n, p, "double"@)
            &&& 0 <= i < log.events.len()
            &&& #[trigger] key_values(
                log,
                keys_at(sample.by@, sample.terms@[m])[p],
                log.events[i].row,
            ).contains(Value::Int(v))
            &&& (v > 0x20_0000_0000_0000 || v < -0x20_0000_0000_0000)
        }
}

/// An event whose key is a negative zero. The index holds -0.0 and 0.0 as two values:
/// measured, Elasticsearch joins neither with the other (`double`, `float`, `half_float`),
/// gives a sample for each where both have events, and fails where -0.0 is carried to a
/// `long` ("\"matches\" is null"). Not modelled.
pub open spec fn is_signed_zero(log: Log, sample: Sample) -> bool {
    exists|n: int, p: int, i: int|
        {
            &&& 0 <= n < sample.terms@.len()
            &&& 0 <= p < keys_at(sample.by@, sample.terms@[n]).len()
            &&& 0 <= i < log.events.len()
            &&& #[trigger] key_values(
                log,
                keys_at(sample.by@, sample.terms@[n])[p],
                log.events[i].row,
            ).contains(Value::Real(0x8000_0000_0000_0000u64))
        }
}

} // verus!
