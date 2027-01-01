//! The occurrences of a sample in any order are the samples that Elasticsearch finds: one
//! for each join key, the events of its steps, all different unless two steps read other keys.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sample;
use opentide_semantics::env::Tuple;
use opentide_semantics::keys::as_keys;
use opentide_semantics::sequence::{SequenceOf, who};
use opentide_semantics::value::{Key as Joined, Record, Text};
use vstd::prelude::*;

use super::{all_alike, all_in, fields_of, none_alike, same_fields, steps_alike};
use crate::eql::meaning::samples::{finds, holds as holds_in, is_fetched, is_sample, may_both};
use crate::eql::meaning::sequences::Occurrence;
use crate::eql::meaning::steps::{
    Log, field_of, has_key, is_of_step, key_value, key_values, keys_at,
};
use crate::eql::mirrors::{are_apart, are_occurrences, picked};
use crate::eql::nodes::tables::lemma_has_keys;
use crate::eql::steps::{are_fields, name_is, none_optional};
use crate::told::sequences::Reading;
use crate::told::there;
use crate::told::unordered::{
    Drawn, draws, entries_of, is_key, lemma_filter_has, row_has, together,
};
use crate::told::windowed::values_of;

verus! {

/// The places of the events that pass.
pub(in crate::eql) open(in crate::eql) spec fn places_of(
    n: nat,
    holds: spec_fn(int) -> bool,
) -> Seq<int> {
    Seq::new(n, |i: int| i).filter(holds)
}

/// The event of the row at place `i` of the table of a step.
pub(in crate::eql) open(in crate::eql) spec fn event_at(
    log: Log,
    holds: spec_fn(int) -> bool,
    i: int,
) -> int {
    places_of(log.events.len(), holds)[i]
}

/// The places that pass are those below `n` that do.
proof fn lemma_places(n: nat, holds: spec_fn(int) -> bool, x: int)
    ensures
        places_of(n, holds).contains(x) <==> 0 <= x < n && holds(x),
{
    let all = Seq::new(n, |i: int| i);
    lemma_filter_has(all, holds, x);
    if all.contains(x) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
        assert(0 <= x < n);
    }
    if 0 <= x < n {
        assert(all[x] == x);
    }
}

/// A row of the table of a step is an event of the log, one that passes.
proof fn lemma_row_event(log: Log, holds: spec_fn(int) -> bool, i: int)
    requires
        0 <= i < picked(log.events, holds).len(),
    ensures
        0 <= event_at(log, holds, i) < log.events.len(),
        holds(event_at(log, holds, i)),
        picked(log.events, holds)[i] == log.events[event_at(log, holds, i)],
{
    let places = places_of(log.events.len(), holds);
    assert(places.len() == picked(log.events, holds).len());
    assert(places.contains(places[i]));
    lemma_places(log.events.len(), holds, places[i]);
}

/// The place in the table of a step of the row of an event.
pub(in crate::eql) open(in crate::eql) spec fn place_of_event(
    log: Log,
    holds: spec_fn(int) -> bool,
    e: int,
) -> int {
    choose|i: int| 0 <= i < picked(log.events, holds).len() && event_at(log, holds, i) == e
}

/// An event that passes is the event of a row of the table.
proof fn lemma_event_row(log: Log, holds: spec_fn(int) -> bool, e: int)
    requires
        0 <= e < log.events.len(),
        holds(e),
    ensures
        0 <= place_of_event(log, holds, e) < picked(log.events, holds).len(),
        event_at(log, holds, place_of_event(log, holds, e)) == e,
{
    let places = places_of(log.events.len(), holds);
    lemma_places(log.events.len(), holds, e);
    let i = choose|i: int| 0 <= i < places.len() && places[i] == e;
    assert(places.len() == picked(log.events, holds).len());
    assert(0 <= i < picked(log.events, holds).len() && event_at(log, holds, i) == e);
}

/// Whether an event has a value in the field of a name: a step fetches it where it names the
/// field among its keys.
proof fn lemma_fetched(log: Log, q: Sample, n: int, row: Record, name: Text)
    requires
        0 <= n < q.terms@.len(),
        are_fields(q.by@, q.terms@),
    ensures
        is_fetched(log, q, n, row, name) <==> (fields_of(q, q.terms@[n]).contains(name) && there(
            field_of(log, name, row),
        )),
{
    let keys = keys_at(q.by@, q.terms@[n]);
    assert(fields_of(q, q.terms@[n]) =~= keys.map_values(
        |k: opentide_eql::reading::Key| name_is(k),
    ));
    assert forall|c: int| 0 <= c < keys.len() implies (#[trigger] keys[c]).field is Some by {
        assert(are_fields(q.by@, q.terms@));
    }
    if is_fetched(log, q, n, row, name) {
        let c = choose|c: int|
            0 <= c < keys.len() && ((#[trigger] keys[c]).field matches Some(field) && field.name@
                == name) && there(key_value(log, keys[c], row));
        assert(fields_of(q, q.terms@[n])[c] == name);
        assert(fields_of(q, q.terms@[n]).contains(name));
    }
    if fields_of(q, q.terms@[n]).contains(name) && there(field_of(log, name, row)) {
        let c = choose|c: int|
            0 <= c < fields_of(q, q.terms@[n]).len() && fields_of(q, q.terms@[n])[c] == name;
        assert(keys[c].field is Some);
        assert(key_value(log, keys[c], row) == field_of(log, name, row));
    }
}

/// Steps that read the same fields fetch the same of an event.
proof fn lemma_alike_fetched(log: Log, q: Sample, m: int, n: int, row: Record, name: Text)
    requires
        0 <= m < q.terms@.len(),
        0 <= n < q.terms@.len(),
        are_fields(q.by@, q.terms@),
        steps_alike(q, m, n),
    ensures
        is_fetched(log, q, m, row, name) == is_fetched(log, q, n, row, name),
{
    lemma_fetched(log, q, m, row, name);
    lemma_fetched(log, q, n, row, name);
    let (a, b) = (fields_of(q, q.terms@[m]), fields_of(q, q.terms@[n]));
    assert(same_fields(a, b));
    if a.contains(name) {
        let k = choose|k: int| 0 <= k < a.len() && a[k] == name;
        assert(b.contains(a[k]));
    }
    if b.contains(name) {
        let k = choose|k: int| 0 <= k < b.len() && b[k] == name;
        assert(a.contains(b[k]));
    }
}

/// Steps that do not read the same fields fetch other things of an event that has a value
/// of each key of both.
proof fn lemma_unlike_fetched(log: Log, q: Sample, m: int, n: int, row: Record)
    requires
        0 <= m < q.terms@.len(),
        0 <= n < q.terms@.len(),
        are_fields(q.by@, q.terms@),
        none_optional(q.by@, q.terms@),
        !steps_alike(q, m, n),
        crate::eql::steps::has_keys(log, keys_at(q.by@, q.terms@[m]), row),
        crate::eql::steps::has_keys(log, keys_at(q.by@, q.terms@[n]), row),
    ensures
        exists|name: Text| #[trigger]
            is_fetched(log, q, m, row, name) != is_fetched(log, q, n, row, name),
{
    let (a, b) = (fields_of(q, q.terms@[m]), fields_of(q, q.terms@[n]));
    assert(!same_fields(a, b));
    if !all_in(a, b) {
        let k = choose|k: int| 0 <= k < a.len() && !b.contains(#[trigger] a[k]);
        lemma_has_value(log, q, m, row, k);
        lemma_fetched(log, q, m, row, a[k]);
        lemma_fetched(log, q, n, row, a[k]);
    } else {
        let k = choose|k: int| 0 <= k < b.len() && !a.contains(#[trigger] b[k]);
        lemma_has_value(log, q, n, row, k);
        lemma_fetched(log, q, m, row, b[k]);
        lemma_fetched(log, q, n, row, b[k]);
    }
}

/// A key that is no `?` has a value where the event has a value of every key.
proof fn lemma_has_value(log: Log, q: Sample, n: int, row: Record, k: int)
    requires
        0 <= n < q.terms@.len(),
        are_fields(q.by@, q.terms@),
        none_optional(q.by@, q.terms@),
        crate::eql::steps::has_keys(log, keys_at(q.by@, q.terms@[n]), row),
        0 <= k < fields_of(q, q.terms@[n]).len(),
    ensures
        there(field_of(log, fields_of(q, q.terms@[n])[k], row)),
{
    let keys = keys_at(q.by@, q.terms@[n]);
    assert(fields_of(q, q.terms@[n]) =~= keys.map_values(
        |k: opentide_eql::reading::Key| name_is(k),
    ));
    assert(keys[k].field is Some);
    assert(!keys[k].field->0.optional);
    assert(key_values(log, keys[k], row).len() > 0);
    if !there(key_value(log, keys[k], row)) {
        assert(key_values(log, keys[k], row) =~= Seq::<opentide_semantics::value::Value>::empty());
    }
    assert(key_value(log, keys[k], row) == field_of(log, fields_of(q, q.terms@[n])[k], row));
}

/// All the steps of a sample that read the same fields are alike two by two.
proof fn lemma_all_alike(q: Sample, m: int, n: int)
    requires
        all_alike(q),
        0 <= m < q.terms@.len(),
        0 <= n < q.terms@.len(),
    ensures
        steps_alike(q, m, n),
{
    assert(steps_alike(q, 0, m) && steps_alike(q, 0, n));
    let (z, a, b) = (
        fields_of(q, q.terms@[0]),
        fields_of(q, q.terms@[m]),
        fields_of(q, q.terms@[n]),
    );
    assert forall|k: int| 0 <= k < a.len() implies b.contains(#[trigger] a[k]) by {
        assert(z.contains(a[k]));
        let j = choose|j: int| 0 <= j < z.len() && z[j] == a[k];
        assert(b.contains(z[j]));
    }
    assert forall|k: int| 0 <= k < b.len() implies a.contains(#[trigger] b[k]) by {
        assert(z.contains(b[k]));
        let j = choose|j: int| 0 <= j < z.len() && z[j] == b[k];
        assert(a.contains(z[j]));
    }
}

/// What the table of each step holds, and what each row of it is read under.
pub(in crate::eql) open(in crate::eql) spec fn is_read(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    holds: Seq<spec_fn(int) -> bool>,
) -> bool {
    &&& s.steps.len() == q.terms@.len()
    &&& holds.len() == s.steps.len()
    &&& r.keys.len() == s.steps.len()
    &&& forall|n: int|
        0 <= n < holds.len() ==> (#[trigger] s.steps[n]).table == picked(log.events, holds[n])
    &&& forall|n: int, i: int, k: Seq<Joined>|
        #![trigger is_key(s.missing, s.list, values_of(r.keys[n], log.events[i].row), k)]
        #![trigger has_key(log, keys_at(q.by@, q.terms@[n]), log.events[i].row, k)]
        0 <= n < holds.len() && 0 <= i < log.events.len() ==> ((holds[n](i) && is_key(
            s.missing,
            s.list,
            values_of(r.keys[n], log.events[i].row),
            k,
        )) == (is_of_step(log, q.by@, q.terms@, n, log.events[i].row) && has_key(
            log,
            keys_at(q.by@, q.terms@[n]),
            log.events[i].row,
            k,
        )))
}

/// What the query claims of the keys, as the lowering uses them.
pub(in crate::eql) open(in crate::eql) spec fn is_keyed_as(q: Sample, s: SequenceOf) -> bool {
    &&& s.reuse == !all_alike(q)
    &&& are_fields(q.by@, q.terms@)
    &&& all_alike(q) || (none_alike(q) && none_optional(q.by@, q.terms@))
}

/// The occurrence of a drawn one: its key and the events of its steps.
pub(in crate::eql) open(in crate::eql) spec fn occurrence_of(
    log: Log,
    holds: Seq<spec_fn(int) -> bool>,
    d: Drawn,
) -> Occurrence {
    Occurrence {
        key: d.key,
        events: Seq::new(d.at.len(), |n: int| event_at(log, holds[n], d.at[n])),
    }
}

/// The rows of a drawn occurrence are events that stand together, as a sample asks.
proof fn lemma_is_sample(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    holds: Seq<spec_fn(int) -> bool>,
    d: Drawn,
)
    requires
        is_read(log, q, s, r, holds),
        is_keyed_as(q, s),
        are_apart(log),
        together(s, r, d),
    ensures
        is_sample(log, q, d.key, occurrence_of(log, holds, d).events),
{
    let events = occurrence_of(log, holds, d).events;
    assert(events.len() == q.terms@.len());
    assert forall|n: int| 0 <= n < events.len() implies holds_in(
        log,
        q,
        n,
        #[trigger] events[n],
        d.key,
    ) by {
        let i = d.at[n];
        assert(row_has(s, r, n, i, d.key));
        lemma_row_event(log, holds[n], i);
        let e = event_at(log, holds[n], i);
        assert(s.steps[n].table[i] == log.events[e]);
        assert(holds[n](e) && is_key(
            s.missing,
            s.list,
            values_of(r.keys[n], log.events[e].row),
            d.key,
        ));
    }
    assert forall|m: int, n: int| 0 <= m < n < events.len() implies may_both(
        log,
        q,
        m,
        #[trigger] events[m],
        n,
        #[trigger] events[n],
    ) by {
        let (em, en) = (events[m], events[n]);
        if em == en {
            let row = log.events[em].row;
            assert(holds_in(log, q, m, em, d.key) && holds_in(log, q, n, en, d.key));
            lemma_has_keys(log, keys_at(q.by@, q.terms@[m]), row, d.key);
            lemma_has_keys(log, keys_at(q.by@, q.terms@[n]), row, d.key);
            if all_alike(q) {
                assert(!s.reuse);
                assert(who(s.steps[m].table[d.at[m]]) != who(s.steps[n].table[d.at[n]]));
                lemma_row_event(log, holds[m], d.at[m]);
                lemma_row_event(log, holds[n], d.at[n]);
            } else {
                lemma_unlike_fetched(log, q, m, n, row);
            }
        }
    }
}

/// Events that stand together as a sample asks are the rows of a drawn occurrence.
proof fn lemma_drawn_of(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    holds: Seq<spec_fn(int) -> bool>,
    key: Seq<Joined>,
    events: Seq<int>,
) -> (d: Drawn)
    requires
        is_read(log, q, s, r, holds),
        is_keyed_as(q, s),
        are_apart(log),
        is_sample(log, q, key, events),
    ensures
        together(s, r, d),
        d.key == key,
        occurrence_of(log, holds, d).events == events,
{
    let n_steps = s.steps.len();
    assert forall|n: int| #![trigger holds[n]] #![trigger events[n]] 0 <= n < n_steps implies {
        &&& 0 <= events[n] < log.events.len()
        &&& holds[n](events[n])
        &&& is_key(s.missing, s.list, values_of(r.keys[n], log.events[events[n]].row), key)
    } by {
        assert(holds_in(log, q, n, events[n], key));
    }
    let at = Seq::new(n_steps, |n: int| place_of_event(log, holds[n], events[n]));
    let d = Drawn { key, at };
    assert forall|n: int| 0 <= n < d.at.len() implies row_has(s, r, n, #[trigger] d.at[n], key) by {
        lemma_event_row(log, holds[n], events[n]);
        lemma_row_event(log, holds[n], d.at[n]);
    }
    assert(occurrence_of(log, holds, d).events =~= events) by {
        assert forall|n: int| 0 <= n < events.len() implies event_at(log, holds[n], d.at[n])
            == #[trigger] events[n] by {
            lemma_event_row(log, holds[n], events[n]);
        }
    }
    if !s.reuse {
        assert forall|m: int, n: int| 0 <= m < n < d.at.len() implies who(
            s.steps[m].table[#[trigger] d.at[m]],
        ) != who(s.steps[n].table[#[trigger] d.at[n]]) by {
            lemma_row_event(log, holds[m], d.at[m]);
            lemma_row_event(log, holds[n], d.at[n]);
            let (em, en) = (events[m], events[n]);
            if who(s.steps[m].table[d.at[m]]) == who(s.steps[n].table[d.at[n]]) {
                assert(log.events[em].behind != Set::<Text>::empty());
                assert(log.events[en].behind != Set::<Text>::empty());
                assert(log.events[em].behind == log.events[en].behind);
                if em != en {
                    assert(false) by {
                        if em < en {
                            assert(log.events[em].behind != log.events[en].behind);
                        } else {
                            assert(log.events[en].behind != log.events[em].behind);
                        }
                    }
                }
                let row = log.events[em].row;
                assert(may_both(log, q, m, em, n, en));
                let name = choose|name: Text| #[trigger]
                    is_fetched(log, q, m, row, name) != is_fetched(log, q, n, row, name);
                lemma_all_alike(q, m, n);
                lemma_alike_fetched(log, q, m, n, row, name);
            }
        }
    }
    d
}

/// The occurrences that are drawn.
pub(in crate::eql) open(in crate::eql) spec fn occurrences_of(
    log: Log,
    holds: Seq<spec_fn(int) -> bool>,
    of: Seq<Drawn>,
) -> Seq<Occurrence> {
    of.map_values(|d: Drawn| occurrence_of(log, holds, d))
}

/// Each occurrence that is drawn is a sample.
proof fn lemma_each_sample(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    of: Seq<Drawn>,
    holds: Seq<spec_fn(int) -> bool>,
)
    requires
        is_read(log, q, s, r, holds),
        is_keyed_as(q, s),
        are_apart(log),
        draws(s, r, of),
    ensures
        forall|a: int|
            0 <= a < of.len() ==> is_sample(
                log,
                q,
                (#[trigger] occurrences_of(log, holds, of)[a]).key,
                occurrences_of(log, holds, of)[a].events,
            ),
{
    let occ = occurrences_of(log, holds, of);
    assert forall|a: int| 0 <= a < of.len() implies is_sample(
        log,
        q,
        (#[trigger] occ[a]).key,
        occ[a].events,
    ) by {
        lemma_is_sample(log, q, s, r, holds, of[a]);
    }
}

/// Each sample has its key among those drawn.
proof fn lemma_each_found(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    of: Seq<Drawn>,
    holds: Seq<spec_fn(int) -> bool>,
)
    requires
        is_read(log, q, s, r, holds),
        is_keyed_as(q, s),
        are_apart(log),
        draws(s, r, of),
    ensures
        forall|key: Seq<Joined>, events: Seq<int>| #[trigger]
            is_sample(log, q, key, events) ==> exists|a: int|
                0 <= a < of.len() && (#[trigger] occurrences_of(log, holds, of)[a]).key == key,
{
    let occ = occurrences_of(log, holds, of);
    assert forall|key: Seq<Joined>, events: Seq<int>| #[trigger]
        is_sample(log, q, key, events) implies exists|a: int|
        0 <= a < of.len() && (#[trigger] occ[a]).key == key by {
        let d = lemma_drawn_of(log, q, s, r, holds, key, events);
        let a = choose|a: int| 0 <= a < of.len() && (#[trigger] of[a]).key == d.key;
        assert(occ[a].key == key);
    }
}

/// The rows of the occurrences are events of the log.
proof fn lemma_are_occurrences(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    of: Seq<Drawn>,
    holds: Seq<spec_fn(int) -> bool>,
)
    requires
        is_read(log, q, s, r, holds),
        draws(s, r, of),
    ensures
        are_occurrences(
            log,
            of.map_values(|d: Drawn| entries_of(s, r, d)),
            occurrences_of(log, holds, of),
        ),
{
    let occ = occurrences_of(log, holds, of);
    let found = of.map_values(|d: Drawn| entries_of(s, r, d));
    assert forall|a: int| 0 <= a < found.len() implies (#[trigger] found[a]).len()
        == occ[a].events.len() by {
        assert(together(s, r, of[a]));
    }
    assert forall|a: int, b: int| 0 <= a < found.len() && 0 <= b < found[a].len() implies 0
        <= occ[a].events[b] < log.events.len() && (#[trigger] found[a][b]).tuple
        == log.events[occ[a].events[b]] by {
        let d = of[a];
        assert(together(s, r, d));
        assert(row_has(s, r, b, d.at[b], d.key));
        lemma_row_event(log, holds[b], d.at[b]);
    }
}

/// What the occurrences of a sample in any order are: the samples that Elasticsearch finds.
pub(in crate::eql) proof fn lemma_finds_sample(
    log: Log,
    q: Sample,
    s: SequenceOf,
    r: Reading,
    of: Seq<Drawn>,
    holds: Seq<spec_fn(int) -> bool>,
)
    requires
        is_read(log, q, s, r, holds),
        is_keyed_as(q, s),
        are_apart(log),
        draws(s, r, of),
    ensures
        finds(log, q, occurrences_of(log, holds, of)),
        are_occurrences(
            log,
            of.map_values(|d: Drawn| entries_of(s, r, d)),
            occurrences_of(log, holds, of),
        ),
{
    let occ = occurrences_of(log, holds, of);
    lemma_each_sample(log, q, s, r, of, holds);
    lemma_each_found(log, q, s, r, of, holds);
    lemma_are_occurrences(log, q, s, r, of, holds);
    assert forall|a: int, b: int| 0 <= a < b < occ.len() implies (#[trigger] occ[a]).key != (
    #[trigger] occ[b]).key by {
        assert(of[a].key != of[b].key);
    }
}

} // verus!
