//! What the node finds for all keys together is what the meaning finds: each occurrence once,
//! every key, in the order of their last events.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::keys::as_keys;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Shared, turn};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::end::lemma_ruled;
use super::keys::is_key_of;
use super::rows::{lemma_in_both, lemma_in_one, lemma_search_row, lemma_table_row};
use super::slots::{lemma_of_step, lemma_positive, stage_of};
use super::state::{is_begun, lemma_rows_to_all, lemma_run};
use super::step::{lemma_row_event, lemma_same_place};
use super::{at_of, events_of, is_set};
use crate::eql::meaning::sequences::{
    Machine, Occurrence, completed, finds_in, holds, is_rank, is_ruled_out, positive, promoted,
    row_of, run, started, stepped,
};
use crate::eql::meaning::steps::{Log, has_values, keys_at};
use crate::eql::mirrors::{are_occurrences, has_place, is_read_by, is_told, mirrors, stages};
use crate::told::pending::{
    Readings, all_of, each_before, found_of, gone_through, lemma_read_in_order, none_there, of_key,
    read_in_order, whole,
};

verus! {

/// What a filter keeps of two that it keeps stands as they stood.
proof fn lemma_filter_two<T>(of: Seq<T>, keep: spec_fn(T) -> bool, a: int, b: int) -> (res: (
    int,
    int,
))
    requires
        0 <= a < b < of.len(),
        keep(of[a]),
        keep(of[b]),
    ensures
        0 <= res.0 < res.1 < of.filter(keep).len(),
        of.filter(keep)[res.0] == of[a],
        of.filter(keep)[res.1] == of[b],
    decreases of.len(),
{
    reveal(Seq::filter);
    let rest = of.drop_last();
    assert(of.filter(keep) == if keep(of.last()) {
        rest.filter(keep).push(of.last())
    } else {
        rest.filter(keep)
    });
    assert(rest[a] == of[a]);
    if b < of.len() - 1 {
        assert(rest[b] == of[b]);
        lemma_filter_two(rest, keep, a, b)
    } else {
        assert(rest.filter(keep).contains(of[a])) by {
            rest.lemma_filter_contains(keep, a);
        }
        let i = choose|i: int| 0 <= i < rest.filter(keep).len() && rest.filter(keep)[i] == of[a];
        (i, rest.filter(keep).len() as int)
    }
}

/// What holds of each two in their order holds of what a filter keeps.
proof fn lemma_filter_pairs<T>(of: Seq<T>, keep: spec_fn(T) -> bool, rel: spec_fn(T, T) -> bool)
    requires
        forall|i: int, j: int| 0 <= i < j < of.len() ==> #[trigger] rel(of[i], of[j]),
    ensures
        forall|i: int, j: int|
            0 <= i < j < of.filter(keep).len() ==> #[trigger] rel(
                of.filter(keep)[i],
                of.filter(keep)[j],
            ),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rel(
            rest[i],
            rest[j],
        ) by {
            assert(rest[i] == of[i] && rest[j] == of[j]);
        }
        lemma_filter_pairs(rest, keep, rel);
        let kept = rest.filter(keep);
        assert(of.filter(keep) == if keep(of.last()) {
            kept.push(of.last())
        } else {
            kept
        });
        assert forall|i: int| 0 <= i < kept.len() implies #[trigger] rel(kept[i], of.last()) by {
            assert(kept.contains(kept[i]));
            rest.lemma_filter_contains_rev(keep, kept[i]);
            let m = choose|m: int| 0 <= m < rest.len() && rest[m] == kept[i];
            assert(rest[m] == of[m] && of.last() == of[of.len() - 1]);
            assert(rel(of[m], of[of.len() - 1]));
        }
        assert forall|i: int, j: int| 0 <= i < j < of.filter(keep).len() implies #[trigger] rel(
            of.filter(keep)[i],
            of.filter(keep)[j],
        ) by {
            if j < kept.len() {
                assert(of.filter(keep)[i] == kept[i] && of.filter(keep)[j] == kept[j]);
            } else {
                assert(of.filter(keep)[i] == kept[i] && of.filter(keep)[j] == of.last());
            }
        }
    }
}

/// A filter of what is mapped is the mapping of what the filter of the mapped keeps.
proof fn lemma_filter_map<T, U>(
    of: Seq<T>,
    map: spec_fn(T) -> U,
    keep: spec_fn(U) -> bool,
    same: spec_fn(T) -> bool,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> same(#[trigger] of[i]) == keep(map(of[i])),
    ensures
        of.map_values(map).filter(keep) == of.filter(same).map_values(map),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() == 0 {
        assert(of.map_values(map).filter(keep) =~= of.filter(same).map_values(map));
    } else {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies same(#[trigger] rest[i]) == keep(
            map(rest[i]),
        ) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_map(rest, map, keep, same);
        let mapped = of.map_values(map);
        assert(mapped.drop_last() =~= rest.map_values(map));
        assert(mapped.last() == map(of.last()));
        assert(same(of[of.len() - 1]) == keep(map(of[of.len() - 1])));
        if same(of.last()) {
            assert(rest.filter(same).push(of.last()).map_values(map) =~= rest.filter(
                same,
            ).map_values(map).push(map(of.last())));
        }
    }
}

/// What the node finds for a key is what the meaning completes for it.
proof fn lemma_one_key(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
    key: Seq<Joined>,
    values: Seq<Value>,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        found_of(found, Shared::Is(key)) == gone_through(
            x,
            r,
            of_key(read_in_order(x), Shared::Is(key)),
        ).1,
    ensures
        ({
            let of = found_of(found, Shared::Is(key));
            &&& completed(log, q, rank, values) == of.map_values(|f: Found| events_of(log, f))
            &&& forall|a: int|
                0 <= a < of.len() ==> (#[trigger] of[a]).len() == positive(q).len() && is_begun(
                    log,
                    x,
                    rank,
                    Shared::Is(key),
                    of[a],
                    rank.len() as int,
                )
            &&& forall|a: int, b: int|
                0 <= a < b < of.len() ==> at_of(log, rank, (#[trigger] of[a]).last()) < at_of(
                    log,
                    rank,
                    (#[trigger] of[b]).last(),
                )
        }),
{
    let k = Shared::Is(key);
    let n = rank.len();
    let ended = lemma_run(log, q, s, r, x, rank, key, values, n);
    lemma_rows_to_all(log, q, s, r, x, rank, k);
    let of = found_of(found, k);
    let none = |f: Found| none_there(x, r, f, x.slots.len());
    let events = |f: Found| events_of(log, f);
    let stands = |e: Seq<int>| !is_ruled_out(log, q, values, e);
    assert(of == ended.filter(none));
    let machine = run(log, q, rank, values, n);
    assert(machine.found == ended.map_values(events));
    assert forall|a: int| 0 <= a < ended.len() implies none(#[trigger] ended[a]) == stands(
        events(ended[a]),
    ) by {
        lemma_ruled(log, q, s, r, x, rank, key, values, ended[a]);
    }
    lemma_filter_map(ended, events, stands, none);
    assert(completed(log, q, rank, values) == machine.found.filter(stands));
    assert forall|a: int| 0 <= a < of.len() implies (#[trigger] of[a]).len() == positive(q).len()
        && is_begun(log, x, rank, k, of[a], n as int) by {
        assert(of.contains(of[a]));
        ended.lemma_filter_contains_rev(none, of[a]);
        let m = choose|m: int| 0 <= m < ended.len() && ended[m] == of[a];
        assert(ended[m].len() == positive(q).len());
    }
    let later = |a: Found, b: Found| at_of(log, rank, a.last()) < at_of(log, rank, b.last());
    assert forall|a: int, b: int| 0 <= a < b < ended.len() implies #[trigger] later(
        ended[a],
        ended[b],
    ) by {}
    lemma_filter_pairs(ended, none, later);
    assert forall|a: int, b: int| 0 <= a < b < of.len() implies at_of(
        log,
        rank,
        (#[trigger] of[a]).last(),
    ) < at_of(log, rank, (#[trigger] of[b]).last()) by {
        assert(later(of[a], of[b]));
    }
}

/// The key of a row that is read is the key of some values.
proof fn lemma_row_key(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    row: Entry,
) -> (values: Seq<Value>)
    requires
        is_set(log, q, s, r, x, rank),
        read_in_order(x).contains(row),
    ensures
        row.key matches Shared::Is(key) && is_key_of(log, q, key, values),
{
    lemma_read_in_order(x);
    let all = read_in_order(x);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == row;
    assert(x.tables.flatten().contains(all[i]));
    lemma_in_one(x.tables, row);
    let n = choose|n: int| 0 <= n < x.tables.len() && (#[trigger] x.tables[n]).contains(row);
    let e = lemma_table_row(log, q, s, r, x, n, row);
    let key = row.key->Is_0;
    assert(is_read_by(log, q, n, e, key));
    let values = choose|values: Seq<Value>| #[trigger]
        has_values(log, keys_at(q.by@, stages(q)[n]), row_of(log, e), values) && as_keys(values)
            == key;
    assert(has_place(log, q, n, e, values));
    values
}

/// The machine waits at each stage but the last.
proof fn lemma_waits_for(log: Log, q: Sequence, rank: Seq<int>, values: Seq<Value>, n: nat)
    ensures
        run(log, q, rank, values, n).waiting.len() == (positive(q).len() - 1) as nat,
    decreases n,
{
    if n > 0 {
        lemma_waits_for(log, q, rank, values, (n - 1) as nat);
    }
}

/// Where the meaning has completed something or holds something, the first step found the key.
proof fn lemma_began(log: Log, q: Sequence, rank: Seq<int>, values: Seq<Value>, n: nat)
    requires
        n <= rank.len(),
    ensures
        ({
            let machine = run(log, q, rank, values, n);
            (machine.found.len() > 0 || exists|j: int|
                0 <= j < machine.waiting.len() && (#[trigger] machine.waiting[j]) is Some)
                ==> exists|u: int|
                0 <= u < rank.len() && holds(log, q, 0, #[trigger] rank[u], values)
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_began(log, q, rank, values, m);
        lemma_waits_for(log, q, rank, values, m);
        let before = run(log, q, rank, values, m);
        let after = run(log, q, rank, values, n);
        let at = m as int;
        let some = |m: Machine|
            m.found.len() > 0 || exists|j: int|
                0 <= j < m.waiting.len() && (#[trigger] m.waiting[j]) is Some;
        assert(after == stepped(log, q, rank, values, before, at));
        if holds(log, q, 0, rank[at], values) {
            assert(0 <= at < rank.len() && holds(log, q, 0, rank[at], values));
        } else if some(after) {
            lemma_seen(log, q, rank, values, before, at);
        }
    }
}

/// An event that the first step does not find makes something only of what was there.
proof fn lemma_seen(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    before: Machine,
    at: int,
)
    requires
        before.waiting.len() == (positive(q).len() - 1) as nat,
        !holds(log, q, 0, rank[at], values),
        ({
            let after = stepped(log, q, rank, values, before, at);
            after.found.len() > 0 || exists|j: int|
                0 <= j < after.waiting.len() && (#[trigger] after.waiting[j]) is Some
        }),
    ensures
        before.found.len() > 0 || exists|j: int|
            0 <= j < before.waiting.len() && (#[trigger] before.waiting[j]) is Some,
{
    let after = stepped(log, q, rank, values, before, at);
    let count = positive(q).len();
    assert(started(log, q, rank, values, at) is None);
    if exists|j: int| 0 <= j < after.waiting.len() && (#[trigger] after.waiting[j]) is Some {
        let j = choose|j: int|
            0 <= j < after.waiting.len() && (#[trigger] after.waiting[j]) is Some;
        assert(after.waiting.len() == before.waiting.len());
        if j > 0 && promoted(log, q, rank, values, before.waiting, j, at) is Some {
            assert(before.waiting[j - 1] is Some);
        } else {
            assert(before.waiting[j] is Some);
        }
    } else if before.found.len() == 0 {
        let taken = promoted(log, q, rank, values, before.waiting, count - 1, at);
        assert(taken is Some);
        assert(before.waiting[count - 2] is Some);
    }
}

/// Values that complete something are the values of a key.
proof fn lemma_completed_key(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    events: Seq<int>,
)
    requires
        is_set(log, q, s, r, x, rank),
        completed(log, q, rank, values).contains(events),
    ensures
        is_key_of(log, q, as_keys(values), values),
{
    let machine = run(log, q, rank, values, rank.len());
    let stands = |e: Seq<int>| !is_ruled_out(log, q, values, e);
    machine.found.lemma_filter_contains_rev(stands, events);
    lemma_began(log, q, rank, values, rank.len());
    let u = choose|u: int| 0 <= u < rank.len() && holds(log, q, 0, #[trigger] rank[u], values);
    lemma_positive(log, q, s, r);
    assert(!crate::eql::meaning::sequences::is_refused(log, q));
    let stage = stage_of(s, 0);
    assert(positive(q)[0].by@ == stages(q)[stage].by@);
    assert(has_place(log, q, stage, rank[u], values));
}

/// An occurrence that the node finds: its rows are of one key, which some values have.
proof fn lemma_one_found(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
    a: int,
) -> (values: Seq<Value>)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        0 <= a < found.len(),
        whole(x, found[a]),
    ensures
        found[a][0].key matches Shared::Is(key) && is_key_of(log, q, key, values) && found_of(
            found,
            Shared::Is(key),
        ).contains(found[a]) && completed(log, q, rank, values).contains(events_of(log, found[a]))
            && found[a].len() == positive(q).len() && is_begun(
            log,
            x,
            rank,
            Shared::Is(key),
            found[a],
            rank.len() as int,
        ),
{
    let f = found[a];
    let k = f[0].key;
    let of = found_of(found, k);
    found.lemma_filter_contains(|g: Found| g[0].key == k, a);
    assert(of.contains(f));
    let rows = of_key(read_in_order(x), k);
    assert(of == gone_through(x, r, rows).1);
    if rows.len() == 0 {
        assert(gone_through(x, r, rows).1.len() == 0);
    }
    assert(rows.contains(rows[0]));
    read_in_order(x).lemma_filter_contains_rev(|e: Entry| e.key == k, rows[0]);
    read_in_order(x).lemma_filter_pred(|e: Entry| e.key == k, 0);
    let values = lemma_row_key(log, q, s, r, x, rank, rows[0]);
    let key = k->Is_0;
    lemma_one_key(log, q, s, r, x, rank, found, key, values);
    let i = choose|i: int| 0 <= i < of.len() && of[i] == f;
    let events = |g: Found| events_of(log, g);
    assert(of.map_values(events)[i] == events_of(log, f));
    assert(of[i].len() == positive(q).len());
    values
}

/// The occurrence that some rows of one key are.
spec fn occurrence_of(log: Log, found: Found) -> Occurrence {
    Occurrence { key: found[0].key->Is_0, events: events_of(log, found) }
}

/// The rows of each occurrence that the node finds are rows of the search, each before the next.
#[verifier::spinoff_prover]
proof fn lemma_each_rows(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
    ensures
        forall|a: int, b: int|
            0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                #[trigger] found[a][b],
            ),
        forall|a: int| 0 <= a < found.len() ==> each_before(x, #[trigger] found[a]),
{
    hide(completed);
    hide(is_told);
    hide(mirrors);
    hide(each_before);
    assert forall|a: int| 0 <= a < found.len() implies {
        &&& each_before(x, #[trigger] found[a])
        &&& forall|b: int| 0 <= b < found[a].len() ==> all_of(x).contains(#[trigger] found[a][b])
    } by {
        assert(whole(x, found[a]));
        let values = lemma_one_found(log, q, s, r, x, rank, found, a);
    }
    assert forall|a: int, b: int| 0 <= a < found.len() && 0 <= b < found[a].len() implies all_of(
        x,
    ).contains(#[trigger] found[a][b]) by {
        assert(each_before(x, found[a]));
    }
}

/// A row of an occurrence has the tuple of its event.
proof fn lemma_each_tuple(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
)
    requires
        is_set(log, q, s, r, x, rank),
        forall|a: int, b: int|
            0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                #[trigger] found[a][b],
            ),
    ensures
        are_occurrences(log, found, found.map_values(|f: Found| occurrence_of(log, f))),
{
    let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
    assert forall|a: int, b: int| 0 <= a < found.len() && 0 <= b < found[a].len() implies 0
        <= occurrences[a].events[b] < log.events.len() && (#[trigger] found[a][b]).tuple
        == log.events[occurrences[a].events[b]] by {
        assert(all_of(x).contains(found[a][b]));
        lemma_row_event(log, q, s, r, x, rank, found[a][b]);
    }
}

/// Whether the meaning completes an occurrence, under some values of its key.
spec fn is_completed(log: Log, q: Sequence, rank: Seq<int>, one: Occurrence) -> bool {
    exists|values: Seq<Value>|
        #![trigger completed(log, q, rank, values)]
        as_keys(values) == one.key && completed(log, q, rank, values).contains(one.events)
}

/// Each occurrence that the node finds is one that the meaning completes.
#[verifier::spinoff_prover]
proof fn lemma_each_completed(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
    ensures
        ({
            let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
            forall|a: int|
                0 <= a < occurrences.len() ==> is_completed(log, q, rank, #[trigger] occurrences[a])
        }),
{
    hide(completed);
    hide(is_told);
    hide(mirrors);
    hide(each_before);
    let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
    assert forall|a: int| 0 <= a < occurrences.len() implies is_completed(
        log,
        q,
        rank,
        #[trigger] occurrences[a],
    ) by {
        assert(whole(x, found[a]));
        let values = lemma_one_found(log, q, s, r, x, rank, found, a);
        assert(occurrences[a] == occurrence_of(log, found[a]));
        assert(as_keys(values) == occurrences[a].key);
        assert(occurrences[a].events == events_of(log, found[a]));
        assert(completed(log, q, rank, values).contains(occurrences[a].events));
    }
}

/// The occurrences that the node finds are in the order of their last events.
#[verifier::spinoff_prover]
proof fn lemma_in_order(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
)
    requires
        is_set(log, q, s, r, x, rank),
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
        forall|a: int, b: int|
            0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                #[trigger] found[a][b],
            ),
        forall|i: int, j: int|
            0 <= i < j < found.len() ==> turn(x.broken, (#[trigger] found[i]).last().who) <= turn(
                x.broken,
                (#[trigger] found[j]).last().who,
            ),
    ensures
        ({
            let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
            forall|a: int, b: int|
                0 <= a < b < occurrences.len() ==> rank.index_of(
                    (#[trigger] occurrences[a]).events.last(),
                ) <= rank.index_of((#[trigger] occurrences[b]).events.last())
        }),
{
    hide(mirrors);
    hide(is_told);
    let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
    assert forall|a: int, b: int| 0 <= a < b < occurrences.len() implies rank.index_of(
        (#[trigger] occurrences[a]).events.last(),
    ) <= rank.index_of((#[trigger] occurrences[b]).events.last()) by {
        assert(whole(x, found[a]) && whole(x, found[b]));
        let (one, two) = (found[a].last(), found[b].last());
        assert(found[a][found[a].len() - 1] == one && found[b][found[b].len() - 1] == two);
        assert(all_of(x).contains(one) && all_of(x).contains(two));
        lemma_order(log, q, s, r, x, rank, one, two);
        assert(occurrences[a].events.last() == super::event_of(log, one));
        assert(occurrences[b].events.last() == super::event_of(log, two));
    }
}

/// What `finds_in` asks, with the second of its parts said by a name of its own.
///
/// This is `finds_in` again, but the solver does not see it. That part is a `forall` over an
/// `exists`, triggered by `found[a]`, which stands only inside the `exists`, so nothing
/// instantiates what a proof knows of it. The statement verifies with
/// `--smt-option smt.mbqi=true`.
proof fn lemma_finds_in(log: Log, q: Sequence, rank: Seq<int>, found: Seq<Occurrence>)
    requires
        found.no_duplicates(),
        forall|a: int| 0 <= a < found.len() ==> is_completed(log, q, rank, #[trigger] found[a]),
        forall|values: Seq<Value>, events: Seq<int>| #[trigger]
            completed(log, q, rank, values).contains(events) ==> found.contains(
                Occurrence { key: as_keys(values), events },
            ),
        forall|a: int, b: int|
            0 <= a < b < found.len() ==> rank.index_of((#[trigger] found[a]).events.last())
                <= rank.index_of((#[trigger] found[b]).events.last()),
    ensures
        finds_in(log, q, rank, found),
{
    admit();
}

/// The occurrences that what the node finds are.
#[verifier::spinoff_prover]
pub proof fn lemma_finds(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
) -> (occurrences: Seq<Occurrence>)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
        forall|i: int, j: int|
            0 <= i < j < found.len() ==> turn(x.broken, (#[trigger] found[i]).last().who) <= turn(
                x.broken,
                (#[trigger] found[j]).last().who,
            ),
    ensures
        are_occurrences(log, found, occurrences),
        finds_in(log, q, rank, occurrences),
        forall|a: int, b: int|
            0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                #[trigger] found[a][b],
            ),
        forall|a: int| 0 <= a < found.len() ==> each_before(x, #[trigger] found[a]),
{
    hide(mirrors);
    hide(is_told);
    hide(completed);
    hide(is_rank);
    let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
    lemma_each_rows(log, q, s, r, x, rank, found);
    lemma_each_tuple(log, q, s, r, x, rank, found);
    lemma_each_completed(log, q, s, r, x, rank, found);
    lemma_no_twice(log, q, s, r, x, rank, found);
    assert forall|values: Seq<Value>, events: Seq<int>| #[trigger]
        completed(log, q, rank, values).contains(events) implies occurrences.contains(
        Occurrence { key: as_keys(values), events },
    ) by {
        let a = lemma_every(log, q, s, r, x, rank, found, values, events);
        assert(occurrences[a] == occurrence_of(log, found[a]));
    }
    lemma_in_order(log, q, s, r, x, rank, found);
    lemma_finds_in(log, q, rank, occurrences);
    occurrences
}

/// Of two rows the one with the later turn stands at no earlier place.
proof fn lemma_order(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    one: Entry,
    two: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        all_of(x).contains(one),
        all_of(x).contains(two),
        turn(x.broken, one.who) <= turn(x.broken, two.who),
    ensures
        at_of(log, rank, one) <= at_of(log, rank, two),
{
    if turn(x.broken, one.who) < turn(x.broken, two.who) {
        assert(super::stands_as(log, x, rank));
    } else {
        let all = all_of(x);
        let i = choose|i: int| 0 <= i < all.len() && all[i] == one;
        let j = choose|j: int| 0 <= j < all.len() && all[j] == two;
        assert(turn(x.broken, all[i].who) == turn(x.broken, all[j].who));
        lemma_same_place(log, q, s, r, x, rank, one, two);
    }
}

/// The node finds no occurrence twice.
proof fn lemma_no_twice(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
    ensures
        found.map_values(|f: Found| occurrence_of(log, f)).no_duplicates(),
{
    let occurrences = found.map_values(|f: Found| occurrence_of(log, f));
    assert forall|a: int, b: int| 0 <= a < b < found.len() implies occurrences[a]
        != occurrences[b] by {
        let values = lemma_one_found(log, q, s, r, x, rank, found, a);
        let other = lemma_one_found(log, q, s, r, x, rank, found, b);
        if occurrences[a] == occurrences[b] {
            let k = found[a][0].key;
            let key = k->Is_0;
            assert(found[b][0].key == k);
            let same = |g: Found| g[0].key == k;
            let (i, j) = lemma_filter_two(found, same, a, b);
            lemma_one_key(log, q, s, r, x, rank, found, key, values);
            let of = found_of(found, k);
            assert(at_of(log, rank, of[i].last()) < at_of(log, rank, of[j].last()));
            let (one, two) = (found[a], found[b]);
            assert(one.len() > 0 && two.len() > 0);
            assert(events_of(log, one).last() == events_of(log, two).last());
            assert(super::event_of(log, one.last()) == super::event_of(log, two.last()));
        }
    }
}

/// Whatever the meaning completes, the node finds.
proof fn lemma_every(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
    values: Seq<Value>,
    events: Seq<int>,
) -> (a: int)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
        completed(log, q, rank, values).contains(events),
    ensures
        0 <= a < found.len(),
        occurrence_of(log, found[a]) == (Occurrence { key: as_keys(values), events }),
{
    let key = as_keys(values);
    let k = Shared::Is(key);
    lemma_completed_key(log, q, s, r, x, rank, values, events);
    assert(found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1);
    lemma_one_key(log, q, s, r, x, rank, found, key, values);
    let of = found_of(found, k);
    let done = completed(log, q, rank, values);
    let i = choose|i: int| 0 <= i < done.len() && done[i] == events;
    let f = of[i];
    assert(events_of(log, f) == events);
    assert(of.contains(f));
    let same = |g: Found| g[0].key == k;
    found.lemma_filter_contains_rev(same, f);
    found.lemma_filter_pred(same, i);
    let a = choose|a: int| 0 <= a < found.len() && found[a] == f;
    a
}

} // verus!
