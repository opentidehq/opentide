//! The group of `selfJoin()`: where every event has each field of the key, what `groupBy()`
//! with `collect()` or `selectLast()` gives of them, and as many rows as the node writes, is
//! what [`grouped`](super::super::stages::joins::grouped) says
//! ([`lemma_group_by_grouped`]). So the stage of the node, which is proved as a `groupBy()`,
//! is the grouping of `selfJoin()` ([`lemma_collated`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{self, at_places};
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{
    both_have, every_key, first_with, group_row, grouped, keyed, keys_meet, no_better, read_of,
    takes, under_key,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{Reading, alone, as_function};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::calls::then;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{kept_row, key_rows};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked, Event, Events, in_any_order, same, there};
#[cfg(verus_keep_ghost)]
use super::aggregates::general_meant::as_many;
#[cfg(verus_keep_ghost)]
use super::aggregates::groups::lemma_parts;
#[cfg(verus_keep_ghost)]
use super::{May, Stage, alike, all_alike, behind};

verus! {

/// The row that the embedded `groupBy()` gives for a key, as a function of a group: one row.
pub open spec fn keeping(kept: Seq<Text>, collect: bool) -> Reading {
    Reading {
        gives: |q: Asked, events: Events, rows: Events|
            rows.len() == 1 && if collect {
                aggregates::collect(
                    q,
                    events,
                    kept,
                    aggregates::collect_limit_default(),
                    aggregates::separator_default(),
                    true,
                    rows,
                )
            } else {
                aggregates::select_last(q, events, kept, rows)
            },
        columns: Seq::empty(),
    }
}

/// Every event has each field of the key.
pub open spec fn all_keyed(events: Events, fields: Seq<Text>) -> bool {
    forall|k: int| 0 <= k < events.len() ==> keyed(#[trigger] events[k], fields)
}

/// What a node over events with their keys may give: the grouping of `selfJoin()`.
pub open spec fn key_reading(
    fields: Seq<Text>,
    limit: nat,
    kept: Seq<Text>,
    collect: bool,
) -> Reading {
    Reading {
        gives: |q: Asked, before: Events, after: Events|
            all_keyed(before, fields) ==> grouped(
                before,
                fields,
                limit,
                |events: Events, row: Event| kept_row(q, events, kept, collect, row),
                after,
            ),
        columns: Seq::empty(),
    }
}

/// The first place that a predicate holds at.
proof fn lemma_least(p: spec_fn(int) -> bool, k: int) -> (j: int)
    requires
        0 <= k,
        p(k),
    ensures
        0 <= j <= k,
        p(j),
        forall|i: int| 0 <= i < j ==> !#[trigger] p(i),
    decreases k,
{
    if exists|i: int| 0 <= i < k && #[trigger] p(i) {
        let i = choose|i: int| 0 <= i < k && #[trigger] p(i);
        lemma_least(p, i)
    } else {
        k
    }
}

/// Where distinct numbers of `of` are as many as the numbers of `all`, each of `all` is one.
proof fn lemma_as_many_of(of: Seq<int>, all: Seq<int>, j: int)
    requires
        of.no_duplicates(),
        all.no_duplicates(),
        of.len() == all.len(),
        forall|i: int| 0 <= i < of.len() ==> all.contains(#[trigger] of[i]),
        all.contains(j),
    ensures
        of.contains(j),
{
    of.unique_seq_to_set();
    all.unique_seq_to_set();
    let (a, b) = (of.to_set(), all.to_set());
    assert forall|x: int| a.contains(x) implies b.contains(x) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all.contains(of[i]));
    }
    vstd::set_lib::lemma_subset_equality(a, b);
    assert(b.contains(j));
}

/// Each group of keyed events has one row of the function, and that is its row.
proof fn lemma_one_row_each(
    q: Asked,
    inputs: Seq<Events>,
    labels: Seq<Event>,
    kept: Seq<Text>,
    collect: bool,
    given: Seq<Events>,
    parts: Seq<Events>,
    after: Events,
)
    requires
        aggregates::group_rows(
            inputs,
            labels,
            as_function(q, keeping(kept, collect)),
            given,
            parts,
        ),
        after == parts.flatten(),
    ensures
        after.len() == inputs.len(),
        given.len() == inputs.len(),
        labels.len() == inputs.len(),
        forall|g: int|
            0 <= g < inputs.len() ==> kept_row(
                q,
                inputs[g],
                kept,
                collect,
                (#[trigger] given[g])[0],
            ) && aggregates::combined(seq![labels[g], given[g][0]], after[g]),
{
    let of = as_function(q, keeping(kept, collect));
    let n = inputs.len();
    assert forall|g: int| 0 <= g < n implies (#[trigger] given[g]).len() == 1 && kept_row(
        q,
        inputs[g],
        kept,
        collect,
        given[g][0],
    ) && parts[g].len() == 1 && aggregates::combined(seq![labels[g], given[g][0]], parts[g][0]) by {
        assert(aggregates::gives(of, inputs[g], given[g]));
        assert(aggregates::labelled(labels[g], given[g], parts[g]));
        assert(aggregates::filled(given[g]) == given[g]);
        let part = parts[g][0];
        let rows = given[g];
        assert(rows =~= seq![rows[0]]);
        assert(kept_row(q, inputs[g], kept, collect, rows[0]));
    }
    let rows = Seq::new(n, |g: int| parts[g][0]);
    assert(after =~= rows) by {
        lemma_parts(rows);
        assert(parts =~= Seq::new(rows.len(), |g: int| seq![rows[g]])) by {
            assert forall|g: int| 0 <= g < n implies #[trigger] parts[g] =~= seq![rows[g]] by {
                assert(given[g].len() == 1);
            }
        }
    }
    assert forall|g: int| 0 <= g < n implies kept_row(
        q,
        inputs[g],
        kept,
        collect,
        (#[trigger] given[g])[0],
    ) && aggregates::combined(seq![labels[g], given[g][0]], after[g]) by {
        assert(after[g] == parts[g][0]);
    }
}

/// Events that have the same text in every field of the key, which they have.
proof fn lemma_same_meet(before: Events, fields: Seq<Text>, a: int, b: int)
    requires
        0 <= a < before.len(),
        0 <= b < before.len(),
        all_keyed(before, fields),
    ensures
        keys_meet(before[a], fields, before[b], fields) == aggregates::same_keys(
            before[a],
            before[b],
            fields,
        ),
{
    assert(keyed(before[a], fields) && keyed(before[b], fields));
    if aggregates::same_keys(before[a], before[b], fields) {
        assert forall|f: int| 0 <= f < fields.len() implies both_have(
            before[a](#[trigger] fields[f]),
            before[b](fields[f]),
        ) by {
            assert(there(before[a](fields[f])));
            assert(there(before[b](fields[f])));
        }
    }
    if keys_meet(before[a], fields, before[b], fields) {
        assert forall|f: int| 0 <= f < fields.len() implies same(
            before[a](#[trigger] fields[f]),
            before[b](fields[f]),
        ) by {
            assert(both_have(before[a](fields[f]), before[b](fields[f])));
        }
    }
}

/// "Same keys" goes both ways and on.
proof fn lemma_same_chain(a: Event, b: Event, c: Event, fields: Seq<Text>)
    requires
        aggregates::same_keys(a, c, fields),
        aggregates::same_keys(b, c, fields),
    ensures
        aggregates::same_keys(a, b, fields),
{
    assert forall|f: int| 0 <= f < fields.len() implies same(
        a(#[trigger] fields[f]),
        b(fields[f]),
    ) by {
        assert(same(a(fields[f]), c(fields[f])));
        assert(same(b(fields[f]), c(fields[f])));
    }
}

/// The first event with the key of the event at `k`.
proof fn lemma_first_with(before: Events, fields: Seq<Text>, k: int) -> (j: int)
    requires
        0 <= k < before.len(),
        all_keyed(before, fields),
    ensures
        0 <= j <= k,
        first_with(before, fields)(j),
        aggregates::same_keys(before[j], before[k], fields),
{
    let like = |i: int|
        0 <= i < before.len() && aggregates::same_keys(before[i], before[k], fields);
    assert(like(k));
    let j = lemma_least(like, k);
    assert(keyed(before[j], fields));
    assert forall|i: int| 0 <= i < j implies !keys_meet(
        #[trigger] before[i],
        fields,
        before[j],
        fields,
    ) by {
        if keys_meet(before[i], fields, before[j], fields) {
            lemma_same_meet(before, fields, i, j);
            lemma_same_chain(before[i], before[k], before[j], fields);
            assert(like(i));
        }
    }
    j
}

/// The first event of each group's key, each of another.
proof fn lemma_group_firsts(before: Events, fields: Seq<Text>, groups: Seq<Seq<int>>) -> (at: Seq<
    int,
>)
    requires
        all_keyed(before, fields),
        aggregates::grouping(before, aggregates::by_fields(fields), groups),
    ensures
        at.len() == groups.len(),
        at.no_duplicates(),
        forall|g: int|
            0 <= g < at.len() ==> 0 <= #[trigger] at[g] < before.len() && first_with(
                before,
                fields,
            )(at[g]) && aggregates::same_keys(before[at[g]], before[groups[g][0]], fields),
{
    let picked = |g: int, j: int|
        0 <= j < before.len() && first_with(before, fields)(j) && aggregates::same_keys(
            before[j],
            before[groups[g][0]],
            fields,
        );
    assert forall|g: int| #![trigger groups[g]] 0 <= g < groups.len() implies exists|j: int|
     #[trigger]
        picked(g, j) by {
        assert(groups[g].len() > 0 && aggregates::places(groups[g], before.len()));
        assert(0 <= groups[g][0] < before.len());
        let head = groups[g][0];
        let j = lemma_first_with(before, fields, head);
        assert(aggregates::same_keys(before[j], before[head], fields));
        assert(picked(g, j));
        assert(exists|x: int| #[trigger] picked(g, x));
    }
    let at = Seq::new(groups.len(), |g: int| choose|j: int| #[trigger] picked(g, j));
    assert forall|g: int| 0 <= g < at.len() implies picked(g, #[trigger] at[g]) by {
        assert(groups[g].len() > 0);
        assert(exists|j: int| #[trigger] picked(g, j));
    }
    assert forall|g: int, h: int| 0 <= g < at.len() && 0 <= h < at.len() && g != h implies at[g]
        != at[h] by {
        if at[g] == at[h] {
            let (a, b) = if g < h {
                (g, h)
            } else {
                (h, g)
            };
            assert(picked(a, at[a]) && picked(b, at[b]));
            assert(aggregates::same_keys(before[groups[a][0]], before[groups[b][0]], fields)) by {
                assert forall|f: int| 0 <= f < fields.len() implies same(
                    before[groups[a][0]](#[trigger] fields[f]),
                    before[groups[b][0]](fields[f]),
                ) by {
                    assert(same(before[at[a]](fields[f]), before[groups[a][0]](fields[f])));
                    assert(same(before[at[b]](fields[f]), before[groups[b][0]](fields[f])));
                }
            }
            assert(!(aggregates::by_fields(fields))(before[groups[a][0]], before[groups[b][0]]));
        }
    }
    assert forall|g: int| 0 <= g < at.len() implies 0 <= #[trigger] at[g] < before.len()
        && first_with(before, fields)(at[g]) && aggregates::same_keys(
        before[at[g]],
        before[groups[g][0]],
        fields,
    ) by {
        assert(picked(g, at[g]));
    }
    at
}

/// As many first events, each of another key, as the node writes rows are the keys that
/// the limit takes.
proof fn lemma_keys_taken(before: Events, fields: Seq<Text>, limit: nat, at: Seq<int>)
    requires
        all_keyed(before, fields),
        as_many(before, fields, limit, at.len()),
        at.no_duplicates(),
        forall|g: int|
            0 <= g < at.len() ==> 0 <= #[trigger] at[g] < before.len() && first_with(
                before,
                fields,
            )(at[g]),
    ensures
        takes(at, before.len(), first_with(before, fields), no_better(), limit),
{
    let first = first_with(before, fields);
    let every = choose|every: Seq<int>|
        #![trigger every.len()]
        takes(every, before.len(), first, no_better(), limit) && every.len() == at.len();
    assert forall|j: int|
        0 <= j < before.len() && #[trigger] first(j) && !at.contains(j) implies at.len()
        == limit by {
        if at.len() != limit {
            assert(every.contains(j));
            assert(every.no_duplicates()) by {
                assert forall|a: int, b: int|
                    0 <= a < every.len() && 0 <= b < every.len() && a != b implies every[a]
                    != every[b] by {
                    if a < b {
                        assert(every[a] != every[b]);
                    } else {
                        assert(every[b] != every[a]);
                    }
                }
            }
            assert forall|i: int| 0 <= i < at.len() implies every.contains(#[trigger] at[i]) by {
                assert(first(at[i]));
            }
            lemma_as_many_of(at, every, j);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < at.len() && 0 <= j < before.len() && first(j) && !at.contains(
            j,
        ) implies !#[trigger] no_better()(j, at[i]) by {}
}

/// Where every key has its row and there are no more rows than the limit, the keys are
/// as many as it allows.
proof fn lemma_keys_fit(before: Events, fields: Seq<Text>, limit: nat, at: Seq<int>)
    requires
        all_keyed(before, fields),
        every_key(before, fields, at),
        at.len() <= limit,
        forall|g: int| 0 <= g < at.len() ==> 0 <= #[trigger] at[g] < before.len(),
    ensures
        aggregates::fits(before, fields, limit),
{
    let kinds = at.map_values(|j: int| before[j]);
    assert forall|k: int| 0 <= k < before.len() implies aggregates::of_a_kind(
        #[trigger] before[k],
        fields,
        kinds,
    ) by {
        let j = lemma_first_with(before, fields, k);
        assert(first_with(before, fields)(j));
        assert(at.contains(j));
        let r = choose|r: int| 0 <= r < at.len() && at[r] == j;
        assert(kinds[r] == before[j]);
        assert forall|f: int| 0 <= f < fields.len() implies same(
            before[k](#[trigger] fields[f]),
            kinds[r](fields[f]),
        ) by {
            assert(same(before[j](fields[f]), before[k](fields[f])));
        }
        assert(aggregates::same_keys(before[k], kinds[r], fields));
    }
    assert(aggregates::all_of_kinds(before, fields, kinds));
}

/// The places of a group are places of events that have its key, each once, and all of
/// them where the groups are all that there are.
#[verifier::spinoff_prover]
proof fn lemma_group_read(
    before: Events,
    fields: Seq<Text>,
    groups: Seq<Seq<int>>,
    g: int,
    mine: int,
    whole: bool,
)
    requires
        all_keyed(before, fields),
        aggregates::grouping(before, aggregates::by_fields(fields), groups),
        whole ==> aggregates::complete(before, groups),
        0 <= g < groups.len(),
        0 <= mine < before.len(),
        aggregates::same_keys(before[mine], before[groups[g][0]], fields),
    ensures
        read_of(before, fields, before[mine], whole, groups[g]),
{
    let read = groups[g];
    let head = groups[g][0];
    assert(groups[g].len() > 0 && aggregates::places(read, before.len()));
    assert(0 <= head < before.len());
    assert forall|i: int| 0 <= i < read.len() implies 0 <= #[trigger] read[i] < before.len()
        && keys_meet(before[mine], fields, before[read[i]], fields) by {
        let k = read[i];
        assert((aggregates::by_fields(fields))(before[groups[g][i]], before[groups[g][0]]));
        lemma_same_chain(before[mine], before[k], before[head], fields);
        lemma_same_meet(before, fields, mine, k);
    }
    assert(read.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < read.len() && 0 <= b < read.len() && a != b implies read[a] != read[b] by {
            if a < b {
                assert(read[a] < read[b]);
            } else {
                assert(read[b] < read[a]);
            }
        }
    }
    if whole {
        assert forall|k: int|
            0 <= k < before.len() && keys_meet(
                before[mine],
                fields,
                #[trigger] before[k],
                fields,
            ) implies read.contains(k) by {
            assert(aggregates::in_a_group(groups, k));
            let h = choose|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).contains(k);
            let i = choose|i: int| 0 <= i < groups[h].len() && groups[h][i] == k;
            if h != g {
                assert(groups[h].len() > 0 && aggregates::places(groups[h], before.len()));
                let other = groups[h][0];
                assert(0 <= other < before.len());
                assert((aggregates::by_fields(fields))(before[groups[h][i]], before[groups[h][0]]));
                lemma_same_meet(before, fields, mine, k);
                assert(aggregates::same_keys(before[head], before[other], fields)) by {
                    assert forall|f: int| 0 <= f < fields.len() implies same(
                        before[head](#[trigger] fields[f]),
                        before[other](fields[f]),
                    ) by {
                        assert(same(before[mine](fields[f]), before[k](fields[f])));
                        assert(same(before[mine](fields[f]), before[head](fields[f])));
                        assert(same(before[k](fields[f]), before[other](fields[f])));
                    }
                }
                if g < h {
                    assert(!(aggregates::by_fields(fields))(
                        before[groups[g][0]],
                        before[groups[h][0]],
                    ));
                } else {
                    assert(!(aggregates::by_fields(fields))(
                        before[groups[h][0]],
                        before[groups[g][0]],
                    ));
                }
            }
        }
    }
}

/// The row that `groupBy()` labels is the row of its key.
proof fn lemma_labelled_row(
    fields: Seq<Text>,
    label: Event,
    made: Event,
    head: Event,
    mine: Event,
    row: Event,
)
    requires
        aggregates::combined(seq![label, made], row),
        aggregates::key_row(label, head, fields),
        aggregates::same_keys(mine, head, fields),
        keyed(mine, fields),
    ensures
        under_key(row, made, mine, fields),
{
    let both = seq![label, made];
    assert forall|name: Text|
        if fields.contains(name) {
            same(#[trigger] row(name), mine(name))
        } else {
            row(name) == made(name)
        } by {
        assert(both[0] == label && both[1] == made);
        if fields.contains(name) {
            let f = choose|f: int| 0 <= f < fields.len() && fields[f] == name;
            assert(same(label(name), head(name)));
            assert(same(mine(fields[f]), head(fields[f])));
            assert(there(mine(fields[f])));
            assert(there(both[0](name)));
        } else {
            assert(!there(label(name)));
            if there(row(name)) {
                let i = choose|i: int|
                    0 <= i < both.len() && row(name) == (#[trigger] both[i])(name);
                assert(i == 1);
            } else if there(made(name)) {
                assert(there(both[1](name)));
            }
        }
    }
}

/// What `groupBy()` gives of events that all have their keys, with as many rows as there
/// are keys, up to the limit, is what the grouping of `selfJoin()` says.
#[verifier::spinoff_prover]
pub proof fn lemma_group_by_grouped(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    kept: Seq<Text>,
    collect: bool,
    after: Events,
)
    requires
        fields.len() > 0,
        all_keyed(before, fields),
        aggregates::group_by(
            q,
            before,
            fields,
            as_function(q, keeping(kept, collect)),
            limit,
            after,
        ),
        as_many(before, fields, limit, after.len()),
    ensures
        grouped(
            before,
            fields,
            limit,
            |events: Events, row: Event| kept_row(q, events, kept, collect, row),
            after,
        ),
{
    let of = as_function(q, keeping(kept, collect));
    let aggregate = |events: Events, row: Event| kept_row(q, events, kept, collect, row);
    let (groups, labels) = choose|groups: Seq<Seq<int>>, labels: Seq<Event>|
        #![trigger aggregates::grouped(before, fields, limit, groups, labels)]
        aggregates::grouped(before, fields, limit, groups, labels) && aggregates::per_group(
            groups.map_values(|s: Seq<int>| at_places(before, s)),
            labels,
            of,
            after,
        );
    let inputs = groups.map_values(|s: Seq<int>| at_places(before, s));
    let (given, parts) = choose|given: Seq<Events>, parts: Seq<Events>| #[trigger]
        aggregates::group_rows(inputs, labels, of, given, parts) && after == parts.flatten();
    lemma_one_row_each(q, inputs, labels, kept, collect, given, parts, after);
    let at = lemma_group_firsts(before, fields, groups);
    lemma_keys_taken(before, fields, limit, at);
    let whole = every_key(before, fields, at);
    if whole {
        assert(at.len() <= limit);
        lemma_keys_fit(before, fields, limit, at);
        assert(aggregates::complete(before, groups));
    }
    assert forall|g: int| 0 <= g < at.len() implies group_row(
        before,
        fields,
        before[at[g]],
        whole,
        aggregate,
        #[trigger] after[g],
    ) by {
        let read = groups[g];
        let made = given[g][0];
        assert(0 <= at[g] < before.len());
        lemma_group_read(before, fields, groups, g, at[g], whole);
        assert(inputs[g] == at_places(before, read));
        assert(aggregate(at_places(before, read), made));
        assert(aggregates::key_row(labels[g], before[groups[g][0]], fields));
        assert(keyed(before[at[g]], fields));
        lemma_labelled_row(fields, labels[g], made, before[groups[g][0]], before[at[g]], after[g]);
    }
    assert(grouped(before, fields, limit, aggregate, after));
}

/// One stage behind another is behind both at once.
pub proof fn lemma_behind_both(may: May, a: Stage, b: Stage)
    ensures
        forall|g: super::super::super::told::plans::Ground, after: Events| #[trigger]
            behind(behind(may, a), b)(g, after) ==> behind(may, then(a, b))(g, after),
{
    assert forall|g: super::super::super::told::plans::Ground, after: Events| #[trigger]
        behind(behind(may, a), b)(g, after) implies behind(may, then(a, b))(g, after) by {
        let (before, made) = choose|before: Events, made: Events| #[trigger]
            behind(may, a)(g, before) && #[trigger] b(g, before, made) && all_alike(made, after);
        let (start, mid) = choose|start: Events, mid: Events| #[trigger]
            may(g, start) && #[trigger] a(g, start, mid) && all_alike(mid, before);
        assert(then(a, b)(g, start, made));
    }
}

/// An event alike to one with its key has it.
proof fn lemma_alike_keyed(a: Events, b: Events, fields: Seq<Text>)
    requires
        all_keyed(a, fields),
        all_alike(a, b),
        forall|f: int| 0 <= f < fields.len() ==> (#[trigger] fields[f]).len() > 0,
    ensures
        all_keyed(b, fields),
{
    assert forall|k: int| 0 <= k < b.len() implies keyed(#[trigger] b[k], fields) by {
        assert(keyed(a[k], fields));
        assert(alike(a[k], b[k]));
        assert forall|f: int| 0 <= f < fields.len() implies there(b[k](#[trigger] fields[f])) by {
            assert(there(a[k](fields[f])));
        }
    }
}

/// A node that gives what [`key_reading`] says of events that all have their keys is the
/// grouping of `selfJoin()`, behind a stage that keeps only such events.
#[verifier::spinoff_prover]
pub proof fn lemma_collated(
    may: May,
    kept_by_key: Stage,
    fields: Seq<Text>,
    limit: nat,
    kept: Seq<Text>,
    collect: bool,
)
    requires
        forall|f: int| 0 <= f < fields.len() ==> (#[trigger] fields[f]).len() > 0,
        forall|g: super::super::super::told::plans::Ground, before: Events, after: Events|
         #[trigger]
            kept_by_key(g, before, after) ==> all_keyed(after, fields),
    ensures
        forall|g: super::super::super::told::plans::Ground, after: Events| #[trigger]
            behind(behind(may, kept_by_key), alone(key_reading(fields, limit, kept, collect)))(
                g,
                after,
            ) ==> behind(may, then(kept_by_key, key_rows(fields, limit, kept, collect)))(g, after),
{
    let reading = key_reading(fields, limit, kept, collect);
    let rows = key_rows(fields, limit, kept, collect);
    let first = behind(may, kept_by_key);
    assert forall|g: super::super::super::told::plans::Ground, after: Events| #[trigger]
        behind(first, alone(reading))(g, after) implies behind(may, then(kept_by_key, rows))(
        g,
        after,
    ) by {
        let (before, made) = choose|before: Events, made: Events| #[trigger]
            first(g, before) && #[trigger] alone(reading)(g, before, made) && all_alike(
                made,
                after,
            );
        let (start, mid) = choose|start: Events, mid: Events| #[trigger]
            may(g, start) && #[trigger] kept_by_key(g, start, mid) && all_alike(mid, before);
        let read = choose|read: Events| #[trigger]
            in_any_order(before, read) && (reading.gives)(rows_asked(g), read, made);
        lemma_alike_keyed(mid, before, fields);
        assert(all_keyed(read, fields)) by {
            let order = choose|order: Seq<int>|
                #![trigger opentide_semantics::env::is_order(order, before.len())]
                opentide_semantics::env::is_order(order, before.len()) && read =~= order.map_values(
                    |i: int| before[i],
                );
            assert forall|k: int| 0 <= k < read.len() implies keyed(#[trigger] read[k], fields) by {
                assert(0 <= order[k] < before.len());
                assert(keyed(before[order[k]], fields));
            }
        }
        assert(rows(g, before, made)) by {
            assert(in_any_order(before, read));
        }
        assert(then(kept_by_key, rows)(g, start, made));
    }
}

} // verus!
