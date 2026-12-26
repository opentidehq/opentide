//! That the rows that fit together in the `sequence` of a correlation are the hits that occur:
//! `sequence.rs`.
//!
//! Only ghost code.
use opentide_semantics::env::{Env, Table, behind};
use opentide_semantics::function::extreme;
use opentide_semantics::keys::{as_keys, lacks};
use opentide_semantics::meaning::table;
use opentide_semantics::sequence::{Entry, SequenceOf, Shared, Who};
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Key, Record, Text, Value, key, one, place};
use opentide_semantics::words::{Edge, MissingKey, PickKind, StepTies};
use opentide_sigma::rule::Word as Named;
use vstd::prelude::*;

use super::super::super::correlated::{
    Hit, Rules, alike, choice, finds_near, holds_both_ends, in_order, is_grouped, near, occurs,
    span, together, under, when, within,
};
use super::super::are_once;
use super::super::says::{
    all_lined_up, all_prepared, by_column, is_near_each_other, is_time, rows_of, seen, time_column,
    times_of,
};
use super::node::texts_of;
use crate::form::{Duration, Value as _};
use crate::made::Reads as _;
use crate::told::sequences::{
    Reading, entry, fit, has_row, in_turn, is_plain, lemma_occurrence_ends, lemma_occurrence_reads,
    names_apart, occurrence, pair_at, pair_fits, reads_steps, rows_at, same_key, times_at, turn_at,
    values,
};

verus! {

// ---- what the node does ----
/// What a step's key term reads of a row.
pub(in super::super) open spec fn key_reading(name: Text) -> spec_fn(Record) -> Value {
    |row: Record| seen(row, by_column(name))
}

/// What a term that names a column reads of one.
pub(in super::super) open spec fn column_reading(name: Text) -> spec_fn(Record) -> Value {
    |row: Record| seen(row, name)
}

/// What the terms of the node read of the rows of `n` rules.
pub(in super::super) open spec fn readings(n: nat, names: Seq<Text>, time: Text) -> Reading {
    Reading {
        keys: Seq::new(n, |i: int| names.map_values(|f: Text| key_reading(f))),
        time: column_reading(time),
    }
}

/// Whether a sequence is that of the node, its options taken as the product takes them.
pub(in super::super) open spec fn is_taken(
    e: Env,
    s: SequenceOf,
    r: Reading,
    n: nat,
    names: Seq<Text>,
    time: Text,
    longest: int,
    ordered: bool,
) -> bool {
    &&& is_plain(s)
    &&& reads_steps(s, r)
    &&& names_apart(s)
    &&& s.steps.len() == n
    &&& s.steps[0].name == decimal(1)
    &&& r == readings(n, names, time)
    &&& s.in_order == ordered
    &&& s.reuse == (ordered ==> choice(e, "same_event"@, 2) == 1)
    &&& s.ties == if ordered && choice(e, "same_time"@, 2) != 1 {
        StepTies::Apart
    } else {
        StepTies::Together
    }
    &&& s.within == Some(Value::Duration(longest))
    &&& s.edge == Some(
        if choice(e, "edge"@, 2) == 0 {
            Edge::Stays
        } else {
            Edge::Splits
        },
    )
    &&& s.pick == if choice(e, "occurrences"@, 2) == 0 {
        PickKind::Every
    } else {
        PickKind::One
    }
    &&& s.missing == if names.len() > 0 && choice(e, "missing_key"@, 2) == 0 {
        MissingKey::Drop
    } else {
        MissingKey::Same
    }
}

// ---- where the rows of the rules stand among all of them ----
/// Where the rows of the rule at place `n` begin among those of all rules.
pub(in super::super) open spec fn off<T>(of: Seq<Seq<T>>, n: int) -> int {
    of.take(n).flatten().len() as int
}

/// The rows of one rule more.
proof fn lemma_off_step<T>(of: Seq<Seq<T>>, n: int)
    requires
        0 <= n < of.len(),
    ensures
        of.take(n + 1).flatten() == of.take(n).flatten() + of[n],
        off(of, n + 1) == off(of, n) + of[n].len(),
{
    assert(of.take(n + 1) =~= of.take(n).push(of[n]));
    of.take(n).lemma_flatten_push(of[n]);
    assert(of.take(n + 1).flatten() =~= of.take(n).flatten() + of[n]);
}

/// The row `i` of the rule at place `n` among all.
pub(in super::super) proof fn lemma_at<T>(of: Seq<Seq<T>>, n: int, i: int)
    requires
        0 <= n < of.len(),
        0 <= i < of[n].len(),
    ensures
        0 <= off(of, n) + i < of.flatten().len(),
        of.flatten()[off(of, n) + i] == of[n][i],
{
    lemma_off_step(of, n);
    let (a, b) = (of.take(n + 1), of.skip(n + 1));
    assert(of =~= a + b);
    vstd::seq_lib::lemma_flatten_concat(a, b);
    assert(of.flatten() =~= a.flatten() + b.flatten());
}

/// And each place among all is one of these.
pub(in super::super) proof fn lemma_find<T>(of: Seq<Seq<T>>, p: int) -> (found: (int, int))
    requires
        0 <= p < of.flatten().len(),
    ensures
        0 <= found.0 < of.len(),
        0 <= found.1 < of[found.0].len(),
        off(of, found.0) + found.1 == p,
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::<T>::empty());
        (0, 0)
    } else {
        let m = of.len() - 1;
        lemma_off_step(of, m);
        assert(of.take(m + 1) =~= of);
        if p < off(of, m) {
            let less = of.take(m);
            let (n, i) = lemma_find(less, p);
            assert(less.take(n) =~= of.take(n));
            (n, i)
        } else {
            (m, p - off(of, m))
        }
    }
}

/// The rules before stand before.
proof fn lemma_off_below<T>(of: Seq<Seq<T>>, m: int, n: int)
    requires
        0 <= m < n <= of.len(),
    ensures
        off(of, m) + of[m].len() <= off(of, n),
    decreases n - m,
{
    lemma_off_step(of, n - 1);
    if m < n - 1 {
        lemma_off_below(of, m, n - 1);
    }
}

/// Two that have as many rows for each rule have them at the same places.
proof fn lemma_off_alike<S, T>(a: Seq<Seq<S>>, b: Seq<Seq<T>>, n: int)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).len() == b[i].len(),
        0 <= n <= a.len(),
    ensures
        off(a, n) == off(b, n),
    decreases n,
{
    if n > 0 {
        lemma_off_alike(a, b, n - 1);
        lemma_off_step(a, n - 1);
        lemma_off_step(b, n - 1);
        assert(a[n - 1].len() == b[n - 1].len());
    } else {
        assert(a.take(0) =~= Seq::empty());
        assert(b.take(0) =~= Seq::empty());
    }
}

/// The places among all of the rows of an occurrence.
pub(in super::super) open spec fn placed(tabs: Seq<Table>, at: Seq<int>) -> Seq<int> {
    Seq::new(at.len(), |n: int| off(tabs, n) + at[n])
}

// ---- the rows that fit together are the hits that occur ----
/// What is known of the rows of the rules and of their hits, and of the sequence over them.
#[verifier::opaque]
pub(in super::super) open spec fn is_lined(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
) -> bool {
    &&& all_lined_up(e, rules, of, hits, tabs)
    &&& are_once(keys, of.group_by@)
    &&& of.rules@.len() > 0
    &&& span(of) is Some
    &&& of.kind matches Some(kind)
    &&& is_taken(
        e,
        s,
        r,
        of.rules@.len(),
        texts_of(keys),
        time_column(rules, of),
        span(of)->0,
        of.kind->0.text@ == "temporal_ordered"@,
    )
    &&& forall|n: int| 0 <= n < tabs.len() ==> (#[trigger] s.steps[n]).table == tabs[n]
}

/// The values of the key of a row.
spec fn key_of(keys: Seq<&Named>, row: Record) -> Seq<Value> {
    texts_of(keys).map_values(|f: Text| seen(row, by_column(f)))
}

/// A value that is compared is a text, or none.
proof fn lemma_alike_is(e: Env, v: Value)
    ensures
        alike(e, v) is Str || alike(e, v) is Missing,
        one(alike(e, v)) == alike(e, v),
{
}

/// Where among the names of the correlation the key at `j` stands.
spec fn at_group(of: opentide_sigma::rule::Correlation, keys: Seq<&Named>, j: int) -> int {
    choose|g: int| 0 <= g < of.group_by@.len() && of.group_by@[g] == *keys[j]
}

/// Which key the name at `g` is.
spec fn at_key(of: opentide_sigma::rule::Correlation, keys: Seq<&Named>, g: int) -> int {
    choose|j: int| 0 <= j < keys.len() && keys[j].text@ == of.group_by@[g].text@
}

/// Each key is a name of the correlation and each name a key.
proof fn lemma_indexes(of: opentide_sigma::rule::Correlation, keys: Seq<&Named>)
    requires
        are_once(keys, of.group_by@),
    ensures
        forall|j: int|
            0 <= j < keys.len() ==> 0 <= #[trigger] at_group(of, keys, j) < of.group_by@.len()
                && of.group_by@[at_group(of, keys, j)] == *keys[j],
        forall|g: int|
            0 <= g < of.group_by@.len() ==> 0 <= #[trigger] at_key(of, keys, g) < keys.len()
                && keys[at_key(of, keys, g)].text@ == of.group_by@[g].text@,
{
    assert forall|j: int| 0 <= j < keys.len() implies 0 <= #[trigger] at_group(of, keys, j)
        < of.group_by@.len() && of.group_by@[at_group(of, keys, j)] == *keys[j] by {
        assert(of.group_by@.contains(*keys[j]));
        let g = choose|g: int| 0 <= g < of.group_by@.len() && of.group_by@[g] == *keys[j];
        assert(0 <= g < of.group_by@.len() && of.group_by@[g] == *keys[j]);
    }
    assert forall|g: int| 0 <= g < of.group_by@.len() implies 0 <= #[trigger] at_key(of, keys, g)
        < keys.len() && keys[at_key(of, keys, g)].text@ == of.group_by@[g].text@ by {
        let j = choose|j: int|
            0 <= j < keys.len() && (#[trigger] keys[j]).text@ == of.group_by@[g].text@;
        assert(0 <= j < keys.len() && keys[j].text@ == of.group_by@[g].text@);
    }
}

/// Whether the columns of a row's keys are the group of a hit.
spec fn has_group(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    hit: Hit,
    row: Record,
) -> bool {
    forall|g: int|
        0 <= g < of.group_by@.len() ==> seen(row, by_column((#[trigger] of.group_by@[g]).text@))
            == alike(e, under(rules, of, of.group_by@[g], hit))
}

/// What is grouped by and what is keyed by are the same values.
proof fn lemma_key_values(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    hit: Hit,
    row: Record,
)
    requires
        are_once(keys, of.group_by@),
        has_group(e, rules, of, hit, row),
    ensures
        key_of(keys, row).len() == keys.len(),
        super::super::super::correlated::group_of(e, rules, of, hit).len() == of.group_by@.len(),
        forall|j: int|
            0 <= j < keys.len() ==> (#[trigger] key_of(keys, row)[j] is Str || key_of(
                keys,
                row,
            )[j] is Missing) && one(key_of(keys, row)[j]) == key_of(keys, row)[j],
        forall|j: int|
            0 <= j < keys.len() ==> #[trigger] key_of(keys, row)[j]
                == super::super::super::correlated::group_of(e, rules, of, hit)[at_group(
                of,
                keys,
                j,
            )],
        forall|g: int|
            0 <= g < of.group_by@.len() ==> #[trigger] super::super::super::correlated::group_of(
                e,
                rules,
                of,
                hit,
            )[g] == key_of(keys, row)[at_key(of, keys, g)],
{
    hide(alike);
    hide(under);
    lemma_indexes(of, keys);
    let group = super::super::super::correlated::group_of(e, rules, of, hit);
    let values = key_of(keys, row);
    assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] values[j] is Str
        || values[j] is Missing) && one(values[j]) == values[j] && values[j] == group[at_group(
        of,
        keys,
        j,
    )] by {
        let g = at_group(of, keys, j);
        assert(of.group_by@[g] == *keys[j]);
        assert(seen(row, by_column(of.group_by@[g].text@)) == group[g]);
        lemma_alike_is(e, under(rules, of, of.group_by@[g], hit));
    }
    assert forall|g: int| 0 <= g < of.group_by@.len() implies #[trigger] group[g] == values[at_key(
        of,
        keys,
        g,
    )] by {
        let j = at_key(of, keys, g);
        assert(keys[j].text@ == of.group_by@[g].text@);
        assert(seen(row, by_column(of.group_by@[g].text@)) == group[g]);
    }
}

/// What is known of one row.
spec fn is_row(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    n: int,
    i: int,
    hit: Hit,
    row: Record,
) -> bool {
    let x = entry(s, r, n, i);
    &&& when(e, hit) is Time
    &&& x.who == hit.who
    &&& x.at == when(e, hit)
    &&& x.place == seq![key(when(e, hit))]
    &&& x.key == Shared::Is(as_keys(key_of(keys, row)))
    &&& values(s, r, n, i) == key_of(keys, row)
    &&& has_row(s, r, n, i) == is_grouped(e, rules, of, hit)
}

/// What the lemmas about single rows take from what is lined up.
proof fn lemma_lined(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
    ensures
        are_once(keys, of.group_by@),
        span(of) is Some,
        of.rules@.len() > 0,
        hits.len() == tabs.len(),
        tabs.len() == of.rules@.len(),
        s.steps.len() == tabs.len(),
        forall|n: int| 0 <= n < tabs.len() ==> (#[trigger] s.steps[n]).table == tabs[n],
        forall|n: int| 0 <= n < hits.len() ==> (#[trigger] hits[n]).len() == tabs[n].len(),
        s.in_order == (of.kind->0.text@ == "temporal_ordered"@),
        s.reuse == (s.in_order ==> choice(e, "same_event"@, 2) == 1),
        s.ties == if s.in_order && choice(e, "same_time"@, 2) != 1 {
            StepTies::Apart
        } else {
            StepTies::Together
        },
        s.within == Some(Value::Duration(span(of)->0)),
        s.edge == Some(
            if choice(e, "edge"@, 2) == 0 {
                Edge::Stays
            } else {
                Edge::Splits
            },
        ),
        s.pick == if choice(e, "occurrences"@, 2) == 0 {
            PickKind::Every
        } else {
            PickKind::One
        },
        s.order.len() == 1,
        s.order[0].dir is Asc,
        s.missing is Drop <==> keys.len() > 0 && choice(e, "missing_key"@, 2) == 0,
        s.missing is Same || s.missing is Drop,
{
    reveal(is_lined);
    assert forall|n: int| 0 <= n < hits.len() implies (#[trigger] hits[n]).len()
        == tabs[n].len() by {
        assert(all_prepared(e, rules, of, hits[n], tabs[n]));
    }
}

/// Each row and its hit.
proof fn lemma_prepared(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    n: int,
    i: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        0 <= n < tabs.len(),
        0 <= i < tabs[n].len(),
    ensures
        hits[n].len() == tabs[n].len(),
        hits[n][i].rule == n,
        hits[n][i].who == Who::Events(tabs[n][i].behind),
        tabs[n][i].behind != Set::<Text>::empty(),
        (when(e, hits[n][i])) is Time,
        one(when(e, hits[n][i])) == when(e, hits[n][i]),
        has_group(e, rules, of, hits[n][i], tabs[n][i].row),
        seen(tabs[n][i].row, time_column(rules, of)) == when(e, hits[n][i]),
        (r.time)(tabs[n][i].row) == when(e, hits[n][i]),
        r.keys[n] == texts_of(keys).map_values(|f: Text| key_reading(f)),
        s.steps[n].table == tabs[n],
{
    reveal(is_lined);
    assert(all_prepared(e, rules, of, hits[n], tabs[n]));
    let hit = hits[n][i];
    let t = tabs[n][i];
    assert(super::super::says::prepared(e, rules, of, hit, t.row));
    assert(is_time(of, hit.first) && is_time(of, hit.last));
    assert(when(e, hit) is Time);
    assert((r.time)(t.row) == seen(t.row, time_column(rules, of)));
    assert(s.steps[n].table == tabs[n]);
}

/// Each row is its hit.
proof fn lemma_row(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    n: int,
    i: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        0 <= n < tabs.len(),
        0 <= i < tabs[n].len(),
    ensures
        hits[n].len() == tabs[n].len(),
        hits[n][i].rule == n,
        is_row(e, rules, of, keys, s, r, n, i, hits[n][i], tabs[n][i].row),
        has_group(e, rules, of, hits[n][i], tabs[n][i].row),
{
    hide(alike);
    hide(under);
    hide(has_group);
    hide(is_grouped);
    lemma_prepared(e, rules, of, keys, s, r, tabs, hits, n, i);
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    let hit = hits[n][i];
    let row = tabs[n][i].row;
    lemma_key_values(e, rules, of, keys, hit, row);
    assert(values(s, r, n, i) =~= key_of(keys, row));
    assert(crate::told::windowed::ones(values(s, r, n, i)) =~= key_of(keys, row)) by {
        assert forall|j: int| 0 <= j < keys.len() implies #[trigger] one(key_of(keys, row)[j])
            == key_of(keys, row)[j] by {
            assert(key_of(keys, row)[j] is Str || key_of(keys, row)[j] is Missing);
        }
    }
    lemma_grouped(e, rules, of, keys, hit, row);
}

/// A row has a key where its hit is in a group.
proof fn lemma_grouped(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    hit: Hit,
    row: Record,
)
    requires
        are_once(keys, of.group_by@),
        has_group(e, rules, of, hit, row),
    ensures
        is_grouped(e, rules, of, hit) <==> choice(e, "missing_key"@, 2) == 1 || !lacks(
            key_of(keys, row),
        ),
        keys.len() == 0 ==> is_grouped(e, rules, of, hit),
{
    let group = super::super::super::correlated::group_of(e, rules, of, hit);
    let values = key_of(keys, row);
    lemma_indexes(of, keys);
    lemma_key_values(e, rules, of, keys, hit, row);
    if lacks(values) {
        let j = choose|j: int| 0 <= j < values.len() && (#[trigger] values[j]) is Missing;
        assert(group[at_group(of, keys, j)] is Missing);
    }
    if exists|g: int| 0 <= g < of.group_by@.len() && (#[trigger] group[g]) is Missing {
        let g = choose|g: int| 0 <= g < of.group_by@.len() && (#[trigger] group[g]) is Missing;
        assert(values[at_key(of, keys, g)] is Missing);
    }
    if keys.len() == 0 {
        assert forall|g: int| 0 <= g < of.group_by@.len() implies !((
        #[trigger] group[g]) is Missing) by {
            assert(0 <= at_key(of, keys, g) < keys.len());
        }
    }
}

/// Texts and what is missing are the same keys where they are the same values.
proof fn lemma_as_keys(a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> (#[trigger] a[j]) is Str || a[j] is Missing,
        forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]) is Str || b[j] is Missing,
    ensures
        as_keys(a) == as_keys(b) <==> a == b,
{
    if as_keys(a) == as_keys(b) {
        assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
            assert(as_keys(a)[j] == key(a[j]));
            assert(as_keys(b)[j] == key(b[j]));
            assert(a[j] is Str || a[j] is Missing);
            assert(b[j] is Str || b[j] is Missing);
        }
        assert(a =~= b);
    }
}

/// Two rows have one key where their hits have one group.
proof fn lemma_same_group(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    a: Hit,
    x: Record,
    b: Hit,
    y: Record,
)
    requires
        are_once(keys, of.group_by@),
        has_group(e, rules, of, a, x),
        has_group(e, rules, of, b, y),
    ensures
        as_keys(key_of(keys, x)) == as_keys(key_of(keys, y))
            <==> super::super::super::correlated::group_of(e, rules, of, a)
            == super::super::super::correlated::group_of(e, rules, of, b),
{
    let ga = super::super::super::correlated::group_of(e, rules, of, a);
    let gb = super::super::super::correlated::group_of(e, rules, of, b);
    let va = key_of(keys, x);
    let vb = key_of(keys, y);
    lemma_indexes(of, keys);
    lemma_key_values(e, rules, of, keys, a, x);
    lemma_key_values(e, rules, of, keys, b, y);
    assert forall|j: int| 0 <= j < va.len() implies (#[trigger] va[j]) is Str
        || va[j] is Missing by {
        assert(key_of(keys, x)[j] == va[j]);
    }
    assert forall|j: int| 0 <= j < vb.len() implies (#[trigger] vb[j]) is Str
        || vb[j] is Missing by {
        assert(key_of(keys, y)[j] == vb[j]);
    }
    lemma_as_keys(va, vb);
    if ga == gb {
        assert forall|j: int| 0 <= j < keys.len() implies #[trigger] va[j] == vb[j] by {
            assert(va[j] == ga[at_group(of, keys, j)]);
            assert(vb[j] == gb[at_group(of, keys, j)]);
        }
        assert(va =~= vb);
    }
    if va == vb {
        assert forall|g: int| 0 <= g < of.group_by@.len() implies #[trigger] ga[g] == gb[g] by {
            assert(ga[g] == va[at_key(of, keys, g)]);
            assert(gb[g] == vb[at_key(of, keys, g)]);
        }
        assert(ga =~= gb);
    }
}

/// Two rows are near each other where their hits are within the time frame.
proof fn lemma_near(e: Env, a: Entry, b: Entry, x: Hit, y: Hit, longest: int, edge: Edge)
    requires
        (when(e, x)) is Time,
        (when(e, y)) is Time,
        a.at == when(e, x),
        b.at == when(e, y),
        edge == if choice(e, "edge"@, 2) == 0 {
            Edge::Stays
        } else {
            Edge::Splits
        },
    ensures
        opentide_semantics::sequence::near(a, b, Some(Value::Duration(longest)), Some(edge))
            == within(e, longest, x, y),
{
    let (s, t) = (a.at->Time_0, b.at->Time_0);
    assert(one(a.at) == a.at);
    assert(one(b.at) == b.at);
    assert(one(Value::Duration(longest)) == Value::Duration(longest));
    assert(opentide_semantics::keys::distance(a.at, b.at) == Some((t - s, 1int)));
    let away = opentide_semantics::keys::size((t - s, 1int));
    let apart = if s < t {
        t - s
    } else {
        s - t
    };
    assert(away == (apart, 1int));
    assert(opentide_semantics::keys::against(away, Value::Duration(longest))
        == opentide_semantics::value::numbers(apart * 1, longest * 1));
    assert(holds_both_ends(e) == (edge == Edge::Stays));
}

/// And stand in turn where their hits do.
proof fn lemma_turn(e: Env, s: SequenceOf, a: Entry, b: Entry, x: Hit, y: Hit)
    requires
        (when(e, x)) is Time,
        (when(e, y)) is Time,
        a.place == seq![key(when(e, x))],
        b.place == seq![key(when(e, y))],
        a.who == x.who,
        b.who == y.who,
        s.order.len() == 1,
        s.order[0].dir is Asc,
        s.reuse == (choice(e, "same_event"@, 2) == 1),
        s.ties == if choice(e, "same_time"@, 2) != 1 {
            StepTies::Apart
        } else {
            StepTies::Together
        },
    ensures
        in_turn(s, a, b) == in_order(e, x, y),
{
    let (t, u) = (when(e, x)->Time_0, when(e, y)->Time_0);
    reveal_with_fuel(opentide_semantics::keys::places, 2);
    assert(key(when(e, x)) == Key::Time(t));
    assert(key(when(e, y)) == Key::Time(u));
    assert(a.place[0] == Key::Time(t));
    assert(b.place[0] == Key::Time(u));
    assert(opentide_semantics::value::keys(Key::Time(t), Key::Time(u))
        == opentide_semantics::value::numbers(t, u));
    assert(opentide_semantics::keys::places(s.order, a.place, b.place, 1)
        == opentide_semantics::value::numbers(t, u));
}

/// Whether two hits may both be of one occurrence.
spec fn may_both(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    a: Hit,
    b: Hit,
) -> bool {
    &&& together(e, rules, of, a, b)
    &&& within(e, span(of)->0, a, b)
    &&& of.kind->0.text@ == "temporal_ordered"@ && a.who == b.who ==> choice(e, "same_event"@, 2)
        == 1
}

/// Two rows fit each other where their hits may.
proof fn lemma_pair(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    m: int,
    i: int,
    n: int,
    j: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        0 <= m < tabs.len(),
        0 <= i < tabs[m].len(),
        0 <= n < tabs.len(),
        0 <= j < tabs[n].len(),
        has_row(s, r, m, i),
        has_row(s, r, n, j),
    ensures
        pair_fits(s, entry(s, r, m, i), entry(s, r, n, j)) <==> may_both(
            e,
            rules,
            of,
            hits[m][i],
            hits[n][j],
        ),
{
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, m, i);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, n, j);
    let (a, b) = (entry(s, r, m, i), entry(s, r, n, j));
    let (x, y) = (hits[m][i], hits[n][j]);
    lemma_same_group(e, rules, of, keys, x, tabs[m][i].row, y, tabs[n][j].row);
    lemma_near(e, a, b, x, y, span(of)->0, s.edge->0);
}

/// And come in turn where they do.
proof fn lemma_next(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    m: int,
    i: int,
    n: int,
    j: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        of.kind->0.text@ == "temporal_ordered"@,
        0 <= m < tabs.len(),
        0 <= i < tabs[m].len(),
        0 <= n < tabs.len(),
        0 <= j < tabs[n].len(),
    ensures
        in_turn(s, entry(s, r, m, i), entry(s, r, n, j)) == in_order(e, hits[m][i], hits[n][j]),
{
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, m, i);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, n, j);
    lemma_turn(e, s, entry(s, r, m, i), entry(s, r, n, j), hits[m][i], hits[n][j]);
}

/// The hit at the place of a row is the hit of that row.
proof fn lemma_placed(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    n: int,
    i: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        0 <= n < tabs.len(),
        0 <= i < tabs[n].len(),
    ensures
        0 <= off(tabs, n) + i < hits.flatten().len(),
        hits.flatten()[off(tabs, n) + i] == hits[n][i],
        0 <= off(tabs, n) + i < tabs.flatten().len(),
        tabs.flatten()[off(tabs, n) + i] == tabs[n][i],
{
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_off_alike(hits, tabs, n);
    lemma_at(tabs, n, i);
    lemma_at(hits, n, i);
}

/// What fits together occurs.
proof fn lemma_fit_occurs(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<int>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        fit(s, r, at),
        at.len() == of.rules@.len(),
    ensures
        occurs(e, rules, of, hits.flatten(), placed(tabs, at)),
{
    let all = hits.flatten();
    let one = placed(tabs, at);
    let ordered = of.kind->0.text@ == "temporal_ordered"@;
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert forall|n: int| 0 <= n < one.len() implies 0 <= #[trigger] one[n] < all.len()
        && all[one[n]].rule == n && is_grouped(e, rules, of, all[one[n]]) by {
        assert(has_row(s, r, n, at[n]));
        assert(s.steps[n].table == tabs[n]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        lemma_row(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
    }
    assert forall|m: int, n: int| 0 <= m < n < one.len() implies {
        let (a, b) = (all[#[trigger] one[m]], all[#[trigger] one[n]]);
        &&& together(e, rules, of, a, b)
        &&& within(e, span(of)->0, a, b)
        &&& ordered && a.who == b.who ==> choice(e, "same_event"@, 2) == 1
    } by {
        assert(has_row(s, r, m, at[m]));
        assert(has_row(s, r, n, at[n]));
        assert(s.steps[m].table == tabs[m]);
        assert(s.steps[n].table == tabs[n]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, m, at[m]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        lemma_pair(e, rules, of, keys, s, r, tabs, hits, m, at[m], n, at[n]);
        assert(pair_at(s, r, at, m, n));
    }
    assert forall|n: int|
        #![trigger one[n]]
        ordered && 0 <= n && n + 1 < one.len() implies in_order(
        e,
        all[one[n]],
        all[one[n + 1]],
    ) by {
        assert(has_row(s, r, n, at[n]));
        assert(has_row(s, r, n + 1, at[n + 1]));
        assert(s.steps[n].table == tabs[n]);
        assert(s.steps[n + 1].table == tabs[n + 1]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, n + 1, at[n + 1]);
        lemma_next(e, rules, of, keys, s, r, tabs, hits, n, at[n], n + 1, at[n + 1]);
        assert(turn_at(s, r, at, n));
    }
}

/// The numbers, in the table of each step, of the rows of hits that occur.
spec fn unplaced(tabs: Seq<Table>, one: Seq<int>) -> Seq<int> {
    Seq::new(one.len(), |n: int| one[n] - off(tabs, n))
}

/// What occurs fits together.
proof fn lemma_occurs_fit(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    one: Seq<int>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        occurs(e, rules, of, hits.flatten(), one),
    ensures
        fit(s, r, unplaced(tabs, one)),
        unplaced(tabs, one).len() == of.rules@.len(),
        placed(tabs, unplaced(tabs, one)) == one,
{
    let all = hits.flatten();
    let at = unplaced(tabs, one);
    let ordered = of.kind->0.text@ == "temporal_ordered"@;
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert(placed(tabs, at) =~= one);
    assert forall|n: int| 0 <= n < at.len() implies has_row(s, r, n, #[trigger] at[n]) && 0 <= at[n]
        < tabs[n].len() && all[one[n]] == hits[n][at[n]] by {
        lemma_in_block(e, rules, of, keys, s, r, tabs, hits, one, n);
    }
    assert forall|m: int, n: int| 0 <= m < n < at.len() implies #[trigger] pair_at(
        s,
        r,
        at,
        m,
        n,
    ) by {
        assert(has_row(s, r, m, at[m]));
        assert(has_row(s, r, n, at[n]));
        lemma_pair(e, rules, of, keys, s, r, tabs, hits, m, at[m], n, at[n]);
        assert(may_both(e, rules, of, all[one[m]], all[one[n]]));
    }
    assert forall|n: int| 0 <= n && n + 1 < at.len() implies #[trigger] turn_at(s, r, at, n) by {
        if s.in_order {
            assert(has_row(s, r, n, at[n]));
            assert(has_row(s, r, n + 1, at[n + 1]));
            lemma_next(e, rules, of, keys, s, r, tabs, hits, n, at[n], n + 1, at[n + 1]);
            assert(in_order(e, all[one[n]], all[one[n + 1]]));
        }
    }
}

/// The hit of a rule in an occurrence is one of that rule's.
proof fn lemma_in_block(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    one: Seq<int>,
    n: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        occurs(e, rules, of, hits.flatten(), one),
        0 <= n < one.len(),
    ensures
        has_row(s, r, n, one[n] - off(tabs, n)),
        0 <= one[n] - off(tabs, n) < tabs[n].len(),
        hits.flatten()[one[n]] == hits[n][one[n] - off(tabs, n)],
{
    let all = hits.flatten();
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert(0 <= one[n] < all.len() && all[one[n]].rule == n && is_grouped(
        e,
        rules,
        of,
        all[one[n]],
    ));
    let (m, i) = lemma_find(hits, one[n]);
    assert(hits[m].len() == tabs[m].len());
    lemma_off_alike(hits, tabs, m);
    lemma_at(hits, m, i);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, m, i);
    assert(m == n);
    assert(s.steps[n].table == tabs[n]);
}

/// The places of the occurrences that the sequence keeps.
pub(in super::super) open spec fn places_of(tabs: Seq<Table>, at: Seq<Seq<int>>) -> Seq<Seq<int>> {
    at.map_values(|one: Seq<int>| placed(tabs, one))
}

/// What the sequence keeps, as `lemma_plain_sequence` says it.
pub(in super::super) open spec fn is_picked(s: SequenceOf, r: Reading, at: Seq<Seq<int>>) -> bool {
    &&& at.no_duplicates()
    &&& forall|i: int|
        0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len() && fit(s, r, at[i])
    &&& s.pick is Every ==> forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() ==> at.contains(one)
    &&& s.pick is One ==> forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() ==> exists|i: int|
            0 <= i < at.len() && same_key(s, r, #[trigger] at[i], one)
    &&& s.pick is One ==> forall|i: int, j: int|
        0 <= i < j < at.len() ==> !same_key(s, r, #[trigger] at[i], #[trigger] at[j])
}

/// What the sequence keeps occurs, each once.
proof fn lemma_kept_occur(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<Seq<int>>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        is_picked(s, r, at),
    ensures
        places_of(tabs, at).no_duplicates(),
        forall|i: int|
            0 <= i < places_of(tabs, at).len() ==> occurs(
                e,
                rules,
                of,
                hits.flatten(),
                #[trigger] places_of(tabs, at)[i],
            ),
{
    let all = hits.flatten();
    let found = places_of(tabs, at);
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert forall|i: int| 0 <= i < found.len() implies occurs(
        e,
        rules,
        of,
        all,
        #[trigger] found[i],
    ) by {
        assert(at[i].len() == s.steps.len() && fit(s, r, at[i]));
        lemma_fit_occurs(e, rules, of, keys, s, r, tabs, hits, at[i]);
    }
    assert forall|i: int, j: int|
        0 <= i < found.len() && 0 <= j < found.len() && i != j implies found[i] != found[j] by {
        assert(at[i] != at[j]);
        if found[i] == found[j] {
            assert(at[i].len() == s.steps.len());
            assert(at[j].len() == s.steps.len());
            assert forall|n: int| 0 <= n < at[i].len() implies at[i][n] == at[j][n] by {
                assert(placed(tabs, at[i])[n] == placed(tabs, at[j])[n]);
            }
            assert(at[i] =~= at[j]);
        }
    }
}

/// With every one, all that occur are among them.
proof fn lemma_finds_all(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<Seq<int>>,
    one: Seq<int>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        is_picked(s, r, at),
        s.pick is Every,
        occurs(e, rules, of, hits.flatten(), one),
    ensures
        places_of(tabs, at).contains(one),
{
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_occurs_fit(e, rules, of, keys, s, r, tabs, hits, one);
    let rows = unplaced(tabs, one);
    assert(at.contains(rows));
    let i = choose|i: int| 0 <= i < at.len() && at[i] == rows;
    assert(places_of(tabs, at)[i] == one);
}

/// With one for each key, one of the key of each that occurs.
proof fn lemma_finds_one(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<Seq<int>>,
    one: Seq<int>,
) -> (i: int)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        is_picked(s, r, at),
        s.pick is One,
        occurs(e, rules, of, hits.flatten(), one),
    ensures
        0 <= i < at.len(),
        together(e, rules, of, hits.flatten()[one[0]], hits.flatten()[placed(tabs, at[i])[0]]),
{
    hide(occurs);
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_occurs_fit(e, rules, of, keys, s, r, tabs, hits, one);
    let rows = unplaced(tabs, one);
    assert(fit(s, r, rows) && rows.len() == s.steps.len());
    let i = choose|i: int| 0 <= i < at.len() && same_key(s, r, #[trigger] at[i], rows);
    let kept = at[i];
    assert(kept.len() == s.steps.len() && fit(s, r, kept));
    lemma_first_keys(e, rules, of, keys, s, r, tabs, hits, rows, kept);
    assert(placed(tabs, rows)[0] == one[0]);
    i
}

/// Two that fit have one key where their first hits are of one group.
proof fn lemma_first_keys(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    a: Seq<int>,
    b: Seq<int>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        fit(s, r, a),
        fit(s, r, b),
        a.len() == s.steps.len(),
        b.len() == s.steps.len(),
    ensures
        same_key(s, r, a, b) || same_key(s, r, b, a) <==> together(
            e,
            rules,
            of,
            hits.flatten()[placed(tabs, a)[0]],
            hits.flatten()[placed(tabs, b)[0]],
        ),
        together(
            e,
            rules,
            of,
            hits.flatten()[placed(tabs, a)[0]],
            hits.flatten()[placed(tabs, b)[0]],
        ) <==> together(
            e,
            rules,
            of,
            hits.flatten()[placed(tabs, b)[0]],
            hits.flatten()[placed(tabs, a)[0]],
        ),
{
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert(has_row(s, r, 0, a[0]));
    assert(has_row(s, r, 0, b[0]));
    assert(s.steps[0].table == tabs[0]);
    lemma_placed(e, rules, of, keys, s, r, tabs, hits, 0, a[0]);
    lemma_placed(e, rules, of, keys, s, r, tabs, hits, 0, b[0]);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, 0, a[0]);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, 0, b[0]);
    lemma_same_group(
        e,
        rules,
        of,
        keys,
        hits[0][a[0]],
        tabs[0][a[0]].row,
        hits[0][b[0]],
        tabs[0][b[0]].row,
    );
    assert(placed(tabs, a)[0] == off(tabs, 0) + a[0]);
    assert(placed(tabs, b)[0] == off(tabs, 0) + b[0]);
}

/// What the sequence keeps is what the correlation finds.
proof fn lemma_finds(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<Seq<int>>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        is_picked(s, r, at),
    ensures
        finds_near(e, rules, of, hits.flatten(), places_of(tabs, at)),
{
    hide(occurs);
    hide(together);
    let all = hits.flatten();
    let found = places_of(tabs, at);
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    lemma_kept_occur(e, rules, of, keys, s, r, tabs, hits, at);
    if choice(e, "occurrences"@, 2) == 0 {
        assert forall|one: Seq<int>| #[trigger]
            occurs(e, rules, of, all, one) implies found.contains(one) by {
            lemma_finds_all(e, rules, of, keys, s, r, tabs, hits, at, one);
        }
    } else {
        assert forall|one: Seq<int>| #[trigger] occurs(e, rules, of, all, one) implies exists|
            i: int,
        |
            0 <= i < found.len() && together(
                e,
                rules,
                of,
                all[one[0]],
                all[(#[trigger] found[i])[0]],
            ) by {
            let i = lemma_finds_one(e, rules, of, keys, s, r, tabs, hits, at, one);
            assert(found[i] == placed(tabs, at[i]));
        }
        assert forall|i: int, j: int| 0 <= i < j < found.len() implies !together(
            e,
            rules,
            of,
            all[(#[trigger] found[i])[0]],
            all[(#[trigger] found[j])[0]],
        ) by {
            assert(at[i].len() == s.steps.len() && fit(s, r, at[i]));
            assert(at[j].len() == s.steps.len() && fit(s, r, at[j]));
            assert(!same_key(s, r, at[i], at[j]));
            lemma_first_keys(e, rules, of, keys, s, r, tabs, hits, at[i], at[j]);
            assert(found[i] == placed(tabs, at[i]));
            assert(found[j] == placed(tabs, at[j]));
        }
    }
}

/// What the rows of the sequence show beside what is found: what a map over it reads.
pub(in super::super) open spec fn shows(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    hits: Seq<Hit>,
    out: Table,
    found: Seq<Seq<int>>,
) -> bool {
    forall|k: int|
        0 <= k < out.len() ==> {
            let one = #[trigger] found[k];
            &&& forall|g: int|
                0 <= g < of.group_by@.len() ==> seen(
                    out[k].row,
                    "1."@ + by_column((#[trigger] of.group_by@[g]).text@),
                ) == alike(e, under(rules, of, of.group_by@[g], hits[one[0]]))
            &&& seen(out[k].row, "first"@) == extreme(times_of(e, hits, one), false)
            &&& seen(out[k].row, "last"@) == extreme(times_of(e, hits, one), true)
        }
}

/// The greatest and the least of some times are times.
proof fn lemma_extreme_time(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Time,
    ensures
        extreme(items, greatest) is Time,
    decreases items.len(),
{
    if items.len() > 1 {
        let less = items.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Time by {
            assert(less[i] == items[i]);
        }
        lemma_extreme_time(less, greatest);
        assert(items.last() == items[items.len() - 1]);
    } else {
        assert(items[0] is Time);
    }
}

/// The events and the times of one occurrence's row of the sequence.
proof fn lemma_out_times(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<int>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        fit(s, r, at),
        at.len() == of.rules@.len(),
    ensures
        ({
            let out = occurrence(s, r, at);
            let one = placed(tabs, at);
            let all = hits.flatten();
            &&& out.behind == behind(rows_of(tabs.flatten(), one))
            &&& opentide_semantics::value::in_order(out.row)
            &&& seen(out.row, "first"@) == extreme(times_of(e, all, one), false)
            &&& seen(out.row, "last"@) == extreme(times_of(e, all, one), true)
            &&& extreme(times_of(e, all, one), false) is Time
            &&& extreme(times_of(e, all, one), true) is Time
        }),
{
    let out = occurrence(s, r, at);
    let one = placed(tabs, at);
    let all = hits.flatten();
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    assert forall|n: int|
        #![trigger rows_of(tabs.flatten(), one)[n]]
        #![trigger times_of(e, all, one)[n]]
        0 <= n < at.len() implies {
        &&& rows_of(tabs.flatten(), one)[n] == rows_at(s, at)[n]
        &&& times_of(e, all, one)[n] == times_at(s, r, at)[n]
        &&& times_of(e, all, one)[n] is Time
    } by {
        assert(has_row(s, r, n, at[n]));
        assert(s.steps[n].table == tabs[n]);
        lemma_placed(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        lemma_prepared(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        lemma_row(e, rules, of, keys, s, r, tabs, hits, n, at[n]);
        assert(entry(s, r, n, at[n]).at == when(e, hits[n][at[n]]));
    }
    assert(rows_of(tabs.flatten(), one) =~= rows_at(s, at));
    assert(times_of(e, all, one) =~= times_at(s, r, at));
    lemma_extreme_time(times_of(e, all, one), false);
    lemma_extreme_time(times_of(e, all, one), true);
    lemma_occurrence_ends(s, r, at);
}

/// The keys of one occurrence's row: those of its first step's.
proof fn lemma_out_keys(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<int>,
    g: int,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        fit(s, r, at),
        at.len() == of.rules@.len(),
        0 <= g < of.group_by@.len(),
    ensures
        seen(occurrence(s, r, at).row, "1."@ + by_column(of.group_by@[g].text@)) == alike(
            e,
            under(rules, of, of.group_by@[g], hits.flatten()[placed(tabs, at)[0]]),
        ),
{
    hide(alike);
    hide(under);
    lemma_lined(e, rules, of, keys, s, r, tabs, hits);
    let c = by_column(of.group_by@[g].text@);
    lemma_first_step(e, rules, of, keys, s, r, tabs, hits);
    reveal_strlit("sigma::by::");
    reveal_strlit("1.");
    assert(c[0] == 's');
    assert(decimal(1) =~= seq!['1']);
    assert("1."@ + c =~= crate::told::sequences::of_step(s.steps[0].name, c));
    lemma_occurrence_reads(s, r, at, 0, c);
    assert(has_row(s, r, 0, at[0]));
    assert(s.steps[0].table == tabs[0]);
    lemma_placed(e, rules, of, keys, s, r, tabs, hits, 0, at[0]);
    lemma_row(e, rules, of, keys, s, r, tabs, hits, 0, at[0]);
    assert(placed(tabs, at)[0] == off(tabs, 0) + at[0]);
}

/// The first step is named 1.
proof fn lemma_first_step(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
    ensures
        names_apart(s),
        s.steps[0].name == decimal(1),
{
    reveal(is_lined);
}

/// The sequence over the tables of the rules finds what the correlation does.
pub(in super::super) proof fn lemma_found(
    e: Env,
    rules: Rules,
    of: opentide_sigma::rule::Correlation,
    keys: Seq<&Named>,
    s: SequenceOf,
    r: Reading,
    tabs: Seq<Table>,
    hits: Seq<Seq<Hit>>,
    at: Seq<Seq<int>>,
    out: Table,
)
    requires
        is_lined(e, rules, of, keys, s, r, tabs, hits),
        is_picked(s, r, at),
        out.len() == at.len(),
        forall|k: int| 0 <= k < out.len() ==> #[trigger] out[k] == occurrence(s, r, at[k]),
    ensures
        is_near_each_other(
            e,
            rules,
            of,
            false,
            tabs.flatten(),
            hits.flatten(),
            out,
            places_of(tabs, at),
        ),
        shows(e, rules, of, hits.flatten(), out, places_of(tabs, at)),
        forall|k: int|
            0 <= k < out.len() ==> {
                let one = #[trigger] places_of(tabs, at)[k];
                &&& extreme(times_of(e, hits.flatten(), one), false) is Time
                &&& extreme(times_of(e, hits.flatten(), one), true) is Time
            },
{
    let all = hits.flatten();
    let found = places_of(tabs, at);
    lemma_finds(e, rules, of, keys, s, r, tabs, hits, at);
    assert forall|k: int| 0 <= k < out.len() implies {
        let one = #[trigger] found[k];
        &&& out[k].behind == behind(rows_of(tabs.flatten(), one))
        &&& opentide_semantics::value::in_order(out[k].row)
        &&& forall|g: int|
            0 <= g < of.group_by@.len() ==> seen(
                out[k].row,
                "1."@ + by_column((#[trigger] of.group_by@[g]).text@),
            ) == alike(e, under(rules, of, of.group_by@[g], all[one[0]]))
        &&& seen(out[k].row, "first"@) == extreme(times_of(e, all, one), false)
        &&& seen(out[k].row, "last"@) == extreme(times_of(e, all, one), true)
        &&& extreme(times_of(e, all, one), false) is Time
        &&& extreme(times_of(e, all, one), true) is Time
    } by {
        assert(out[k] == occurrence(s, r, at[k]));
        assert(at[k].len() == s.steps.len() && fit(s, r, at[k]));
        lemma_out_times(e, rules, of, keys, s, r, tabs, hits, at[k]);
        assert forall|g: int| 0 <= g < of.group_by@.len() implies seen(
            out[k].row,
            "1."@ + by_column((#[trigger] of.group_by@[g]).text@),
        ) == alike(e, under(rules, of, of.group_by@[g], all[found[k][0]])) by {
            lemma_out_keys(e, rules, of, keys, s, r, tabs, hits, at[k], g);
        }
    }
}

} // verus!
