//! A `map` that drops columns, as the stage that takes those fields out of each event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{
    Ground, Names, ground, has_plans, lemma_table_less, lemma_table_of, table_of,
};

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, rows};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_columns_apart, lemma_own_columns};
#[cfg(verus_keep_ghost)]
use super::layouts::*;
#[cfg(verus_keep_ghost)]
use super::maps::*;
#[cfg(verus_keep_ghost)]
use super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// An event without some fields.
pub open spec fn without(e: Event, names: Seq<Text>) -> Event {
    |name: Text|
        if names.contains(name) {
            Value::Missing
        } else {
            e(name)
        }
}

/// Whether a stage may make of each event of a flow that event without these fields.
pub open spec fn takes(
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) ==> {
            let was = event_of(ground(w), s.query, s.cols, row);
            changes(ground(w), does, was, without(was, fields))
        }
}

/// The columns of some fields.
pub open spec fn dropped_columns(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|name: Text| column_of(name))
}

/// The layout behind a stage that drops some fields, one after another.
pub open spec fn drop_all(cols: Layout, names: Seq<Text>) -> Layout
    decreases names.len(),
{
    if names.len() == 0 {
        cols
    } else {
        drop_in(drop_all(cols, names.drop_last()), names.last())
    }
}

/// Whether a field can go: it is no element of an array that is one column, and not
/// that array.
pub open spec fn droppable(cols: Layout, name: Text) -> bool {
    !cols.lists.contains(column_of(name)) && array_of(cols, name) is None
}

/// Which columns that layout has.
pub proof fn lemma_drop_all(cols: Layout, names: Seq<Text>)
    ensures
        ({
            let (after, gone) = (drop_all(cols, names), dropped_columns(names));
            &&& after.lists == cols.lists
            &&& after == Layout {
                made: after.made,
                numbers: after.numbers,
                no_time: after.no_time,
                ..cols
            }
            &&& after.no_time == (cols.no_time || names.contains("@timestamp"@))
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) == (cols.numbers.contains(c) && !gone.contains(c))
            &&& forall|c: Text|
                !gone.contains(c) ==> #[trigger] after.made.contains(c) == cols.made.contains(c)
            &&& forall|n: Text| #[trigger]
                names.contains(n) ==> after.made.contains(column_of(n)) == itself(cols, n)
        }),
    decreases names.len(),
{
    if names.len() > 0 {
        let less = names.drop_last();
        let last = names.last();
        lemma_drop_all(cols, less);
        assert(names =~= less.push(last));
        assert(dropped_columns(names) =~= dropped_columns(less).push(column_of(last)));
        let (was, after) = (drop_all(cols, less), drop_all(cols, names));
        assert(after == drop_in(was, last));
        let gone = dropped_columns(names);
        assert forall|c: Text| #[trigger]
            gone.contains(c) == (dropped_columns(less).contains(c) || c == column_of(last)) by {
            lemma_pushed(dropped_columns(less), column_of(last), c);
        }
        assert forall|n: Text| #[trigger] names.contains(n) implies after.made.contains(
            column_of(n),
        ) == itself(cols, n) by {
            lemma_pushed(less, last, n);
            lemma_columns_apart(n, last);
        }
        lemma_pushed(less, last, "@timestamp"@);
    }
}

/// What a sequence has with one more at its end.
pub proof fn lemma_pushed<A>(of: Seq<A>, one: A, x: A)
    ensures
        of.push(one).contains(x) == (of.contains(x) || x == one),
{
    let all = of.push(one);
    if of.contains(x) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all[i] == x);
    }
    assert(all[of.len() as int] == one);
    if all.contains(x) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
        if i < of.len() {
            assert(of[i] == x);
        }
    }
}

/// A row without the columns of some fields is sound, and its event lacks them.
pub proof fn lemma_fields_dropped(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    names: Seq<Text>,
)
    requires
        sound(g, query, cols, row),
        forall|i: int| 0 <= i < names.len() ==> droppable(cols, #[trigger] names[i]),
        forall|c: Text|
            !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == if dropped_columns(
                names,
            ).contains(c) {
                Value::Missing
            } else {
                value_at(row, c)
            },
    ensures
        sound(g, query, drop_all(cols, names), new),
        alike(
            event_of(g, query, drop_all(cols, names), new),
            without(event_of(g, query, cols, row), names),
        ),
{
    let after = drop_all(cols, names);
    let gone = dropped_columns(names);
    lemma_drop_all(cols, names);
    lemma_seen(g, query, cols, row);
    lemma_own_columns();
    assert forall|c: Text| #[trigger] gone.contains(c) implies !own(c) by {
        let i = choose|i: int| 0 <= i < gone.len() && gone[i] == c;
        lemma_columns_apart(names[i], names[i]);
    }
    assert(seems(after, new)) by {
        assert forall|c: Text| #[trigger] after.numbers.contains(c) implies !own(c)
            && after.made.contains(c) && !after.lists.contains(c) && (numeral(one(value_at(new, c)))
            || one(value_at(new, c)) is Missing) by {
            assert(cols.numbers.contains(c));
        }
    }
    lemma_seen(g, query, after, new);
    let (was, is) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let meant = without(was, names);
    assert forall|n: Text| n.len() > 0 implies #[trigger] is(n) == #[trigger] meant(n) by {
        let c = column_of(n);
        lemma_columns_apart(n, n);
        assert(is(n) == seen(after, new, n));
        assert(was(n) == seen(cols, row, n));
        assert(array_of(after, n) == array_of(cols, n));
        lemma_at_names();
        if names.contains(n) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == n;
            assert(droppable(cols, names[i]));
            assert(gone[i] == c);
            assert(gone.contains(c));
        } else {
            assert(!gone.contains(c)) by {
                if gone.contains(c) {
                    let i = choose|i: int| 0 <= i < gone.len() && gone[i] == c;
                    lemma_columns_apart(names[i], n);
                }
            }
            if array_of(cols, n) is Some {
                let list = array_of(cols, n)->0;
                lemma_columns_apart(list, list);
                assert(!gone.contains(column_of(list))) by {
                    if gone.contains(column_of(list)) {
                        let i = choose|i: int| 0 <= i < gone.len() && gone[i] == column_of(list);
                        lemma_columns_apart(names[i], list);
                        assert(droppable(cols, names[i]));
                    }
                }
            }
        }
    }
}

/// Where no column goes, what was so is so behind a stage that changes no field.
pub proof fn lemma_drops_nothing(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        flows(j, names, s, may),
        takes(names, s, Seq::empty(), does),
    ensures
        flows(j, names, s, behind(may, each_by(does))),
{
    let later = behind(may, each_by(does));
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let last = |g: Ground, rows: Table| sits(g, s, later, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        lemma_table_of(w, j, p, at, names, first);
        let rows = table(w, p, at)->Ok_0;
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies later(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            let before = arranged(events(g, s, rows), order);
            assert(may(g, before));
            let made = Seq::new(
                before.len(),
                |i: int| choose|e: Event| #[trigger] does(g, before[i], e) && alike(e, before[i]),
            );
            assert forall|i: int| 0 <= i < before.len() implies does(
                g,
                before[i],
                #[trigger] made[i],
            ) && alike(made[i], before[i]) by {
                let row = rows[order[i]].row;
                assert(0 <= order[i] < rows.len());
                assert(fit(g, s, row));
                let was = event_of(g, s.query, s.cols, row);
                assert(before[i] == was);
                assert(without(was, Seq::empty()) =~= was);
            }
            assert(each_by(does)(g, before, made));
            assert(all_alike(made, before));
        }
    }
    reveal(table_of);
}

/// A `map` that drops the columns of some fields, and columns of the module's own that
/// no field and no order reads, is the stage that takes those fields out.
pub proof fn lemma_forget_flows(
    j: formal::Json,
    input: formal::Json,
    drop: Seq<Text>,
    names: Names,
    s: Shape,
    also: spec_fn(Ground, Record) -> bool,
    may: May,
    keys: Seq<Text>,
    fields: Seq<Text>,
    mine: Seq<Text>,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        flows(input, names, s, may),
        takes(names, s, fields, does),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, Seq::<(String, Term)>::empty(), None, drop),
        forall|c: Text| #[trigger]
            drop.contains(c) == (dropped_columns(fields).contains(c) || mine.contains(c)),
        heeds(s.by, keys),
        forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]),
        forall|i: int| 0 <= i < fields.len() ==> droppable(s.cols, #[trigger] fields[i]),
        forall|i: int|
            0 <= i < mine.len() ==> own(#[trigger] mine[i]) && !of_the_event(mine[i])
                && !keys.contains(mine[i]),
        // What else is known of a row behind it.
        forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row), also(ground(w), new)]
            has_plans(w, names) && fit(ground(w), s, row) && (forall|c: Text| #[trigger]
                value_at(new, c) == if drop.contains(c) {
                    Value::Missing
                } else {
                    value_at(row, c)
                }) ==> also(ground(w), new),
    ensures
        flows(
            j,
            names,
            Shape { cols: drop_all(s.cols, fields), also, ..s },
            behind(may, each_by(does)),
        ),
{
    let t = Shape { cols: drop_all(s.cols, fields), also, ..s };
    let of = Seq::<(String, Term)>::empty();
    let values = |q: Asked| Seq::<Value>::empty();
    let gone = dropped_columns(fields);
    assert forall|row: Record, new: Record, c: Text| #[trigger]
        is_behind(row, new, of, Seq::empty(), None, drop) implies #[trigger] value_at(new, c)
        == if drop.contains(c) {
        Value::Missing
    } else {
        value_at(row, c)
    } by {
        let set = of.map_values(|one: (String, Term)| one.0@);
        assert(set =~= Seq::empty());
        assert(value_at(new, c) == then_holds(row, set, Seq::empty(), None, drop, c));
    }
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
        has_plans(w, names) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            None,
            drop,
        ) implies fit(ground(w), t, new) && changes(
        ground(w),
        does,
        event_of(ground(w), s.query, s.cols, row),
        event_of(ground(w), t.query, t.cols, new),
    ) by {
        let g = ground(w);
        assert(is_behind(row, new, of, Seq::empty(), None, drop));
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c)
            == if gone.contains(c) {
            Value::Missing
        } else {
            value_at(row, c)
        } by {
            assert(drop.contains(c) == (gone.contains(c) || mine.contains(c)));
            if mine.contains(c) {
                let i = choose|i: int| 0 <= i < mine.len() && mine[i] == c;
                assert(own(mine[i]) && !of_the_event(mine[i]));
            }
        }
        lemma_fields_dropped(g, s.query, s.cols, row, new, fields);
        let was = event_of(g, s.query, s.cols, row);
        assert(changes(g, does, was, without(was, fields)));
        let made = choose|made: Event| #[trigger]
            does(g, was, made) && alike(made, without(was, fields));
        let is = event_of(g, t.query, t.cols, new);
        assert forall|name: Text| name.len() > 0 implies #[trigger] made(name) == #[trigger] is(
            name,
        ) by {
            assert(made(name) == without(was, fields)(name));
        }
        assert(does(g, was, made) && alike(made, is));
        assert(also(g, new));
    }
    assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
        #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
        {
            &&& has_plans(w, names)
            &&& fit(ground(w), s, a)
            &&& fit(ground(w), s, b)
            &&& is_behind(a, x, of, values(asked(ground(w), s.query, s.cols, a)), None, drop)
            &&& is_behind(b, y, of, values(asked(ground(w), s.query, s.cols, b)), None, drop)
        } implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
        assert(is_behind(a, x, of, Seq::empty(), None, drop));
        assert(is_behind(b, y, of, Seq::empty(), None, drop));
        assert forall|c: Text| #[trigger] keys.contains(c) implies value_at(x, c) == value_at(a, c)
            && value_at(y, c) == value_at(b, c) by {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
            assert(own(keys[i]));
            assert(!drop.contains(c)) by {
                if gone.contains(c) {
                    let k = choose|k: int| 0 <= k < gone.len() && gone[k] == c;
                    lemma_columns_apart(fields[k], fields[k]);
                }
                if mine.contains(c) {
                    let k = choose|k: int| 0 <= k < mine.len() && mine[k] == c;
                    assert(!keys.contains(mine[k]));
                }
            }
        }
    }
    assert(does_as(s, t, of, None, drop, names, values, does));
    lemma_mapped(j, input, of, None, drop, names, s, t, may, values, does);
}

// ---- One stage behind another
/// The stage that makes of each event what `to` does.
pub open spec fn to_each(to: spec_fn(Event) -> Event) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event| y == to(x)
}

/// What is so of a flow is so where more is allowed of it.
pub proof fn lemma_weaker(j: formal::Json, names: Names, s: Shape, may: May, more: May)
    requires
        flows(j, names, s, may),
        forall|g: Ground, a: Events| #[trigger] may(g, a) ==> more(g, a),
    ensures
        flows(j, names, s, more),
{
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let last = |g: Ground, rows: Table| sits(g, s, more, rows);
    assert forall|g: Ground, rows: Table| #[trigger] first(g, rows) implies last(g, rows) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies more(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            assert(may(g, arranged(events(g, s, rows), order)));
        }
    }
    lemma_table_less(j, names, first, last);
}

/// Two events that are alike to a third are alike.
pub proof fn lemma_alike_through(a: Event, b: Event, c: Event)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
    assert forall|name: Text| name.len() > 0 implies #[trigger] a(name) == #[trigger] c(name) by {
        assert(a(name) == b(name));
        assert(b(name) == c(name));
    }
}

/// Two stages behind each other are the one that does both, to each event.
pub proof fn lemma_then(
    may: May,
    first: spec_fn(Event) -> Event,
    does: spec_fn(Ground, Event, Event) -> bool,
    both: spec_fn(Event) -> Event,
)
    requires
        forall|g: Ground, was: Event, x: Event, y: Event|
            #![trigger does(g, x, y), first(was)]
            does(g, x, y) && alike(first(was), x) ==> alike(both(was), y),
    ensures
        forall|g: Ground, a: Events| #[trigger]
            behind(behind(may, each_by(to_each(first))), each_by(does))(g, a) ==> behind(
                may,
                each_by(to_each(both)),
            )(g, a),
{
    let one = behind(may, each_by(to_each(first)));
    assert forall|g: Ground, a: Events| #[trigger] behind(one, each_by(does))(g, a) implies behind(
        may,
        each_by(to_each(both)),
    )(g, a) by {
        let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
            one(g, b1) && #[trigger] each_by(does)(g, b1, m1) && all_alike(m1, a);
        let (b0, m0) = choose|b0: Events, m0: Events| #[trigger]
            may(g, b0) && #[trigger] each_by(to_each(first))(g, b0, m0) && all_alike(m0, b1);
        let made = Seq::new(b0.len(), |i: int| both(b0[i]));
        assert forall|i: int| 0 <= i < b0.len() implies to_each(both)(g, b0[i], #[trigger] made[i])
            && alike(made[i], a[i]) by {
            assert(to_each(first)(g, b0[i], m0[i]));
            assert(alike(m0[i], b1[i]));
            assert(does(g, b1[i], m1[i]));
            assert(alike(both(b0[i]), m1[i]));
            assert(alike(m1[i], a[i]));
            lemma_alike_through(made[i], m1[i], a[i]);
        }
        assert(each_by(to_each(both))(g, b0, made));
        assert(all_alike(made, a));
    }
}

/// What may be so may be so behind a stage that does nothing.
pub proof fn lemma_stays(may: May)
    ensures
        forall|g: Ground, a: Events| #[trigger]
            may(g, a) ==> behind(may, each_by(to_each(|e: Event| e)))(g, a),
{
    let same = |e: Event| e;
    assert forall|g: Ground, a: Events| #[trigger] may(g, a) implies behind(
        may,
        each_by(to_each(same)),
    )(g, a) by {
        assert forall|i: int| 0 <= i < a.len() implies to_each(same)(g, a[i], #[trigger] a[i]) by {}
        assert(each_by(to_each(same))(g, a, a));
        assert(all_alike(a, a));
    }
}

// ---- Renaming
/// An event with fields renamed, one pair after another.
pub open spec fn renamed_all(
    q: super::super::stages::Asked,
    e: Event,
    pairs: Seq<(Text, Text)>,
) -> Event
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        e
    } else {
        rows::rename(q, renamed_all(q, e, pairs.drop_last()), pairs.last().0, pairs.last().1)
    }
}

/// A field that no pair names keeps what it held.
proof fn lemma_unnamed(
    q: super::super::stages::Asked,
    e: Event,
    pairs: Seq<(Text, Text)>,
    name: Text,
)
    requires
        forall|i: int|
            0 <= i < pairs.len() ==> name != (#[trigger] pairs[i]).0 && name != pairs[i].1,
    ensures
        renamed_all(q, e, pairs)(name) == e(name),
    decreases pairs.len(),
{
    if pairs.len() > 0 {
        let less = pairs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies name != (#[trigger] less[i]).0 && name
            != less[i].1 by {
            assert(less[i] == pairs[i]);
        }
        lemma_unnamed(q, e, less, name);
        assert(pairs.last() == pairs[pairs.len() - 1]);
    }
}

/// Of pairs that share no name, each does to its two fields what it does alone.
proof fn lemma_apart(q: super::super::stages::Asked, e: Event, pairs: Seq<(Text, Text)>, at: int)
    requires
        rows::apart(pairs),
        0 <= at < pairs.len(),
    ensures
        ({
            let (from, to) = pairs[at];
            let (all, one) = (renamed_all(q, e, pairs), rows::rename(q, e, from, to));
            all(from) == one(from) && all(to) == one(to)
        }),
    decreases pairs.len(),
{
    let less = pairs.drop_last();
    let n = pairs.len() - 1;
    let (from, to) = pairs[at];
    let (last_from, last_to) = pairs.last();
    assert(pairs.last() == pairs[n]);
    assert(rows::apart(less)) by {
        assert forall|i: int, j: int|
            #![trigger less[i], less[j]]
            0 <= i < less.len() && 0 <= j < less.len() && i != j implies less[i].0 != less[j].0
            && less[i].0 != less[j].1 && less[i].1 != less[j].1 by {
            assert(less[i] == pairs[i] && less[j] == pairs[j]);
        }
    }
    if at == n {
        assert forall|i: int| 0 <= i < less.len() implies from != (#[trigger] less[i]).0 && from
            != less[i].1 && to != less[i].0 && to != less[i].1 by {
            assert(less[i] == pairs[i]);
            assert(pairs[n].0 != pairs[i].1);
            assert(pairs[i].0 != pairs[n].1);
        }
        lemma_unnamed(q, e, less, from);
        lemma_unnamed(q, e, less, to);
    } else {
        assert(less[at] == pairs[at]);
        lemma_apart(q, e, less, at);
        assert(pairs[at].0 != pairs[n].0);
        assert(pairs[at].0 != pairs[n].1);
        assert(pairs[n].0 != pairs[at].1);
        assert(pairs[at].1 != pairs[n].1);
    }
}

/// Renaming the pairs one after another is what `rename` of them may make of an event.
pub proof fn lemma_renames(q: super::super::stages::Asked, e: Event, pairs: Seq<(Text, Text)>)
    ensures
        rows::renames(q, e, pairs, renamed_all(q, e, pairs)),
{
    let after = renamed_all(q, e, pairs);
    assert forall|name: Text|
        (forall|i: int|
            0 <= i < pairs.len() ==> name != (#[trigger] pairs[i]).0 && name
                != pairs[i].1) implies #[trigger] after(name) == e(name) by {
        lemma_unnamed(q, e, pairs, name);
    }
    if rows::apart(pairs) {
        assert forall|i: int| 0 <= i < pairs.len() implies {
            let (from, to) = #[trigger] pairs[i];
            let moved = rows::rename(q, e, from, to);
            after(from) == moved(from) && after(to) == moved(to)
        } by {
            lemma_apart(q, e, pairs, i);
        }
    }
}

/// What a stage may make of more events it may make of those, too.
pub proof fn lemma_behind_more(may: May, more: May, does: spec_fn(Ground, Event, Event) -> bool)
    requires
        forall|g: Ground, a: Events| #[trigger] may(g, a) ==> more(g, a),
    ensures
        forall|g: Ground, a: Events| #[trigger]
            behind(may, each_by(does))(g, a) ==> behind(more, each_by(does))(g, a),
{
    assert forall|g: Ground, a: Events| #[trigger] behind(may, each_by(does))(g, a) implies behind(
        more,
        each_by(does),
    )(g, a) by {
        let (b, m) = choose|b: Events, m: Events| #[trigger]
            may(g, b) && #[trigger] each_by(does)(g, b, m) && all_alike(m, a);
        assert(more(g, b));
    }
}

/// What a stage may make of events, one that allows more may make too.
pub proof fn lemma_more_done(
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    more: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        forall|g: Ground, x: Event, y: Event| #[trigger] does(g, x, y) ==> more(g, x, y),
    ensures
        forall|g: Ground, a: Events| #[trigger]
            behind(may, each_by(does))(g, a) ==> behind(may, each_by(more))(g, a),
{
    assert forall|g: Ground, a: Events| #[trigger] behind(may, each_by(does))(g, a) implies behind(
        may,
        each_by(more),
    )(g, a) by {
        let (b, m) = choose|b: Events, m: Events| #[trigger]
            may(g, b) && #[trigger] each_by(does)(g, b, m) && all_alike(m, a);
        assert forall|i: int| 0 <= i < b.len() implies more(g, b[i], #[trigger] m[i]) by {
            assert(does(g, b[i], m[i]));
        }
        assert(each_by(more)(g, b, m));
    }
}

} // verus!
