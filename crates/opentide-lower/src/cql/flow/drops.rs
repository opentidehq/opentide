//! A `map` that drops columns, as the stage that takes those fields out of each event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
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
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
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

/// The stage that takes these fields out of each event.
pub open spec fn drops(names: Seq<Text>) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event| y == without(x, names)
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

/// Where nothing goes, what was so is so behind the stage.
pub proof fn lemma_drops_nothing(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    fields: Seq<Text>,
)
    requires
        flows(j, names, s, may),
        fields.len() == 0,
    ensures
        flows(j, names, s, behind(may, each_by(drops(fields)))),
{
    let later = behind(may, each_by(drops(fields)));
    assert forall|g: Ground, x: Events| #[trigger] may(g, x) implies later(g, x) by {
        let same = |a: Event, b: Event| drops(fields)(g, a, b);
        assert forall|i: int| 0 <= i < x.len() implies same(x[i], #[trigger] x[i]) by {
            assert(without(x[i], fields) =~= x[i]);
        }
        assert(each_by(drops(fields))(g, x, x));
        assert(all_alike(x, x));
    }
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let last = |g: Ground, rows: Table| sits(g, s, later, rows);
    assert forall|g: Ground, rows: Table| #[trigger] first(g, rows) implies last(g, rows) by {}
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
)
    requires
        flows(input, names, s, may),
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
            behind(may, each_by(drops(fields))),
        ),
{
    let t = Shape { cols: drop_all(s.cols, fields), also, ..s };
    let of = Seq::<(String, Term)>::empty();
    let values = |q: Asked| Seq::<Value>::empty();
    let does = drops(fields);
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
        assert(does(g, was, without(was, fields)));
        assert(alike(without(was, fields), event_of(g, t.query, t.cols, new)));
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

} // verus!
