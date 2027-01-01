//! The three nodes of `split()` of an array that is one column: a `map` that puts the
//! elements in a column of the module's own, an `expand` of it, and a `map` that puts the
//! element and its place in their fields. [`lemma_pieces_flow`] is the flow behind the
//! first, [`lemma_split_column`] that behind all three.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_left, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{fits_name, names_it, staying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::longest;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column, holds, listed, one, own, over, value_at,
};
#[cfg(verus_keep_ghost)]
use crate::words::{DropKeep, Maps};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{Opening, cell, element_at, lists_of, rows_of, set_at};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::set_on;

#[cfg(verus_keep_ghost)]
use super::super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, Layout, column_of, field, item, list_column, list_of, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{digits, text_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    in_any_order, listed_run, reordered, split_lists, unnumbered, values_end,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{agree_on, on_named};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{ends_at, has_element, piece, within};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::columns::{lemma_columns_apart, lemma_lists, lemma_nothing_below, lemma_reads, settled};
#[cfg(verus_keep_ghost)]
use super::super::layouts::{lemma_fields_set, of_the_event};
#[cfg(verus_keep_ghost)]
use super::super::maps::{
    is_behind, last_of, lemma_given, lemma_mapped, says_map, then_holds,
};
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::{any_order, lemma_forget, shuffled};
#[cfg(verus_keep_ghost)]
use super::super::{
    Shape, all_alike, alike, asked, behind, changes, each_by, event_of, events, fit, flat, flows,
    sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::mapped::{expands_mapped, lemma_mapped_behind, made_of};
#[cfg(verus_keep_ghost)]
use super::pieces::{lemma_runs_agree, same_named};
#[cfg(verus_keep_ghost)]
use super::split_listed::{
    goes, inside, lemma_kept_row, lemma_listed_said, lemma_piece_row, lemma_plain_field,
    lemma_remade_sound, lemma_set_names, listed_does, remade, split_cols, splittable,
};
#[cfg(verus_keep_ghost)]
use super::split_written::lemma_element_name;

verus! {

/// The column of the elements, that of one element and that of its place.
pub(in crate::cql) open spec fn pieces() -> Text {
    "$pieces"@
}

pub(in crate::cql) open spec fn one_piece() -> Text {
    "$piece"@
}

pub(in crate::cql) open spec fn place() -> Text {
    "$place"@
}

/// The elements of a list column of a row: none where it is not there.
pub(in crate::cql) open spec fn held_list(row: Record, array: Text) -> Value {
    let v = value_at(row, list_column(array));
    if v is Missing {
        Value::List(Seq::empty())
    } else {
        v
    }
}

/// What the three columns are to one another and to the rows' own.
proof fn lemma_own_three()
    ensures
        own(pieces()) && own(one_piece()) && own(place()),
        !of_the_event(pieces()) && !of_the_event(one_piece()) && !of_the_event(place()),
        pieces() != one_piece() && pieces() != place() && one_piece() != place(),
{
    reveal_strlit("$pieces");
    reveal_strlit("$piece");
    reveal_strlit("$place");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(pieces().len() == 7 && one_piece().len() == 6 && place().len() == 6);
    assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3);
    assert(one_piece()[2] != place()[2]);
}

/// The stage that leaves each event as it is.
pub(in crate::cql) open spec fn as_it_was() -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event| y == x
}

/// The flow behind the first `map`: its rows also have the elements in the module's column.
pub(in crate::cql) open spec fn with_pieces(s: Shape, array: Text) -> Shape {
    Shape {
        by: any_order(),
        also: |g: Ground, row: Record|
            (s.also)(g, row) && value_at(row, pieces()) == held_list(row, array),
        ..s
    }
}

/// A `map` that sets one column sets that column alone.
proof fn lemma_one_set(row: Record, new: Record, of: Seq<(String, crate::form::Term)>, v: Value)
    requires
        of.len() == 1,
        is_behind(row, new, of, seq![v], None, Seq::empty()),
    ensures
        forall|c: Text| #[trigger]
            value_at(new, c) == if c == of[0].0@ {
                v
            } else {
                value_at(row, c)
            },
{
    let set = of.map_values(|one: (String, crate::form::Term)| one.0@);
    assert(set =~= seq![of[0].0@]);
    assert forall|c: Text| #[trigger]
        value_at(new, c) == if c == of[0].0@ {
            v
        } else {
            value_at(row, c)
        } by {
        assert(value_at(new, c) == then_holds(row, set, seq![v], None, Seq::empty(), c));
        reveal_with_fuel(last_of, 3);
        assert(set.drop_last() =~= Seq::empty());
    }
}

/// The column of a list is none of the module's own.
proof fn lemma_list_not_own(array: Text)
    requires
        array.len() > 0,
        array[0] != '$',
    ensures
        list_column(array) != pieces(),
        !own(list_column(array)),
{
    reveal_strlit("$pieces");
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    assert(list_column(array) == array + seq!['[', ']']);
    assert(list_column(array)[0] == array[0]);
}

/// The first `map`.
pub(in crate::cql) proof fn lemma_pieces_flow(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, crate::form::Term)>,
    names: Names,
    s: Shape,
    may: spec_fn(Ground, Events) -> bool,
    array: Text,
)
    requires
        flows(input, names, s, may),
        array.len() > 0,
        array[0] != '$',
        of.len() == 1,
        of[0].0@ == pieces(),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        worth_there(names, s.query, s.cols, of[0].1, |q: Asked| held_list(q.row, array)),
        // What else is known of a row is of the query's columns alone.
        forall|g: Ground, row: Record, new: Record|
            #![trigger (s.also)(g, row), (s.also)(g, new)]
            (s.also)(g, row) && (forall|c: Text| !own(c) ==> value_at(new, c) == value_at(row, c))
                ==> (s.also)(g, new),
    ensures
        flows(j, names, with_pieces(s, array), behind(shuffled(may), each_by(as_it_was()))),
{
    let loose = Shape { by: any_order(), ..s };
    let t = with_pieces(s, array);
    let values: spec_fn(Asked) -> Seq<Value> = |q: Asked| seq![held_list(q.row, array)];
    let none = Seq::<Text>::empty();
    let does = as_it_was();
    lemma_forget(input, names, s, may);
    lemma_own_three();
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        loose.query,
        loose.cols,
        (#[trigger] of[k]).1,
        super::super::fields::nth(values, k),
    ) by {
        assert(k == 0);
        assert forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(
                ground(w),
                s.query,
                s.cols,
                here.row,
            ) implies #[trigger] crate::told::worth(
            w,
            of[k].1,
            here,
            super::super::fields::nth(values, k)(asked(ground(w), s.query, s.cols, here.row)),
        ) by {
            let q = asked(ground(w), s.query, s.cols, here.row);
            let says = |q: Asked| held_list(q.row, array);
            assert(super::super::fields::nth(values, k)(q) == says(q));
            assert(q.row == here.row);
        }
    }
    assert(super::super::maps::does_as(loose, t, of, None, none, names, values, does)) by {
        assert forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), loose, row), fit(ground(w), t, new)]
            has_plans(w, names) && fit(ground(w), loose, row) && is_behind(
                row,
                new,
                of,
                values(asked(ground(w), loose.query, loose.cols, row)),
                None,
                none,
            ) implies fit(ground(w), t, new) && changes(
            ground(w),
            does,
            event_of(ground(w), loose.query, loose.cols, row),
            event_of(ground(w), t.query, t.cols, new),
        ) by {
            let g = ground(w);
            let v = held_list(row, array);
            lemma_one_set(row, new, of, v);
            lemma_columns_apart(array, array);
            let to = Seq::<(Text, bool)>::empty();
            assert(super::super::layouts::sets(row, new, to, Seq::empty())) by {
                assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(
                    new,
                    c,
                ) == value_at(row, c) by {
                    assert(c != pieces());
                }
            }
            lemma_fields_set(g, s.query, s.cols, row, new, to, Seq::empty());
            assert(super::super::layouts::sets_in(s.cols, to) == s.cols);
            let x = event_of(g, s.query, s.cols, row);
            let y = event_of(g, s.query, s.cols, new);
            assert(super::super::layouts::with_all(x, to, Seq::empty()) =~= x);
            assert(does(g, x, x));
            assert(alike(x, y)) by {
                assert forall|name: Text| name.len() > 0 implies #[trigger] x(name) == #[trigger] y(
                    name,
                ) by {
                    assert(y(name) == x(name));
                }
            }
            assert(held_list(new, array) == v) by {
                assert(list_column(array) != pieces()) by {
                    lemma_list_not_own(array);
                }
            }
            assert((s.also)(g, new)) by {
                assert((s.also)(g, row));
                assert forall|c: Text| !own(c) implies value_at(new, c) == value_at(row, c) by {
                    assert(c != pieces());
                }
            }
        }
        assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
            #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (loose.by)(ground(w), a, b)]
            has_plans(w, names) && fit(ground(w), loose, a) && fit(ground(w), loose, b)
                && is_behind(
                a,
                x,
                of,
                values(asked(ground(w), loose.query, loose.cols, a)),
                None,
                none,
            ) && is_behind(
                b,
                y,
                of,
                values(asked(ground(w), loose.query, loose.cols, b)),
                None,
                none,
            ) implies (t.by)(ground(w), x, y) == (loose.by)(ground(w), a, b) by {}
    }
    lemma_mapped(j, input, of, None, none, names, loose, t, shuffled(may), values, does);
}

// ---- The `expand` and the `map` behind it
/// What the meaning makes of an event's `@id` at a place.
pub(in crate::cql) open spec fn id_at(id: Value, place: Value) -> Value {
    if id is Missing {
        Value::Missing
    } else {
        Value::Str(text_of(id) + "__"@ + text_of(place))
    }
}

/// Whether the second `map` takes the element: the row has pieces.
pub(in crate::cql) open spec fn takes_piece(row: Record) -> bool {
    let n = listed(value_at(row, pieces())).len();
    0 < n && fits(n as int)
}

/// What the second `map` sets on a row of the `expand`: the array's column, `_index` and
/// `@id`.
pub(in crate::cql) open spec fn remakes(array: Text) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        if takes_piece(row) {
            seq![
                value_at(row, one_piece()),
                value_at(row, place()),
                id_at(value_at(row, "@id"@), value_at(row, place())),
            ]
        } else {
            seq![value_at(row, column_of(array)), value_at(row, "_index"@), value_at(row, "@id"@)]
        }
}

/// Whether the second `map`'s terms can be read of a row.
pub(in crate::cql) open spec fn readable(row: Record) -> bool {
    &&& !(value_at(row, pieces()) is Missing)
    &&& forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c))
    &&& one_string(value_at(row, "@id"@))
}

/// The columns that the second `map` sets, and those that it drops.
pub(in crate::cql) open spec fn sets_to(array: Text) -> Seq<Text> {
    seq![column_of(array), "_index"@, "@id"@]
}

pub(in crate::cql) open spec fn gone(array: Text) -> means::Naming {
    means::Naming {
        names: seq![pieces(), one_piece(), place(), list_column(array)],
        like: seq![column_of(array) + seq!['[', '*']],
    }
}

/// Whether the plan is the second `map` over the `expand` of the input.
pub(in crate::cql) open spec fn says_remade(
    p: means::Plan,
    input: formal::Json,
    array: Text,
) -> bool {
    p matches means::Plan::Map { input: e, set, keep, drop } && *e matches means::Plan::Expand {
        input: q,
        columns,
        index,
        missing,
        empty,
        maps,
    } && {
        &&& says_plan(input, *q)
        &&& columns == seq![(pieces(), one_piece())]
        &&& index == Some(place())
        &&& maps == means::Choice::<Maps>::Set(Maps::One)
        &&& keep is None
        &&& drop == gone(array)
        &&& set.len() == 3
        &&& set[0].0 == sets_to(array)[0] && set[1].0 == sets_to(array)[1] && set[2].0 == sets_to(
            array,
        )[2]
    }
}

/// Whether each term of the second `map` gives its value.
pub(in crate::cql) open spec fn gives_remade(w: World, p: means::Plan, array: Text) -> bool {
    p matches means::Plan::Map { set, .. } && forall|here: Scope, k: int|
        readable(here.row) && 0 <= k < set.len() ==> #[trigger] gives(
            w,
            set[k].1,
            here,
            remakes(array)(here.row)[k],
        )
}

/// A name that ends in `*` fits what starts with the rest of it.
proof fn lemma_starts(head: Text, c: Text)
    requires
        forall|i: int| 0 <= i < head.len() ==> head[i] != '*',
    ensures
        fits_name(head.push('*'), c) == (head.len() <= c.len() && c.take(head.len() as int)
            == head),
    decreases head.len(), c.len(),
{
    let p = head.push('*');
    if head.len() == 0 {
        assert(p.skip(1) =~= Seq::<char>::empty());
        assert(c.take(0) =~= head);
        reveal_with_fuel(fits_name, 2);
        assert(p[0] == '*' && p.len() == 1);
        if c.len() > 0 {
            lemma_starts(head, c.skip(1));
            assert(c.skip(1).take(0) =~= head);
            assert(fits_name(p, c.skip(1)));
        } else {
            assert(fits_name(p.skip(1), c));
        }
        assert(fits_name(p, c));
    } else {
        assert(p[0] == head[0]);
        let rest = head.skip(1);
        assert(p.skip(1) =~= rest.push('*'));
        if c.len() > 0 {
            lemma_starts(rest, c.skip(1));
            if head.len() <= c.len() {
                if c.take(head.len() as int) == head {
                    assert(c.take(head.len() as int)[0] == c[0]);
                    assert(c.skip(1).take(rest.len() as int) =~= rest);
                }
                if c[0] == head[0] && c.skip(1).take(rest.len() as int) == rest {
                    assert forall|i: int| 0 <= i < head.len() implies c.take(head.len() as int)[i]
                        == head[i] by {
                        if i > 0 {
                            assert(c.skip(1).take(rest.len() as int)[i - 1] == rest[i - 1]);
                        }
                    }
                    assert(c.take(head.len() as int) =~= head);
                }
            }
        }
    }
}

/// What a column without a dot, or of a flat row one of the query's, reads.
pub(in crate::cql) proof fn lemma_cell(row: Record, c: Text)
    requires
        own(c) && (forall|i: int| 0 <= i < c.len() ==> c[i] != '.') || !own(c) && forall|c: Text|
            !own(c) ==> flat(#[trigger] value_at(row, c)),
    ensures
        column(Value::Map(row), c) == value_at(row, c),
{
    reveal(column);
    assert forall|at: int| 0 < at < c.len() && c[at] == '.' implies flat(
        #[trigger] value_at(row, c.take(at)),
    ) by {
        let first = c.take(at);
        assert(first[0] == c[0]);
        if c[0] == '$' {
            assert(c[1] == '$');
            assert(first[1] == c[1]);
        }
        assert(!own(first));
    }
    lemma_place(row, c);
    if !holds(row, c) {
        lemma_nothing_below(row, c, c.len());
    }
}

/// What the `expand` is told, as far as a row of the module's goes.
pub(in crate::cql) open spec fn opens_pieces(o: Opening) -> bool {
    &&& o.columns == seq![(pieces(), one_piece())]
    &&& o.index == Some(place())
    &&& o.maps is One
    &&& o.most is None
}

/// A row of the `expand`: how many a row gives, and what each holds.
proof fn lemma_expanded_row(r: Tuple, o: Opening, i: int)
    requires
        opens_pieces(o),
        !(value_at(r.row, pieces()) is Missing),
        0 <= i < rows_of(r, o).len(),
    ensures
        ({
            let items = listed(value_at(r.row, pieces()));
            let row = rows_of(r, o)[i].row;
            &&& rows_of(r, o).len() == (if items.len() > 0 {
                items.len()
            } else {
                1nat
            })
            &&& value_at(row, one_piece()) == element_at(items, i)
            &&& value_at(row, place()) == Value::Int(i)
            &&& forall|c: Text|
                c != one_piece() && c != place() ==> #[trigger] value_at(row, c) == value_at(
                    r.row,
                    c,
                )
        }),
{
    lemma_own_three();
    reveal_strlit("$pieces");
    let items = listed(value_at(r.row, pieces()));
    lemma_cell(r.row, pieces());
    let lists = lists_of(r, o);
    assert(lists.len() == 1);
    assert(cell(r, pieces()) == value_at(r.row, pieces()));
    assert(lists[0] == items);
    assert(longest(lists) == items.len()) by {
        reveal_with_fuel(longest, 3);
    }
    let set = set_at(r, o, i);
    assert(set =~= seq![(one_piece(), element_at(items, i))]);
    let first = over(r.row, set);
    let row = rows_of(r, o)[i].row;
    let put = seq![(place(), Value::Int(i))];
    assert(row == over(first, put)) by {
        reveal_with_fuel(over, 3);
        assert(put.drop_last() =~= Seq::empty());
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) == if c == place() {
            Value::Int(i)
        } else if c == one_piece() {
            element_at(items, i)
        } else {
            value_at(r.row, c)
        } by {
        lemma_over(first, put, c);
        lemma_over(r.row, set, c);
        lemma_one_name(put, c);
        lemma_one_name(set, c);
    }
}

/// A record of one column holds it.
proof fn lemma_one_name(r: Record, c: Text)
    requires
        r.len() == 1,
    ensures
        holds(r, c) == (r[0].0 == c),
        holds(r, c) ==> value_at(r, c) == r[0].1,
{
    lemma_place(r, c);
    lemma_place(r.drop_last(), c);
    assert(r.drop_last() =~= Seq::empty());
    reveal_with_fuel(opentide_semantics::value::place, 3);
}

/// What stands in the columns of a row behind the second `map`.
proof fn lemma_mapped_columns(
    x: Record,
    set: Seq<(Text, means::Term)>,
    array: Text,
    values: Seq<Value>,
    c: Text,
)
    requires
        set.len() == 3,
        values.len() == 3,
        set[0].0 == sets_to(array)[0] && set[1].0 == sets_to(array)[1] && set[2].0 == sets_to(
            array,
        )[2],
        array.len() > 0,
        array[0] != '$' && array[0] != '@',
        array != "_index"@,
        forall|i: int| 0 <= i < array.len() ==> array[i] != '*',
    ensures
        value_at(set_on(x, set, None, gone(array), values), c) == if c == column_of(array) {
            values[0]
        } else if c == "_index"@ {
            values[1]
        } else if c == "@id"@ {
            values[2]
        } else if c == pieces() || c == one_piece() || c == place() || c == list_column(array) || (
        !own(c) && goes(array, c)) {
            Value::Missing
        } else {
            value_at(x, c)
        },
{
    lemma_set_names();
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    assert(array != "@id"@) by {
        reveal_strlit("@id");
    }
    let drop = gone(array);
    let head = column_of(array) + seq!['['];
    assert(column_of(array) + seq!['[', '*'] =~= head.push('*'));
    assert(forall|i: int| 0 <= i < head.len() ==> head[i] != '*');
    lemma_starts(head, c);
    let stays = |f: (Text, Value)| !names_it(drop, f.0);
    let left = staying(x, None, drop);
    assert(left == x.filter(stays)) by {
        let keep = None::<means::Naming>;
        let same = |f: (Text, Value)|
            !names_it(drop, f.0) && match keep {
                Some(of) => names_it(of, f.0),
                None => true,
            };
        assert(left == x.filter(same));
        assert(same =~= stays);
    }
    let to = sets_to(array);
    let given = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    assert(given =~= Seq::new(to.len(), |k: int| (to[k], values[k])));
    lemma_given(to, values, c);
    lemma_over(left, given, c);
    lemma_left(x, stays, c);
    assert(names_it(drop, c) == (drop.names.contains(c) || (!own(c) && fits_name(drop.like[0], c))))
        by {
        if !own(c) && fits_name(drop.like[0], c) {
        }
    }
    assert(drop.names.contains(c) == (c == pieces() || c == one_piece() || c == place() || c
        == list_column(array))) by {
        assert(drop.names[0] == pieces() && drop.names[1] == one_piece() && drop.names[2] == place()
            && drop.names[3] == list_column(array));
    }
    reveal_with_fuel(last_of, 5);
    assert(to.drop_last() =~= seq![column_of(array), "_index"@]);
    assert(to.drop_last().drop_last() =~= seq![column_of(array)]);
    assert(to.drop_last().drop_last().drop_last() =~= Seq::empty());
}

/// An element of a list column is what the event has under the element's name.
proof fn lemma_element_field(g: Ground, query: Text, cols: Layout, row: Record, array: Text, k: nat)
    requires
        splittable(cols, array),
        cols.lists.contains(list_column(array)),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        k <= i64::MAX,
    ensures
        event_of(g, query, cols, row)(nth(array, k)) == ({
            let items = listed(held_list(row, array));
            if k < items.len() {
                one(items[k as int])
            } else {
                Value::Missing
            }
        }),
{
    let q = asked(g, query, cols, row);
    let name = nth(array, k);
    lemma_element_name(array, k);
    lemma_lists(g, query, cols, row, array);
    assert(list_of(q, name) == Some(array));
    let v = value_at(row, list_column(array));
    reveal_with_fuel(one, 3);
    assert(field(q, name) == item(q, array, k));
}

/// The rows that the two nodes make of one row are sound, and are what the row was but
/// for the element, its place and `@id`.
#[verifier::spinoff_prover]
proof fn lemma_made_rows(
    g: Ground,
    query: Text,
    cols: Layout,
    r: Tuple,
    o: Opening,
    array: Text,
    set: Seq<(Text, means::Term)>,
    t: Shape,
    made: Seq<Tuple>,
)
    requires
        splittable(cols, array),
        cols.lists.contains(list_column(array)),
        !cols.numbers.contains("@id"@),
        forall|i: int| 0 <= i < array.len() ==> array[i] != '*',
        opens_pieces(o),
        sound(g, query, cols, r.row),
        value_at(r.row, pieces()) == held_list(r.row, array),
        set.len() == 3,
        set[0].0 == sets_to(array)[0] && set[1].0 == sets_to(array)[1] && set[2].0 == sets_to(
            array,
        )[2],
        t.query == query,
        t.cols == split_cols(cols, array),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        made == rows_of(r, o).map_values(
            |x: Tuple|
                Tuple { row: set_on(x.row, set, None, gone(array), remakes(array)(x.row)), ..x },
        ),
        !(held_list(r.row, array) is Missing),
        forall|i: int|
            0 <= i < listed(held_list(r.row, array)).len() ==> {
                let e = #[trigger] one(listed(held_list(r.row, array))[i]);
                !(e is Missing) && settled(e) && one_string(e)
            },
        one_string(value_at(r.row, "@id"@)) && flat(value_at(r.row, "@id"@)),
    ensures
        forall|i: int|
            0 <= i < made.len() ==> {
                let new = (#[trigger] made[i]).row;
                let items = listed(held_list(r.row, array));
                let n = items.len();
                let c = column_of(array);
                let id = value_at(r.row, "@id"@);
                &&& fit(g, t, new)
                &&& 0 < n && fits(n as int) ==> i < n && remade(
                    r.row,
                    new,
                    array,
                    one(items[i]),
                    Value::Int(i),
                    id_at(id, Value::Int(i)),
                )
                &&& n == 0 ==> remade(
                    r.row,
                    new,
                    array,
                    value_at(r.row, c),
                    value_at(r.row, "_index"@),
                    id,
                )
            },
{
    let v = value_at(r.row, list_column(array));
    let held = held_list(r.row, array);
    let items = listed(held);
    let n = items.len();
    let c = column_of(array);
    lemma_list_not_own(array);
    lemma_own_three();
    lemma_set_names();
    lemma_columns_apart(array, array);
    assert(c == array);
    let id = value_at(r.row, "@id"@);
    assert(!own("@id"@));
    assert forall|i: int| 0 <= i < made.len() implies {
        let new = (#[trigger] made[i]).row;
        &&& fit(g, t, new)
        &&& 0 < n && fits(n as int) ==> i < n && remade(
            r.row,
            new,
            array,
            one(items[i]),
            Value::Int(i),
            id_at(id, Value::Int(i)),
        )
        &&& n == 0 ==> remade(r.row, new, array, value_at(r.row, c), value_at(r.row, "_index"@), id)
    } by {
        lemma_expanded_row(r, o, i);
        let row = rows_of(r, o)[i].row;
        let new = made[i].row;
        let values = remakes(array)(row);
        assert(made[i].row == set_on(row, set, None, gone(array), values));
        assert(value_at(row, pieces()) == held);
        let takes = 0 < n && fits(n as int);
        assert(takes_piece(row) == takes);
        assert(c != one_piece() && c != place() && "@id"@ != one_piece() && "@id"@ != place()
            && "_index"@ != one_piece() && "_index"@ != place()) by {
            assert(!own(c) && !own("_index"@));
        }
        let value = if takes {
            one(items[i])
        } else {
            value_at(r.row, c)
        };
        let at = if takes {
            Value::Int(i)
        } else {
            value_at(r.row, "_index"@)
        };
        let now = if takes {
            id_at(id, Value::Int(i))
        } else {
            id
        };
        assert(values.len() == 3 && values[0] == value && values[1] == at && values[2] == now);
        assert(remade(r.row, new, array, value, at, now)) by {
            assert forall|name: Text| !own(name) || of_the_event(name) implies #[trigger] value_at(
                new,
                name,
            ) == if name == c {
                value
            } else if name == "_index"@ {
                at
            } else if name == "@id"@ {
                now
            } else if goes(array, name) {
                Value::Missing
            } else {
                value_at(r.row, name)
            } by {
                lemma_mapped_columns(row, set, array, values, name);
                assert(name != pieces() && name != one_piece() && name != place());
                if of_the_event(name) {
                    lemma_own_goes(array, name);
                }
            }
        }
        assert(!cols.lists.contains(c)) by {
            lemma_no_list_of(g, query, cols, r.row, array);
        }
        assert(flat(value) && one_string(value));
        assert(!own("_index"@));
        assert(flat(at) && one_string(at));
        assert(flat(now) && one_string(now));
        if cols.numbers.contains("_index"@) {
            if takes {
                lemma_whole_is_numeral(i);
            } else {
                let q = asked(g, query, cols, r.row);
                assert(laid_out(q));
                lemma_reads(g, query, cols, r.row, "_index"@);
                assert(read(q, "_index"@) == one(value_at(r.row, "_index"@)));
            }
        }
        lemma_remade_sound(g, query, cols, r.row, new, array, value, at, now);
        assert((t.also)(g, new));
    }
}

/// The events of the rows that the two nodes make of one row are a run that `split()`
/// may give.
#[verifier::spinoff_prover]
proof fn lemma_run(
    g: Ground,
    query: Text,
    cols: Layout,
    r: Tuple,
    o: Opening,
    array: Text,
    set: Seq<(Text, means::Term)>,
    t: Shape,
    named: spec_fn(Text) -> bool,
    made: Seq<Tuple>,
)
    requires
        splittable(cols, array),
        cols.lists.contains(list_column(array)),
        !cols.lists.contains("@id"@),
        !cols.numbers.contains("@id"@),
        forall|i: int| 0 <= i < array.len() ==> array[i] != '*',
        forall|name: Text| name.len() > 0 && #[trigger] named(name) ==> !inside(array, name),
        opens_pieces(o),
        sound(g, query, cols, r.row),
        value_at(r.row, pieces()) == held_list(r.row, array),
        set.len() == 3,
        set[0].0 == sets_to(array)[0] && set[1].0 == sets_to(array)[1] && set[2].0 == sets_to(
            array,
        )[2],
        t.query == query,
        t.cols == split_cols(cols, array),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        made == rows_of(r, o).map_values(
            |x: Tuple|
                Tuple { row: set_on(x.row, set, None, gone(array), remakes(array)(x.row)), ..x },
        ),
    ensures
        forall|i: int| 0 <= i < made.len() ==> fit(g, t, (#[trigger] made[i]).row),
        listed_does(array, named)(g, event_of(g, query, cols, r.row), events(g, t, made)),
{
    let x = event_of(g, query, cols, r.row);
    let run = events(g, t, made);
    let v = value_at(r.row, list_column(array));
    let held = held_list(r.row, array);
    let items = listed(held);
    let n = items.len();
    let c = column_of(array);
    lemma_list_not_own(array);
    lemma_own_three();
    lemma_set_names();
    lemma_columns_apart(array, array);
    assert(c == array);
    assert(flat(v) && !(held is Missing));
    // Each element is a value that a field holds.
    assert forall|i: int| 0 <= i < n implies {
        let e = #[trigger] one(items[i]);
        !(e is Missing) && settled(e) && one_string(e)
    } by {
        reveal_with_fuel(one, 3);
        if held is List {
            assert(held == v || items =~= Seq::empty());
            assert(!(items[i] is Map) && !(items[i] is List) && !(items[i] is Missing));
        } else {
            assert(items[i] == held);
        }
    }
    let id = value_at(r.row, "@id"@);
    assert(!own("@id"@));
    assert(one_string(id) && flat(id));
    lemma_made_rows(g, query, cols, r, o, array, set, t, made);
    if n > i64::MAX {
        lemma_element_field(g, query, cols, r.row, array, i64::MAX as nat);
        assert(there(x(nth(array, i64::MAX as nat))));
        assert(unnumbered(x, array));
    } else {
        assert(values_end(x, array, n)) by {
            assert forall|i: nat| i < n implies there(x(#[trigger] nth(array, i))) by {
                lemma_element_field(g, query, cols, r.row, array, i);
                assert(!(one(items[i as int]) is Missing));
            }
            lemma_element_field(g, query, cols, r.row, array, n);
        }
        if rows_of(r, o).len() > 0 {
            lemma_expanded_row(r, o, 0);
        } else {
            assert(n == 0) by {
                if n > 0 {
                    lemma_count(r, o, array);
                }
            }
        }
        if n > 0 {
            lemma_count(r, o, array);
            assert(run.len() == n);
            assert forall|k: int| 0 <= k < n implies same_named(
                #[trigger] run[k],
                piece(x, array, k as nat),
                named,
            ) by {
                let new = made[k].row;
                assert(run[k] == event_of(g, query, t.cols, new));
                lemma_element_field(g, query, cols, r.row, array, k as nat);
                let e = x(nth(array, k as nat));
                assert(e == one(items[k]));
                lemma_piece_id(g, query, cols, r.row, array, k as nat);
                assert(fits(n as int));
                assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies run[k](
                    name,
                ) == piece(x, array, k as nat)(name) by {
                    lemma_piece_row(g, query, cols, r.row, new, array, k as nat, name);
                }
            }
        } else {
            lemma_count(r, o, array);
            assert(run.len() <= 1);
            if run.len() == 1 {
                let new = made[0].row;
                assert(run[0] == event_of(g, query, t.cols, new));
                assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies run[0](
                    name,
                ) == x(name) by {
                    lemma_kept_row(g, query, cols, r.row, new, array, name);
                }
                assert(same_named(run[0], x, named));
            }
        }
    }
}

/// The columns of the module's own that a field reads are inside no array.
proof fn lemma_own_goes(array: Text, name: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        of_the_event(name),
    ensures
        !goes(array, name),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    let head = column_of(array) + seq!['['];
    assert(head[0] == array[0] && name[0] == '$');
    if head.len() <= name.len() && name.take(head.len() as int) == head {
        assert(name.take(head.len() as int)[0] == name[0]);
    }
    assert(list_column(array)[0] == array[0]);
}

/// The column of an array's name is no list.
proof fn lemma_no_list_of(g: Ground, query: Text, cols: Layout, row: Record, array: Text)
    requires
        splittable(cols, array),
    ensures
        !cols.lists.contains(column_of(array)),
{
}

/// How many rows the `expand` gives of a row.
proof fn lemma_count(r: Tuple, o: Opening, array: Text)
    requires
        opens_pieces(o),
        !(value_at(r.row, pieces()) is Missing),
    ensures
        ({
            let n = listed(value_at(r.row, pieces())).len();
            &&& n > 0 ==> rows_of(r, o).len() == n
            &&& n == 0 ==> rows_of(r, o).len() <= 1
        }),
{
    lemma_own_three();
    reveal_strlit("$pieces");
    lemma_cell(r.row, pieces());
    assert(cell(r, pieces()) == value_at(r.row, pieces()));
    let lists = lists_of(r, o);
    assert(lists.len() == 1);
    assert(lists[0] == listed(value_at(r.row, pieces())));
    assert(longest(lists) == lists[0].len()) by {
        reveal_with_fuel(longest, 3);
    }
}

/// What the piece of an event has in `@id` is what the module puts there.
proof fn lemma_piece_id(g: Ground, query: Text, cols: Layout, row: Record, array: Text, k: nat)
    requires
        splittable(cols, array),
        !cols.lists.contains("@id"@),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        one_string(value_at(row, "@id"@)),
    ensures
        piece(event_of(g, query, cols, row), array, k)("@id"@) == id_at(
            value_at(row, "@id"@),
            Value::Int(k as int),
        ),
        settled(piece(event_of(g, query, cols, row), array, k)("@id"@)),
{
    let x = event_of(g, query, cols, row);
    let name = "@id"@;
    lemma_set_names();
    reveal_strlit("_index");
    reveal_strlit("@id");
    reveal_strlit("@timestamp");
    lemma_plain_field(g, query, cols, row, name);
    let id = value_at(row, name);
    assert(one(id) == id) by {
        reveal_with_fuel(one, 3);
    }
    assert(x(name) == id);
    assert(name != "_index"@);
    if array.len() <= name.len() && name.take(array.len() as int) == array {
        assert(name.take(array.len() as int)[0] == name[0]);
    }
    lemma_digits_decimal(k);
    if !(id is Missing) {
        assert(there(x(name)));
        assert(text_of(Value::Int(k as int)) == digits(k)) by {
            reveal_with_fuel(one, 2);
        }
    }
    reveal_with_fuel(one, 3);
}

/// The digits of a number are written as its text is.
proof fn lemma_digits_decimal(n: nat)
    ensures
        digits(n) == decimal(n),
    decreases n,
{
    if n >= 10 {
        lemma_digits_decimal(n / 10);
        assert(digits(n) =~= decimal(n / 10).push(digit((n % 10) as int)));
    } else {
        assert(digits(n) =~= seq![digit(n as int)]);
    }
}

/// A whole number is one that a column of numbers holds.
proof fn lemma_whole_is_numeral(i: int)
    ensures
        numeral(one(Value::Int(i))),
{
    reveal_with_fuel(one, 2);
}

} // verus!
