//! `split()` of an array that is one column: a `map` that puts the elements in a column of
//! the module's own, an `expand` of it, and a `map` that puts the element, its place and
//! `@id` in their fields. Every other case is left to the code behind the entry.
//!
//! The `map` sets `@id` also where the query does not name it: the meaning splits the
//! `@id` of an event that has one, and no layout says that a row has no such column.
//! Where no stage has changed the rows, a `map` before the three puts `@id` and
//! `@ingesttimestamp` in their fields, so that each piece has both.

#[cfg(verus_keep_ghost)]
use crate::told::one_meets;
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, own, value_at};
use vstd::prelude::*;

use super::super::super::names::{bare, listed};
use super::super::super::steps::written::{each_once, given, switched, text_written};
use super::super::super::{Flow, Lowerer};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{
    bare as function_of, comes_out, how_many, lemma_call_worth, lemma_concat, made_call, together,
};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Json;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Plan, Term, list, text};
#[cfg(verus_keep_ghost)]
use crate::made::{each, put_in};
use crate::placed::{self, plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
use crate::words::{DropKeep, Maps};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::chooses::lemma_above;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_listed::{
    goes, inside, lemma_column_stays, remade, splittable,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::{
    as_it_was, carried, lemma_freshened, lemma_order_absorbed,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::{
    gives_remade, gone, held_list, id_at, lemma_cell, lemma_listed_one, lemma_pieces_flow_of,
    lemma_split_column, readable, remakes, says_remade, sets_to, takes_piece,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_field_settled, set_in, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, lemma_lists};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::nth;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{
    array_of, columns_of, lemma_fields_set, lemma_last_name, lemma_seen as lemma_row_seen,
    of_the_event, seems, seen, sets, sets_in, with_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{does_as, is_behind, last_of, lemma_mapped, then_holds};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::{lemma_forget, shuffled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, alike, all_alike, changes, each_by, event_of, fit, flows, vendors, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Shape, asked, behind, flat, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, column_of, list_column, read};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, field, is_number, last_open};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{array_means, split_args, split_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{is_piece, piece_of, query_name};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::text_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Events, there};
#[cfg(verus_keep_ghost)]
use super::super::super::{lemma_no_list_name, lemma_number_name};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_map_says, lemma_two_names};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each_pair, listed as json_list, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_plain_gives, lemma_tests_tell, lemma_text_worth, true_when, worth};

verus! {

/// A row that has the two fields of its event in their columns is a row of the same event,
/// also where the layout says that a stage has changed it.
#[verifier::spinoff_prover]
proof fn lemma_freshened_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    of: Seq<(String, Term)>,
    number: bool,
    timed: bool,
)
    requires
        sound(g, query, cols, row),
        !cols.lists.contains("@id"@),
        !cols.lists.contains("@ingesttimestamp"@),
        of.len() == 2,
        of[0].0@ == "@id"@,
        of[1].0@ == "@ingesttimestamp"@,
        number == is_number(asked(g, query, cols, row), "@id"@),
        timed == is_number(asked(g, query, cols, row), "@ingesttimestamp"@),
        is_behind(
            row,
            new,
            of,
            seq![
                field(asked(g, query, cols, row), "@id"@),
                field(asked(g, query, cols, row), "@ingesttimestamp"@),
            ],
            None,
            Seq::empty(),
        ),
    ensures
        ({
            let after = Layout {
                changed: true,
                ..set_in(set_in(cols, "@id"@, number), "@ingesttimestamp"@, timed)
            };
            &&& sound(g, query, after, new)
            &&& alike(event_of(g, query, cols, row), event_of(g, query, after, new))
        }),
{
    reveal_strlit("@id");
    reveal_strlit("@ingesttimestamp");
    let (one, two) = ("@id"@, "@ingesttimestamp"@);
    assert(one.len() == 3 && two.len() == 16);
    lemma_columns_apart(one, two);
    assert(column_of(one) == one);
    assert(column_of(two) == two);
    let q = asked(g, query, cols, row);
    let values = seq![field(q, one), field(q, two)];
    let to = seq![(one, number), (two, timed)];
    let set = of.map_values(|a: (String, Term)| a.0@);
    assert(set =~= seq![one, two]);
    assert(columns_of(to) =~= set);
    assert(sets(row, new, to, values)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(to), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(row, c)
            }
        } by {
            assert(value_at(new, c) == then_holds(row, set, values, None, Seq::empty(), c));
            reveal_with_fuel(last_of, 4);
            assert(set.drop_last() =~= seq![one]);
            assert(set.drop_last().drop_last() =~= Seq::empty());
        }
    }
    assert forall|i: int| 0 <= i < to.len() implies can_set(cols, (#[trigger] to[i]).0) && settled(
        values[i],
    ) && one_string(values[i]) && (to[i].1 ==> numeral(values[i]) || values[i] is Missing) by {
        lemma_field_settled(g, query, cols, row, to[i].0);
        assert(one.last() == 'd');
        assert(two.last() == 'p');
        assert(can_set(cols, one));
        assert(can_set(cols, two));
    }
    lemma_fields_set(g, query, cols, row, new, to, values);
    let mid = sets_in(cols, to);
    assert(mid == set_in(set_in(cols, one, number), two, timed)) by {
        assert(to.drop_last() =~= seq![(one, number)]);
        assert(to.drop_last().drop_last() =~= Seq::empty());
        reveal_with_fuel(sets_in, 3);
    }
    let after = Layout { changed: true, ..mid };
    lemma_row_seen(g, query, mid, new);
    lemma_row_seen(g, query, after, new);
    assert(seems(after, new));
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, mid, new);
    let z = event_of(g, query, after, new);
    assert forall|name: Text| name.len() > 0 implies #[trigger] x(name) == #[trigger] z(name) by {
        assert(z(name) == seen(after, new, name));
        assert(y(name) == seen(mid, new, name));
        assert(array_of(after, name) == array_of(mid, name));
        lemma_columns_apart(name, one);
        lemma_columns_apart(name, two);
        assert(seen(after, new, name) == seen(mid, new, name));
        let w = with_all(x, to, values);
        assert(y(name) == w(name));
        lemma_last_name(to, name);
        let i = last_of(columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i].0 == name);
            assert(values[i] == field(q, name));
            assert(x(name) == field(q, name));
        }
    }
}

/// What every row has of some fields, its pieces have of those but the array's and
/// `_index`, none of which is inside the array.
proof fn lemma_carried(t: Shape, g: Ground, row: Record, present: Set<Text>, array: Text)
    requires
        all_there(present, row),
        forall|name: Text| #[trigger] present.contains(name) ==> !goes_on_in(name, array),
        array.len() > 0,
        array[0] != '$',
        forall|h: Ground, new: Record|
            all_there(present.remove(array).remove("_index"@), new) ==> #[trigger] (t.also)(h, new),
    ensures
        carried(t, g, row, array),
{
    assert forall|new: Record, value: Value, at: Value, now: Value| #[trigger]
        remade(row, new, array, value, at, now) && (value_at(row, "@id"@) is Missing || !(
        now is Missing)) implies (t.also)(g, new) by {
        let left = present.remove(array).remove("_index"@);
        assert forall|name: Text| #[trigger] left.contains(name) implies !(value_at(
            new,
            column_of(name),
        ) is Missing) by {
            let c = column_of(name);
            assert(present.contains(name));
            lemma_columns_apart(name, array);
            lemma_columns_apart(name, "_index"@);
            lemma_columns_apart(name, "@id"@);
            reveal_strlit("_index");
            reveal_strlit("@id");
            assert(column_of(array) == array);
            assert(column_of("_index"@) == "_index"@);
            assert(column_of("@id"@) == "@id"@);
            assert(!(value_at(row, c) is Missing));
            if name.len() > 0 {
                if c != "@id"@ {
                    assert(!inside(array, name)) by {
                        if inside(array, name) {
                            assert(name.subrange(0, 0 + array.len() as int) =~= array);
                            assert(goes_on_in(name, array));
                        }
                    }
                    lemma_column_stays(array, name);
                }
            } else {
                assert(c.len() == 0) by {
                    assert(c =~= name);
                }
                assert(!goes(array, c));
            }
        }
        assert(all_there(left, new));
    }
}

/// Whether a term gives a field of the events behind a layout.
#[verifier::opaque]
spec fn field_worth(term: Term, query: Text, cols: Layout, name: Text) -> bool {
    forall|q: Asked, w: World, here: Scope| #[trigger]
        (Place { query, cols }).sees(q, w, here) ==> worth(w, term, here, field(q, name))
}

/// Whether this says if a field is a number.
#[verifier::opaque]
spec fn field_number(query: Text, cols: Layout, name: Text, number: bool) -> bool {
    forall|g: Ground, row: Record|
        #![trigger sound(g, query, cols, row)]
        sound(g, query, cols, row) ==> number == is_number(asked(g, query, cols, row), name)
}

/// What the `map` of the two fields sets.
spec fn fresh_values() -> spec_fn(Asked) -> Seq<Value> {
    |q: Asked| seq![field(q, "@id"@), field(q, "@ingesttimestamp"@)]
}

/// The terms of the `map` of the two fields give what `fresh_values` says.
#[verifier::spinoff_prover]
proof fn lemma_freshen_worth(of: Seq<(String, Term)>, names: Names, query: Text, cols: Layout)
    requires
        of.len() == 2,
        field_worth(of[0].1, query, cols, "@id"@),
        field_worth(of[1].1, query, cols, "@ingesttimestamp"@),
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
    ensures
        forall|k: int|
            0 <= k < of.len() ==> worth_there(
                names,
                query,
                cols,
                (#[trigger] of[k]).1,
                nth(fresh_values(), k),
            ),
{
    hide(field);
    reveal(field_worth);
    let values = fresh_values();
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        query,
        cols,
        (#[trigger] of[k]).1,
        nth(values, k),
    ) by {
        assert forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(
                ground(w),
                query,
                cols,
                here.row,
            ) implies #[trigger] worth(
            w,
            of[k].1,
            here,
            nth(values, k)(asked(ground(w), query, cols, here.row)),
        ) by {
            let g = ground(w);
            let q = asked(g, query, cols, here.row);
            assert(q.env == w.env);
            assert((names.given)(g));
            assert(vendors(g));
            assert((Place { query, cols }).sees(q, w, here));
        }
    }
}

/// A `map` that puts the two fields of an event in their columns does nothing to the events.
#[verifier::spinoff_prover]
proof fn lemma_freshen_does(
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    t: Shape,
    number: bool,
    timed: bool,
)
    requires
        of.len() == 2,
        of[0].0@ == "@id"@,
        of[1].0@ == "@ingesttimestamp"@,
        !s.cols.lists.contains("@id"@),
        !s.cols.lists.contains("@ingesttimestamp"@),
        field_number(s.query, s.cols, "@id"@, number),
        field_number(s.query, s.cols, "@ingesttimestamp"@, timed),
        t.query == s.query,
        t.by == s.by,
        s.by == super::super::super::flow::sort_nodes::any_order(),
        t.cols == (Layout {
            changed: true,
            ..set_in(set_in(s.cols, "@id"@, number), "@ingesttimestamp"@, timed)
        }),
        forall|g: Ground, row: Record, new: Record|
            #![trigger (s.also)(g, row), (t.also)(g, new)]
            (s.also)(g, row) && (forall|c: Text|
                c != "@id"@ && c != "@ingesttimestamp"@ ==> value_at(new, c) == value_at(row, c))
                ==> (t.also)(g, new),
    ensures
        does_as(s, t, of, None, Seq::empty(), names, fresh_values(), as_it_was()),
{
    hide(field);
    hide(sound);
    hide(is_number);
    let values = fresh_values();
    let none = Seq::<Text>::empty();
    let does = as_it_was();
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
        has_plans(w, names) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            None,
            none,
        ) implies fit(ground(w), t, new) && changes(
        ground(w),
        does,
        event_of(ground(w), s.query, s.cols, row),
        event_of(ground(w), t.query, t.cols, new),
    ) by {
        let g = ground(w);
        assert(sound(g, s.query, s.cols, row));
        assert(number == is_number(asked(g, s.query, s.cols, row), "@id"@) && timed == is_number(
            asked(g, s.query, s.cols, row),
            "@ingesttimestamp"@,
        )) by {
            reveal(field_number);
        }
        lemma_freshened_row(g, s.query, s.cols, row, new, of, number, timed);
        assert((t.also)(g, new)) by {
            assert((s.also)(g, row));
            assert forall|c: Text| c != "@id"@ && c != "@ingesttimestamp"@ implies value_at(new, c)
                == value_at(row, c) by {
                let set = of.map_values(|a: (String, Term)| a.0@);
                assert(value_at(new, c) == then_holds(
                    row,
                    set,
                    fresh_values()(asked(g, s.query, s.cols, row)),
                    None,
                    Seq::empty(),
                    c,
                ));
                reveal_with_fuel(last_of, 4);
                assert(set.drop_last() =~= seq!["@id"@]);
                assert(set.drop_last().drop_last() =~= Seq::empty());
                assert(set =~= seq!["@id"@, "@ingesttimestamp"@]);
            }
        }
        let x = event_of(g, s.query, s.cols, row);
        let y = event_of(g, s.query, t.cols, new);
        assert(does(g, x, x));
        assert(alike(x, y));
    }
}

/// Whether the plan is the `expand` of the module's column over the input.
spec fn expands_pieces(j: formal::Json, base: formal::Json) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Expand { input: q, columns, index, maps, .. }
            && says_plan(base, *q) && columns == seq![("$pieces"@, "$piece"@)] && index == Some(
            "$place"@,
        ) && maps == means::Choice::<Maps>::Set(Maps::One))
}

/// What a column of a row reads.
spec fn read_of(row: Record, c: Text) -> Value {
    one(column(Value::Map(row), c))
}

/// The columns of a row that the second `map` reads are read as they stand.
proof fn lemma_columns(row: Record, array: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
    ensures
        column(Value::Map(row), "$pieces"@) == value_at(row, "$pieces"@),
        column(Value::Map(row), "$piece"@) == value_at(row, "$piece"@),
        column(Value::Map(row), "$place"@) == value_at(row, "$place"@),
        column(Value::Map(row), "_index"@) == value_at(row, "_index"@),
        column(Value::Map(row), "@id"@) == value_at(row, "@id"@),
        !own(array) ==> column(Value::Map(row), array) == value_at(row, array),
{
    reveal_strlit("$pieces");
    reveal_strlit("$piece");
    reveal_strlit("$place");
    reveal_strlit("_index");
    reveal_strlit("@id");
    lemma_cell(row, "$pieces"@);
    lemma_cell(row, "$piece"@);
    lemma_cell(row, "$place"@);
    lemma_cell(row, "_index"@);
    lemma_cell(row, "@id"@);
    if !own(array) {
        lemma_cell(row, array);
    }
}

/// `size` of what a column holds.
proof fn lemma_size(w: World, of: Term, called: Term, r: Term, s: Scope)
    requires
        made_call(called, means::Function::Size, seq![of]),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> says_term(called.formal(), x),
        worth(w, of, s, read_of(s.row, "$pieces"@)),
    ensures
        worth(w, r, s, how_many(read_of(s.row, "$pieces"@))),
{
    let v = read_of(s.row, "$pieces"@);
    assert(comes_out(w.env, means::Function::Size, seq![v], how_many(v))) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Size, seq![v], false, inner) == Ok::<Value, Stop>(
                how_many(v),
            ) by {
            reveal(call);
            reveal(function);
            assert(seq![v][0] == v);
        }
    }
    lemma_call_worth(w, called, means::Function::Size, seq![of], s, seq![v], how_many(v));
}

/// Nothing is above a number.
proof fn lemma_nothing_above(e: Env, own: Map<Text, Text>, op: means::Op, case: Case)
    requires
        op == means::Op::Gt,
    ensures
        !one_meets(e, own, op, case, Value::Missing, seq![Value::Int(0)]),
{
    let all = opentide_semantics::value::listed(one(Value::Missing));
    assert(all =~= seq![Value::Missing]) by {
        reveal_with_fuel(one, 2);
    }
}

/// `concat` is a function of no options.
proof fn lemma_concat_named()
    ensures
        function_of("concat"@) == Some(
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
        ),
{
    reveal_strlit("split");
    reveal_strlit("get");
    reveal_strlit("join");
    reveal_strlit("size");
    reveal_strlit("list");
    reveal_strlit("concat");
    reveal_strlit("lower");
    reveal_strlit("upper");
}

/// The identity of an event, `__` and the place of an element, joined.
proof fn lemma_id_joined(w: World, called: Term, args: Seq<Term>, s: Scope, id: Value, place: Value)
    requires
        made_call(called, means::Function::Concat { missing: means::Choice::Set("spread"@) }, args),
        args.len() == 3,
        worth(w, args[0], s, id),
        worth(w, args[1], s, Value::Str("__"@)),
        worth(w, args[2], s, place),
        !(id is Missing) && one_string(id),
        place is Int,
    ensures
        worth(w, called, s, id_at(id, place)),
{
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    let values = seq![id, Value::Str("__"@), place];
    let shown = id_at(id, place);
    assert(as_text(id) is Some) by {
        reveal_with_fuel(one, 3);
    }
    assert(as_text(Value::Str("__"@)) == Some("__"@)) by {
        reveal_with_fuel(one, 2);
    }
    assert(as_text(place) == Some(text_of(place))) by {
        reveal_with_fuel(one, 2);
    }
    let parts = seq![text_of(id), "__"@, text_of(place)];
    assert(all_texts(values) == Some(parts)) by {
        reveal_with_fuel(all_texts, 5);
        assert(values.drop_last() =~= seq![id, Value::Str("__"@)]);
        assert(values.drop_last().drop_last() =~= seq![id]);
        assert(values.drop_last().drop_last().drop_last() =~= Seq::empty());
        assert(all_texts(values)->0 =~= parts);
    }
    assert(joined(parts, Seq::empty()) =~= text_of(id) + "__"@ + text_of(place)) by {
        reveal_with_fuel(joined, 5);
        assert(parts.drop_last() =~= seq![text_of(id), "__"@]);
        assert(parts.drop_last().drop_last() =~= seq![text_of(id)]);
    }
    assert(together(values, Seq::empty()) == shown);
    assert(comes_out(w.env, f, values, shown)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(shown) by {
            lemma_concat(w.env, values, inner);
        }
    }
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        s,
        values[i],
    ) by {}
    lemma_call_worth(w, called, f, args, s, values, shown);
}

/// What the plan of the second `map` is.
proof fn lemma_remade_says(
    base: formal::Json,
    node: formal::Json,
    under: formal::Json,
    of: Seq<(String, Term)>,
    drops: Seq<String>,
    like: Text,
    likes: Seq<Json>,
    p: means::Plan,
    array: Text,
)
    requires
        is_node(
            base,
            "map"@,
            seq![("input"@, under), ("set"@, each_pair(of)), ("drop"@, each(drops))],
        ),
        put_in(base, "drop_like"@, json_list(likes), node),
        likes.len() == 1,
        json(likes[0]) == formal::Json::Str(like),
        says_plan(node, p),
    ensures
        p matches means::Plan::Map { input: e, set, keep, drop } && says_plan(under, *e)
            && keep is None && drop.names == drops.map_values(|n: String| n@) && drop.like == seq![
            like,
        ] && set.len() == of.len() && (forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i].0@ && says_term(
                of[i].1.formal(),
                set[i].1,
            )),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("map");
    let members = seq![("input"@, under), ("set"@, each_pair(of)), ("drop"@, each(drops))];
    lemma_node(base, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "drop"@);
    lemma_map_says(node, p);
    let listed_like = json_list(likes);
    assert(listed_like->List_0 =~= seq![formal::Json::Str(like)]);
    if let means::Plan::Map { set, drop, .. } = p {
        assert(set.len() == of.len()) by {
            assert(each_pair(of)->List_0.len() == of.len());
        }
        assert forall|i: int| 0 <= i < of.len() implies (#[trigger] set[i]).0 == of[i].0@
            && says_term(of[i].1.formal(), set[i].1) by {
            assert(each_pair(of)->List_0[i] == crate::made::pair(of[i]));
        }
        assert(form::names(each(drops)) == Some(drop.names));
        assert(drop.names =~= drops.map_values(|n: String| n@)) by {
            assert forall|i: int| 0 <= i < drops.len() implies drop.names[i]
                == #[trigger] drops[i]@ by {
                assert(each(drops)->List_0[i] == drops[i].formal());
            }
        }
        assert(form::names(listed_like) == Some(drop.like));
        assert(drop.like =~= seq![like]) by {
            assert(listed_like->List_0[0] == formal::Json::Str(like));
        }
    }
}

/// Whether a query has the name of an array followed by what a field inside it goes on
/// with.
spec fn goes_on_in(query: Text, field: Text) -> bool {
    exists|i: int|
        0 <= i && i + field.len() < query.len() && #[trigger] query.subrange(i, i + field.len())
            == field && (query[i + field.len()] == '[' || query[i + field.len()] == '.')
}

/// A query that has not, names no field inside the array.
proof fn lemma_none_inside(query: Text, field: Text)
    requires
        field.len() > 0,
        field[0] != '@',
        field[0] != '#',
        !goes_on_in(query, field),
    ensures
        forall|name: Text|
            name.len() > 0 && #[trigger] query_name(query, name) ==> !inside(field, name),
{
    assert forall|name: Text| name.len() > 0 && #[trigger] query_name(query, name) implies !inside(
        field,
        name,
    ) by {
        if inside(field, name) {
            assert(name.take(field.len() as int)[0] == name[0]);
            let way = if piece_of(query, 0, name) {
                0int
            } else if piece_of(query, 1, name) {
                1int
            } else {
                2int
            };
            assert(piece_of(query, way, name));
            let (a, b) = choose|a: int, b: int| #[trigger]
                is_piece(query, way, a, b) && name == query.subrange(a, b);
            assert(query.subrange(a, a + field.len()) =~= name.take(field.len() as int));
            assert(query[a + field.len()] == name[field.len() as int]);
        }
    }
}

} // verus!

/// Whether the name of an array is one that the proof takes: no name of a row's own, no
/// `*`, no `]` at its end, and nothing in the query goes on from it as a field inside.
#[verus_spec(r =>
    ensures
        r ==> field@.len() > 0 && field@[0] != '$' && field@[0] != '@' && field@[0] != '#'
            && field@.last() != ']' && (forall|i: int| 0 <= i < field@.len() ==> field@[i] != '*')
            && !goes_on_in(query@, field@),
)]
fn plain_array(query: &str, field: &str) -> bool {
    let n = field.unicode_len();
    if n == 0 {
        return false;
    }
    let first = field.get_char(0);
    if first == '$' || first == '@' || first == '#' || field.get_char(n - 1) == ']' {
        return false;
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == field@.len(),
            k <= n,
            forall|i: int| 0 <= i < k ==> field@[i] != '*',
        decreases n - k,
    ))]
    while k < n {
        if field.get_char(k) == '*' {
            return false;
        }
        k += 1;
    }
    !goes_on(query, field)
}

/// Whether a text goes on from the name of an array as from a field inside it: `a.`,
/// `a[`, or either behind the backtick that closes the name.
#[verus_spec(r =>
    ensures
        !r ==> !goes_on_in(query@, field@),
)]
fn goes_on(query: &str, field: &str) -> bool {
    let n = field.unicode_len();
    let m = query.unicode_len();
    if m <= n {
        return false;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == field@.len(),
            m == query@.len(),
            n < m,
            at <= m - n,
            forall|i: int|
                0 <= i < at ==> !(#[trigger] query@.subrange(i, i + n) == field@ && (query@[i + n]
                    == '[' || query@[i + n] == '.')),
        decreases m - n - at,
    ))]
    while at < m - n {
        let after = query.get_char(at + n);
        // A name in backticks closes before it goes on.
        let closed =
            after == '`' && m - n - at > 1 && matches!(query.get_char(at + n + 1), '[' | '.');
        if after == '[' || after == '.' || closed {
            let mut same = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == field@.len(),
                    m == query@.len(),
                    at < m - n,
                    same <= n,
                    forall|i: int| 0 <= i < same ==> query@[at + i] == field@[i],
                ensures
                    same <= n,
                    same == n ==> forall|i: int| 0 <= i < n ==> query@[at + i] == field@[i],
                    same < n ==> query@[at + same] != field@[same as int],
                decreases n - same,
            ))]
            while same < n {
                if query.get_char(at + same) != field.get_char(same) {
                    break;
                }
                same += 1;
            }
            if same == n {
                return true;
            }
            proof! {
                assert(query@.subrange(at as int, at + n)[same as int] == query@[at + same]);
            }
        }
        at += 1;
    }
    false
}

/// The array of a `split()` that the proof takes.
#[verus_spec(r =>
    ensures
        r matches Some(field) ==> split_args(*call) == Some(field@),
)]
fn split_field(call: &Call) -> Option<String> {
    let parameters = ["field", "strip"];
    if call.stray || !each_once(call, &parameters) || switched(call, "strip", false) != Some(false)
    {
        return None;
    }
    let field = match given(call, "field") {
        Some(given) => {
            let written = text_written(given)?;
            let name = bare(written.as_str());
            // A name in backticks is left as it is written.
            if name.as_str().unicode_len() != written.as_str().unicode_len() {
                return None;
            }
            name
        }
        None => "_events".to_owned(),
    };
    if field.as_str().unicode_len() == 0 {
        return None;
    }
    proof! {
        reveal_strlit("_events");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "strip"@]);
    }
    Some(field)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `split()` of an array that is one column, where it is proved; else nothing is
    /// changed.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "split"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)),
            r ==> exists|s: Stage|
                array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(super) fn split_listed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some(field) = split_field(call) else {
            return false;
        };
        let field = field.as_str();
        if !flow.cols.lists.contains(field)
            || flow.cols.numbers.contains("@id")
            || field == "_index"
            || !plain_array(self.query, field)
        {
            return false;
        }
        // Elements that the query, or a saved search it calls, reads the fields of are
        // objects, which this does not split.
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.texts@.len(),
            decreases self.texts@.len() - i,
        ))]
        while i < self.texts.len() {
            if goes_on(self.texts[i], field) {
                return false;
            }
            i += 1;
        }
        // A name that every row has may not be that of a field inside the array, whose
        // column goes.
        let present = flow.cols.present.list();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= present@.len(),
                forall|i: int|
                    0 <= i < k ==> !goes_on_in(#[trigger] texts_of(present@)[i], field@),
            decreases present@.len() - k,
        ))]
        while k < present.len() {
            if goes_on(present[k].as_str(), field) {
                return false;
            }
            proof! { assert(texts_of(present@)[k as int] == present@[k as int]@); }
            k += 1;
        }
        proof! {
            reveal_strlit("@id");
            reveal_strlit("_index");
            lemma_number_name(flow.cols, "@id"@);
            lemma_columns_apart("@id"@, "@id"@);
            assert forall|name: Text| #[trigger]
                flow.cols.kept().0.contains(name) implies !goes_on_in(name, field@) by {
                assert(texts_of(present@).to_set().contains(name));
                let i = choose|i: int|
                    0 <= i < texts_of(present@).len() && texts_of(present@)[i] == name;
                assert(!goes_on_in(texts_of(present@)[i], field@));
            }
        }
        proof_decl! {
            let ghost (was, before) = (flow.may(), flow.cols.layout());
        }
        // A piece is a row of its own, and the plan keeps no order of them.
        let ordered = !flow.cols.no_order();
        if ordered {
            self.forget_order(flow);
        }
        proof_decl! { let ghost loose = flow.may(); }
        let fresh = !flow.cols.changed;
        if fresh {
            self.freshen(flow, at);
        }
        self.split_column_proved(call, flow, field, at);
        proof! {
            let array = field@;
            let query = self.query@;
            let named = |name: Text| query_name(query, name);
            let stage = super::super::super::stages::named::on_named(
                super::super::super::stages::arrays::in_any_order(
                    super::super::super::stages::arrays::split_lists(array),
                ),
                named,
            );
            let last = if fresh {
                behind(loose, each_by(as_it_was()))
            } else {
                loose
            };
            assert(flow.may() == behind(last, stage));
            assert forall|g: Ground, after: Events| #[trigger] behind(last, stage)(g, after)
                implies behind(was, stage)(g, after) by {
                if fresh {
                    lemma_freshened(g, loose, array, named, after);
                }
                if ordered {
                    lemma_order_absorbed(g, was, array, named, after);
                }
            }
            lemma_weaker(
                flow.plan.formal(),
                self.plans(),
                flow.shape(query),
                behind(last, stage),
                behind(was, stage),
            );
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            assert(split_means(query, before, *call, stage));
        }
        true
    }

    /// The rows taken in any order: what an order that a column has is lost to.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == old(flow).cols.layout(),
            final(flow).cols.kept().0 == old(flow).cols.kept().0,
            final(flow).cols.kept().1.len() == 0,
            final(flow).may() == behind(shuffled(old(flow).may()), each_by(as_it_was())),
    )]
    fn forget_order(&self, flow: &mut Flow) {
        proof_decl! {
            let ghost names = self.plans();
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
        }
        flow.cols.lose_order();
        proof! {
            lemma_forget(flow.plan.formal(), names, s, was);
            let t = flow.shape(query);
            assert(t.by =~= super::super::super::flow::sort_nodes::any_order());
            let more = behind(shuffled(was), each_by(as_it_was()));
            assert forall|g: Ground, a: Events| #[trigger] shuffled(was)(g, a) implies more(g, a) by {
                assert(each_by(as_it_was())(g, a, a));
                assert(all_alike(a, a));
            }
            lemma_weaker(flow.plan.formal(), names, t, shuffled(was), more);
            flow.said@ = more;
            lemma_behind_closed(shuffled(was), each_by(as_it_was()));
        }
    }

    /// A field as the events have it, and whether it is a number.
    #[verus_spec(r =>
        ensures
            field_worth(r.0, self.query@, cols.layout(), name@),
            field_number(self.query@, cols.layout(), name@, r.1),
            r.1 && name@ == "@id"@ ==> cols.layout().numbers.contains(column_of(name@)),
    )]
    fn fresh_term(
        &self,
        name: &str,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> (Term, bool) {
        let (term, number) = self.read(name, cols, at);
        proof! {
            let query = self.query@;
            let layout = cols.layout();
            reveal_strlit("@id");
            reveal_strlit("@timestamp");
            reveal_strlit("@ingesttimestamp");
            assert("@id"@.len() == 3 && "@timestamp"@.len() == 10 && "@ingesttimestamp"@.len() == 16);
            let g: Ground = arbitrary();
            let row: Record = arbitrary();
            let some = asked(g, query, layout, row);
            assert(some.cols == layout);
            assert(number == is_number(some, name@));
            assert(field_worth(term, query, layout, name@)) by {
                reveal(field_worth);
                assert(self.place(*cols) == (Place { query, cols: layout }));
            }
            assert(field_number(query, layout, name@, number)) by {
                reveal(field_number);
                assert forall|g: Ground, row: Record|
                    #![trigger sound(g, query, layout, row)]
                    sound(g, query, layout, row) implies number == is_number(
                    asked(g, query, layout, row),
                    name@,
                ) by {
                    let q = asked(g, query, layout, row);
                    assert(q.cols == layout);
                }
            }
        }
        (term, number)
    }

    /// `@id` and `@ingesttimestamp` of events that no stage has changed, each put in the
    /// column of its field: the same events, in rows that a later stage can copy.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            !old(flow).cols.layout().changed,
            old(flow).cols.kept().1.len() == 0,
            !old(flow).cols.layout().numbers.contains("@id"@),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout().changed,
            final(flow).cols.layout().lists == old(flow).cols.layout().lists,
            final(flow).cols.layout().elements == old(flow).cols.layout().elements,
            !final(flow).cols.layout().numbers.contains("@id"@),
            final(flow).cols.kept().0 == old(flow).cols.kept().0.remove("@id"@).remove(
                "@ingesttimestamp"@,
            ),
            final(flow).cols.kept().1.len() == 0,
            final(flow).may() == behind(old(flow).may(), each_by(as_it_was())),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn freshen(&self, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost names = self.plans();
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
            let ghost cols = start.cols.layout();
        }
        let (id, number) = self.fresh_term("@id", &flow.cols, at);
        let (ingest, timed) = self.fresh_term("@ingesttimestamp", &flow.cols, at);
        proof! {
            reveal_strlit("@id");
            assert(column_of("@id"@) == "@id"@);
            assert(!number);
        }
        flow.cols.set("@id", number);
        flow.cols.set("@ingesttimestamp", timed);
        flow.cols.changed = true;
        proof! {
            assert(flow.cols.layout() == (Layout {
                changed: true,
                ..set_in(set_in(cols, "@id"@, number), "@ingesttimestamp"@, timed)
            }));
            assert(flow.cols.kept().1 =~= Seq::empty());
        }
        let one_name = "@id".to_owned();
        let two_name = "@ingesttimestamp".to_owned();
        proof_decl! { let ghost of = seq![(one_name, id), (two_name, ingest)]; }
        let set = vec![(one_name, id), (two_name, ingest)];
        proof! { assert(set@ =~= of); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            reveal_strlit("@id");
            reveal_strlit("@ingesttimestamp");
            lemma_no_list_name(start.cols, "@id"@);
            lemma_no_list_name(start.cols, "@ingesttimestamp"@);
            let t = flow.shape(query);
            super::super::super::lemma_plans_vendors(*self);
            let does = as_it_was();
            assert(t.by =~= super::super::super::flow::sort_nodes::any_order());
            assert(s.by =~= t.by);
            let present = start.cols.kept().0;
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger (s.also)(g, row), (t.also)(g, new)]
                (s.also)(g, row) && (forall|c: Text|
                    c != "@id"@ && c != "@ingesttimestamp"@ ==> value_at(new, c) == value_at(
                        row,
                        c,
                    )) implies (t.also)(g, new) by {
                assert(all_there(present, row));
                assert forall|name: Text| #[trigger]
                    flow.cols.kept().0.contains(name) implies !(value_at(new, column_of(name)) is Missing) by {
                    assert(present.contains(name));
                    lemma_columns_apart(name, "@id"@);
                    lemma_columns_apart(name, "@ingesttimestamp"@);
                    assert(column_of("@id"@) == "@id"@);
                    assert(column_of("@ingesttimestamp"@) == "@ingesttimestamp"@);
                }
                assert(all_there(flow.cols.kept().0, new));
            }
            assert forall|p: means::Plan| #[trigger] says_plan(node.formal(), p) implies says_map(p, under, of, None, Seq::empty()) by {
                lemma_sets(node.formal(), under, of, p);
            }
            lemma_freshen_worth(of, names, s.query, s.cols);
            lemma_freshen_does(of, names, s, t, number, timed);
            assert forall|q: Asked| (#[trigger] fresh_values()(q)).len() == of.len() by {}
            lemma_mapped(node.formal(), under, of, None, Seq::empty(), names, s, t, was, fresh_values(), does);
            lemma_behind_closed(was, each_by(does));
            flow.said@ = behind(was, each_by(does));
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, behind(was, each_by(does)));
        }
    }

    /// The three nodes of [`Lowerer::split_listed`].
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            split_args(*call) == Some(field@),
            old(flow).cols.layout().lists.contains(list_column(field@)),
            old(flow).cols.layout().changed,
            forall|name: Text| #[trigger]
                old(flow).cols.kept().0.contains(name) ==> !goes_on_in(name, field@),
            old(flow).cols.kept().1.len() == 0,
            !old(flow).cols.layout().numbers.contains("@id"@),
            field@.len() > 0 && field@[0] != '$' && field@[0] != '@' && field@[0] != '#',
            field@.last() != ']',
            field@ != "_index"@,
            forall|i: int| 0 <= i < field@.len() ==> field@[i] != '*',
            !goes_on_in(self.query@, field@),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            exists|s: Stage|
                split_means(self.query@, old(flow).cols.layout(), *call, s)
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `call`")
    )]
    fn split_column_proved(&self, call: &Call, flow: &mut Flow, field: &str, at: ByteSpan) {
        proof_decl! {
            let ghost names = self.plans();
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
            let ghost cols = start.cols.layout();
        }
        // A row without the array is one that the vendor says nothing of.
        let empty = Choice::open(
            &self.profile.unknown("split_empty"),
            DropKeep::Drop,
            DropKeep::Keep,
        );
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let first = self.pieces_node(input, field, &flow.cols, at);
        proof_decl! { let ghost one_formal = first.formal(); }
        let expanded = self.expand_pieces(first, empty, at);
        proof_decl! { let ghost two_formal = expanded.formal(); }
        flow.plan = self.remake_node(expanded, field, at);
        proof! { assert(expands_pieces(two_formal, one_formal)); }
        let number = flow.cols.numbers.contains("_index");
        flow.cols.set(field, false);
        // An event that is kept as it is has the `_index` that it had.
        flow.cols.set("_index", number);
        flow.cols.changed = true;
        flow.cols.no_list(field);
        proof! {
            let after = flow.cols.layout();
            let t = flow.shape(query);
            lemma_columns_apart(field@, field@);
            reveal_strlit("_index");
            lemma_columns_apart("_index"@, "_index"@);
            assert(after.made =~= cols.made.insert(column_of(field@)).insert("_index"@));
            assert(after.numbers =~= cols.numbers.remove(column_of(field@)));
            assert(t.by =~= super::super::super::flow::sort_nodes::any_order());
            reveal_strlit("@id");
            lemma_no_list_name(start.cols, field@);
            lemma_no_list_name(start.cols, "_index"@);
            lemma_no_list_name(start.cols, "@id"@);
            assert(column_of(field@) == field@);
            assert(splittable(cols, field@));
            let array = field@;
            let named = |name: Text| query_name(query, name);
            lemma_none_inside(query, array);
            let present = start.cols.kept().0;
            assert(flow.cols.kept().0 =~= present.remove(array).remove("_index"@));
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger (s.also)(g, row), (s.also)(g, new)]
                (s.also)(g, row) && (forall|c: Text| #![trigger own(c)] !own(c) ==> value_at(new, c) == value_at(row, c))
                    implies (s.also)(g, new) by {
                assert(all_there(present, row));
                assert forall|name: Text| #[trigger] present.contains(name) implies !(value_at(
                    new,
                    column_of(name),
                ) is Missing) by {
                    lemma_columns_apart(name, name);
                }
                assert(all_there(present, new));
            }
            assert forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) implies carried(
                t,
                g,
                row,
                array,
            ) by {
                assert(all_there(present, row));
                lemma_carried(t, g, row, present, array);
            }
            lemma_pieces_flow_of(names, one_formal, under, s, was, array);
            lemma_split_column(flow.plan.formal(), one_formal, names, s, t, was, array, named);
            let stage = super::super::super::stages::named::on_named(
                super::super::super::stages::arrays::in_any_order(
                    super::super::super::stages::arrays::split_lists(array),
                ),
                named,
            );
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(split_means(query, cols, *call, stage));
        }
    }

    /// The `map` that puts the elements of the column of an array in the module's own.
    #[verus_spec(r =>
        requires
            cols.layout().lists.contains(list_column(array@)),
        ensures
            exists|of: Seq<(String, Term)>|
                #![trigger of.len()]
                of.len() == 1 && of[0].0@ == "$pieces"@
                    && (forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_map(p, input.formal(), of, None, Seq::empty()))
                    && worth_there(self.plans(), self.query@, cols.layout(), of[0].1, |q: Asked| held_list(q.row, array@)),
    )]
    fn pieces_node(
        &self,
        input: Plan,
        array: &str,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost under = input.formal(); }
        let elements = self.elements_of_column(array, cols, at);
        let name = "$pieces".to_owned();
        proof_decl! { let ghost of = seq![(name, elements)]; }
        let set = vec![(name, elements)];
        proof! { assert(set@ =~= of); }
        let node = input.map(set);
        let r = self.plan_placed(node, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies says_map(p, under, of, None, Seq::empty()) by {
                lemma_sets(node.formal(), under, of, p);
            }
            let query = self.query@;
            let layout = cols.layout();
            let says_list = |q: Asked| held_list(q.row, array@);
            assert forall|w: World, here: Scope|
                has_plans(w, self.plans()) && #[trigger] sound(ground(w), query, layout, here.row)
                    implies #[trigger] worth(w, of[0].1, here, says_list(asked(ground(w), query, layout, here.row))) by {
                let q = asked(ground(w), query, layout, here.row);
                assert(q.env == w.env);
                assert((Place { query, cols: layout }).sees(q, w, here));
                lemma_lists(ground(w), query, layout, here.row, array@);
                assert(read(q, list_column(array@)) == one(value_at(here.row, list_column(array@))));
            }
        }
        r
    }

    /// The `expand` of the module's column, one element in each row with its place.
    #[verus_spec(r =>
        ensures
            expands_pieces(r.formal(), input.formal()),
    )]
    fn expand_pieces(&self, input: Plan, empty: Choice<DropKeep>, at: ByteSpan) -> Plan {
        proof_decl! { let ghost under = input.formal(); }
        let pair = ("$pieces".to_owned(), "$piece".to_owned());
        proof_decl! { let ghost two = seq![pair]; }
        let pairs = vec![pair];
        proof! { assert(pairs@ =~= two); }
        proof_decl! { let ghost kept = empty.formal(); }
        let node = input.expand(pairs, DropKeep::Drop, empty, Maps::One);
        proof_decl! { let ghost first = node.formal(); }
        let place = "$place";
        let node = node.with("index", place);
        let r = self.plan_placed(node, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (p matches means::Plan::Expand { input: q, columns, index, maps, .. }
                && says_plan(under, *q)
                && columns == seq![("$pieces"@, "$piece"@)]
                && index == Some("$place"@)
                && maps == means::Choice::<Maps>::Set(Maps::One)) by {
                reveal_strlit("node");
                reveal_strlit("input");
                reveal_strlit("columns");
                reveal_strlit("index");
                reveal_strlit("missing");
                reveal_strlit("empty");
                reveal_strlit("maps");
                let of = seq![
                    ("input"@, under),
                    ("columns"@, each_two(two)),
                    ("missing"@, DropKeep::Drop.formal()),
                    ("empty"@, kept),
                    ("maps"@, Maps::One.formal()),
                ];
                assert(is_node(first, "expand"@, of));
                lemma_node(first, "expand"@, of);
                assert(of[0].0 == "input"@ && of[1].0 == "columns"@ && of[2].0 == "missing"@);
                assert(of[3].0 == "empty"@ && of[4].0 == "maps"@);
                lemma_expand_says(node.formal(), p);
                crate::made::Reads::lemma_reads(Maps::One);
                lemma_two_names(two);
                assert(two.map_values(|n: (String, String)| (n.0@, n.1@)) =~= seq![("$pieces"@, "$piece"@)]);
            }
        }
        r
    }

    /// The `map` behind it: the element, its place and `@id` in their fields, where the
    /// row has an element, and the module's columns and those inside the array gone.
    #[verus_spec(r =>
        requires
            array@.len() > 0,
            array@[0] != '$',
        ensures
            forall|base: formal::Json, p: means::Plan| #![trigger expands_pieces(input.formal(), base), says_plan(r.formal(), p)]
                expands_pieces(input.formal(), base) && says_plan(r.formal(), p) ==> says_remade(p, base, array@),
            forall|w: World, p: means::Plan| #[trigger] says_plan(r.formal(), p) && #[trigger] has_plans(w, self.plans())
                ==> gives_remade(w, p, array@),
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    fn remake_node(&self, input: Plan, array: &str, at: ByteSpan) -> Plan {
        proof_decl! { let ghost under = input.formal(); }
        let name = stored(array);
        let x1 = self.column_of_row("$piece", at);
        let y1 = self.column_of_row(name.as_str(), at);
        let x2 = self.column_of_row("$place", at);
        let y2 = self.column_of_row("_index", at);
        let x3 = self.id_at_place(at);
        let y3 = self.column_of_row("@id", at);
        proof_decl! { let ghost (g1, h1, g2, h2, g3, h3) = (x1, y1, x2, y2, x3, y3); }
        let value = self.if_split(x1, y1, at);
        let place = self.if_split(x2, y2, at);
        let id = self.if_split(x3, y3, at);
        let mut pattern = stored(array);
        pattern.push('[');
        pattern.push('*');
        let like = pattern.as_str();
        let first = (stored(array), value);
        let second = ("_index".to_owned(), place);
        let third = ("@id".to_owned(), id);
        proof_decl! { let ghost of = seq![first, second, third]; }
        let set = vec![first, second, third];
        proof! { assert(set@ =~= of); }
        let all = "$pieces".to_owned();
        let each = "$piece".to_owned();
        let position = "$place".to_owned();
        let whole = listed(array);
        proof_decl! { let ghost drops = seq![all, each, position, whole]; }
        let drop = vec![all, each, position, whole];
        proof! { assert(drop@ =~= drops); }
        let node = input.replace(set, drop);
        proof_decl! { let ghost base = node.formal(); }
        let quoted = text(like);
        proof_decl! { let ghost one_like = quoted; }
        let patterns = vec![quoted];
        proof_decl! { let ghost all_likes = patterns@; }
        let node = node.with("drop_like", list(patterns));
        let r = self.plan_placed(node, at);
        proof! {
            lemma_columns_apart(array@, array@);
            reveal_strlit("_index");
            reveal_strlit("@id");
            assert(like@ =~= column_of(array@) + seq!['[', '*']);
            assert(column_of(array@) == array@);
            assert forall|below: formal::Json, p: means::Plan| #![trigger expands_pieces(under, below), says_plan(r.formal(), p)]
                expands_pieces(under, below) && says_plan(r.formal(), p) implies says_remade(p, below, array@) by {
                lemma_remade_says(base, node.formal(), under, of, drops, like@, all_likes, p, array@);
                assert(drops.map_values(|n: String| n@) =~= gone(array@).names);
                assert(sets_to(array@) =~= seq![column_of(array@), "_index"@, "@id"@]);
                if let means::Plan::Map { input: e, .. } = p {
                    assert(says_plan(under, *e));
                }
            }
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (p matches means::Plan::Map { set: terms, .. }
                && terms.len() == 3 && says_term(of[0].1.formal(), terms[0].1)
                && says_term(of[1].1.formal(), terms[1].1) && says_term(of[2].1.formal(), terms[2].1)) by {
                lemma_remade_says(base, node.formal(), under, of, drops, like@, all_likes, p, array@);
            }
            assert forall|w: World, p: means::Plan| #[trigger] says_plan(r.formal(), p) && #[trigger] has_plans(w, self.plans())
                implies gives_remade(w, p, array@) by {
                if let means::Plan::Map { set: terms, .. } = p {
                    assert forall|here: Scope, k: int|
                        readable(here.row, array@) && 0 <= k < terms.len() implies #[trigger] crate::told::gives(
                        w,
                        terms[k].1,
                        here,
                        remakes(array@)(here.row)[k],
                    ) by {
                        let row = here.row;
                        let c = column_of(array@);
                        assert(c == array@);
                        assert(!own(c));
                        lemma_columns(row, array@);
                        let q = asked(ground(w), Seq::empty(), arbitrary(), row);
                        assert(q.row == row);
                        assert(read(q, "$piece"@) == value_at(row, "$piece"@));
                        assert(read(q, name@) == value_at(row, c)) by {
                            assert(name@ == c);
                        }
                        assert(one(value_at(row, "$place"@)) == value_at(row, "$place"@)) by {
                            reveal_with_fuel(one, 2);
                        }
                        assert(read(q, "$place"@) == value_at(row, "$place"@));
                        assert(read(q, "_index"@) == value_at(row, "_index"@));
                        assert(one(value_at(row, "@id"@)) == value_at(row, "@id"@)) by {
                            reveal_with_fuel(one, 3);
                        }
                        assert(read(q, "@id"@) == value_at(row, "@id"@));
                        let made_id = id_at(value_at(row, "@id"@), value_at(row, "$place"@));
                        assert(worth(w, g1, here, read(q, "$piece"@)));
                        assert(worth(w, h1, here, read(q, name@)));
                        assert(worth(w, g2, here, read(q, "$place"@)));
                        assert(worth(w, h2, here, read(q, "_index"@)));
                        assert(worth(w, g3, here, made_id));
                        assert(worth(w, h3, here, read(q, "@id"@)));
                        assert(worth(w, of[k].1, here, remakes(array@)(here.row)[k]));
                        assert(says_term(of[k].1.formal(), terms[k].1));
                    }
                }
            }
        }
        r
    }

    /// The value of the element where the row has one, else the one that it had.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, a: Value, b: Value|
                #![trigger worth(w, made, s, a), worth(w, old_value, s, b)]
                !(value_at(s.row, "$pieces"@) is Missing) && flat(value_at(s.row, "$pieces"@)) && (forall|c: Text| !own(c) ==> flat(#[trigger] value_at(s.row, c)))
                    && worth(w, made, s, a) && worth(w, old_value, s, b)
                    ==> worth(w, r, s, if takes_piece(s.row) { a } else { b }),
    )]
    fn if_split(&self, made: Term, old_value: Term, at: ByteSpan) -> Term {
        let pieces = self.column_of_row("$pieces", at);
        proof_decl! { let ghost held = pieces; }
        proof! {
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
        }
        proof_decl! { let ghost first_args = seq![held]; }
        let parts = vec![pieces];
        proof! { assert(parts@ =~= first_args); }
        let sized = plain_call("size", parts);
        proof_decl! { let ghost called = sized; }
        let size = term(&self.s, sized, at);
        let nought = self.whole(0, at);
        proof_decl! { let ghost (x, zero) = (size, nought); }
        let some = self.holds(size, Op::Gt, nought, at);
        proof_decl! { let ghost test = some; }
        let chosen = Term::choose(vec![(some, made)], Some(old_value));
        proof_decl! { let ghost choice = chosen; }
        let r = plain_term(&self.s, chosen, at);
        proof! {
            assert forall|w: World, s: Scope, a: Value, b: Value|
                #![trigger worth(w, made, s, a), worth(w, old_value, s, b)]
                !(value_at(s.row, "$pieces"@) is Missing) && flat(value_at(s.row, "$pieces"@)) && (forall|c: Text| !own(c) ==> flat(#[trigger] value_at(s.row, c)))
                    && worth(w, made, s, a) && worth(w, old_value, s, b)
                    implies worth(w, r, s, if takes_piece(s.row) { a } else { b }) by {
                lemma_columns(s.row, Seq::empty());
                let q = asked(ground(w), Seq::empty(), arbitrary(), s.row);
                assert(worth(w, held, s, read(q, "$pieces"@)));
                assert(read(q, "$pieces"@) == read_of(s.row, "$pieces"@));
                lemma_size(w, held, called, x, s);
                let raw = value_at(s.row, "$pieces"@);
                lemma_listed_one(raw);
                let v = one(raw);
                assert(v == read_of(s.row, "$pieces"@));
                let count = how_many(v);
                let n = opentide_semantics::value::listed(v).len() as int;
                let holds = takes_piece(s.row);
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies crate::told::gives(
                    w,
                    y,
                    s,
                    if holds { a } else { b },
                ) by {
                    assert(says_term(choice.formal(), y));
                    if let means::Term::Choose(ps, other) = y {
                        assert(ps.len() == 1);
                        assert(says(test.formal(), ps[0].0));
                        assert(worth(w, zero, s, Value::Int(0)));
                        let values = seq![Value::Int(0)];
                        lemma_tests_tell(w, ps[0].0, x, Op::Gt, seq![zero], s, count, values);
                        let t = ps[0].0->Test_0;
                        let case = opentide_semantics::env::taken(w.env, t.case);
                        if fits(n) {
                            assert(count == Value::Int(n));
                            lemma_above(w.env, w.module.tokenizers, n, 0);
                            assert(case == Case::Exact);
                        } else {
                            lemma_nothing_above(w.env, w.module.tokenizers, t.op, case);
                        }
                        assert(crate::told::tells(w, ps[0].0, s, holds));
                        assert(says_term(made.formal(), ps[0].1));
                        assert(says_term(old_value.formal(), *other->0));
                        assert(crate::told::gives(w, ps[0].1, s, a));
                        assert(crate::told::gives(w, *other->0, s, b));
                        crate::told::algebra::lemma_choose_gives(
                            w,
                            ps,
                            other,
                            s,
                            if holds { 0int } else { 1int },
                            seq![holds],
                            if holds { a } else { b },
                        );
                    }
                }
            }
        }
        r
    }

    /// `@id` with the place of the element: none for an event without one.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope|
                one_string(value_at(s.row, "@id"@)) && value_at(s.row, "$place"@) is Int && (forall|c: Text| !own(c) ==> flat(#[trigger] value_at(s.row, c)))
                    ==> #[trigger] worth(w, r, s, id_at(value_at(s.row, "@id"@), value_at(s.row, "$place"@))),
    )]
    fn id_at_place(&self, at: ByteSpan) -> Term {
        let id = self.column_of_row("@id", at);
        let written = Term::text("__");
        proof_decl! { let ghost words = written; }
        let between = plain_term(&self.s, written, at);
        let place = self.column_of_row("$place", at);
        proof_decl! { let ghost args = seq![id, between, place]; }
        let parts = vec![id, between, place];
        proof! { assert(parts@ =~= args); reveal_strlit("concat"); lemma_concat_named(); }
        let joined_up = plain_call("concat", parts);
        proof_decl! { let ghost called = joined_up; }
        let of = term(&self.s, joined_up, at);
        let present_id = self.column_of_row("@id", at);
        proof_decl! { let ghost asked_of = present_id; }
        let there = placed::present(&self.s, present_id, at);
        proof_decl! { let ghost test = there; }
        let chosen = Term::choose(vec![(there, of)], None);
        proof_decl! { let ghost choice = chosen; }
        let r = plain_term(&self.s, chosen, at);
        proof! {
            assert forall|w: World, s: Scope|
                one_string(value_at(s.row, "@id"@)) && value_at(s.row, "$place"@) is Int && (forall|c: Text| !own(c) ==> flat(#[trigger] value_at(s.row, c)))
                    implies #[trigger] worth(w, r, s, id_at(value_at(s.row, "@id"@), value_at(s.row, "$place"@))) by {
                lemma_columns(s.row, "@id"@);
                let v = value_at(s.row, "@id"@);
                let p = value_at(s.row, "$place"@);
                let shown = id_at(v, p);
                let q = asked(ground(w), Seq::empty(), arbitrary(), s.row);
                assert(one(v) == v && one(p) == p) by {
                    reveal_with_fuel(one, 3);
                }
                assert(worth(w, args[0], s, read(q, "@id"@)));
                assert(worth(w, args[2], s, read(q, "$place"@)));
                assert(worth(w, asked_of, s, read(q, "@id"@)));
                lemma_text_worth(w, words, s, "__"@);
                assert(worth(w, asked_of, s, v));
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies crate::told::gives(
                    w,
                    y,
                    s,
                    shown,
                ) by {
                    assert(says_term(choice.formal(), y));
                    if let means::Term::Choose(ps, other) = y {
                        assert(ps.len() == 1);
                        assert(says(test.formal(), ps[0].0));
                        assert(true_when(w, test, s, !(v is Missing)));
                        let holds = !(v is Missing);
                        if holds {
                            lemma_id_joined(w, called, args, s, v, p);
                            assert(says_term(of.formal(), ps[0].1));
                            assert(worth(w, of, s, shown));
                        }
                        crate::told::algebra::lemma_choose_gives(
                            w,
                            ps,
                            other,
                            s,
                            if holds { 0int } else { 1int },
                            seq![holds],
                            shown,
                        );
                    }
                }
            }
        }
        r
    }
}
