//! `array:append()` of an array held as fields, whose new values are literals and field
//! names: a `map` that counts the elements there are, one that holds the new values, one
//! that sets the fields, and one that drops the two columns. Of an array that is one
//! column it is a `map` that sets the column to the list with the new values behind it.
//! Every other case is left to the code behind the entry.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Expr;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call as call_of, function, get};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, own, value_at};
use vstd::prelude::*;

use super::super::super::Columns;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_column_of_the_name, lemma_element_name, lemma_last_open, lemma_parts_set,
    lemma_still_sound, list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::list_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{alike, event_of, flat as flat_value, is_row};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{last_open, list_of, numbered};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{full_with, longer_than_read, parts_written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::row_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{self, written};
#[cfg(verus_keep_ghost)]
use super::array_filter::{
    Says, elements_of, lemma_column_reads, lemma_element_read, lemma_reads_column,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;

use super::super::super::elements::{ELEMENTS, field_at, flat};
use super::super::super::names::has_char;
use super::super::super::steps::written::{each_once, given, items_in, text_written};
use super::super::super::{Flow, Lowerer};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, how_many, lemma_call_worth, made_call};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::Why;
use crate::form::{Op, Plan, Predicate, Term};
use crate::placed::{self, term};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_flow::{
    appendable, counted_row, counts, held_of, held_row, holds_new, lemma_append_flow, sets_places,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_nodes::{first_from, lemma_first_from};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_stage::{
    count_says, first_col, held_says, new_values, of_asked, place_says, places, same_new,
    set_value, written_col,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_nodes::{lemma_cell, lemma_digits_decimal};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_drops, lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::{lemma_field_steady, same_columns};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Shape, asked, behind, each_by, flows, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::unsaid_value;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, arg_value, column_of, field, list_column, read, value};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    append_args, append_does, array_append_means, array_in, array_means,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{nth, there};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_not_present_tells, lemma_tests_tell, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

verus! {

/// The values that are there.
spec fn those(of: Seq<Value>) -> Seq<Value> {
    of.filter(|v: Value| there(v))
}

proof fn lemma_those(of: Seq<Value>)
    ensures
        opentide_semantics::function::present(of) == those(of),
{
    reveal(Seq::filter);
    assert((|v: Value| !(v is Missing)) =~= (|v: Value| there(v)));
}

/// A literal, or the name of a field.
spec fn plain(a: Arg) -> bool {
    a.is matches Given::Expr(x) && match x.is {
        Kind::Text(_) => true,
        Kind::Number(_) => true,
        Kind::Bool(..) => true,
        Kind::Name(n) => n@.len() > 0 && !n@.contains('*'),
        _ => false,
    }
}

/// Whether it is a name.
spec fn is_name(a: Arg) -> bool {
    a.is matches Given::Expr(x) && x.is is Name
}

/// The name that it is.
spec fn name_of(a: Arg) -> Text {
    match a.is {
        Given::Expr(x) => match x.is {
            Kind::Name(n) => n@,
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// What such a value is.
spec fn plain_value(q: Asked, a: Arg) -> Value {
    match a.is {
        Given::Expr(x) => match x.is {
            Kind::Name(n) => field(q, n@),
            _ => arg_value(q, a, 0),
        },
        _ => Value::Missing,
    }
}

/// It is what the meaning says of the argument, one string, and read of the fields alone.
proof fn lemma_plain(q: Asked, p: Asked, a: Arg, depth: nat)
    requires
        plain(a),
        depth < super::super::super::meaning::DEPTH,
    ensures
        arg_value(q, a, depth) == plain_value(q, a),
        is_name(a) || plain_value(q, a) == plain_value(p, a),
        !is_name(a) ==> one_string(plain_value(q, a)),
{
    reveal_with_fuel(arg_value, 2);
    reveal_with_fuel(value, 2);
}

/// The new values read only the fields, and are one string each.
proof fn lemma_values(
    query: Text,
    cols: super::super::super::meaning::Layout,
    args: Seq<Arg>,
    depth: nat,
)
    requires
        depth < super::super::super::meaning::DEPTH,
        forall|i: int| 0 <= i < args.len() ==> plain(#[trigger] args[i]),
    ensures
        same_new(query, cols, args, depth),
        forall|g: crate::told::plans::Ground, row: Record, i: int|
            sound(g, query, cols, row) && 0 <= i < new_values(
                asked(g, query, cols, row),
                args,
                depth,
            ).len() ==> one_string(
                #[trigger] new_values(asked(g, query, cols, row), args, depth)[i],
            ),
{
    assert forall|g: crate::told::plans::Ground, row: Record, new: Record|
        #![trigger new_values(asked(g, query, cols, new), args, depth), sound(g, query, cols, row)]
        sound(g, query, cols, row) && sound(g, query, cols, new) && same_columns(
            row,
            new,
        ) implies new_values(asked(g, query, cols, new), args, depth) == new_values(
        asked(g, query, cols, row),
        args,
        depth,
    ) by {
        let (q, p) = (asked(g, query, cols, row), asked(g, query, cols, new));
        assert(args.map_values(|v: Arg| arg_value(p, v, depth)) =~= args.map_values(
            |v: Arg| arg_value(q, v, depth),
        )) by {
            assert forall|i: int| 0 <= i < args.len() implies arg_value(p, args[i], depth)
                == arg_value(q, #[trigger] args[i], depth) by {
                let a = args[i];
                lemma_plain(p, q, a, depth);
                lemma_plain(q, p, a, depth);
                if is_name(a) {
                    let n = name_of(a);
                    lemma_field_steady(query, cols, n);
                    let says = |q: Asked| field(q, n);
                    assert(says(p) == says(q));
                }
            }
        }
    }
    assert forall|g: crate::told::plans::Ground, row: Record, i: int|
        sound(g, query, cols, row) && 0 <= i < new_values(
            asked(g, query, cols, row),
            args,
            depth,
        ).len() implies one_string(
        #[trigger] new_values(asked(g, query, cols, row), args, depth)[i],
    ) by {
        let q = asked(g, query, cols, row);
        let all = args.map_values(|v: Arg| arg_value(q, v, depth));
        let keep = |v: Value| there(v);
        let found = new_values(q, args, depth)[i];
        assert(all.filter(keep).contains(found));
        all.lemma_filter_contains_rev(keep, found);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == found;
        let a = args[k];
        lemma_plain(q, q, a, depth);
        if is_name(a) {
            let n = name_of(a);
            lemma_field_steady(query, cols, n);
            let says = |q: Asked| field(q, n);
            assert(super::super::super::seen::one_string(says(q))) by {
                assert(cols.elements == Map::<Text, Text>::empty());
                super::super::super::columns::lemma_field_one_string(q, n);
            }
        }
    }
}

/// An element's name is the field the lowering reads.
proof fn lemma_element_is(array: Text, k: nat)
    ensures
        super::super::super::meaning::element_field(array, k as int) == nth(array, k),
        nth(array, k).len() > 0,
{
    lemma_digits_decimal(k);
}

/// An element of an array that is no column of a list may be set.
proof fn lemma_can_set(cols: super::super::super::meaning::Layout, array: Text, k: nat)
    requires
        !cols.lists.contains(list_column(array)),
        !cols.lists.contains(column_of(nth(array, k))),
    ensures
        super::super::super::flow::columns::can_set(cols, nth(array, k)),
{
    let name = nth(array, k);
    lemma_element_is(array, k);
    super::super::super::flow::arrays::split_written::lemma_element_name(array, k);
    assert(name.take(array.len() as int) =~= array);
}

/// Whether the first of some predicates that holds is at this place.
spec fn first_says(
    w: World,
    cases: Seq<(Predicate, Term)>,
    other: Term,
    s: Scope,
    holds: Seq<bool>,
    n: int,
) -> bool {
    &&& holds.len() == cases.len()
    &&& 0 <= n <= cases.len()
    &&& forall|j: int| 0 <= j < cases.len() ==> true_when(w, (#[trigger] cases[j]).0, s, holds[j])
    &&& forall|j: int| 0 <= j < n ==> !#[trigger] holds[j]
    &&& n < cases.len() ==> holds[n] && worth(w, cases[n].1, s, Value::Int(n))
    &&& n == cases.len() ==> worth(w, other, s, Value::Int(n))
}

/// The operator that a comparison is read with.
pub(super) open spec fn op_of(op: Op) -> means::Op {
    match op {
        Op::Ge => means::Op::Ge,
        Op::Lt => means::Op::Lt,
        _ => means::Op::Eq,
    }
}

/// Whether a predicate holds or not, and as the numbers stand where both are whole.
pub(super) open spec fn compares(
    w: World,
    p: Predicate,
    s: Scope,
    op: means::Op,
    x: int,
    v: Value,
) -> bool {
    exists|h: bool| #[trigger]
        true_when(w, p, s, h) && (v is Int ==> h == int_meets(op, x, v->Int_0))
}

/// Whether a row has the count and holds values that the third node reads.
spec fn placeable(row: Record) -> bool {
    &&& value_at(row, "$first"@) is Int
    &&& 0 <= value_at(row, "$first"@)->Int_0 <= 17
    &&& forall|i: int|
        0 <= i < listed(value_at(row, "$written"@)).len() ==> !(#[trigger] listed(
            value_at(row, "$written"@),
        )[i] is List)
    &&& value_at(row, "$first"@) != Value::Int(17) ==> value_at(row, "$written"@) is List && listed(
        value_at(row, "$written"@),
    ).len() <= i64::MAX && forall|i: int|
        0 <= i < listed(value_at(row, "$written"@)).len() ==> !(#[trigger] listed(
            value_at(row, "$written"@),
        )[i] is Missing)
}

/// A value read as one is listed as it is.
proof fn lemma_one_listed(v: Value)
    requires
        forall|i: int| 0 <= i < listed(v).len() ==> !(#[trigger] listed(v)[i] is List),
    ensures
        listed(opentide_semantics::value::one(v)) == listed(v),
        v is List && (forall|i: int|
            0 <= i < listed(v).len() ==> !(#[trigger] listed(v)[i] is Missing)) ==> how_many(
            opentide_semantics::value::one(v),
        ) == how_many(v),
{
    reveal_with_fuel(opentide_semantics::value::one, 3);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(listed(v)[0] is List));
            assert(listed(items[0]) =~= items);
            if !(listed(v)[0] is Missing) {
                assert(how_many(items[0]) == how_many(v));
            }
        }
    }
}

/// The term of an argument is worth what the argument is.
#[verifier::opaque]
spec fn of_the_arg(place: Place, term: Term, a: Arg, depth: nat) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) ==> worth(w, term, s, arg_value(q, a, depth))
}

/// The list of some terms is that of the values that are there.
#[verifier::opaque]
spec fn lists_those(r: Term, values: Seq<Term>) -> bool {
    forall|w: World, s: Scope, of: Seq<Value>|
        values.len() == of.len() && (forall|i: int|
            0 <= i < values.len() ==> worth(w, #[trigger] values[i], s, of[i]))
            ==> #[trigger] worth(w, r, s, Value::List(those(of)))
}

/// The term counts the elements there are.
#[verifier::opaque]
pub(super) open spec fn counts_first(place: Place, r: Term, array: Text) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) ==> worth(w, r, s, count_says(q, array))
}

/// The term is one of two, by the count in the row.
#[verifier::opaque]
spec fn holds_either(place: Place, r: Term, list: Term, asked_for: Term) -> bool {
    forall|q: Asked, w: World, s: Scope, l: Value, a: Value|
        #![trigger place.sees(q, w, s), worth(w, list, s, l), worth(w, asked_for, s, a)]
        place.sees(q, w, s) && value_at(s.row, "$first"@) is Int && worth(w, list, s, l) && worth(
            w,
            asked_for,
            s,
            a,
        ) ==> worth(
            w,
            r,
            s,
            if value_at(s.row, "$first"@) == Value::Int(17) {
                a
            } else {
                l
            },
        )
}

/// The term of the second node is worth what the values held are.
#[verifier::opaque]
spec fn holds_values(place: Place, r: Term, args: Seq<Arg>, depth: nat, at: ByteSpan) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) && value_at(s.row, "$first"@) is Int ==> worth(
            w,
            r,
            s,
            held_of(q, args, depth, at),
        )
}

/// The term sets a place of the array.
#[verifier::opaque]
spec fn sets_at(place: Place, r: Term, element: Text, k: nat) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) && placeable(s.row) ==> worth(
            w,
            r,
            s,
            set_value(
                value_at(s.row, "$first"@),
                value_at(s.row, "$written"@),
                field(q, element),
                k,
            ),
        )
}

/// A plan of a draft is a `map`.
#[verifier::opaque]
spec fn maps(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    drop: Seq<Text>,
) -> bool {
    forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_map(p, input, of, None, drop)
}

/// The term of a number of values.
#[verifier::opaque]
spec fn sizes(r: Term, of: Term) -> bool {
    forall|w: World, s: Scope, v: Value| #[trigger]
        worth(w, of, s, v) ==> worth(w, r, s, how_many(v))
}

/// The term of an item.
#[verifier::opaque]
spec fn gets(r: Term, of: Term, place: Term) -> bool {
    forall|w: World, s: Scope, v: Value, i: int|
        #![trigger worth(w, of, s, v), worth(w, place, s, Value::Int(i))]
        worth(w, of, s, v) && worth(w, place, s, Value::Int(i)) ==> worth(
            w,
            r,
            s,
            get(v, Value::Int(i)),
        )
}

/// The term of a difference of two small numbers.
#[verifier::opaque]
spec fn takes_away(r: Term, a: Term, b: Term) -> bool {
    forall|w: World, s: Scope, x: int, y: int|
        #![trigger worth(w, a, s, Value::Int(x)), worth(w, b, s, Value::Int(y))]
        worth(w, a, s, Value::Int(x)) && worth(w, b, s, Value::Int(y)) && 0 <= x < 0x1_0000 && 0
            <= y < 0x1_0000 ==> worth(w, r, s, Value::Int(x - y))
}

/// The predicate of a comparison.
#[verifier::opaque]
pub(super) open spec fn compares_to(r: Predicate, a: Term, op: means::Op, b: Term) -> bool {
    forall|w: World, s: Scope, x: int, v: Value|
        #![trigger worth(w, a, s, Value::Int(x)), worth(w, b, s, v)]
        worth(w, a, s, Value::Int(x)) && worth(w, b, s, v) && !(v is List) ==> compares(
            w,
            r,
            s,
            op,
            x,
            v,
        )
}

/// The predicate that both of two hold.
#[verifier::opaque]
spec fn joins(r: Predicate, a: Predicate, b: Predicate) -> bool {
    forall|w: World, s: Scope, x: bool, y: bool|
        #![trigger true_when(w, a, s, x), true_when(w, b, s, y)]
        true_when(w, a, s, x) && true_when(w, b, s, y) ==> true_when(w, r, s, x && y)
}

/// The term of the first of two cases that holds.
#[verifier::opaque]
spec fn picks(r: Term, p1: Predicate, t1: Term, p2: Predicate, t2: Term, other: Term) -> bool {
    forall|w: World, s: Scope, x: bool, y: bool, u: Value, v: Value, o: Value|
        #![trigger true_when(w, p1, s, x), true_when(w, p2, s, y), worth(w, t1, s, u), worth(w, t2, s, v), worth(w, other, s, o)]
        true_when(w, p1, s, x) && true_when(w, p2, s, y) && worth(w, t1, s, u) && worth(w, t2, s, v)
            && worth(w, other, s, o) ==> worth(
            w,
            r,
            s,
            if x {
                u
            } else if y {
                v
            } else {
                o
            },
        )
}

/// What the terms of one place are worth of a row that has the count and the values.
#[verifier::spinoff_prover]
proof fn lemma_place_worth(
    w: World,
    s: Scope,
    r: Term,
    old_value: Term,
    place: Term,
    first: Term,
    written: Term,
    nought: Term,
    past: Term,
    count: Term,
    from: Term,
    after: Predicate,
    under: Predicate,
    within: Predicate,
    more: Predicate,
    got: Term,
    appended: Term,
    old: Value,
    k: int,
)
    requires
        placeable(s.row),
        0 <= k < 0x100,
        sizes(count, written),
        takes_away(from, place, first),
        compares_to(after, from, means::Op::Ge, nought),
        compares_to(under, from, means::Op::Lt, count),
        joins(within, after, under),
        compares_to(more, first, means::Op::Eq, past),
        gets(got, written, place),
        gets(appended, written, from),
        picks(r, more, got, within, appended, old_value),
        worth(w, old_value, s, old),
        worth(w, place, s, Value::Int(k)),
        worth(w, first, s, value_at(s.row, "$first"@)),
        worth(w, written, s, opentide_semantics::value::one(value_at(s.row, "$written"@))),
        worth(w, nought, s, Value::Int(0)),
        worth(w, past, s, Value::Int(17)),
    ensures
        worth(
            w,
            r,
            s,
            set_value(value_at(s.row, "$first"@), value_at(s.row, "$written"@), old, k as nat),
        ),
{
    let n = value_at(s.row, "$first"@)->Int_0;
    let raw = value_at(s.row, "$written"@);
    let held = opentide_semantics::value::one(raw);
    lemma_one_listed(raw);
    let many = how_many(held);
    let diff = Value::Int(k - n);
    assert(worth(w, count, s, many)) by {
        reveal(sizes);
    }
    assert(worth(w, from, s, diff)) by {
        reveal(takes_away);
    }
    assert(compares(w, after, s, means::Op::Ge, k - n, Value::Int(0))) by {
        reveal(compares_to);
    }
    assert(compares(w, under, s, means::Op::Lt, k - n, many)) by {
        reveal(compares_to);
    }
    assert(compares(w, more, s, means::Op::Eq, n, Value::Int(17))) by {
        reveal(compares_to);
    }
    let below = choose|h: bool| #[trigger]
        true_when(w, under, s, h) && (many is Int ==> h == int_meets(
            means::Op::Lt,
            k - n,
            many->Int_0,
        ));
    let h1 = choose|h: bool| #[trigger]
        true_when(w, after, s, h) && (Value::Int(0) is Int ==> h == int_meets(
            means::Op::Ge,
            k - n,
            Value::Int(0)->Int_0,
        ));
    let h0 = choose|h: bool| #[trigger]
        true_when(w, more, s, h) && (Value::Int(17) is Int ==> h == int_meets(
            means::Op::Eq,
            n,
            Value::Int(17)->Int_0,
        ));
    assert(true_when(w, within, s, h1 && below)) by {
        reveal(joins);
    }
    let a = get(held, Value::Int(k));
    let b = get(held, diff);
    assert(worth(w, got, s, a) && worth(w, appended, s, b)) by {
        reveal(gets);
    }
    assert(a == get(raw, Value::Int(k)));
    assert(b == get(raw, diff));
    let target = if h0 {
        a
    } else if h1 && below {
        b
    } else {
        old
    };
    assert(worth(w, r, s, target)) by {
        reveal(picks);
    }
    if n != 17 {
        assert(raw is List);
        assert(listed(raw).len() <= i64::MAX ==> many == Value::Int(listed(raw).len() as int));
    }
}

/// A comparison of two whole numbers.
pub(super) open spec fn int_meets(op: means::Op, a: int, b: int) -> bool {
    match op {
        means::Op::Ge => a >= b,
        means::Op::Lt => a < b,
        _ => a == b,
    }
}

proof fn lemma_positive(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_positive((n - 1) as nat);
    }
}

pub(super) proof fn lemma_ints(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    a: int,
    b: int,
)
    requires
        op == means::Op::Ge || op == means::Op::Lt || op == means::Op::Eq,
    ensures
        crate::told::one_meets(
            e,
            own,
            op,
            opentide_semantics::words::Case::Exact,
            Value::Int(a),
            seq![Value::Int(b)],
        ) == int_meets(op, a, b),
{
    let same = crate::told::plain(op, opentide_semantics::words::Case::Exact);
    lemma_positive(1074);
    let unit = opentide_semantics::value::two_to(1074) as int;
    assert((a * unit >= b * unit) == (a >= b) && (a * unit < b * unit) == (a < b) && (a * unit == b
        * unit) == (a == b)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(opentide_semantics::test::compare(e, own, same, Value::Int(a), Value::Int(b)) is True
        == int_meets(op, a, b));
    let all = listed(opentide_semantics::value::one(Value::Int(a)));
    let values = seq![Value::Int(b)];
    assert(all =~= seq![Value::Int(a)]);
    if int_meets(op, a, b) {
        assert(opentide_semantics::test::compare(e, own, same, all[0], values[0]) is True);
    }
}

/// What is read of the two columns that hold the count and the values.
proof fn lemma_the_two_read(q: Asked, row: Record)
    requires
        q.row == row,
        placeable(row),
    ensures
        read(q, "$first"@) == value_at(row, "$first"@),
        read(q, "$written"@) == opentide_semantics::value::one(value_at(row, "$written"@)),
{
    reveal_strlit("$first");
    reveal_strlit("$written");
    lemma_cell(row, "$first"@);
    lemma_cell(row, "$written"@);
}

/// The terms of one place set it.
#[verifier::spinoff_prover]
proof fn lemma_place_set(
    at_place: Place,
    r: Term,
    element: Text,
    k: int,
    old_value: Term,
    place: Term,
    first: Term,
    written: Term,
    nought: Term,
    past: Term,
    count: Term,
    from: Term,
    after: Predicate,
    under: Predicate,
    within: Predicate,
    more: Predicate,
    got: Term,
    appended: Term,
)
    requires
        0 <= k < 0x100,
        forall|q: Asked, w: World, s: Scope| #[trigger]
            at_place.sees(q, w, s) ==> worth(w, old_value, s, field(q, element)),
        forall|w: World, s: Scope| #[trigger] worth(w, place, s, Value::Int(k)),
        forall|q: Asked, w: World, s: Scope|
            #![trigger worth(w, first, s, read(q, "$first"@))]
            q.row == s.row ==> worth(w, first, s, read(q, "$first"@)),
        forall|q: Asked, w: World, s: Scope|
            #![trigger worth(w, written, s, read(q, "$written"@))]
            q.row == s.row ==> worth(w, written, s, read(q, "$written"@)),
        forall|w: World, s: Scope| #[trigger] worth(w, nought, s, Value::Int(0)),
        forall|w: World, s: Scope| #[trigger] worth(w, past, s, Value::Int(17)),
        sizes(count, written),
        takes_away(from, place, first),
        compares_to(after, from, means::Op::Ge, nought),
        compares_to(under, from, means::Op::Lt, count),
        joins(within, after, under),
        compares_to(more, first, means::Op::Eq, past),
        gets(got, written, place),
        gets(appended, written, from),
        picks(r, more, got, within, appended, old_value),
    ensures
        sets_at(at_place, r, element, k as nat),
{
    reveal(sets_at);
    assert forall|q: Asked, w: World, s: Scope| #[trigger]
        at_place.sees(q, w, s) && placeable(s.row) implies worth(
        w,
        r,
        s,
        set_value(
            value_at(s.row, "$first"@),
            value_at(s.row, "$written"@),
            field(q, element),
            k as nat,
        ),
    ) by {
        lemma_the_two_read(q, s.row);
        assert(worth(w, first, s, read(q, "$first"@)));
        assert(worth(w, written, s, read(q, "$written"@)));
        assert(worth(w, nought, s, Value::Int(0)) && worth(w, past, s, Value::Int(17)));
        lemma_place_worth(
            w,
            s,
            r,
            old_value,
            place,
            first,
            written,
            nought,
            past,
            count,
            from,
            after,
            under,
            within,
            more,
            got,
            appended,
            field(q, element),
            k,
        );
    }
}

/// The list and the box, by the count, are the values held.
proof fn lemma_holds_values(
    place: Place,
    r: Term,
    list: Term,
    unsaid: Term,
    values: Seq<Term>,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
)
    requires
        holds_either(place, r, list, unsaid),
        lists_those(list, values),
        values.len() == args.len(),
        forall|k: int|
            0 <= k < args.len() ==> of_the_arg(place, #[trigger] values[k], args[k], depth),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> worth(w, unsaid, s, unsaid_value(q, "array:append"@, at)),
    ensures
        holds_values(place, r, args, depth, at),
{
    reveal(holds_values);
    assert forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) && value_at(s.row, "$first"@) is Int implies worth(
        w,
        r,
        s,
        held_of(q, args, depth, at),
    ) by {
        let all = args.map_values(|a: Arg| arg_value(q, a, depth));
        assert forall|i: int| 0 <= i < values.len() implies worth(
            w,
            #[trigger] values[i],
            s,
            all[i],
        ) by {
            assert(of_the_arg(place, values[i], args[i], depth));
            reveal(of_the_arg);
        }
        assert(worth(w, list, s, Value::List(those(all)))) by {
            reveal(lists_those);
        }
        assert(those(all) =~= new_values(q, args, depth));
        assert(worth(w, unsaid, s, unsaid_value(q, "array:append"@, at)));
        reveal_strlit("$first");
        reveal(holds_either);
    }
}

/// The four nodes, by what their terms are worth, are the stage.
#[verifier::spinoff_prover]
proof fn lemma_taken(
    under: formal::Json,
    j1: formal::Json,
    j2: formal::Json,
    j3: formal::Json,
    j4: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    keys: Seq<Text>,
    call: Call,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
)
    requires
        call.name@ == "array:append"@,
        append_args(call) == Some((array, args)),
        array.len() > 0,
        depth < super::super::super::meaning::DEPTH,
        forall|i: int| 0 <= i < args.len() ==> plain(#[trigger] args[i]),
        ELEMENTS + args.len() <= reach <= 80,
        s.cols.lists == Set::<Text>::empty(),
        s.cols.elements == Map::<Text, Text>::empty(),
        s.cols.around == Seq::<Text>::empty(),
        flows(under, names, s, may),
        t.cols == sets_in(s.cols, places(array, reach)),
        t.query == s.query,
        t.by == s.by,
        heeds(s.by, keys),
        forall|c: Text| #[trigger]
            keys.contains(c) ==> own(c) && c != first_col() && c != written_col(),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        of1.len() == 1 && of1[0].0@ == first_col(),
        of2.len() == 1 && of2[0].0@ == written_col(),
        of3.len() == reach,
        forall|k: int| 0 <= k < reach ==> (#[trigger] of3[k]).0@ == column_of(nth(array, k as nat)),
        counts_first(Place { query: s.query, cols: s.cols }, of1[0].1, array),
        holds_values(Place { query: s.query, cols: s.cols }, of2[0].1, args, depth, call.at),
        forall|k: int|
            0 <= k < reach ==> sets_at(
                Place { query: s.query, cols: s.cols },
                (#[trigger] of3[k]).1,
                nth(array, k as nat),
                k as nat,
            ),
        maps(j1, under, of1, Seq::empty()),
        maps(j2, j1, of2, Seq::empty()),
        maps(j3, j2, of3, Seq::empty()),
        maps(j4, j3, Seq::empty(), seq![written_col(), first_col()]),
    ensures
        flows(
            j4,
            names,
            t,
            behind(may, each_by(append_does(s.query, s.cols, depth, array, args, call.at))),
        ),
        array_means(
            s.query,
            s.cols,
            call,
            depth,
            each_by(append_does(s.query, s.cols, depth, array, args, call.at)),
            t.cols,
        ),
        t.cols.elements == Map::<Text, Text>::empty(),
{
    let query = s.query;
    let before = s.cols;
    assert forall|k: nat| k < reach implies super::super::super::flow::columns::can_set(
        before,
        #[trigger] nth(array, k),
    ) by {
        lemma_can_set(before, array, k);
    }
    lemma_values(query, before, args, depth);
    assert forall|i: int|
        0 <= i < places(array, reach).len() implies super::super::super::flow::columns::can_set(
        before,
        (#[trigger] places(array, reach)[i]).0,
    ) by {
        assert(places(array, reach)[i].0 == nth(array, i as nat));
    }
    super::super::super::flow::layouts::lemma_sets_in(before, places(array, reach));
    reveal(maps);
    assert(appendable(names, s, t, keys, array, args, depth, call.at, reach));
    assert(counts(names, query, before, array, of1)) by {
        assert forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(
                ground(w),
                query,
                before,
                here.row,
            ) implies #[trigger] worth(
            w,
            of1[0].1,
            here,
            count_says(asked(ground(w), query, before, here.row), array),
        ) by {
            let q = asked(ground(w), query, before, here.row);
            assert(q.env == w.env);
            assert((Place { query, cols: before }).sees(q, w, here));
            reveal(counts_first);
        }
    }
    assert(holds_new(names, query, before, args, depth, call.at, of2)) by {
        assert forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] counted_row(
                ground(w),
                query,
                before,
                here.row,
            ) implies #[trigger] worth(
            w,
            of2[0].1,
            here,
            held_of(asked(ground(w), query, before, here.row), args, depth, call.at),
        ) by {
            let q = asked(ground(w), query, before, here.row);
            assert(q.env == w.env);
            assert((Place { query, cols: before }).sees(q, w, here));
            reveal_strlit("$first");
            reveal(holds_values);
        }
    }
    assert(sets_places(names, query, before, array, reach, of3)) by {
        assert forall|w: World, here: Scope, k: int|
            has_plans(w, names) && held_row(ground(w), query, before, here.row) && 0 <= k
                < reach implies #[trigger] worth(
            w,
            of3[k].1,
            here,
            place_says(asked(ground(w), query, before, here.row), array, k as nat),
        ) by {
            let q = asked(ground(w), query, before, here.row);
            assert(q.env == w.env);
            assert((Place { query, cols: before }).sees(q, w, here));
            reveal_strlit("$first");
            reveal_strlit("$written");
            assert(placeable(here.row));
            assert(sets_at(
                Place { query, cols: before },
                of3[k].1,
                nth(array, k as nat),
                k as nat,
            ));
            reveal(sets_at);
        }
    }
    lemma_append_flow(
        under,
        j1,
        j2,
        j3,
        j4,
        names,
        s,
        t,
        may,
        keys,
        array,
        args,
        depth,
        call.at,
        reach,
        of1,
        of2,
        of3,
    );
    let stage = each_by(append_does(query, before, depth, array, args, call.at));
    reveal_strlit("split");
    reveal_strlit("splitString");
    reveal_strlit("array:filter");
    reveal_strlit("array:eval");
    reveal_strlit("array:append");
    assert("array:append"@[6] != "array:filter"@[6]);
    assert(array_append_means(query, before, call, depth, stage));
    assert(array_means(query, before, call, depth, stage, t.cols));
}

} // verus!

/// Whether a value is a literal or the name of a field.
#[verus_spec(r =>
    ensures
        r ==> plain(*arg),
)]
fn plain_arg(arg: &Arg) -> bool {
    let Given::Expr(expr) = &arg.is else {
        return false;
    };
    match &expr.is {
        Kind::Text(_) | Kind::Number(_) | Kind::Bool(..) => true,
        Kind::Name(name) => name.as_str().unicode_len() > 0 && !has_char(name.as_str(), '*'),
        _ => false,
    }
}

/// `list_concat` of two lists.
#[verus_spec(r =>
    ensures
        made_call(r, means::Function::ListConcat, of@),
)]
fn plain_joined(of: Vec<Term>) -> Term {
    proof! {
        reveal_strlit("split");
        reveal_strlit("get");
        reveal_strlit("join");
        reveal_strlit("size");
        reveal_strlit("list");
        reveal_strlit("list_concat");
        reveal_strlit("least");
        reveal_strlit("slice");
        reveal_strlit("list_sort");
        reveal_strlit("list_distinct");
    }
    plain_call("list_concat", of)
}

verus! {

/// Values of which each is there are all there.
pub(in crate::cql) proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !(#[trigger] of[i] is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_all_present(of.drop_last());
        assert(of.drop_last().push(of.last()) =~= of);
    }
}

/// A new value is there.
proof fn lemma_new_there(q: Asked, args: Seq<Arg>, depth: nat, i: int)
    requires
        0 <= i < new_values(q, args, depth).len(),
    ensures
        there(new_values(q, args, depth)[i]),
{
    let all = args.map_values(|v: Arg| arg_value(q, v, depth));
    let keep = |v: Value| there(v);
    let found = new_values(q, args, depth)[i];
    assert(all.filter(keep).contains(found));
    all.lemma_filter_contains_rev(keep, found);
}

/// The elements of two lists, one after the other.
proof fn lemma_two_flat(a: Value, b: Value)
    ensures
        seq![a, b].map_values(|x: Value| listed(x)).flatten() == listed(a) + listed(b),
{
    let each = seq![a, b].map_values(|x: Value| listed(x));
    assert(each =~= seq![listed(a), listed(b)]);
    reveal_with_fuel(Seq::flatten, 3);
    assert(each.drop_first() =~= seq![listed(b)]);
    assert(each.drop_first().drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(each.flatten() =~= listed(a) + listed(b));
}

/// The call of `list_concat` of two lists is their elements in a row.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_two_lists_worth(
    w: World,
    r: Term,
    args: Seq<Term>,
    s: Scope,
    a: Value,
    b: Value,
)
    requires
        made_call(r, means::Function::ListConcat, args),
        args.len() == 2,
        worth(w, args[0], s, a),
        worth(w, args[1], s, b),
    ensures
        worth(w, r, s, Value::List(present(listed(a) + listed(b)))),
{
    let of = seq![a, b];
    let v = Value::List(present(listed(a) + listed(b)));
    assert(comes_out(w.env, means::Function::ListConcat, of, v)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call_of(w.env, means::Function::ListConcat, of, false, inner) == Ok::<Value, Stop>(
                v,
            ) by {
            reveal(call_of);
            reveal(function);
            lemma_two_flat(a, b);
        }
    }
    assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], s, of[i]) by {}
    lemma_call_worth(w, r, means::Function::ListConcat, args, s, of, v);
}

/// The event of a row with the new values behind the list is what the meaning asks
/// behind the one before.
proof fn lemma_append_gives(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    args: Seq<Arg>,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        args.len() <= 64,
        forall|i: int|
            0 <= i < new_values(asked(g, query, cols, row), args, depth).len() ==> one_string(
                #[trigger] new_values(asked(g, query, cols, row), args, depth)[i],
            ),
        list_set(
            row,
            new,
            array,
            Value::List(
                elements_of(asked(g, query, cols, row), array) + new_values(
                    asked(g, query, cols, row),
                    args,
                    depth,
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, array), new),
        exists|made: Event| #[trigger]
            append_does(query, cols, depth, array, args, at)(g, event_of(g, query, cols, row), made)
                && alike(made, event_of(g, query, list_in(cols, array), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, array), new);
    let old = elements_of(q, array);
    let more = new_values(q, args, depth);
    let all = old + more;
    let v = Value::List(all);
    lemma_column_reads(g, query, cols, row, array);
    assert(flat_value(v)) by {
        assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
        all[i] is List) && !(all[i] is Missing) by {
            if i >= old.len() {
                lemma_new_there(q, args, depth, i - old.len());
                assert(one_string(more[i - old.len()]));
            }
        }
    }
    lemma_still_sound(g, query, cols, row, new, array, v);
    let does = append_does(query, cols, depth, array, args, at);
    let keep = |v: Value| there(v);
    let found = args.map_values(|a: Arg| arg_value(q, a, depth));
    assert(more == found.filter(keep));
    found.lemma_filter_len(keep);
    if full_with(cols, x, array, args.len()) {
        assert(does(g, x, y));
    } else {
        let most = (i64::MAX - args.len()) as nat;
        if old.len() > most {
            lemma_element_read(g, query, cols, row, array, most);
            assert(x(nth(array, most)) == old[most as int]);
        }
        lemma_element_read(g, query, cols, row, array, i64::MAX as nat);
        lemma_reads_column(g, query, cols, row, array);
        assert(holds_parts(v, all));
        lemma_parts_set(g, query, cols, row, new, array, v, all);
        let parted = choose|parted: Event| #[trigger]
            parts_written(x, parted, array, all) && alike(parted, y);
        let stays = choose|stays: bool|
            forall|name: Text|
                name != array + seq!['[', ']'] ==> #[trigger] parted(name) == (#[trigger] written(
                    x,
                    array,
                    0,
                    all,
                    stays,
                ))(name);
        let made = written(x, array, old.len(), more, true);
        let whole = array + seq!['[', ']'];
        assert forall|name: Text| name.len() > 0 implies #[trigger] made(name) == y(name) by {
            if name == whole {
                lemma_no_whole(asked(g, query, cols, row), array);
                lemma_no_whole(asked(g, query, list_in(cols, array), new), array);
                assert(made(name) == x(name));
                assert forall|i: nat| whole != #[trigger] nth(array, i) by {
                    lemma_element_name(array, i);
                }
            } else {
                assert(parted(name) == written(x, array, 0, all, stays)(name));
                assert(alike(parted, y));
                assert(parted(name) == y(name));
                lemma_written_behind(g, query, cols, row, array, more, stays, name);
            }
        }
        let fns = args.map_values(|a: Arg| |e: Event| arg_value(q, a, depth));
        let each = fns.map_values(|f: spec_fn(Event) -> Value| f(x));
        assert(each =~= found);
        assert(rows::reads(x, array, old));
        assert(rows::array_append(rows_asked(g), x, array, fns, made)) by {
            assert(each.filter(|v: Value| there(v)) =~= more) by {
                assert((|v: Value| there(v)) =~= keep);
            }
        }
        assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
        assert(!longer_than_read(cols, x, array, array));
        assert(does(g, x, made));
    }
}

/// The field named `a[]` is none where `a` is one column.
proof fn lemma_no_whole(q: Asked, array: Text)
    requires
        q.cols.elements == Map::<Text, Text>::empty(),
        q.cols.lists.contains(list_column(array)),
    ensures
        field(q, array + seq!['[', ']']) is Missing,
{
    let whole = array + seq!['[', ']'];
    lemma_column_of_the_name(array);
    assert(whole.len() == array.len() + 2);
    assert(array.push('[') + seq![']'] =~= whole);
    lemma_last_open(array, seq![']']);
    assert(whole.subrange(array.len() + 1int, whole.len() - 1) =~= Seq::<char>::empty());
    assert(!numbered(whole));
    assert(list_of(q, whole) is None);
    assert(q.cols.lists.contains(column_of(whole)));
}

/// Writing the whole list from its start or the new values behind it is one event.
proof fn lemma_written_behind(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    row: Record,
    array: Text,
    more: Seq<Value>,
    stays: bool,
    name: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        name.len() > 0,
        elements_of(asked(g, query, cols, row), array).len() + more.len() <= i64::MAX,
    ensures
        written(
            event_of(g, query, cols, row),
            array,
            0,
            elements_of(asked(g, query, cols, row), array) + more,
            stays,
        )(name) == written(
            event_of(g, query, cols, row),
            array,
            elements_of(asked(g, query, cols, row), array).len(),
            more,
            true,
        )(name),
{
    let x = event_of(g, query, cols, row);
    let old = elements_of(asked(g, query, cols, row), array);
    let all = old + more;
    let n = old.len();
    if exists|i: nat| i < all.len() && name == #[trigger] nth(array, 0 + i) {
        let i = choose|i: nat| i < all.len() && name == #[trigger] nth(array, 0 + i);
        assert(name == nth(array, i));
        if i < n {
            lemma_element_read(g, query, cols, row, array, i);
            assert forall|k: nat| k < more.len() implies name != #[trigger] nth(array, n + k) by {
                lemma_names_differ(array, i, n + k);
            }
        } else {
            let k = (i - n) as nat;
            assert(name == nth(array, n + k));
            let j = choose|j: nat| j < more.len() && name == #[trigger] nth(array, n + j);
            if j != k {
                lemma_names_differ(array, n + j, n + k);
            }
        }
    } else {
        assert forall|k: nat| k < more.len() implies name != #[trigger] nth(array, n + k) by {
            assert(nth(array, 0 + (n + k)) == nth(array, n + k));
        }
        if exists|i: nat| i >= 0 + all.len() && name == #[trigger] nth(array, i) {
            let i = choose|i: nat| i >= 0 + all.len() && name == #[trigger] nth(array, i);
            lemma_element_read(g, query, cols, row, array, i);
        }
    }
}

/// Two places of an array have two names.
proof fn lemma_names_differ(array: Text, i: nat, j: nat)
    requires
        i != j,
        i <= i64::MAX,
        j <= i64::MAX,
    ensures
        nth(array, i) != nth(array, j),
{
    lemma_element_name(array, i);
    lemma_element_name(array, j);
}

} // verus!

/// The array of an `array:append()` and its values, where the proof takes them.
#[verus_spec(r =>
    ensures
        r matches Some((name, items)) ==> append_args(*call) == Some((name@, items@))
            && name@.len() > 0 && items@.len() <= 64
            && forall|i: int| 0 <= i < items@.len() ==> plain(#[trigger] items@[i]),
)]
fn append_asked(call: &Call) -> Option<(String, &Vec<Arg>)> {
    let parameters = ["array", "values"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let array = given(call, "array")?;
    let name = flat(text_written(array)?.as_str())?;
    let items = items_in(given(call, "values")?)?;
    if items.len() > 64 || name.as_str().unicode_len() == 0 {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            forall|k: int| 0 <= k < i ==> plain(#[trigger] items@[k]),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if !plain_arg(&items[i]) {
            return None;
        }
        i += 1;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["array"@, "values"@]);
        assert(array_in(*array) == Some(name@));
    }
    Some((name, items))
}

#[verus_verify]
impl Lowerer<'_> {
    /// `array:append()` of an array held as fields, where it is proved; else nothing is
    /// changed.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:append"@,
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    pub(super) fn append_fields(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, items)) = append_asked(call) else {
            return false;
        };
        let name = name.as_str();
        if self.depth >= super::super::super::DEPTH
            || !flow.cols.lists.is_empty()
            || !flow.cols.elements.is_empty()
            || !flow.cols.present.is_empty()
            || flow.cols.sorts_by("$first")
            || flow.cols.sorts_by("$written")
        {
            return false;
        }
        proof_decl! {
            let ghost (query, was, before) = (self.query@, flow.may(), flow.cols.layout());
            let ghost (start, depth) = (*flow, self.depth as nat);
        }
        let mut values: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= items@.len(),
                values@.len() == i,
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < super::super::super::meaning::DEPTH,
                self.plans() == old(self).plans(),
                flow.cols.layout() == before,
                crate::cql::steps::pending_holds(),
                forall|k: int| 0 <= k < items@.len() ==> plain(#[trigger] items@[k]),
                forall|k: int| 0 <= k < i ==> of_the_arg(
                    Place { query: old(self).query@, cols: before },
                    #[trigger] values@[k],
                    items@[k],
                    depth,
                ),
            decreases items@.len() - i,
        ))]
        while i < items.len() {
            let value = self.arg_value(&items[i], &flow.cols).0;
            proof! {
                reveal(of_the_arg);
                assert(plain(items@[i as int]));
                assert forall|q: Asked, w: World, s: Scope| #[trigger] (Place { query: old(self).query@, cols: before }).sees(q, w, s)
                    implies worth(w, value, s, arg_value(q, items@[i as int], depth)) by {}
            }
            values.push(value);
            i += 1;
        }
        let count = items.len();
        proof_decl! { let ghost given_values = values@; }
        let list = self.listed_values(values, at);
        let unsaid = self.boxed_term(call.at, "array:append", Why::Unsupported, &flow.cols);
        proof_decl! { let ghost (list_term, unsaid_term) = (list, unsaid); }
        self.bounded();
        let first = self.first_missing(name, &flow.cols, at);
        proof_decl! { let ghost under = flow.plan.formal(); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let column = "$first".to_owned();
        proof_decl! { let ghost of1 = seq![(column, first)]; }
        let set = vec![(column, first)];
        proof! { assert(set@ =~= of1); }
        let node = input.map(set);
        proof_decl! { let ghost node1 = node.formal(); }
        let one = self.plan_placed(node, at);
        proof_decl! { let ghost j1 = one.formal(); }
        proof! {
            assert(maps(j1, under, of1, Seq::empty())) by {
                reveal(maps);
                assert forall|p: means::Plan| #[trigger] says_plan(j1, p) implies says_map(p, under, of1, None, Seq::empty()) by {
                    lemma_sets(node1, under, of1, p);
                }
            }
        }
        let held = self.held_term(list, unsaid, &flow.cols, at);
        proof! {
            lemma_holds_values(Place { query, cols: before }, held, list_term, unsaid_term, given_values, items@, depth, call.at);
        }
        let column = "$written".to_owned();
        proof_decl! { let ghost of2 = seq![(column, held)]; }
        let set = vec![(column, held)];
        proof! { assert(set@ =~= of2); }
        let node = one.map(set);
        proof_decl! { let ghost node2 = node.formal(); }
        let two = self.plan_placed(node, at);
        proof_decl! { let ghost j2 = two.formal(); }
        proof! {
            assert(maps(j2, j1, of2, Seq::empty())) by {
                reveal(maps);
                assert forall|p: means::Plan| #[trigger] says_plan(j2, p) implies says_map(p, j1, of2, None, Seq::empty()) by {
                    lemma_sets(node2, j1, of2, p);
                }
            }
        }
        #[expect(clippy::cast_possible_truncation, reason = "64 values at most")]
        let reach = ELEMENTS + count as u32;
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut k: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= reach,
                reach <= 80,
                set@.len() == k,
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.plans() == old(self).plans(),
                name@.len() > 0,
                flow.cols.layout() == before,
                flow.cols.kept() == start.cols.kept(),
                forall|j: int| 0 <= j < k ==> (#[trigger] set@[j]).0@ == column_of(nth(name@, j as nat)),
                forall|j: int| 0 <= j < k ==> sets_at(
                    Place { query: old(self).query@, cols: before },
                    (#[trigger] set@[j]).1,
                    nth(name@, j as nat),
                    j as nat,
                ),
            decreases reach - k,
        ))]
        while k < reach {
            let element = field_at(name, k);
            proof! { lemma_element_is(name@, k as nat); }
            let value = self.place_term(element.as_str(), k, &flow.cols, at);
            set.push((stored(element.as_str()), value));
            k += 1;
        }
        let mut k: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= reach,
                flow.cols.layout() == sets_in(before, places(name@, k as nat)),
                flow.cols.kept() == start.cols.kept(),
                start.cols.kept().0 == Set::<Text>::empty(),
            decreases reach - k,
        ))]
        while k < reach {
            let element = field_at(name, k);
            proof! { lemma_element_is(name@, k as nat); }
            flow.cols.set(element.as_str(), false);
            proof! {
                assert(places(name@, (k + 1) as nat).drop_last() =~= places(name@, k as nat));
                assert(places(name@, (k + 1) as nat).last() == (nth(name@, k as nat), false));
                assert(start.cols.kept().0.remove(element@) =~= Set::<Text>::empty());
            }
            k += 1;
        }
        proof_decl! { let ghost of3 = set@; }
        let node = two.map(set);
        proof_decl! { let ghost node3 = node.formal(); }
        let three = self.plan_placed(node, at);
        proof_decl! { let ghost j3 = three.formal(); }
        proof! {
            assert(maps(j3, j2, of3, Seq::empty())) by {
                reveal(maps);
                assert forall|p: means::Plan| #[trigger] says_plan(j3, p) implies says_map(p, j2, of3, None, Seq::empty()) by {
                    lemma_sets(node3, j2, of3, p);
                }
            }
        }
        let scratch = vec!["$written".to_owned(), "$first".to_owned()];
        proof_decl! { let ghost gone = scratch@; }
        let node = three.without(scratch);
        proof_decl! { let ghost node4 = node.formal(); }
        flow.plan = self.plan_placed(node, at);
        proof! {
            let names = self.plans();
            let place = Place { query, cols: before };
            let t = flow.shape(query);
            super::super::super::lemma_plans_vendors(*self);
            assert(maps(flow.plan.formal(), j3, Seq::empty(), seq![written_col(), first_col()])) by {
                reveal(maps);
                reveal_strlit("$first");
                reveal_strlit("$written");
                assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p) implies says_map(p, j3, Seq::empty(), None, seq![written_col(), first_col()]) by {
                    lemma_drops(node4, j3, gone, p);
                    assert(gone.map_values(|n: String| n@) =~= seq![written_col(), first_col()]);
                }
            }
            assert(before.lists =~= Set::<Text>::empty());
            assert(before.elements =~= Map::<Text, Text>::empty());
            assert(before.around =~= Seq::empty());
            assert(t.by =~= start.shape(query).by);
            assert forall|g: crate::told::plans::Ground, row: Record| #[trigger] (t.also)(g, row) by {}
            lemma_by_keys(start.cols.kept().1, false);
            let keys = columns(start.cols.kept().1);
            assert forall|c: Text| #[trigger] keys.contains(c) implies own(c) && c != first_col() && c != written_col() by {
                reveal_strlit("$first");
                reveal_strlit("$written");
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
                assert(own(start.cols.kept().1[i].0));
            }
            lemma_taken(
                under, j1, j2, j3, flow.plan.formal(), names, start.shape(query), t, was, keys, *call,
                name@, items@, depth, reach as nat, of1, of2, of3,
            );
            let stage = each_by(append_does(query, before, depth, name@, items@, call.at));
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
        }
        true
    }

    /// `array:append()` of an array that is one column, where it is proved; else nothing
    /// is changed.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:append"@,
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn append_listed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, items)) = append_asked(call) else {
            return false;
        };
        let name = name.as_str();
        if self.depth >= super::super::super::DEPTH || !flow.cols.lists.contains(name) {
            return false;
        }
        proof_decl! {
            let ghost (query, before) = (self.query@, flow.cols.layout());
            let ghost depth = self.depth as nat;
        }
        let kept = self.joined_term(name, items, &flow.cols, call.at);
        proof_decl! {
            let ghost says: Says = |q: Asked| Value::List(elements_of(q, name@) + new_values(q, items@, depth));
            let ghost does = append_does(query, before, depth, name@, items@, call.at);
        }
        proof! {
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger list_set(row, new, name@, says(asked(g, query, before, row))), sound(g, query, before, row)]
                sound(g, query, before, row) && list_set(row, new, name@, says(asked(g, query, before, row)))
                    implies sound(g, query, list_in(before, name@), new) && exists|made: Event| #[trigger]
                    does(g, event_of(g, query, before, row), made) && alike(
                        made,
                        event_of(g, query, list_in(before, name@), new),
                    ) by {
                lemma_values(query, before, items@, depth);
                lemma_append_gives(g, query, before, row, new, depth, name@, items@, call.at);
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, name, kept, at);
        proof! {
            let s = each_by(does);
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            reveal_strlit("array:eval");
            reveal_strlit("array:append");
            assert("split"@.len() != "array:append"@.len());
            assert("splitString"@.len() != "array:append"@.len());
            assert("array:filter"@ != "array:append"@) by {
                assert("array:filter"@[6] != "array:append"@[6]);
            }
            assert("array:eval"@.len() != "array:append"@.len());
            assert(array_append_means(query, before, *call, depth, s));
            assert(array_means(query, before, *call, depth, s, flow.cols.layout()));
            assert(list_in(before, name@).lists =~= before.lists);
            assert(list_in(before, name@).elements =~= before.elements);
        }
        true
    }

    /// The elements of the column with the new values behind them.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < super::super::super::DEPTH,
            name@.len() > 0,
            cols.layout().lists.contains(list_column(name@)),
            forall|k: int| 0 <= k < items@.len() ==> plain(#[trigger] items@[k]),
        ensures
            final(self).as_before(*old(self)),
            forall|w: World, s: Scope|
                #![trigger old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)]
                old(self).place(*cols).sees(asked(ground(w), old(self).query@, cols.layout(), s.row), w, s)
                    && sound(ground(w), old(self).query@, cols.layout(), s.row) ==> worth(
                    w,
                    r,
                    s,
                    Value::List(
                        elements_of(asked(ground(w), old(self).query@, cols.layout(), s.row), name@)
                            + new_values(
                            asked(ground(w), old(self).query@, cols.layout(), s.row),
                            items@,
                            old(self).depth as nat,
                        ),
                    ),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn joined_term(&mut self, name: &str, items: &[Arg], cols: &Columns, at: ByteSpan) -> Term {
        let list = self.elements_of_column(name, cols, at);
        proof_decl! { let ghost source = list; }
        let values = self.new_terms(items, cols);
        proof_decl! { let ghost given_values = values@; }
        let more = self.listed_values(values, at);
        proof_decl! { let ghost added = more; }
        let both = vec![list, more];
        proof_decl! { let ghost parts = both@; }
        let made = plain_joined(both);
        proof_decl! { let ghost called = made; }
        let kept = term(&self.s, made, at);
        proof! {
            let (query, before) = (self.query@, cols.layout());
            let depth = old(self).depth as nat;
            assert forall|w: World, s: Scope| #[trigger] old(self).place(*cols).sees(asked(ground(w), query, before, s.row), w, s)
                && sound(ground(w), query, before, s.row)
                implies worth(w, kept, s, Value::List(elements_of(asked(ground(w), query, before, s.row), name@) + new_values(asked(ground(w), query, before, s.row), items@, depth))) by {
                let g = ground(w);
                let q = asked(g, query, before, s.row);
                let from = if read(q, list_column(name@)) is Missing { Value::List(Seq::empty()) } else { read(q, list_column(name@)) };
                assert(worth(w, source, s, from));
                let all = items@.map_values(|a: Arg| arg_value(q, a, depth));
                assert forall|i: int| 0 <= i < given_values.len() implies worth(w, #[trigger] given_values[i], s, all[i]) by {
                    assert(of_the_arg(Place { query, cols: before }, given_values[i], items@[i], depth));
                    reveal(of_the_arg);
                }
                let new = Value::List(those(all));
                assert(worth(w, added, s, new)) by {
                    reveal(lists_those);
                }
                assert(those(all) =~= new_values(q, items@, depth));
                lemma_column_reads(g, query, before, s.row, name@);
                assert(listed(from) =~= elements_of(q, name@));
                assert forall|i: int| 0 <= i < parts.len() implies worth(w, #[trigger] parts[i], s, seq![from, new][i]) by {}
                lemma_two_lists_worth(w, called, parts, s, from, new);
                let joined = listed(from) + listed(new);
                lemma_values(query, before, items@, depth);
                assert(present(joined) =~= joined) by {
                    assert forall|i: int| 0 <= i < joined.len() implies !(#[trigger] joined[i] is Missing) by {
                        if i >= listed(from).len() {
                            lemma_new_there(q, items@, depth, i - listed(from).len());
                        }
                    }
                    lemma_all_present(joined);
                }
            }
        }
        kept
    }

    /// The terms of the new values.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < super::super::super::DEPTH,
            forall|k: int| 0 <= k < items@.len() ==> plain(#[trigger] items@[k]),
        ensures
            final(self).as_before(*old(self)),
            r@.len() == items@.len(),
            forall|k: int| 0 <= k < items@.len() ==> of_the_arg(
                old(self).place(*cols), #[trigger] r@[k], items@[k], old(self).depth as nat),
    )]
    fn new_terms(&mut self, items: &[Arg], cols: &Columns) -> Vec<Term> {
        proof_decl! { let ghost (place, depth) = (self.place(*cols), self.depth as nat); }
        let mut values: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= items@.len(),
                values@.len() == i,
                self.as_before(*old(self)),
                place == old(self).place(*cols),
                depth == old(self).depth,
                depth < super::super::super::meaning::DEPTH,
                crate::cql::steps::pending_holds(),
                forall|k: int| 0 <= k < items@.len() ==> plain(#[trigger] items@[k]),
                forall|k: int| 0 <= k < i ==> of_the_arg(place, #[trigger] values@[k], items@[k], depth),
            decreases items@.len() - i,
        ))]
        while i < items.len() {
            let value = self.arg_value(&items[i], cols).0;
            proof! {
                reveal(of_the_arg);
                assert(plain(items@[i as int]));
                assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s)
                    implies worth(w, value, s, arg_value(q, items@[i as int], depth)) by {}
            }
            values.push(value);
            i += 1;
        }
        values
    }

    /// The list of the new values, those without one left out.
    #[verus_spec(r =>
        ensures
            lists_those(r, values@),
    )]
    fn listed_values(&self, values: Vec<Term>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = values@; }
        proof! {
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
        }
        let made = plain_call("list", values);
        proof_decl! { let ghost called = made; }
        let r = term(&self.s, made, at);
        proof! {
            reveal(lists_those);
            assert forall|w: World, s: Scope, of: Seq<Value>| given.len() == of.len() && (forall|i: int|
                0 <= i < given.len() ==> worth(w, #[trigger] given[i], s, of[i])) implies #[trigger] worth(
                w,
                r,
                s,
                Value::List(those(of)),
            ) by {
                let v = Value::List(those(of));
                assert(comes_out(w.env, means::Function::List, of, v)) by {
                    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                        call_of(w.env, means::Function::List, of, false, inner) == Ok::<Value, Stop>(v) by {
                        crate::called::lemma_list(w.env, of, inner);
                        lemma_those(of);
                    }
                }
                lemma_call_worth(w, called, means::Function::List, given, s, of, v);
            }
        }
        r
    }

    /// The first index that the array has no element at, among those read; one more than
    /// the last where there is none.
    #[verus_spec(r =>
        requires
            name@.len() > 0,
        ensures
            counts_first(self.place(*cols), r, name@),
    )]
    pub(super) fn first_missing(
        &self,
        name: &str,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Term {
        let mut starts: Vec<(Predicate, Term)> = Vec::new();
        let mut k: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= ELEMENTS + 1,
                starts@.len() == k,
                forall|j: int, q: Asked, w: World, s: Scope|
                    #![trigger starts@[j], self.place(*cols).sees(q, w, s)]
                    0 <= j < k && self.place(*cols).sees(q, w, s)
                        ==> true_when(w, starts@[j].0, s, !there(field(q, nth(name@, j as nat)))),
                forall|j: int, w: World, s: Scope| 0 <= j < k ==> #[trigger] worth(w, starts@[j].1, s, Value::Int(j)),
            decreases ELEMENTS + 1 - k,
        ))]
        while k <= ELEMENTS {
            let element = field_at(name, k);
            proof! { lemma_element_is(name@, k as nat); }
            let value = self.read(element.as_str(), cols, at).0;
            let missing = self.not_there(&value, at);
            let place = self.whole(i64::from(k), at);
            proof_decl! { let ghost (read_one, test) = (value, missing); }
            starts.push((missing, place));
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies true_when(w, test, s, !there(field(q, nth(name@, k as nat)))) by {
                    assert(worth(w, read_one, s, field(q, nth(name@, k as nat))));
                    super::super::super::seen::lemma_field_seen(self.place(*cols), q, w, s, nth(name@, k as nat));
                }
            }
            k += 1;
        }
        proof_decl! { let ghost cases = starts@; }
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost other = past; }
        let r = self.first_of(starts, past, at);
        proof! {
            reveal(counts_first);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, r, s, count_says(q, name@)) by {
                let x = of_asked(q);
                let n = first_from(x, name@, 0);
                lemma_first_from(x, name@, 0);
                let holds = Seq::new(17, |j: int| !there(field(q, nth(name@, j as nat))));
                assert forall|j: int| 0 <= j < cases.len() implies true_when(w, #[trigger] cases[j].0, s, holds[j]) by {}
                assert forall|j: nat| j <= 16 implies x(#[trigger] nth(name@, j)) == field(q, nth(name@, j)) by {
                    lemma_element_is(name@, j);
                }
                assert forall|j: int| 0 <= j < n && j < 17 implies !#[trigger] holds[j] by {
                    assert(there(x(nth(name@, j as nat))));
                }
                if n <= 16 {
                    assert(holds[n as int]);
                }
                assert(worth(w, other, s, Value::Int(17)));
                assert(first_says(w, cases, other, s, holds, n as int));
            }
        }
        r
    }

    /// Whether a value is missing.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, *value, s, v) && !(v is List) ==> true_when(w, r, s, !there(v)),
    )]
    fn not_there(&self, value: &Term, at: ByteSpan) -> Predicate {
        let made = Predicate::present(value.again());
        proof_decl! { let ghost tested = made; }
        let there_one = placed::put(&self.s, made, at);
        proof_decl! { let ghost there_made = there_one; }
        let made = Predicate::not(there_one);
        proof_decl! { let ghost negated = made; }
        let r = placed::put(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, *value, s, v) && !(v is List) implies true_when(w, r, s, !there(v)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, !there(v)) by {
                    assert(says(negated.formal(), p));
                    let inner = p->Not_0;
                    assert(says(there_made.formal(), *inner));
                    assert(says(tested.formal(), *inner));
                    assert(*inner is Present);
                    let x = inner->Present_0;
                    assert(says_term(value.formal(), x));
                    assert(inner->Present_1 == means::Choice::<bool>::Set(false));
                    assert(*inner == means::Predicate::Present(x, means::Choice::Set(false)));
                    assert(p == means::Predicate::Not(Box::new(means::Predicate::Present(x, means::Choice::Set(false)))));
                    lemma_not_present_tells(w, x, s, v);
                }
            }
        }
        r
    }

    /// The place of the first of some predicates that holds, else what stands behind.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, holds: Seq<bool>, n: int| #[trigger] first_says(w, starts@, past, s, holds, n)
                ==> worth(w, r, s, Value::Int(n)),
    )]
    fn first_of(&self, starts: Vec<(Predicate, Term)>, past: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (cases, other) = (starts@, past); }
        let chosen = Term::choose(starts, Some(past));
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert forall|w: World, s: Scope, holds: Seq<bool>, n: int| #[trigger] first_says(w, cases, other, s, holds, n)
                implies worth(w, r, s, Value::Int(n)) by {
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies crate::told::gives(w, y, s, Value::Int(n)) by {
                    assert(says_term(choice.formal(), y));
                    let ps = y->Choose_0;
                    let last = y->Choose_1;
                    assert(crate::made::cases_say(cases, ps));
                    assert(says_term(other.formal(), *last->0));
                    assert forall|j: int| 0 <= j < ps.len() implies tells(w, #[trigger] ps[j].0, s, holds[j]) by {
                        assert(says(cases[j].0.formal(), ps[j].0));
                        assert(true_when(w, cases[j].0, s, holds[j]));
                    }
                    if n < cases.len() {
                        assert(says_term(cases[n].1.formal(), ps[n].1));
                        assert(worth(w, cases[n].1, s, Value::Int(n)));
                    }
                    crate::told::algebra::lemma_choose_gives(w, ps, last, s, n, holds, Value::Int(n));
                }
            }
        }
        r
    }

    /// The values to hold: the new ones, or LogScale's answer where the array has more
    /// elements than are read.
    #[verus_spec(r =>
        ensures
            holds_either(self.place(*cols), r, list, asked),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `cols`")
    )]
    fn held_term(
        &self,
        list: Term,
        asked: Term,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Term {
        let first = self.column_of_row("$first", at);
        proof_decl! { let ghost counted = first; }
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost bound = past; }
        let more = self.holds(first, Op::Eq(None), past, at);
        proof_decl! { let ghost test = more; let ghost (answer, otherwise) = (asked, list); }
        let cases = vec![(more, asked)];
        proof_decl! { let ghost cases_g = cases@; }
        let chosen = Term::choose(cases, Some(list));
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            reveal(holds_either);
            assert forall|q: Asked, w: World, s: Scope, l: Value, a: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, otherwise, s, l), worth(w, answer, s, a)]
                self.place(*cols).sees(q, w, s) && value_at(s.row, "$first"@) is Int && worth(w, otherwise, s, l)
                    && worth(w, answer, s, a) implies worth(
                    w,
                    r,
                    s,
                    if value_at(s.row, "$first"@) == Value::Int(17) { a } else { l },
                ) by {
                reveal_strlit("$first");
                assert(q.row == s.row);
                lemma_cell(s.row, "$first"@);
                let n = value_at(s.row, "$first"@)->Int_0;
                assert(worth(w, counted, s, read(q, "$first"@)));
                assert(read(q, "$first"@) == Value::Int(n));
                let v = if n == 17 { a } else { l };
                assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies crate::told::gives(w, y, s, v) by {
                    assert(says_term(choice.formal(), y));
                    let ps = y->Choose_0;
                    let last = y->Choose_1;
                    assert(cases_g.len() == 1);
                    assert(crate::made::cases_say(cases_g, ps));
                    assert(says(test.formal(), ps[0].0));
                    assert(says_term(answer.formal(), ps[0].1));
                    assert(says_term(otherwise.formal(), *last->0));
                    assert(worth(w, bound, s, Value::Int(17)));
                    let values = seq![Value::Int(17)];
                    let given = seq![bound];
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) && !(values[i] is List) by {}
                    lemma_tests_tell(w, ps[0].0, counted, Op::Eq(None), given, s, Value::Int(n), values);
                    let t = ps[0].0->Test_0;
                    let case = opentide_semantics::env::taken(w.env, t.case);
                    assert(t.op == means::Op::Eq);
                    assert(case == opentide_semantics::words::Case::Exact);
                    lemma_ints(w.env, w.module.tokenizers, means::Op::Eq, n, 17);
                    assert(tells(w, ps[0].0, s, n == 17));
                    crate::told::algebra::lemma_choose_gives(
                        w,
                        ps,
                        last,
                        s,
                        if n == 17 { 0int } else { 1int },
                        seq![n == 17],
                        v,
                    );
                }
            }
        }
        r
    }

    /// What one place of the array is set to.
    #[verus_spec(r =>
        requires
            k < 0x100,
        ensures
            sets_at(self.place(*cols), r, element@, k as nat),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn place_term(
        &self,
        element: &str,
        k: u32,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Term {
        let old_value = self.read(element, cols, at).0;
        let place = self.whole(i64::from(k), at);
        let first = self.column_of_row("$first", at);
        let written = self.column_of_row("$written", at);
        proof_decl! { let ghost (g_old, g_place, g_first, g_written) = (old_value, place, first, written); }
        let count = self.counted_size(&written, at);
        let from = self.whole_less(&place, &first, at);
        let nought = self.whole(0, at);
        proof_decl! { let ghost (g_count, g_from, g_nought) = (count, from, nought); }
        let after = self.compared_whole(&from, Op::Ge, nought, at);
        let under = self.compared_whole(&from, Op::Lt, count, at);
        proof_decl! { let ghost (g_after, g_under) = (after, under); }
        let within = self.both_hold(after, under, at);
        proof_decl! { let ghost g_within = within; }
        let past = self.whole(i64::from(ELEMENTS + 1), at);
        proof_decl! { let ghost g_past = past; }
        let more = self.compared_whole(&first, Op::Eq(None), past, at);
        proof_decl! { let ghost g_more = more; }
        let got = self.element_at(&written, place, at);
        let appended = self.element_at(&written, from, at);
        proof_decl! { let ghost (g_got, g_app) = (got, appended); }
        let r = self.one_of_three(more, got, within, appended, old_value, at);
        proof! {
            lemma_place_set(
                self.place(*cols), r, element@, k as int, g_old, g_place, g_first, g_written, g_nought, g_past,
                g_count, g_from, g_after, g_under, g_within, g_more, g_got, g_app,
            );
        }
        r
    }

    /// How many a value has.
    #[verus_spec(r =>
        ensures
            sizes(r, *of),
    )]
    fn counted_size(&self, of: &Term, at: ByteSpan) -> Term {
        proof! {
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
            reveal_strlit("concat");
            reveal_strlit("lower");
            reveal_strlit("upper");
        }
        let one = of.again();
        proof_decl! { let ghost g = one; }
        let of_one = vec![one];
        proof_decl! { let ghost given = of_one@; }
        let sized = plain_call("size", of_one);
        proof_decl! { let ghost called = sized; }
        let r = term(&self.s, sized, at);
        proof! {
            reveal(sizes);
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, *of, s, v) implies worth(w, r, s, how_many(v)) by {
                let args = given;
                assert(args =~= seq![g]);
                assert(comes_out(w.env, means::Function::Size, seq![v], how_many(v))) by {
                    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                        call_of(w.env, means::Function::Size, seq![v], false, inner) == Ok::<Value, Stop>(how_many(v)) by {
                        crate::called::lemma_size(w.env, v, inner);
                    }
                }
                assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], s, seq![v][i]) by {}
                lemma_call_worth(w, called, means::Function::Size, args, s, seq![v], how_many(v));
            }
        }
        r
    }

    /// An item of a value.
    #[verus_spec(r =>
        ensures
            gets(r, *of, place),
    )]
    fn element_at(&self, of: &Term, place: Term, at: ByteSpan) -> Term {
        proof! {
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
        }
        let one = of.again();
        proof_decl! { let ghost (g, h) = (one, place); }
        let got = plain_call("get", vec![one, place]);
        proof_decl! { let ghost called = got; }
        let r = term(&self.s, got, at);
        proof! {
            reveal(gets);
            assert forall|w: World, s: Scope, v: Value, i: int|
                #![trigger worth(w, *of, s, v), worth(w, h, s, Value::Int(i))]
                worth(w, *of, s, v) && worth(w, h, s, Value::Int(i)) implies worth(w, r, s, get(v, Value::Int(i))) by {
                let args = seq![g, h];
                let values = seq![v, Value::Int(i)];
                let out = get(v, Value::Int(i));
                assert(comes_out(w.env, means::Function::Get, values, out)) by {
                    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                        call_of(w.env, means::Function::Get, values, false, inner) == Ok::<Value, Stop>(out) by {
                        super::super::super::read::lemma_get_at(w.env, v, i, inner);
                        assert(v is Missing ==> listed(v) =~= seq![v]);
                    }
                }
                assert forall|j: int| 0 <= j < args.len() implies worth(w, #[trigger] args[j], s, values[j]) by {}
                lemma_call_worth(w, called, means::Function::Get, args, s, values, out);
            }
        }
        r
    }

    /// The difference of two whole numbers that are small.
    #[verus_spec(r =>
        ensures
            takes_away(r, *a, *b),
    )]
    fn whole_less(&self, a: &Term, b: &Term, at: ByteSpan) -> Term {
        let (one, other) = (a.again(), b.again());
        proof_decl! { let ghost (g, h) = (one, other); }
        let r = self.two("subtract", one, other, at);
        proof! {
            reveal(takes_away);
            reveal_strlit("subtract");
            let args = seq![g, h];
            assert(made_call(r, means::Function::Subtract, args)) by {
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (t matches means::Term::Call(f, xs, false) && f == means::Function::Subtract
                    && crate::made::terms_say(crate::made::each(args), xs)) by {
                    let f = t->Call_0;
                    crate::told::lemma_known("subtract"@, crate::made::each(args), f);
                }
            }
            assert forall|w: World, s: Scope, x: int, y: int|
                #![trigger worth(w, *a, s, Value::Int(x)), worth(w, *b, s, Value::Int(y))]
                worth(w, *a, s, Value::Int(x)) && worth(w, *b, s, Value::Int(y)) && 0 <= x < 0x1_0000 && 0 <= y
                    < 0x1_0000 implies worth(w, r, s, Value::Int(x - y)) by {
                let values = seq![Value::Int(x), Value::Int(y)];
                let out = Value::Int(x - y);
                assert(comes_out(w.env, means::Function::Subtract, values, out)) by {
                    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                        call_of(w.env, means::Function::Subtract, values, false, inner) == Ok::<Value, Stop>(out) by {
                        crate::told::lemma_call_moved(w.env, false, Value::Int(x), Value::Int(y), inner);
                    }
                }
                assert forall|j: int| 0 <= j < args.len() implies worth(w, #[trigger] args[j], s, values[j]) by {}
                lemma_call_worth(w, r, means::Function::Subtract, args, s, values, out);
            }
        }
        r
    }

    /// A comparison of a whole number with a value.
    #[verus_spec(r =>
        requires
            op == Op::Ge || op == Op::Lt || op == Op::Eq(None),
        ensures
            compares_to(r, *a, op_of(op), b),
    )]
    pub(super) fn compared_whole(&self, a: &Term, op: Op, b: Term, at: ByteSpan) -> Predicate {
        let one = a.again();
        proof_decl! { let ghost (g, h, how) = (one, b, op); }
        let r = self.holds(one, op, b, at);
        proof! {
            reveal(compares_to);
            assert forall|w: World, s: Scope, x: int, v: Value|
                #![trigger worth(w, *a, s, Value::Int(x)), worth(w, h, s, v)]
                worth(w, *a, s, Value::Int(x)) && worth(w, h, s, v) && !(v is List) implies compares(w, r, s, op_of(how), x, v) by {
                let values = seq![v];
                let meets = crate::told::one_meets(w.env, w.module.tokenizers, op_of(how), opentide_semantics::words::Case::Exact, Value::Int(x), values);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, meets) by {
                    let given = seq![h];
                    assert(crate::told::tests(p, g, how, given));
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) && !(values[i] is List) by {}
                    lemma_tests_tell(w, p, g, how, given, s, Value::Int(x), values);
                    let t = p->Test_0;
                    assert(t.op == op_of(how));
                    assert(opentide_semantics::env::taken(w.env, t.case) == opentide_semantics::words::Case::Exact);
                }
                assert(true_when(w, r, s, meets));
                if v is Int {
                    lemma_ints(w.env, w.module.tokenizers, op_of(how), x, v->Int_0);
                    assert(values =~= seq![Value::Int(v->Int_0)]);
                }
            }
        }
        r
    }

    /// Both of two predicates.
    #[verus_spec(r =>
        ensures
            joins(r, a, b),
    )]
    fn both_hold(&self, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (g, h) = (a, b); }
        let of = vec![a, b];
        proof_decl! { let ghost parts_of = of@; }
        let made = Predicate::all(of);
        proof_decl! { let ghost all_made = made; }
        let r = placed::put(&self.s, made, at);
        proof! {
            reveal(joins);
            assert(parts_of =~= seq![g, h]);
            assert forall|w: World, s: Scope, x: bool, y: bool|
                #![trigger true_when(w, g, s, x), true_when(w, h, s, y)]
                true_when(w, g, s, x) && true_when(w, h, s, y) implies true_when(w, r, s, x && y) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, x && y) by {
                    assert(says(all_made.formal(), p));
                    let parts = p->All_0;
                    assert(says(g.formal(), parts[0]));
                    assert(says(h.formal(), parts[1]));
                    let hold = seq![x, y];
                    assert forall|j: int| 0 <= j < parts.len() implies tells(w, #[trigger] parts[j], s, hold[j]) by {}
                    crate::told::lemma_all_tells(w, parts, s, hold);
                    assert((forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j]) <==> x && y) by {
                        assert(hold[0] == x && hold[1] == y);
                    }
                }
            }
        }
        r
    }

    /// The value of the first case that holds, of two, else the last.
    #[verus_spec(r =>
        ensures
            picks(r, p1, t1, p2, t2, other),
    )]
    fn one_of_three(
        &self,
        p1: Predicate,
        t1: Term,
        p2: Predicate,
        t2: Term,
        other: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (a, b, c, d, e) = (p1, t1, p2, t2, other); }
        let cases = vec![(p1, t1), (p2, t2)];
        proof_decl! { let ghost given = cases@; }
        let chosen = Term::choose(cases, Some(other));
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            reveal(picks);
            assert forall|w: World, s: Scope, x: bool, y: bool, u: Value, v: Value, o: Value|
                #![trigger true_when(w, a, s, x), true_when(w, c, s, y), worth(w, b, s, u), worth(w, d, s, v), worth(w, e, s, o)]
                true_when(w, a, s, x) && true_when(w, c, s, y) && worth(w, b, s, u) && worth(w, d, s, v)
                    && worth(w, e, s, o) implies worth(w, r, s, if x { u } else if y { v } else { o }) by {
                let out = if x { u } else if y { v } else { o };
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies crate::told::gives(w, t, s, out) by {
                    assert(says_term(choice.formal(), t));
                    let ps = t->Choose_0;
                    let last = t->Choose_1;
                    assert(given.len() == 2);
                    assert(crate::made::cases_say(given, ps));
                    assert(says(a.formal(), ps[0].0));
                    assert(says(c.formal(), ps[1].0));
                    assert(says_term(b.formal(), ps[0].1));
                    assert(says_term(d.formal(), ps[1].1));
                    assert(says_term(e.formal(), *last->0));
                    let holds = seq![x, y];
                    assert forall|j: int| 0 <= j < 2 implies tells(w, #[trigger] ps[j].0, s, holds[j]) by {}
                    let pick = if x { 0int } else if y { 1int } else { 2int };
                    crate::told::algebra::lemma_choose_gives(w, ps, last, s, pick, holds, out);
                }
            }
        }
        r
    }
}
