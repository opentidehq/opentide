//! `earliest` and `latest`: the value of the row with the least or the greatest `_time`, of those
//! that have the field.
//!
//! What is proved: the module's `first` and `last` in the order of the time are Splunk's of the
//! same rows in any order ([`lemma_ended_told`], [`lemma_time_bag`]). Of rows at one time each
//! engine picks. The time is one that is known: the event's own, or a column of times.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Site, Stop, Table as Tuples, each as each_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get as get_in, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, place_of as place_in, places, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg as meant_agg, by, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole as whole_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, column as column_at, key, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cells::lemma_reads_itself;
#[cfg(verus_keep_ghost)]
use super::counted_gives::lemma_same_items;
#[cfg(verus_keep_ghost)]
use super::counted_said::rows_at;
#[cfg(verus_keep_ghost)]
use super::flows::cols_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::field_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, at_time, has_value, known_read, read_of, some_has, timed_row, untimed,
    values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, is_of, is_time, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::table::{Clock, Column, Kind, reads};
use super::table::{Table, whole};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Order, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, lemma_agg_plain, lemma_aggregate_says, lemma_order, lemma_order_key, lemma_set,
    says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::ends::{
    has_one, is_end, is_ended, is_of_end, lemma_end, orders_by, orders_on, precedes,
};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::all_in;
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, worth};
use crate::words::{Dir, Place};

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a function is one of the two.
pub(in crate::spl) open spec fn by_time(f: Function) -> bool {
    f is Earliest || f is Latest
}

/// Whether the rows have a time that is known to be one.
pub(in crate::spl) open spec fn has_time(cols: Layout) -> bool {
    !(cols.clock is Gone) && known_of(cols, "_time"@).kind is Time
}

/// The first value of what a field holds.
pub(in crate::spl) open spec fn first_of(v: Value) -> Value {
    if !(v is Missing) && 0 < listed(v).len() {
        listed(v)[0]
    } else {
        Value::Missing
    }
}

// ---- The first value
/// `get` of the first place.
proof fn lemma_get(e: Env, v: Value)
    ensures
        comes_out(e, means::Function::Get, seq![v, Value::Int(0)], first_of(v)),
{
    let args = seq![v, Value::Int(0)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(first_of(v)) by {
        reveal(call);
        reveal(function);
        assert(args[0] == v && args[1] == Value::Int(0));
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(fits(0));
            assert(whole_of(Value::Int(0)) == Some(0int));
        }
    }
}

} // verus!

/// The first value of a list.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, first_of(v)),
)]
pub(super) fn first_value(of: Term) -> Term {
    proof! { letters!["get"]; }
    let args = vec![of, whole(0)];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("get", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, first_of(v)) by {
            lemma_get(w.env, v);
            assert(worth(w, given[1], at, Value::Int(0)));
            lemma_call_worth(w, r, means::Function::Get, given, at, seq![v, Value::Int(0)], first_of(v));
        }
    }
    r
}

verus! {

// ---- The order
/// Where a row stands: at its time.
pub(in crate::spl) open spec fn spot(cols: Layout) -> spec_fn(Record) -> Seq<Key> {
    |row: Record| seq![key(one(column_at(Value::Map(row), place_of(cols, "_time"@))))]
}

/// Whether an order is that of the time, upwards.
pub(in crate::spl) open spec fn by_the_time(cols: Layout, w: World, order: Seq<By>) -> bool {
    order.len() == 1 && order[0].dir is Asc && order[0].missing is Last && orders_by(
        w,
        order,
        spot(cols),
    )
}

/// Whether an aggregate reads its rows in that order.
pub(in crate::spl) open spec fn goes_by_time(cols: Layout, a: means::Aggregate) -> bool {
    a.order matches Some(o) && forall|w: World| #[trigger] by_the_time(cols, w, ordering(w, o))
}

/// Whether an aggregate of the module is the function, in the order of the time.
pub(in crate::spl) open spec fn as_ended(cols: Layout, f: Function, a: means::Aggregate) -> bool {
    &&& f is Earliest ==> a.agg is First
    &&& f is Latest ==> a.agg is Last
    &&& !a.each && a.skip_missing == means::Choice::Set(true)
    &&& goes_by_time(cols, a)
}

/// Whether a draft of an order is that.
spec fn is_time_order(cols: Layout, order: Order) -> bool {
    order.0@.len() == 1 && {
        let k = order.0@[0];
        &&& reads(k.0, place_of(cols, "_time"@))
        &&& k.1.formal() == Dir::Asc.formal()
        &&& k.2.formal() == Place::Last.formal()
    }
}

/// It is read so.
#[verifier::spinoff_prover]
proof fn lemma_time_order(cols: Layout, order: Order, a: means::Aggregate)
    requires
        is_time_order(cols, order),
        a.order matches Some(o) && says_order(order.formal(), o),
    ensures
        goes_by_time(cols, a),
{
    let o = a.order->0;
    lemma_order(order, o);
    let keys = o->Set_0;
    lemma_order_key(order.0@[0], keys[0]);
    lemma_set::<Dir>(Dir::Asc, keys[0].dir);
    lemma_set::<Place>(Place::Last, keys[0].missing);
    let t = order.0@[0].0;
    let name = place_of(cols, "_time"@);
    assert forall|w: World| #[trigger] by_the_time(cols, w, ordering(w, o)) by {
        let by = ordering(w, o);
        assert(by.len() == 1 && by[0].dir is Asc && by[0].missing is Last) by {
            reveal(ordering);
            reveal(opentide_semantics::meaning::by);
        }
        assert forall|at: Scope| #[trigger]
            place_in(by, at) == Ok::<Seq<Key>, Stop>(spot(cols)(at.row)) by {
            let v = one(column_at(Value::Map(at.row), name));
            let there = at.part(0);
            let terms = by.map_values(|b: By| b.term);
            let f = |i: int| (terms[i])(at.part(i as nat));
            assert(worth(w, t, there, one(column_at(Value::Map(there.row), name))));
            assert(gives(w, keys[0].by, there, v));
            assert(terms[0] == by[0].term);
            assert((by[0].term)(there) == Ok::<Value, Stop>(v)) by {
                reveal(ordering);
                reveal(opentide_semantics::meaning::by);
                reveal(gives);
                assert(alike(there, there));
            }
            assert(f(0) == Ok::<Value, Stop>(v));
            lemma_each(1, f);
            assert(read_all(terms, at) == each_of(1, f));
            let got = each_of(1, f)->Ok_0;
            assert(got =~= seq![v]);
            assert(as_keys(got) =~= seq![key(v)]);
        }
    }
}

/// Such an aggregate is read as it is made.
#[verifier::spinoff_prover]
proof fn lemma_ended_read(
    cols: Layout,
    name: Text,
    f: Function,
    agg: Agg,
    t: Term,
    order: Order,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        by_time(f),
        is_time_order(cols, order),
        match agg {
            Agg::First(of, by) => f is Earliest && of == t && by.formal() == order.formal(),
            Agg::Last(of, by) => f is Latest && of == t && by.formal() == order.formal(),
            _ => false,
        },
        j == aggregate_json(name, agg),
        says_aggregate(j, a),
    ensures
        a.name == name,
        a.condition is None && a.estimate is None,
        a.of matches Some(x) && says_term(t.formal(), x),
        as_ended(cols, f, a),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "skip_missing" "first" "last"];
    let word = agg.says().0;
    let all = seq![
        ("name"@, formal::Json::Str(name)),
        ("agg"@, formal::Json::Str(word)),
        ("of"@, t.formal()),
        ("order"@, order.formal()),
    ];
    assert(j->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_aggregate_says(j, a);
    lemma_agg_plain(j, a.agg, word);
    assert(get(j, "where"@) is None);
    assert(get(j, "estimate"@) is None);
    assert(get(j, "elements"@) is None);
    assert(get(j, "skip_missing"@) is None);
    lemma_time_order(cols, order, a);
}

} // verus!

/// The aggregate, of the first value of each row.
#[verus_spec(r =>
    ensures
        forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) ==> {
            &&& a.name == name@
            &&& a.condition is None && a.estimate is None
            &&& a.of matches Some(x) && says_term(of.formal(), x)
            &&& as_ended(cols_of(*table), if last { Function::Latest } else { Function::Earliest }, a)
        },
)]
pub(super) fn at_an_end(name: &str, of: Term, table: &Table, last: bool) -> Aggregate {
    proof_decl! { let ghost t = of; let ghost cols = cols_of(*table); }
    let time = table.read("_time");
    let order = Order(vec![(time, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
    proof_decl! { let ghost by = order; }
    let order = Choice::of(order);
    let agg = if last {
        Agg::Last(of, order)
    } else {
        Agg::First(of, order)
    };
    proof_decl! { let ghost made = agg; }
    let r = Aggregate::new(name, agg);
    proof! {
        let f = if last { Function::Latest } else { Function::Earliest };
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies {
            &&& a.name == name@
            &&& a.condition is None && a.estimate is None
            &&& a.of matches Some(x) && says_term(t.formal(), x)
            &&& as_ended(cols, f, a)
        } by {
            lemma_ended_read(cols, name@, f, made, t, by, r.formal(), a);
        }
    }
    r
}

verus! {

// ---- What it gives
/// What is known of the column of such an aggregate: one value of the field.
pub(in crate::spl) open spec fn end_column(cols: Layout, a: Asked) -> Column {
    Column { kind: known_read(cols, a.of).kind, list: false, evaluated: false }
}

/// Whether a value is as that column holds it.
pub(in crate::spl) open spec fn end_well(kind: Kind, v: Value) -> bool {
    v is Missing || !(v is List) && !(v is Map) && !(v is Bool) && !(v is Duration) && is_of(
        kind,
        v,
    )
}

/// Whether the rows hold what is known of the field and of the time, and the aggregate reads the
/// first value of the field.
pub(in crate::spl) open spec fn reads_ends(
    s: Searched,
    cols: Layout,
    ask: Asked,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    &&& has_time(cols)
    &&& forall|row: Record| #[trigger]
        good(row) ==> {
            let (v, time) = (read_of(s, cols, row, ask.of), field_of(s, cols, row, "_time"@));
            &&& is_held(known_read(cols, ask.of), v)
            &&& value(row) == first_of(v)
            &&& is_held(known_of(cols, "_time"@), time)
            &&& spot(cols)(row) == seq![key(time)]
        }
}

/// The first value of what a column holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_first_of(of: Column, v: Value)
    requires
        is_held(of, v),
    ensures
        values_of(v).len() == 0 <==> first_of(v) is Missing,
        values_of(v).len() > 0 ==> first_of(v) == values_of(v)[0],
        one(first_of(v)) == first_of(v),
        end_well(of.kind, first_of(v)),
        !of.list ==> first_of(v) == v,
{
    if !(v is Missing) {
        let items = listed(v);
        assert(values_of(v) == items);
        if items.len() > 0 {
            let x = items[0];
            assert(!(x is List) && !(x is Map) && !(x is Missing));
            assert(is_of(of.kind, x));
            if v is List {
                assert(!(v->List_0[0] is Bool) && !(v->List_0[0] is Duration));
            }
        }
    }
}

/// Of two rows with a time, the one that does not stand after has the time that is not greater.
#[verifier::spinoff_prover]
proof fn lemma_times(
    cols: Layout,
    order: Seq<By>,
    line: Seq<int>,
    table: Tuples,
    i: int,
    j: int,
    a: int,
    b: int,
)
    requires
        order.len() == 1 && order[0].dir is Asc && order[0].missing is Last,
        spot(cols)(table[i].row) == seq![key(Value::Time(a))],
        spot(cols)(table[j].row) == seq![key(Value::Time(b))],
        precedes(order, spot(cols), line, table, i, j),
    ensures
        a <= b,
{
    reveal_with_fuel(places, 2);
}

/// It is Splunk's of the rows.
#[verifier::spinoff_prover]
proof fn lemma_end_gives(
    s: Searched,
    cols: Layout,
    ask: Asked,
    order: Seq<By>,
    line: Seq<int>,
    table: Tuples,
    members: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
    last: bool,
    v: Value,
)
    requires
        order.len() == 1 && order[0].dir is Asc && order[0].missing is Last,
        reads_ends(s, cols, ask, good, value),
        all_in(table, members, good),
        is_of_end(order, spot(cols), line, table, members, value, last, v),
    ensures
        at_time(s, cols, rows_at(table, members), ask.of, last, false, one(v)),
        end_well(known_read(cols, ask.of).kind, v),
{
    hide(is_held);
    hide(spot);
    hide(precedes);
    hide(end_well);
    hide(first_of);
    hide(values_of);
    let rows = rows_at(table, members);
    let of = ask.of;
    let known = known_read(cols, of);
    assert forall|j: int| 0 <= j < members.len() implies {
        let row = #[trigger] rows[j];
        &&& row == table[members[j]].row && good(row)
        &&& has_value(s, cols, row, of) <==> has_one(table, members, value, j)
        &&& has_value(s, cols, row, of) ==> one(value(row)) == values_of(
            read_of(s, cols, row, of),
        )[0]
        &&& one(value(row)) == value(row)
        &&& end_well(known.kind, value(row))
    } by {
        assert(0 <= members[j] < table.len());
        lemma_first_of(known, read_of(s, cols, rows[j], of));
    }
    if exists|k: int| 0 <= k < members.len() && #[trigger] has_one(table, members, value, k) {
        let k = choose|k: int| #[trigger]
            is_end(order, spot(cols), line, table, members, value, last, k) && v == one(
                value(table[members[k]].row),
            );
        assert(has_value(s, cols, rows[k], of));
        assert(some_has(s, cols, rows, of));
        assert(one(v) == v);
        if !untimed(s, cols, rows, of) {
            assert(timed_row(s, cols, rows, of, last, k)) by {
                assert forall|j: int|
                    0 <= j < rows.len() && has_value(s, cols, #[trigger] rows[j], of) implies ({
                    let (x, y) = (
                        super::meaning::stages::statistics::row_time(s, cols, rows[j])->0,
                        super::meaning::stages::statistics::row_time(s, cols, rows[k])->0,
                    );
                    if last {
                        x <= y
                    } else {
                        y <= x
                    }
                }) by {
                    assert(has_one(table, members, value, j));
                    let x = lemma_its_time(s, cols, ask, rows[j], good, value);
                    let y = lemma_its_time(s, cols, ask, rows[k], good, value);
                    if last {
                        lemma_times(cols, order, line, table, members[j], members[k], x, y);
                    } else {
                        lemma_times(cols, order, line, table, members[k], members[j], y, x);
                    }
                }
            }
        }
    } else {
        assert forall|i: int| 0 <= i < rows.len() implies !has_value(
            s,
            cols,
            #[trigger] rows[i],
            of,
        ) by {
            assert(!has_one(table, members, value, i));
        }
        assert(one(v) is Missing);
        reveal(end_well);
    }
}

/// The time of a row that has one.
proof fn lemma_its_time(
    s: Searched,
    cols: Layout,
    ask: Asked,
    row: Record,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> (t: int)
    requires
        reads_ends(s, cols, ask, good, value),
        good(row),
        super::meaning::stages::statistics::row_time(s, cols, row) is Some,
    ensures
        super::meaning::stages::statistics::row_time(s, cols, row) == Some(t),
        spot(cols)(row) == seq![key(Value::Time(t))],
{
    let time = field_of(s, cols, row, "_time"@);
    assert(is_held(known_of(cols, "_time"@), time));
    if !(time is Missing) {
        assert(listed(time) =~= seq![time]);
        assert(is_of(Kind::Time, listed(time)[0]));
    }
    time->Time_0
}

/// What the aggregate says, whatever the engine picks.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ended_told(
    w: World,
    s: Searched,
    cols: Layout,
    ask: Asked,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        by_time(ask.function),
        as_ended(cols, ask.function, a),
        a.condition is None && a.estimate is None,
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        reads_ends(s, cols, ask, good, value),
        all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            meant_agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && at_time(
            s,
            cols,
            rows_at(table, members),
            ask.of,
            ask.function is Latest,
            false,
            one(v),
        ) && end_well(known_read(cols, ask.of).kind, v),
{
    hide(reads_ends);
    hide(all_in);
    hide(at_time);
    hide(is_of_end);
    let order = ordering(w, a.order->0);
    assert(by_the_time(cols, w, order));
    assert(is_ended(a));
    assert(orders_on(w, order, spot(cols), good));
    lemma_end(w, a, table, members, turn, here, spot(cols), value, good);
    let line = opentide_semantics::env::picked(w.env, turn, table.len());
    let v = opentide_semantics::aggregate::aggregate(
        w.env,
        meant_agg(w, a),
        table,
        members,
        turn,
        here,
    )->Ok_0;
    lemma_end_gives(
        s,
        cols,
        ask,
        order,
        line,
        table,
        members,
        good,
        value,
        ask.function is Latest,
        v,
    );
}

/// It is that of the same rows in another order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_time_bag(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    of: Of,
    last: bool,
    v: Value,
)
    requires
        a.to_multiset() == b.to_multiset(),
        at_time(s, cols, a, of, last, false, v),
    ensures
        at_time(s, cols, b, of, last, false, v),
{
    hide(has_value);
    hide(values_of);
    hide(super::meaning::stages::statistics::row_time);
    lemma_same_items(a, b);
    assert forall|i: int| 0 <= i < b.len() implies a.contains(#[trigger] b[i]) by {
        assert(b.contains(b[i]));
    }
    assert forall|i: int| 0 <= i < a.len() implies b.contains(#[trigger] a[i]) by {
        assert(a.contains(a[i]));
    }
    if some_has(s, cols, a, of) {
        let i = choose|i: int| 0 <= i < a.len() && has_value(s, cols, #[trigger] a[i], of);
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
        assert(b.contains(a[i]));
        assert(has_value(s, cols, b[j], of));
        assert(some_has(s, cols, b, of));
        if untimed(s, cols, a, of) {
            let i = choose|i: int|
                0 <= i < a.len() && has_value(s, cols, #[trigger] a[i], of)
                    && super::meaning::stages::statistics::row_time(s, cols, a[i]) is None;
            assert(b.contains(a[i]));
            let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
            assert(has_value(s, cols, b[j], of));
            assert(untimed(s, cols, b, of));
        } else {
            let i = choose|i: int|
                0 <= i < a.len() && #[trigger] timed_row(s, cols, a, of, last, i)
                    && super::meaning::stages::statistics::like(
                    v,
                    values_of(read_of(s, cols, a[i], of))[0],
                );
            assert(b.contains(a[i]));
            let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
            assert(timed_row(s, cols, b, of, last, j)) by {
                assert forall|l: int|
                    0 <= l < b.len() && has_value(s, cols, #[trigger] b[l], of) implies ({
                    let (x, y) = (
                        super::meaning::stages::statistics::row_time(s, cols, b[l])->0,
                        super::meaning::stages::statistics::row_time(s, cols, b[j])->0,
                    );
                    if last {
                        x <= y
                    } else {
                        y <= x
                    }
                }) by {
                    assert(a.contains(b[l]));
                    let m = choose|m: int| 0 <= m < a.len() && a[m] == b[l];
                    assert(has_value(s, cols, a[m], of));
                }
            }
        }
    } else {
        assert forall|j: int| 0 <= j < b.len() implies !has_value(s, cols, #[trigger] b[j], of) by {
            assert(a.contains(b[j]));
            let i = choose|i: int| 0 <= i < a.len() && a[i] == b[j];
            assert(!has_value(s, cols, a[i], of));
        }
    }
}

/// The two words are the functions.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_words_ended()
    ensures
        super::meaning::stages::statistics::function("earliest"@) == Some(Function::Earliest),
        super::meaning::stages::statistics::function("latest"@) == Some(Function::Latest),
{
    letters!["earliest" "latest"];
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range" "stdev" "stdevp" "var" "varp" "median" "values" "list" "first" "last" "earliest_time" "latest_time"];
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Ascii, "earliest"@)
        =~= "earliest"@);
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Ascii, "latest"@)
        =~= "latest"@);
    assert("earliest"@.len() == 8 && "earliest"@[0] == 'e' && "distinct_count"@.len() == 14);
    assert("latest"@.len() == 6 && "latest"@[0] == 'l');
    assert("stdevp"@.len() == 6 && "stdevp"@[0] == 's' && "median"@[0] == 'm' && "values"@[0]
        == 'v');
}

} // verus!
