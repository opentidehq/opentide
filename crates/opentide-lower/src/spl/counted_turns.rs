//! `first` and `last`: the value of the first or the last row, in the order that the table runs in,
//! of those that have the field.
//!
//! What is proved: where the order of the table is known, the module's `first` and `last` in that
//! order are Splunk's of the rows in one order that its keys allow: the one that the node picks
//! where rows tie ([`lemma_turn_order`]). The node picks it once, for all its groups and for every
//! such aggregate, so one order of the table stands for all of them ([`lemma_turned_told`],
//! [`lemma_end_of_group`]). Of a row that has several values of the field each takes the last one.
//!
//! Where nobody says in which order the rows run ([`turns_known`]), nothing is said: the engine
//! picks a row, and the meaning has no order to compare it with.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Scope, Site, Stop, Table as Tuples, each as each_of, is_order, picked,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, place_of as place_in, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg as meant_agg, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole as whole_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order as Stand, Record, Text, Value, listed, one, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir as Way, Place as Lack};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::counted_ends::end_well;
#[cfg(verus_keep_ghost)]
use super::counted_rows::{all_textual, lemma_times};
#[cfg(verus_keep_ghost)]
use super::firsts::lemma_reads_order;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, at_end, end_row, has_value, known_read, members, read_of, some_has,
    times_in, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, is_of};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::table::{Column, Running, runs_by};
use super::table::{Table, whole};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, lemma_agg_plain, lemma_aggregate_says, says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::arranged::{arranged, lemma_order_has};
#[cfg(verus_keep_ghost)]
use crate::told::ends::{
    has_one, is_end, is_ended, is_of_end, lemma_end, lemma_index, lemma_line, lemma_stable,
    orders_on, precedes, stands_by,
};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::{all_in, rows_of, times_of, ways_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{
    directions, is_sorted, lemma_places_stand, lemma_sorted_order, lemma_stands_order, stands,
    within,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_each, worth};

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a function is one of the two.
pub(in crate::spl) open spec fn by_turn(f: Function) -> bool {
    f is First || f is Last
}

/// Whether an aggregate is one of them, of a field.
pub(in crate::spl) open spec fn is_turned(a: Asked) -> bool {
    by_turn(a.function) && a.of is Field
}

/// Whether a function goes by the order of the table: these two, and `list`.
pub(in crate::spl) open spec fn by_order(f: Function) -> bool {
    by_turn(f) || f is List
}

/// Whether an aggregate does, of a field.
pub(in crate::spl) open spec fn is_ordered(a: Asked) -> bool {
    by_order(a.function) && a.of is Field
}

/// Whether the order of a table is known, where one of some aggregates goes by it.
pub(in crate::spl) open spec fn turns_known(order: Running, asks: Seq<Asked>) -> bool {
    forall|j: int| 0 <= j < asks.len() && by_order((#[trigger] asks[j]).function) ==> order is By
}

/// The last value of what a field holds.
pub(in crate::spl) open spec fn last_of(v: Value) -> Value {
    if !(v is Missing) && 0 < listed(v).len() {
        listed(v).last()
    } else {
        Value::Missing
    }
}

// ---- The last value
/// `get` of the last place.
proof fn lemma_get(e: Env, v: Value)
    ensures
        comes_out(e, means::Function::Get, seq![v, Value::Int(-1)], last_of(v)),
{
    let args = seq![v, Value::Int(-1)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(last_of(v)) by {
        reveal(call);
        reveal(function);
        assert(args[0] == v && args[1] == Value::Int(-1));
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(fits(-1));
            assert(whole_of(Value::Int(-1)) == Some(-1int));
        }
    }
}

} // verus!

/// The last value of a list.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, last_of(v)),
)]
pub(super) fn last_value(of: Term) -> Term {
    proof! { letters!["get"]; }
    let args = vec![of, whole(-1)];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("get", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, last_of(v)) by {
            lemma_get(w.env, v);
            assert(worth(w, given[1], at, Value::Int(-1)));
            lemma_call_worth(w, r, means::Function::Get, given, at, seq![v, Value::Int(-1)], last_of(v));
        }
    }
    r
}

verus! {

/// The last value of what a column holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_last_of(of: Column, v: Value)
    requires
        is_held(of, v),
    ensures
        values_of(v).len() == 0 <==> last_of(v) is Missing,
        values_of(v).len() > 0 ==> last_of(v) == values_of(v).last(),
        one(last_of(v)) == last_of(v),
        end_well(of.kind, last_of(v)),
        !of.list ==> last_of(v) == v,
{
    if !(v is Missing) {
        let items = listed(v);
        assert(values_of(v) == items);
        if items.len() > 0 {
            let i = items.len() - 1;
            let x = items[i];
            assert(!(x is List) && !(x is Map) && !(x is Missing));
            assert(is_of(of.kind, x));
            if v is List {
                assert(!(v->List_0[i] is Bool) && !(v->List_0[i] is Duration));
            }
        }
    }
}

// ---- The aggregate
/// Whether an aggregate of the module is the function.
pub(in crate::spl) open spec fn as_turned(f: Function, a: means::Aggregate) -> bool {
    is_ended(a) && (f is First ==> a.agg is First) && (f is Last ==> a.agg is Last)
}

/// Whether an aggregate reads its rows in an order of the table, where that is known.
pub(in crate::spl) open spec fn runs_so(order: Running, a: means::Aggregate) -> bool {
    order matches Running::By(keys) ==> (a.order matches Some(o) && exists|j: formal::Json|
     #[trigger]
        says_order(j, o) && runs_by(j, keys@))
}

/// Such an aggregate is read as it is made.
#[verifier::spinoff_prover]
proof fn lemma_turned_read(
    name: Text,
    f: Function,
    agg: Agg,
    t: Term,
    order: formal::Json,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        by_turn(f),
        match agg {
            Agg::First(of, by) => f is First && of == t && by.formal() == order,
            Agg::Last(of, by) => f is Last && of == t && by.formal() == order,
            _ => false,
        },
        j == aggregate_json(name, agg),
        says_aggregate(j, a),
    ensures
        a.name == name,
        a.of matches Some(x) && says_term(t.formal(), x),
        as_turned(f, a),
        a.order matches Some(o) && says_order(order, o),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "skip_missing" "first" "last"];
    let word = agg.says().0;
    let all = seq![
        ("name"@, formal::Json::Str(name)),
        ("agg"@, formal::Json::Str(word)),
        ("of"@, t.formal()),
        ("order"@, order),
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
}

} // verus!

/// The aggregate, of the last value of each row, in the order of the table.
#[verus_spec(r =>
    ensures
        forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) ==> {
            &&& a.name == name@
            &&& a.of matches Some(x) && says_term(of.formal(), x)
            &&& as_turned(if last { Function::Last } else { Function::First }, a)
            &&& runs_so(table.order, a)
        },
)]
pub(super) fn at_a_turn(
    profile: &Profile,
    name: &str,
    of: Term,
    table: &Table,
    last: bool,
) -> Aggregate {
    proof_decl! { let ghost t = of; }
    let order = table.running(profile);
    proof_decl! { let ghost by = order.formal(); }
    let agg = if last {
        Agg::Last(of, order)
    } else {
        Agg::First(of, order)
    };
    proof_decl! { let ghost made = agg; }
    let r = Aggregate::new(name, agg);
    proof! {
        let f = if last { Function::Last } else { Function::First };
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies {
            &&& a.name == name@
            &&& a.of matches Some(x) && says_term(t.formal(), x)
            &&& as_turned(f, a)
            &&& runs_so(table.order, a)
        } by {
            lemma_turned_read(name@, f, made, t, by, r.formal(), a);
        }
    }
    r
}

verus! {

// ---- One order of the rows
/// The keys of a row.
pub(in crate::spl) open spec fn place_by(values: spec_fn(Record) -> Seq<Value>) -> spec_fn(
    Record,
) -> Seq<Key> {
    |row: Record| as_keys(values(row))
}

/// How two rows of a table stand.
spec fn row_order(
    table: Tuples,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(int, int) -> Stand {
    |x: int, y: int|
        stands(ways, as_keys(values(table[x].row)), as_keys(values(table[y].row)), ways.len())
}

/// Whether an order has the rows by their keys, and those that tie as a line has them.
#[verifier::opaque]
pub(in crate::spl) open spec fn in_turn(
    table: Tuples,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
    line: Seq<int>,
    found: Seq<int>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < table.len() && 0 <= j < table.len() && ({
            let so = stands(
                ways,
                as_keys(values(table[i].row)),
                as_keys(values(table[j].row)),
                ways.len(),
            );
            so is Before || so is Tied && line.index_of(i) <= line.index_of(j)
        }) ==> #[trigger] found.index_of(i) <= #[trigger] found.index_of(j)
}

/// There is such an order, and the keys of the table allow it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_turn_order(
    e: Env,
    turn: Site,
    table: Tuples,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> (found: Seq<int>)
    ensures
        is_order(found, table.len()),
        is_sorted(table, found, ways, values),
        in_turn(table, ways, values, picked(e, turn, table.len()), found),
{
    hide(stands);
    hide(sorted);
    let n = table.len();
    let line = picked(e, turn, n);
    lemma_line(e, turn, n);
    assert(is_order(line, n)) by {
        assert(is_order(Seq::new(n, |i: int| i), n));
    }
    let by = row_order(table, ways, values);
    let so = |x: int, y: int| line.index_of(x) <= line.index_of(y);
    let key = |x: int| as_keys(values(table[x].row));
    assert forall|a: int, b: int| #[trigger] by(b, a) == turned(by(a, b)) by {
        lemma_stands_order(ways, key(a), key(b), key(a));
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(
        a,
        c,
    ) is After) by {
        lemma_stands_order(ways, key(a), key(b), key(c));
    }
    assert forall|i: int, j: int| 0 <= i < j < line.len() implies so(
        #[trigger] line[i],
        #[trigger] line[j],
    ) by {
        lemma_index(line, i);
        lemma_index(line, j);
    }
    lemma_stable(line, by, so);
    let itself = |x: int| x;
    assert forall|i: int, j: int| 0 <= i < j < line.len() implies itself(#[trigger] line[i])
        != itself(#[trigger] line[j]) by {}
    lemma_sorted_order(line, by, itself);
    let found = sorted(line, by);
    assert(is_order(found, n)) by {
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] found[i] < n by {
            assert(line.contains(found[i]));
        }
        assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] found[i]
            != #[trigger] found[j] by {
            assert(itself(found[i]) != itself(found[j]));
        }
    }
    assert(is_sorted(table, found, ways, values)) by {
        assert forall|i: int, j: int|
            #![trigger found[i], found[j]]
            0 <= i < j < found.len() implies !(stands(
            ways,
            as_keys(values(table[found[i]].row)),
            as_keys(values(table[found[j]].row)),
            ways.len(),
        ) is After) by {
            assert(!(by(found[i], found[j]) is After));
        }
    }
    assert(in_turn(table, ways, values, line, found)) by {
        reveal(in_turn);
        assert forall|i: int, j: int|
            0 <= i < n && 0 <= j < n && (by(i, j) is Before || by(i, j) is Tied && line.index_of(i)
                <= line.index_of(j)) implies #[trigger] found.index_of(i)
            <= #[trigger] found.index_of(j) by {
            lemma_order_has(found, n, i);
            lemma_order_has(found, n, j);
            lemma_order_has(line, n, i);
            lemma_order_has(line, n, j);
            let (a, b) = (found.index_of(i), found.index_of(j));
            assert(found[a] == i && found[b] == j);
            if b < a {
                assert(stands_by(by, so, found[b], found[a]));
                assert(by(j, i) == turned(by(i, j)));
                assert(line[line.index_of(i)] == i && line[line.index_of(j)] == j);
            }
        }
    }
    found
}

// ---- What the aggregate says
/// Whether the row at a place of some has a value.
pub(in crate::spl) open spec fn has_at(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    members: Seq<int>,
    k: int,
) -> bool {
    has_value(s, cols, table[members[k]].row, of)
}

/// Whether it is the first of those that have one in an order of the table, or the last.
pub(in crate::spl) open spec fn is_end_at(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    members: Seq<int>,
    found: Seq<int>,
    last: bool,
    k: int,
) -> bool {
    &&& 0 <= k < members.len() && has_at(s, cols, of, table, members, k)
    &&& forall|j: int|
        0 <= j < members.len() && #[trigger] has_at(s, cols, of, table, members, j) ==> if last {
            found.index_of(members[j]) <= found.index_of(members[k])
        } else {
            found.index_of(members[k]) <= found.index_of(members[j])
        }
}

/// Whether a value is the last one of that row.
#[verifier::opaque]
pub(in crate::spl) open spec fn end_told(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    members: Seq<int>,
    found: Seq<int>,
    last: bool,
    v: Value,
) -> bool {
    &&& one(v) == v
    &&& if exists|k: int|
        0 <= k < members.len() && #[trigger] has_at(s, cols, of, table, members, k) {
        exists|k: int| #[trigger]
            is_end_at(s, cols, of, table, members, found, last, k) && v == values_of(
                read_of(s, cols, table[members[k]].row, of),
            ).last()
    } else {
        v is Missing
    }
}

/// Whether the rows hold what is known of the field, and the aggregate reads its last value.
pub(in crate::spl) open spec fn reads_last_of(
    s: Searched,
    cols: Layout,
    ask: Asked,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
) -> bool {
    forall|row: Record| #[trigger]
        good(row) ==> is_held(known_read(cols, ask.of), read_of(s, cols, row, ask.of)) && value(row)
            == last_of(read_of(s, cols, row, ask.of))
}

/// The end in the order of the aggregate is the end in the order of the table.
#[verifier::spinoff_prover]
proof fn lemma_same_end(
    s: Searched,
    cols: Layout,
    ask: Asked,
    order: Seq<By>,
    ways: Seq<(Way, Lack)>,
    values: spec_fn(Record) -> Seq<Value>,
    line: Seq<int>,
    found: Seq<int>,
    table: Tuples,
    members: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
    last: bool,
    v: Value,
)
    requires
        order.len() == ways.len(),
        forall|k: int|
            0 <= k < order.len() ==> (#[trigger] order[k]).dir == ways[k].0 && order[k].missing
                == ways[k].1,
        in_turn(table, ways, values, line, found),
        reads_last_of(s, cols, ask, good, value),
        all_in(table, members, good),
        is_of_end(order, place_by(values), line, table, members, value, last, v),
    ensures
        end_told(s, cols, ask.of, table, members, found, last, v),
        end_well(known_read(cols, ask.of).kind, v),
{
    hide(is_held);
    hide(end_well);
    hide(last_of);
    hide(values_of);
    hide(stands);
    hide(opentide_semantics::keys::places);
    reveal(end_told);
    let of = ask.of;
    let known = known_read(cols, of);
    assert forall|j: int| 0 <= j < members.len() implies {
        let row = table[#[trigger] members[j]].row;
        &&& has_at(s, cols, of, table, members, j) <==> has_one(table, members, value, j)
        &&& has_at(s, cols, of, table, members, j) ==> one(value(row)) == values_of(
            read_of(s, cols, row, of),
        ).last()
        &&& one(value(row)) == value(row)
        &&& end_well(known.kind, value(row))
    } by {
        assert(0 <= members[j] < table.len());
        let row = table[members[j]].row;
        assert(good(row));
        lemma_last_of(known, read_of(s, cols, row, of));
    }
    if exists|k: int| 0 <= k < members.len() && #[trigger] has_one(table, members, value, k) {
        let k = choose|k: int| #[trigger]
            is_end(order, place_by(values), line, table, members, value, last, k) && v == one(
                value(table[members[k]].row),
            );
        assert(members[k] == members[k]);
        assert(has_at(s, cols, of, table, members, k));
        assert(is_end_at(s, cols, of, table, members, found, last, k)) by {
            assert forall|j: int|
                0 <= j < members.len() && #[trigger] has_at(
                    s,
                    cols,
                    of,
                    table,
                    members,
                    j,
                ) implies if last {
                found.index_of(members[j]) <= found.index_of(members[k])
            } else {
                found.index_of(members[k]) <= found.index_of(members[j])
            } by {
                assert(0 <= members[j] < table.len() && 0 <= members[k] < table.len());
                assert(has_one(table, members, value, j));
                let (a, b) = if last {
                    (members[j], members[k])
                } else {
                    (members[k], members[j])
                };
                assert(precedes(order, place_by(values), line, table, a, b));
                lemma_places_stand(
                    order,
                    ways,
                    as_keys(values(table[a].row)),
                    as_keys(values(table[b].row)),
                    ways.len(),
                );
                reveal(in_turn);
            }
        }
    } else {
        assert forall|k: int| 0 <= k < members.len() implies !#[trigger] has_at(
            s,
            cols,
            of,
            table,
            members,
            k,
        ) by {
            assert(members[k] == members[k]);
            assert(!has_one(table, members, value, k));
        }
        reveal(end_well);
    }
}

/// The order of the aggregate has the keys of the table, in their directions.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_order_so(
    w: World,
    o: means::Choice<Seq<means::OrderKey>>,
    j: formal::Json,
    keys: Seq<(Term, bool)>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        says_order(j, o),
        runs_by(j, keys),
        forall|row: Record| (#[trigger] values(row)).len() == keys.len(),
        forall|at: Scope, k: int|
            good(at.row) && 0 <= k < keys.len() ==> #[trigger] worth(
                w,
                keys[k].0,
                at,
                values(at.row)[k],
            ),
        forall|row: Record, k: int|
            good(row) && 0 <= k < keys.len() ==> one(#[trigger] values(row)[k]) == values(row)[k],
    ensures
        orders_on(w, ordering(w, o), place_by(values), good),
        ordering(w, o).len() == keys.len(),
        forall|k: int|
            0 <= k < keys.len() ==> (#[trigger] ordering(w, o)[k]).dir == super::flows::ways(
                keys,
            )[k].0 && ordering(w, o)[k].missing == super::flows::ways(keys)[k].1,
{
    lemma_reads_order(j, keys, o);
    let all = o->Set_0;
    let by = ordering(w, o);
    let ways = super::flows::ways(keys);
    assert(directions(w.env, all) == ways);
    assert(o == means::Choice::Set(all));
    assert(by.len() == keys.len()) by {
        reveal(ordering);
        reveal(opentide_semantics::meaning::by);
    }
    assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] by[k]).dir == ways[k].0
        && by[k].missing == ways[k].1 by {
        reveal(ordering);
        reveal(opentide_semantics::meaning::by);
        assert(directions(w.env, all)[k] == ways[k]);
    }
    assert forall|at: Scope| good(at.row) implies #[trigger] place_in(by, at) == Ok::<
        Seq<Key>,
        Stop,
    >(place_by(values)(at.row)) by {
        let terms = by.map_values(|b: By| b.term);
        let f = |i: int| (terms[i])(at.part(i as nat));
        let vs = values(at.row);
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
            vs[i],
        ) by {
            let there = at.part(i as nat);
            assert(there.row == at.row);
            assert(worth(w, keys[i].0, there, values(there.row)[i]));
            assert(says_term(keys[i].0.formal(), all[i].by));
            assert(gives(w, all[i].by, there, vs[i]));
            assert((by[i].term)(there) == Ok::<Value, Stop>(vs[i])) by {
                reveal(ordering);
                reveal(opentide_semantics::meaning::by);
                reveal(gives);
                assert(crate::told::alike(there, there));
            }
            assert(terms[i] == by[i].term);
        }
        lemma_each(keys.len(), f);
        assert(read_all(terms, at) == each_of(keys.len(), f));
        assert(each_of(keys.len(), f)->Ok_0 =~= vs);
    }
}

/// What the aggregate says of some rows of the table, in its order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_turned_told(
    w: World,
    s: Searched,
    cols: Layout,
    ask: Asked,
    a: means::Aggregate,
    order: Running,
    values: spec_fn(Record) -> Seq<Value>,
    table: Tuples,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    found: Seq<int>,
    good: spec_fn(Record) -> bool,
    value: spec_fn(Record) -> Value,
)
    requires
        by_turn(ask.function),
        as_turned(ask.function, a),
        runs_so(order, a),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        order matches Running::By(keys) && {
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys@.len()
            &&& forall|at: Scope, k: int|
                good(at.row) && 0 <= k < keys@.len() ==> #[trigger] worth(
                    w,
                    keys@[k].0,
                    at,
                    values(at.row)[k],
                )
            &&& forall|row: Record, k: int|
                good(row) && 0 <= k < keys@.len() ==> one(#[trigger] values(row)[k]) == values(
                    row,
                )[k]
            &&& in_turn(
                table,
                super::flows::ways(keys@),
                values,
                picked(w.env, turn, table.len()),
                found,
            )
        },
        reads_last_of(s, cols, ask, good, value),
        all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            meant_agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && end_told(s, cols, ask.of, table, members, found, ask.function is Last, v)
            && end_well(known_read(cols, ask.of).kind, v),
{
    hide(reads_last_of);
    hide(all_in);
    hide(is_of_end);
    hide(end_well);
    let keys = super::table::keys_of(order);
    let o = a.order->0;
    let j = choose|j: formal::Json| #[trigger] says_order(j, o) && runs_by(j, keys);
    lemma_order_so(w, o, j, keys, values, good);
    lemma_end(w, a, table, members, turn, here, place_by(values), value, good);
    let v = opentide_semantics::aggregate::aggregate(
        w.env,
        meant_agg(w, a),
        table,
        members,
        turn,
        here,
    )->Ok_0;
    lemma_same_end(
        s,
        cols,
        ask,
        ordering(w, o),
        super::flows::ways(keys),
        values,
        picked(w.env, turn, table.len()),
        found,
        table,
        members,
        good,
        value,
        ask.function is Last,
        v,
    );
}

// ---- The rows of a group in an order
/// A row is among those of a key where it has the key at least once.
proof fn lemma_among_rows(
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    k: Seq<Key>,
    n: nat,
    i: int,
)
    ensures
        rows_of(ways_of(table, values), n, k).contains(i) <==> 0 <= i < n && times_of(
            ways_of(table, values)(i),
            k,
        ) > 0,
    decreases n,
{
    let keys = ways_of(table, values);
    let all = rows_of(keys, n, k);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_among_rows(table, values, k, m, i);
        let before = rows_of(keys, m, k);
        let more = crate::told::repeated::copies(times_of(keys(n - 1), k), n - 1);
        assert(all == before + more);
        if before.contains(i) {
            let p = choose|p: int| 0 <= p < before.len() && before[p] == i;
            assert(all[p] == i);
        }
        if i == n - 1 && times_of(keys(i), k) > 0 {
            assert(all[before.len() as int] == i);
        }
        if all.contains(i) {
            let p = choose|p: int| 0 <= p < all.len() && all[p] == i;
            if p < before.len() {
                assert(before[p] == i);
            } else {
                assert(more[p - before.len()] == i);
            }
        }
    }
}

/// Whether a row has the key, and a value of what is read.
spec fn counts_at(
    s: Searched,
    cols: Layout,
    of: Of,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    p: int,
) -> bool {
    times_in(cells(rows[p]), k, false) > 0 && has_value(s, cols, rows[p], of)
}

/// Each row of a group that has a value is one of the table.
proof fn lemma_member_of(
    s: Searched,
    cols: Layout,
    of: Of,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    i: int,
)
    requires
        0 <= i < members(rows, cells, k, false).len(),
        has_value(s, cols, members(rows, cells, k, false)[i], of),
    ensures
        exists|p: int| 0 <= p < rows.len() && #[trigger] counts_at(s, cols, of, rows, cells, k, p),
    decreases rows.len(),
{
    hide(has_value);
    let front = rows.drop_last();
    let before = members(front, cells, k, false);
    if i < before.len() {
        assert(members(rows, cells, k, false)[i] == before[i]);
        lemma_member_of(s, cols, of, front, cells, k, i);
        let p = choose|p: int|
            0 <= p < front.len() && #[trigger] counts_at(s, cols, of, front, cells, k, p);
        assert(front[p] == rows[p]);
        assert(counts_at(s, cols, of, rows, cells, k, p));
    } else {
        assert(members(rows, cells, k, false)[i] == rows.last());
        assert(counts_at(s, cols, of, rows, cells, k, rows.len() - 1));
    }
}

/// The first row of the table that counts, or the last, is the end of the group.
#[verifier::spinoff_prover]
proof fn lemma_end_member(
    s: Searched,
    cols: Layout,
    of: Of,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    last: bool,
    p: int,
) -> (i: int)
    requires
        0 <= p < rows.len(),
        counts_at(s, cols, of, rows, cells, k, p),
        forall|q: int|
            0 <= q < rows.len() && #[trigger] counts_at(s, cols, of, rows, cells, k, q)
                ==> if last {
                q <= p
            } else {
                p <= q
            },
    ensures
        0 <= i < members(rows, cells, k, false).len(),
        members(rows, cells, k, false)[i] == rows[p],
        end_row(s, cols, members(rows, cells, k, false), of, last, i),
    decreases rows.len(),
{
    hide(has_value);
    let all = members(rows, cells, k, false);
    let front = rows.drop_last();
    let before = members(front, cells, k, false);
    let n = rows.len() - 1;
    assert forall|q: int| 0 <= q < n implies #[trigger] counts_at(s, cols, of, front, cells, k, q)
        == counts_at(s, cols, of, rows, cells, k, q) by {
        assert(front[q] == rows[q]);
    }
    if p == n {
        let i = if last {
            all.len() - 1
        } else {
            before.len() as int
        };
        assert forall|j: int|
            0 <= j < all.len() && has_value(s, cols, #[trigger] all[j], of) implies if last {
            j <= i
        } else {
            i <= j
        } by {
            if !last && j < before.len() {
                assert(before[j] == all[j]);
                lemma_member_of(s, cols, of, front, cells, k, j);
                let q = choose|q: int|
                    0 <= q < front.len() && #[trigger] counts_at(s, cols, of, front, cells, k, q);
                assert(counts_at(s, cols, of, rows, cells, k, q));
            }
        }
        i
    } else {
        assert(counts_at(s, cols, of, front, cells, k, p));
        let i = lemma_end_member(s, cols, of, front, cells, k, last, p);
        assert(all[i] == before[i]);
        assert forall|j: int|
            0 <= j < all.len() && has_value(s, cols, #[trigger] all[j], of) implies if last {
            j <= i
        } else {
            i <= j
        } by {
            if j < before.len() {
                assert(before[j] == all[j]);
            } else if last {
                assert(all[j] == rows[n]);
                assert(counts_at(s, cols, of, rows, cells, k, n));
            }
        }
        i
    }
}

/// What is said of the rows of a key is Splunk's of the group in that order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_end_of_group(
    s: Searched,
    cols: Layout,
    of: Of,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    found: Seq<int>,
    last: bool,
    v: Value,
)
    requires
        is_order(found, table.len()),
        forall|i: int|
            0 <= i < table.len() ==> all_textual(
                cells((#[trigger] table[i]).row),
                values(table[i].row),
            ) && cells(table[i].row).len() == k.len(),
        end_told(
            s,
            cols,
            of,
            table,
            rows_of(ways_of(table, values), table.len(), k.map_values(|t: Text| Key::Str(t))),
            found,
            last,
            v,
        ),
    ensures
        at_end(s, cols, members(arranged(table, found), cells, k, false), of, last, v),
        one(v) == v,
{
    hide(has_value);
    hide(all_textual);
    hide(values_of);
    hide(times_in);
    hide(times_of);
    reveal(end_told);
    let n = table.len();
    let ks = k.map_values(|t: Text| Key::Str(t));
    let mine = rows_of(ways_of(table, values), n, ks);
    let rows = arranged(table, found);
    let all = members(rows, cells, k, false);
    // A row of the table counts at its place in the order as it does among those of the key.
    assert forall|p: int| 0 <= p < n implies {
        &&& 0 <= #[trigger] found[p] < n && found.index_of(found[p]) == p
        &&& mine.contains(found[p]) <==> times_in(cells(rows[p]), k, false) > 0
    } by {
        let i = found[p];
        lemma_index(found, p);
        lemma_among_rows(table, values, ks, n, i);
        assert(rows[p] == table[i].row);
        lemma_times(cells(table[i].row), values(table[i].row), k);
    }
    if exists|m: int| 0 <= m < mine.len() && #[trigger] has_at(s, cols, of, table, mine, m) {
        let m = choose|m: int| #[trigger]
            is_end_at(s, cols, of, table, mine, found, last, m) && v == values_of(
                read_of(s, cols, table[mine[m]].row, of),
            ).last();
        lemma_among_rows(table, values, ks, n, mine[m]);
        assert(mine.contains(mine[m]));
        lemma_order_has(found, n, mine[m]);
        let p = found.index_of(mine[m]);
        assert(found[p] == mine[m]);
        assert(rows[p] == table[mine[m]].row);
        assert(counts_at(s, cols, of, rows, cells, k, p));
        assert forall|q: int|
            0 <= q < rows.len() && #[trigger] counts_at(
                s,
                cols,
                of,
                rows,
                cells,
                k,
                q,
            ) implies if last {
            q <= p
        } else {
            p <= q
        } by {
            assert(mine.contains(found[q]));
            let j = choose|j: int| 0 <= j < mine.len() && mine[j] == found[q];
            assert(has_at(s, cols, of, table, mine, j));
        }
        let i = lemma_end_member(s, cols, of, rows, cells, k, last, p);
        assert(has_value(s, cols, all[i], of));
        assert(some_has(s, cols, all, of));
        assert(end_row(s, cols, all, of, last, i));
    } else {
        assert forall|i: int| 0 <= i < all.len() implies !has_value(
            s,
            cols,
            #[trigger] all[i],
            of,
        ) by {
            if has_value(s, cols, all[i], of) {
                lemma_member_of(s, cols, of, rows, cells, k, i);
                let p = choose|p: int|
                    0 <= p < rows.len() && #[trigger] counts_at(s, cols, of, rows, cells, k, p);
                assert(mine.contains(found[p]));
                let j = choose|j: int| 0 <= j < mine.len() && mine[j] == found[p];
                assert(has_at(s, cols, of, table, mine, j));
            }
        }
    }
}

/// The words are the functions.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_words_turned()
    ensures
        super::meaning::stages::statistics::function("first"@) == Some(Function::First),
        super::meaning::stages::statistics::function("last"@) == Some(Function::Last),
        super::meaning::stages::statistics::function("list"@) == Some(Function::List),
{
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range" "stdev" "stdevp" "var" "varp" "median" "values" "list" "first" "last"];
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Ascii, "first"@)
        =~= "first"@);
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Ascii, "last"@)
        =~= "last"@);
    assert(opentide_semantics::text::fold(opentide_semantics::words::Case::Ascii, "list"@)
        =~= "list"@);
    assert("first"@.len() == 5 && "first"@[0] == 'f');
    assert("last"@.len() == 4 && "last"@[0] == 'l' && "last"@[1] == 'a');
    assert("count"@[0] == 'c' && "sumsq"@[0] == 's' && "range"@[0] == 'r' && "stdev"@[0] == 's'
        && "estdc"@[0] == 'e');
    assert("mean"@[0] == 'm' && "varp"@[0] == 'v' && "list"@[1] == 'i');
}

} // verus!
