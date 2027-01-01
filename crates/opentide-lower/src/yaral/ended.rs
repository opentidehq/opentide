//! `window.first` and `window.last`: a `first` or `last` of the module in the order of the first
//! argument gives the second argument of a row that the pages allow (`outcomes::is_end`).
//!
//! What is proved ([`lemma_end_told`]): that, of the rows of a group that the function reads.
//! Which of two rows with the same value to sort by gives its value is open in the pages, and
//! any may. The aggregate that the lowering makes of the function (`Lowering::aggregate_of`) is
//! read as that one ([`lemma_end_read`]). Nothing is said where a row's value to sort by stays
//! missing, as that of a whole time does, which the module puts behind the others, so that its
//! value is given only where no row has one. The pages sort by an integer, and an absent one is 0.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs::lemma_filter_map;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Table, taken};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{as_keys, places};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Record, Text, Value, key, keys, one};
use opentide_yaral::reading::Call;
use vstd::prelude::*;

use super::aggs_read::{is_total_json, lemma_option_names};
use super::grouped::passes;
use super::meaning::stages::events::{Ctx, Member, asked_of};
use super::meaning::stages::outcomes::{self, argument, is_end, is_total, pairs};
use super::meaning::value;
use super::totals::lemma_names;
use crate::form::{Agg, Choice, Order, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, lemma_aggregate_says, lemma_order, lemma_order_key, lemma_set, says_aggregate,
};
use crate::made::{lemma_absent, lemma_there, says, says_term};
use crate::told::groups::ended::{has_value, is_end_of, is_ending, one_said, order_of, stands_out};
use crate::told::groups::{counted, is_said};
use crate::words::{Dir, Place};

verus! {

/// The two functions that read the rows of a group in an order.
pub open spec fn is_end_name(name: Text) -> bool {
    name == "window.first"@ || name == "window.last"@
}

/// Whether an aggregate is the one of such a function: the last or the first of the values, in
/// the order of what the first argument gives, from the least, with what is missing at the end
/// that is not read.
pub open spec fn is_end_agg(w: World, call: Call, a: means::Aggregate) -> bool {
    &&& a.order is Some
    &&& a.agg is Last <==> call.name@ == "window.last"@
    &&& order_of(a).len() == 1
    &&& taken(w.env, order_of(a)[0].dir) is Asc
    &&& taken(w.env, order_of(a)[0].missing) == far_side(a.agg is Last)
}

/// Where the rows without a value to sort by are: before the others for the last of them, and
/// after them for the first.
pub open spec fn far_side(last: bool) -> Place {
    if last {
        Place::First
    } else {
        Place::Last
    }
}

/// Whether it reads of the joined rows what the function reads: the second argument, of each row
/// that has it, in the order of the first.
pub open spec fn reads_end(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    call: Call,
    read: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
) -> bool {
    argument(call, 0) matches Some(first) && argument(call, 1) matches Some(of) && forall|i: int|
        0 <= i < rows.len() ==> {
            &&& read((#[trigger] rows[i]).row) == value(asked_of(ctx, members[i]), of, 0)
            &&& by(rows[i].row) == seq![value(asked_of(ctx, members[i]), first, 0)]
            &&& outcomes::counted(ctx, members[i], of) == passes(only, rows[i].row)
        }
}

/// Whether each row that the function reads has a value to sort by, and one single value.
pub open spec fn ends_fit(ctx: Ctx, members: Seq<Member>, call: Call) -> bool {
    argument(call, 0) matches Some(first) && argument(call, 1) matches Some(of) && forall|i: int|
        0 <= i < pairs(ctx, members, first, of).len() ==> is_pair(
            #[trigger] pairs(ctx, members, first, of)[i],
        )
}

/// The same of one row.
pub open spec fn is_pair(p: (Value, Value)) -> bool {
    !(key(p.0) is Missing) && !(p.1 is Missing) && one(p.1) == p.1
}

/// The rows that the function reads are those that the aggregate reads.
proof fn lemma_pairs_read(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    at: Seq<int>,
    call: Call,
    read: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
)
    requires
        members.len() == rows.len(),
        reads_end(ctx, members, rows, call, read, by, only),
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
    ensures
        ({
            let all = pairs(
                ctx,
                at.map_values(|i: int| members[i]),
                argument(call, 0)->0,
                argument(call, 1)->0,
            );
            let some = counted(rows, at, only);
            all.len() == some.len() && forall|k: int|
                0 <= k < some.len() ==> 0 <= #[trigger] some[k] < rows.len() && all[k] == (
                    by(rows[some[k]].row)[0],
                    read(rows[some[k]].row),
                )
        }),
{
    let (first, of) = (argument(call, 0)->0, argument(call, 1)->0);
    let made = |i: int| members[i];
    let there = |m: Member| outcomes::counted(ctx, m, of);
    let worth = |m: Member| (value(asked_of(ctx, m), first, 0), value(asked_of(ctx, m), of, 0));
    lemma_filter_map(at, made, there);
    let f = |i: int| there(made(i));
    super::grouped::lemma_reads_some(at, rows.len(), f, only, rows);
    let some = counted(rows, at, only);
    let all = pairs(ctx, at.map_values(made), first, of);
    assert(all =~= some.map_values(made).map_values(worth));
    assert forall|k: int| 0 <= k < some.len() implies 0 <= #[trigger] some[k] < rows.len() && all[k]
        == (by(rows[some[k]].row)[0], read(rows[some[k]].row)) by {
        opentide_semantics::algebra::seqs::lemma_filter_has(at, f, some[k]);
        assert(some.contains(some[k]));
        let i = choose|i: int| 0 <= i < at.len() && at[i] == some[k];
        assert(0 <= at[i] < rows.len());
        assert(rows[some[k]] == rows[some[k]]);
    }
}

/// Two rows stand in the order as the values that they are sorted by.
proof fn lemma_one_place(w: World, call: Call, a: means::Aggregate, x: Seq<Value>, y: Seq<Value>)
    requires
        is_end_agg(w, call, a),
        x.len() == 1 && y.len() == 1,
        !(key(x[0]) is Missing) && !(key(y[0]) is Missing),
    ensures
        ({
            let order = opentide_semantics::meaning::by(w, order_of(a));
            places(order, as_keys(x), as_keys(y), order.len()) == keys(key(x[0]), key(y[0]))
        }),
{
    reveal(opentide_semantics::meaning::by);
    reveal_with_fuel(places, 2);
    let order = opentide_semantics::meaning::by(w, order_of(a));
    assert(order.len() == 1);
    assert(order[0].dir is Asc && order[0].missing == far_side(a.agg is Last));
    assert(as_keys(x)[0] == key(x[0]) && as_keys(y)[0] == key(y[0]));
}

/// What the aggregate gives of the rows of a group is a value that the pages allow.
#[verifier::spinoff_prover]
pub proof fn lemma_end_told(
    ctx: Ctx,
    members: Seq<Member>,
    w: World,
    rows: Table,
    at: Seq<int>,
    call: Call,
    a: means::Aggregate,
    read: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
    v: Value,
)
    requires
        members.len() == rows.len(),
        is_end_name(call.name@),
        is_end_agg(w, call, a),
        reads_end(ctx, members, rows, call, read, by, only),
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
        one_said(w, a, rows, counted(rows, at, only), Some(read), by, v),
        ends_fit(ctx, at.map_values(|i: int| members[i]), call),
    ensures
        is_total(ctx, at.map_values(|i: int| members[i]), call, v),
{
    hide(value);
    hide(outcomes::is_of);
    hide(is_said);
    hide(keys);
    hide(key);
    hide(one);
    hide(outcomes::counted);
    let of = at.map_values(|i: int| members[i]);
    let all = pairs(ctx, of, argument(call, 0)->0, argument(call, 1)->0);
    let some = counted(rows, at, only);
    let order = opentide_semantics::meaning::by(w, order_of(a));
    let last = a.agg is Last;
    lemma_pairs_read(ctx, members, rows, at, call, read, by, only);
    if all.len() > 0 {
        assert(is_end_of(order, last, rows, some, read, by, v));
        assert forall|k: int| 0 <= k < some.len() implies has_value(rows, read, #[trigger] some[k])
            && !(key(all[k].0) is Missing) && all[k].1 == one(read(rows[some[k]].row)) by {
            assert(is_pair(all[k]));
        }
        assert(some.contains(some[0]) && has_value(rows, read, some[0]));
        let i = choose|i: int|
            some.contains(i) && #[trigger] has_value(rows, read, i) && v == one(read(rows[i].row))
                && forall|j: int|
                some.contains(j) && #[trigger] has_value(rows, read, j) ==> stands_out(
                    order,
                    last,
                    by,
                    rows,
                    i,
                    j,
                );
        let k = choose|k: int| 0 <= k < some.len() && some[k] == i;
        assert(v == all[k].1);
        assert forall|j: int| 0 <= j < all.len() implies {
            let stands = keys(key(all[k].0), key((#[trigger] all[j]).0));
            if last {
                !(stands is Before)
            } else {
                !(stands is After)
            }
        } by {
            assert(has_value(rows, read, some[j]) && some.contains(some[j]));
            assert(stands_out(order, last, by, rows, i, some[j]));
            assert(0 <= some[j] < rows.len() && 0 <= some[k] < rows.len());
            assert(rows[some[j]] == rows[some[j]] && rows[some[k]] == rows[some[k]]);
            lemma_one_place(w, call, a, by(rows[i].row), by(rows[some[j]].row));
        }
        assert(is_end(v, all, last));
    }
}

// ---- What the lowering writes
/// Whether an order is that of a term alone, from the least, with what is missing at the end that
/// is not read.
pub(super) open spec fn is_order_by(by: Choice<Order>, first: Term, last: bool) -> bool {
    exists|of: Order|
        by.formal() == of.formal() && (#[trigger] of.0@).len() == 1 && of.0@[0].0 == first
            && of.0@[0].1.formal() == Dir::Asc.formal() && of.0@[0].2.formal() == far_side(
            last,
        ).formal()
}

/// Whether this is the aggregate that the lowering makes of the two arguments: the second, in
/// the order of the first.
pub(super) open spec fn is_end_made(name: Text, agg: Agg, first: Term, value: Term) -> bool {
    match agg {
        Agg::First(of, by) => name == "window.first"@ && of == value && is_order_by(
            by,
            first,
            false,
        ),
        Agg::Last(of, by) => name == "window.last"@ && of == value && is_order_by(by, first, true),
        _ => false,
    }
}

/// What is read of it, with its place and with rows left out or none: a `first` or `last` that
/// skips a row without a value, of a term that is read of the second argument, in the order of
/// one that is read of the first.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_end_read(
    j: formal::Json,
    under: Text,
    agg: Agg,
    first: Term,
    value: Term,
    search: bool,
    w: World,
    call: Call,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        is_end_made(call.name@, agg, first, value),
        is_total_json(j, aggregate_json(under, agg), call.name@, search),
    ensures
        a.name == under,
        is_ending(w.env, a),
        is_end_agg(w, call, a),
        says_term(value.formal(), a.of->Some_0),
        says_term(first.formal(), order_of(a)[0].by),
        match (get(j, "where"@), a.condition) {
            (Some(v), Some(p)) => says(v, p),
            (None, None) => true,
            _ => false,
        },
{
    let name = call.name@;
    lemma_names();
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    assert("window.first"@.len() == 12 && "window.last"@.len() == 11);
    lemma_option_names();
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("over");
    reveal_strlit("one");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("first");
    reveal_strlit("last");
    let base = aggregate_json(under, agg);
    let all = base->Object_0;
    let by = match agg {
        Agg::First(_, by) => by,
        Agg::Last(_, by) => by,
        _ => arbitrary(),
    };
    let last = agg is Last;
    let word = if agg is First {
        "first"@
    } else {
        "last"@
    };
    let four = seq![
        ("name"@, formal::Json::Str(under)),
        ("agg"@, formal::Json::Str(word)),
        ("of"@, value.formal()),
        ("order"@, by.formal()),
    ];
    assert(all =~= four);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    assert(get(base, "name"@) == Some(formal::Json::Str(under)));
    assert(get(base, "agg"@) == Some(formal::Json::Str(word)));
    assert(get(base, "of"@) == Some(value.formal()));
    assert(get(base, "order"@) == Some(by.formal()));
    assert(get(base, "elements"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "skip_missing"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "skip_missing"@) == get(base, "skip_missing"@));
    assert(if word == "first"@ {
        a.agg is First
    } else {
        a.agg is Last
    }) by {
        reveal(form::agg);
    }
    let of = choose|of: Order|
        by.formal() == of.formal() && (#[trigger] of.0@).len() == 1 && of.0@[0].0 == first
            && of.0@[0].1.formal() == Dir::Asc.formal() && of.0@[0].2.formal() == far_side(
            last,
        ).formal();
    let o = a.order->Some_0;
    lemma_order(of, o);
    let key = o->Set_0[0];
    lemma_order_key(of.0@[0], key);
    lemma_set(Dir::Asc, key.dir);
    lemma_set(far_side(last), key.missing);
}

} // verus!
