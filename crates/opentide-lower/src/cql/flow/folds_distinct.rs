//! `count(f, distinct=true)`: the aggregate counts the different texts of a field, or gives
//! what the engine estimates for that count. Both are what [`says_distinct`] allows, which is
//! what the meaning says of the count.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::own_scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Site, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, key, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::field;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{counted, estimated, held, held_in, listing};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Event, Events, text_of, there};
#[cfg(verus_keep_ghost)]
use super::aggregates::groups::text_said;
#[cfg(verus_keep_ghost)]
use super::aggregates::members::{places_in, said_in, says_in};
#[cfg(verus_keep_ghost)]
use super::columns::lemma_field_settled;
#[cfg(verus_keep_ghost)]
use super::folds::{Said, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_count::lemma_one_gives;
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, events, fit, vendors, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::members::lemma_values_of_members;
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, group_at, lemma_read_order, read_in, read_order};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;

verus! {

/// The number of the different texts that the events have in a field, or what the engine
/// estimates for that number.
pub open spec fn says_distinct(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        (v is Int || v is Real) && exists|d: Seq<Text>| #[trigger]
            listing(d, held_in(read, f)) && (v == Value::Int(d.len() as int) || exists|site: Site|
             #[trigger]
                (e.estimates)(site, Value::Int(d.len() as int)) == v)
}

/// What is said of the aggregate is what the count may say.
pub proof fn lemma_distinct_counted(q: Stated, read: Events, of: Option<Text>, v: Value)
    requires
        of is Some,
        says_distinct(of->0)(q.env, read, v),
    ensures
        counted(q, read, of, true, v),
{
    let d = choose|d: Seq<Text>| #[trigger]
        listing(d, held_in(read, of->0)) && (v == Value::Int(d.len() as int) || exists|site: Site|
         #[trigger]
            (q.env.estimates)(site, Value::Int(d.len() as int)) == v);
    assert(estimated(q, d.len(), v));
    assert(listing(d, held_in(read, of->0)) && estimated(q, d.len(), v));
}

/// No events have no texts, so their count may say none.
pub proof fn lemma_none_counted(q: Stated, of: Option<Text>)
    requires
        of is Some,
    ensures
        counted(q, Seq::empty(), of, true, Value::Int(0)),
{
    let none = Seq::<Event>::empty();
    let d = Seq::<Text>::empty();
    assert(listing(d, held_in(none, of->0))) by {
        assert forall|t: Text| d.contains(t) <==> #[trigger] held_in(none, of->0)(t) by {}
    }
    assert(estimated(q, d.len(), Value::Int(0)));
    assert(listing(d, held_in(none, of->0)) && estimated(q, d.len(), Value::Int(0)));
}

/// Of texts, the ones "without repeats" are each text once.
pub proof fn lemma_different_texts(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
    ensures
        different(items).no_duplicates(),
        forall|v: Value| #[trigger] different(items).contains(v) <==> items.contains(v),
    decreases items.len(),
{
    reveal_with_fuel(different, 2);
    if items.len() > 0 {
        let less = items.drop_last();
        let last = items.last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] is Str by {
            assert(less[i] == items[i]);
        }
        lemma_different_texts(less);
        let before = different(less);
        assert(last == items[items.len() - 1]);
        assert(has_key(before, last) <==> before.contains(last)) by {
            if has_key(before, last) {
                let i = choose|i: int|
                    0 <= i < before.len() && key(#[trigger] before[i]) == key(last);
                assert(before.contains(before[i]));
                assert(less.contains(before[i]));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == before[i];
                assert(less[k] is Str);
                assert(key(before[i]) == Key::Str(before[i]->Str_0));
                assert(key(last) == Key::Str(last->Str_0));
                assert(before[i] == last);
            }
            if before.contains(last) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == last;
                assert(key(before[i]) == key(last));
            }
        }
        assert(items =~= less.push(last));
        assert forall|v: Value| #[trigger] different(items).contains(v) <==> items.contains(v) by {
            assert(items.contains(v) <==> less.contains(v) || v == last) by {
                if less.contains(v) {
                    let k = choose|k: int| 0 <= k < less.len() && less[k] == v;
                    assert(items[k] == v);
                }
                if v == last {
                    assert(items[items.len() - 1] == v);
                }
                if items.contains(v) {
                    let k = choose|k: int| 0 <= k < items.len() && items[k] == v;
                    if k < less.len() {
                        assert(less[k] == v);
                    }
                }
            }
            if has_key(before, last) {
                assert(different(items) == before);
            } else {
                assert(different(items) == before.push(last));
                if before.contains(v) {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == v;
                    assert(before.push(last)[k] == v);
                }
                if v == last {
                    assert(before.push(last)[before.len() as int] == v);
                }
            }
        }
    }
}

/// As many texts are "different" among these values as some listing of the field's texts
/// is long, where the values are the texts of the events that have the field.
proof fn lemma_distinct_listing(items: Seq<Value>, read: Events, f: Text)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
        forall|t: Text| #[trigger] held(read, f, t) <==> items.contains(Value::Str(t)),
    ensures
        exists|d: Seq<Text>| #[trigger]
            listing(d, held_in(read, f)) && d.len() == different(items).len(),
{
    lemma_different_texts(items);
    let all = different(items);
    let d = all.map_values(|v: Value| v->Str_0);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == Value::Str(d[i]) by {
        assert(all.contains(all[i]));
        assert(items.contains(all[i]));
        let k = choose|k: int| 0 <= k < items.len() && items[k] == all[i];
        assert(items[k] is Str);
    }
    assert(d.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i]
            != d[j] by {
            assert(all[i] != all[j]);
        }
    }
    assert forall|t: Text| d.contains(t) <==> #[trigger] held_in(read, f)(t) by {
        assert(held_in(read, f)(t) == held(read, f, t));
        assert(held(read, f, t) <==> all.contains(Value::Str(t)));
        if d.contains(t) {
            let i = choose|i: int| 0 <= i < d.len() && d[i] == t;
            assert(all.contains(all[i]));
        }
        if all.contains(Value::Str(t)) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == Value::Str(t);
            assert(d[i] == t);
        }
    }
    assert(listing(d, held_in(read, f)));
}

/// The texts of a field of each row that the aggregate reads, and the events that the said
/// value is of: the same rows, each in an order of its own.
pub proof fn lemma_texts_of_rows(
    g: Ground,
    s: Shape,
    rows: Table,
    name: Text,
    value: spec_fn(Record) -> Value,
    taken: Seq<int>,
    told: Seq<int>,
)
    requires
        name.len() > 0,
        is_order(taken, rows.len()),
        is_order(told, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|row: Record| #[trigger]
            value(row) == text_said(name)(asked(g, s.query, s.cols, row)),
    ensures
        forall|i: int|
            0 <= i < present(read_in(rows, value, taken)).len() ==> #[trigger] present(
                read_in(rows, value, taken),
            )[i] is Str,
        forall|t: Text| #[trigger]
            held(arranged(events(g, s, rows), told), name, t) <==> present(
                read_in(rows, value, taken),
            ).contains(Value::Str(t)),
{
    let n = rows.len();
    let read = arranged(events(g, s, rows), told);
    let every_one = read_in(rows, value, taken);
    let items = present(every_one);
    let keep = |v: Value| !(v is Missing);
    // What each row's value is, by what its event has.
    assert forall|i: int| 0 <= i < n implies {
        let x = #[trigger] events(g, s, rows)[i](name);
        &&& one(value(rows[i].row)) == if there(x) {
            Value::Str(text_of(x))
        } else {
            Value::Missing
        }
    } by {
        let row = rows[i].row;
        assert(fit(g, s, row));
        lemma_field_settled(g, s.query, s.cols, row, name);
        let q = asked(g, s.query, s.cols, row);
        assert(events(g, s, rows)[i](name) == field(q, name));
        reveal_with_fuel(one, 2);
    }
    assert forall|i: int| 0 <= i < items.len() implies #[trigger] items[i] is Str by {
        every_one.lemma_filter_pred(keep, i);
        every_one.lemma_filter_contains_rev(keep, items[i]);
        let k = choose|k: int| 0 <= k < every_one.len() && every_one[k] == items[i];
        let at = taken[k];
        assert(0 <= at < n);
        assert(every_one[k] == one(value(rows[at].row)));
    }
    assert forall|t: Text| #[trigger] held(read, name, t) <==> items.contains(Value::Str(t)) by {
        if held(read, name, t) {
            let k = choose|k: int|
                0 <= k < read.len() && there((#[trigger] read[k])(name)) && text_of(read[k](name))
                    == t;
            let at = told[k];
            assert(0 <= at < n);
            assert(read[k] == events(g, s, rows)[at]);
            crate::told::groups::lemma_order_has(taken, n, at);
            let j = choose|j: int| 0 <= j < taken.len() && taken[j] == at;
            assert(every_one[j] == Value::Str(t));
            every_one.lemma_filter_contains(keep, j);
        }
        if items.contains(Value::Str(t)) {
            every_one.lemma_filter_contains_rev(keep, Value::Str(t));
            let k = choose|k: int| 0 <= k < every_one.len() && every_one[k] == Value::Str(t);
            let at = taken[k];
            assert(0 <= at < n);
            assert(every_one[k] == one(value(rows[at].row)));
            crate::told::groups::lemma_order_has(told, n, at);
            let j = choose|j: int| 0 <= j < told.len() && told[j] == at;
            assert(read[j] == events(g, s, rows)[at]);
            assert(there(read[j](name)) && text_of(read[j](name)) == t);
        }
    }
}

/// So many texts are "different" among them as some listing of the field's texts is long.
proof fn lemma_distinct_of_rows(
    g: Ground,
    s: Shape,
    rows: Table,
    name: Text,
    value: spec_fn(Record) -> Value,
    taken: Seq<int>,
    told: Seq<int>,
)
    requires
        name.len() > 0,
        is_order(taken, rows.len()),
        is_order(told, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|row: Record| #[trigger]
            value(row) == text_said(name)(asked(g, s.query, s.cols, row)),
    ensures
        exists|d: Seq<Text>| #[trigger]
            listing(d, held_in(arranged(events(g, s, rows), told), name)) && d.len() == different(
                present(read_in(rows, value, taken)),
            ).len(),
{
    lemma_texts_of_rows(g, s, rows, name, value, taken, told);
    lemma_distinct_listing(
        present(read_in(rows, value, taken)),
        arranged(events(g, s, rows), told),
        name,
    );
}

/// What the aggregate of `count(f, distinct=true)` is read as.
proof fn lemma_counting_distinct(
    j: formal::Json,
    mid: formal::Json,
    says: formal::Json,
    column: Text,
    of: Term,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(j, mid),
        put_in(aggregate_json(column, Agg::Distinct(of)), "estimate"@, says, mid),
    ensures
        a.name == column,
        a.agg is Distinct,
        !a.each,
        a.order is None,
        a.condition is None,
        a.of matches Some(x) && says_term(of.formal(), x),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("distinct");
    let base = aggregate_json(column, Agg::Distinct(of));
    let all = seq![
        ("name"@, formal::Json::Str(column)),
        ("agg"@, formal::Json::Str("distinct"@)),
        ("of"@, of.formal()),
    ];
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    reveal(form::agg);
}

/// An aggregate of the different texts of a field says how many there are, or what the
/// engine estimates for that: of all rows, and of the rows of a group.
#[verifier::spinoff_prover]
pub proof fn lemma_says_distinct(
    names: Names,
    s: Shape,
    j: formal::Json,
    mid: formal::Json,
    says: formal::Json,
    column: Text,
    name: Text,
    term: Term,
)
    requires
        dressed(j, mid),
        put_in(aggregate_json(column, Agg::Distinct(term)), "estimate"@, says, mid),
        name.len() > 0,
        worth_there(names, s.query, s.cols, term, text_said(name)),
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
    ensures
        says_of(names, s, j, column, says_distinct(name)),
        says_in(names, s, j, column, says_distinct(name)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_distinct(name), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            lemma_counting_distinct(j, mid, says, column, term, a);
            let members = every(rows.len());
            let turn = group_at(at).site;
            let own = crate::told::folded::group_own(at);
            let order = read_order(w.env, rows, at);
            lemma_read_order(w.env, rows, at);
            assert(is_order(order, rows.len()));
            assert(those(rows, members) =~= rows) by {
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] those(rows, members)[i]
                    == rows[i] by {
                    assert(members[i] == i);
                }
            }
            lemma_aggregated_distinct(names, s, w, a, rows, members, turn, own, name, term, order);
        }
    }
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_distinct(name), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            lemma_counting_distinct(j, mid, says, column, term, a);
            lemma_aggregated_distinct(names, s, w, a, rows, members, turn, at, name, term, order);
        }
    }
}

/// The same for the rows of some places of a table, which the value is said of in `order`.
#[verifier::spinoff_prover]
proof fn lemma_aggregated_distinct(
    names: Names,
    s: Shape,
    w: World,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    turn: Site,
    at: Scope,
    name: Text,
    term: Term,
    order: Seq<int>,
)
    requires
        has_plans(w, names),
        vendors(ground(w)),
        name.len() > 0,
        worth_there(names, s.query, s.cols, term, text_said(name)),
        a.agg is Distinct,
        !a.each,
        a.order is None,
        a.condition is None,
        a.of matches Some(x) && says_term(term.formal(), x),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
        is_order(order, members.len()),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            members,
            turn,
            at,
        ) matches Ok(v) && says_distinct(name)(
            w.env,
            arranged(events(ground(w), s, those(rows, members)), order),
            v,
        ),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    let g = ground(w);
    let good = |row: Record| fit(g, s, row);
    let value = |row: Record| text_said(name)(asked(g, s.query, s.cols, row));
    let own = own_scope(a, at);
    let x = a.of->Some_0;
    assert forall|here: Scope|
        #![trigger within(here, own)]
        within(here, own) && good(here.row) implies crate::told::gives(
        w,
        x,
        here,
        value(here.row),
    ) by {
        lemma_one_gives(names, s, term, text_said(name), w, x, here);
    }
    assert forall|k: int| 0 <= k < members.len() implies good(#[trigger] rows[members[k]].row) by {
        assert(0 <= members[k] < rows.len());
    }
    lemma_values_of_members(w, a, rows, members, turn, own, value, good);
    let made = opentide_semantics::meaning::agg(w, a);
    reveal(opentide_semantics::meaning::agg);
    assert(made.agg == a);
    let sub = those(rows, members);
    let exact = opentide_semantics::aggregate::exact(w.env, made, rows, members, turn, own)->Ok_0.0;
    let picked = choose|o: Seq<int>|
        #![trigger read_in(sub, value, o)]
        is_order(o, members.len()) && exact == opentide_semantics::aggregate::aggregated(
            w.env,
            a,
            read_in(sub, value, o),
            present(read_in(sub, value, o)),
        );
    assert forall|i: int| 0 <= i < sub.len() implies fit(g, s, (#[trigger] sub[i]).row) by {
        assert(0 <= members[i] < rows.len());
    }
    lemma_distinct_of_rows(g, s, sub, name, value, picked, order);
    let read = arranged(events(g, s, sub), order);
    let d = choose|d: Seq<Text>| #[trigger]
        listing(d, held_in(read, name)) && d.len() == different(
            present(read_in(sub, value, picked)),
        ).len();
    let n = Value::Int(d.len() as int);
    assert(exact == n) by {
        reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
    }
    // What the engine estimates for a count is a number.
    assert(crate::cql::seen::estimates_counts(w.env));
    reveal(crate::cql::seen::estimates_counts);
    let site = own.site;
    let given = (w.env.estimates)(site, n);
    assert(given is Int || given is Real);
    assert(listing(d, held_in(read, name)));
}

} // verus!
