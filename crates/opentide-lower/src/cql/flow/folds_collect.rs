//! `collect()` of one field: the aggregate lists the different texts of the field, as many as
//! the limit allows, which [`says_texts`] allows; a term puts them together into the column
//! ([`says_collected`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::called::per_text;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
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
use opentide_semantics::value::{Record, Text, Value, column, holds, listed, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::field;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{collected, held, joined, together};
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
use super::folds_distinct::{lemma_different_texts, lemma_texts_of_rows};
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, events, fit, vendors, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, From, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, by_whom, lemma_aggregate_says, lemma_count, says_aggregate,
};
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

/// The texts of a list, or nothing where it has none.
pub open spec fn texts_listed(kept: Seq<Text>) -> Value {
    if kept.len() == 0 {
        Value::Missing
    } else {
        Value::List(kept.map_values(|t: Text| Value::Str(t)))
    }
}

/// What the aggregate of `collect()` writes: a list of different texts that the events have
/// in the field, `limit` at most, and fewer only where the field has no more.
pub open spec fn says_texts(f: Text, limit: nat) -> Said {
    |e: Env, read: Events, v: Value|
        exists|kept: Seq<Text>| #[trigger]
            collected(read, f, limit, kept) && v == texts_listed(kept)
}

/// What the column of `collect()` holds: the texts put together.
pub open spec fn says_collected(f: Text, limit: nat, separator: Text) -> Said {
    |e: Env, read: Events, v: Value|
        exists|kept: Seq<Text>| #[trigger]
            collected(read, f, limit, kept) && v == together(kept, separator)
}

/// The list of `collect()` with its `max` and with nothing where it read no value.
pub open spec fn collecting(
    j: formal::Json,
    column: Text,
    of: Term,
    limit: u32,
    stated: formal::Json,
    m1: formal::Json,
    m2: formal::Json,
) -> bool {
    &&& dressed(j, m2)
    &&& put_in(aggregate_json(column, Agg::Set(of)), "max"@, stated, m1)
    &&& put_in(m1, "empty"@, formal::Json::Str("missing"@), m2)
    &&& stated == limit.formal() || exists|who: From| #[trigger]
        by_whom(limit.formal(), who) == stated
}

/// What the aggregate of `collect()` is read as.
proof fn lemma_collecting(
    j: formal::Json,
    column: Text,
    of: Term,
    limit: u32,
    stated: formal::Json,
    m1: formal::Json,
    m2: formal::Json,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        collecting(j, column, of, limit, stated, m1, m2),
    ensures
        a.name == column,
        a.agg is Distincts,
        !a.each,
        a.order is None,
        a.condition is None,
        a.of matches Some(x) && says_term(of.formal(), x),
        a.max == Some(means::Choice::Set(limit as nat)),
        a.empty == Some(Value::Missing),
        a.estimate is None,
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("empty");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("set");
    reveal_strlit("missing");
    reveal_strlit("list");
    let base = aggregate_json(column, Agg::Set(of));
    let all = seq![
        ("name"@, formal::Json::Str(column)),
        ("agg"@, formal::Json::Str("set"@)),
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
    assert(get(base, "estimate"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "max"@) == Some(stated));
    assert(get(j, "empty"@) == Some(formal::Json::Str("missing"@)));
    lemma_count(limit, a.max->Some_0);
    reveal(form::agg);
}

/// The aggregate gives a list of different texts of the field, as `collect()` keeps them.
#[verifier::spinoff_prover]
pub proof fn lemma_says_texts(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    name: Text,
    term: Term,
    limit: u32,
    stated: formal::Json,
    m1: formal::Json,
    m2: formal::Json,
)
    requires
        collecting(j, column, term, limit, stated, m1, m2),
        limit >= 1,
        name.len() > 0,
        worth_there(names, s.query, s.cols, term, text_said(name)),
    ensures
        says_in(names, s, j, column, says_texts(name, limit as nat)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(
            names,
            s,
            j,
            column,
            says_texts(name, limit as nat),
            w,
            a,
            rows,
            members,
            turn,
            at,
            order,
        ) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            lemma_collecting(j, column, term, limit, stated, m1, m2, a);
            lemma_aggregated_texts(
                names,
                s,
                w,
                a,
                rows,
                members,
                turn,
                at,
                name,
                term,
                limit as nat,
                order,
            );
        }
    }
}

/// The first values, `most` at most.
pub open spec fn taken_up_to(all: Seq<Value>, most: nat) -> Seq<Value> {
    if most < all.len() {
        all.take(most as int)
    } else {
        all
    }
}

/// The different ones of the texts that the events have, `limit` at most, are what
/// `collect()` may keep.
proof fn lemma_collected_of(read: Events, name: Text, limit: nat, items: Seq<Value>)
    requires
        limit >= 1,
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
        forall|t: Text| #[trigger] held(read, name, t) <==> items.contains(Value::Str(t)),
    ensures
        exists|kept: Seq<Text>| #[trigger]
            collected(read, name, limit, kept) && taken_up_to(different(items), limit)
                == kept.map_values(|t: Text| Value::Str(t)),
{
    lemma_different_texts(items);
    let all = different(items);
    let values = taken_up_to(all, limit);
    let kept = values.map_values(|v: Value| v->Str_0);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] is Str && items.contains(
        all[i],
    ) by {
        assert(all.contains(all[i]));
        let k = choose|k: int| 0 <= k < items.len() && items[k] == all[i];
        assert(items[k] is Str);
    }
    assert(values =~= kept.map_values(|t: Text| Value::Str(t))) by {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] values[i] == Value::Str(
            kept[i],
        ) by {
            assert(values[i] == all[i]);
        }
    }
    assert(collected(read, name, limit, kept)) by {
        assert forall|i: int, j: int|
            0 <= i < kept.len() && 0 <= j < kept.len() && i != j implies kept[i] != kept[j] by {
            assert(values[i] == all[i] && values[j] == all[j]);
            assert(all[i] != all[j]);
        }
        assert forall|i: int| 0 <= i < kept.len() implies held(read, name, #[trigger] kept[i]) by {
            assert(values[i] == all[i]);
            assert(items.contains(Value::Str(kept[i])));
        }
        if kept.len() < limit {
            assert(values == all);
            assert forall|t: Text| #[trigger] held(read, name, t) implies kept.contains(t) by {
                assert(items.contains(Value::Str(t)));
                assert(all.contains(Value::Str(t)));
                let i = choose|i: int| 0 <= i < all.len() && all[i] == Value::Str(t);
                assert(kept[i] == t);
            }
        }
    }
    assert(collected(read, name, limit, kept) && values == kept.map_values(
        |t: Text| Value::Str(t),
    ));
}

/// What the aggregate makes of the values that it read.
proof fn lemma_listed_values(
    e: Env,
    a: means::Aggregate,
    every_one: Seq<Value>,
    items: Seq<Value>,
    limit: nat,
)
    requires
        a.agg is Distincts,
        a.max == Some(means::Choice::Set(limit)),
        a.empty == Some(Value::Missing),
    ensures
        ({
            let values = taken_up_to(different(items), limit);
            opentide_semantics::aggregate::aggregated(e, a, every_one, items) == if values.len()
                == 0 {
                Value::Missing
            } else {
                Value::List(values)
            }
        }),
{
    reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
}

#[verifier::spinoff_prover]
proof fn lemma_aggregated_texts(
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
    limit: nat,
    order: Seq<int>,
)
    requires
        has_plans(w, names),
        name.len() > 0,
        limit >= 1,
        worth_there(names, s.query, s.cols, term, text_said(name)),
        a.agg is Distincts,
        !a.each,
        a.order is None,
        a.condition is None,
        a.of matches Some(x) && says_term(term.formal(), x),
        a.max == Some(means::Choice::Set(limit)),
        a.empty == Some(Value::Missing),
        a.estimate is None,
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
        ) matches Ok(v) && says_texts(name, limit)(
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
    lemma_texts_of_rows(g, s, sub, name, value, picked, order);
    let items = present(read_in(sub, value, picked));
    let read = arranged(events(g, s, sub), order);
    let all = different(items);
    let values = taken_up_to(all, limit);
    lemma_collected_of(read, name, limit, items);
    let kept = choose|kept: Seq<Text>| #[trigger]
        collected(read, name, limit, kept) && values == kept.map_values(|t: Text| Value::Str(t));
    lemma_listed_values(w.env, a, read_in(sub, value, picked), items, limit);
    assert(values.len() == kept.len());
    assert(exact == texts_listed(kept));
}

/// What the term of the `map` gives of what the aggregate wrote.
pub open spec fn put_together(got: Value, separator: Text) -> Value {
    per_text(
        Value::Str(separator),
        |by: Text| crate::called::together(listed(one(got)), by),
    )
}

/// The texts that the aggregate listed, put together, are the ones that `collect()` kept
/// put together.
pub proof fn lemma_put_together(kept: Seq<Text>, separator: Text)
    ensures
        put_together(texts_listed(kept), separator) == together(kept, separator),
{
    reveal_with_fuel(one, 3);
    let got = texts_listed(kept);
    let parts = listed(one(got));
    if kept.len() == 0 {
        assert(parts =~= seq![Value::Missing]);
        assert(crate::called::together(parts, separator) is Missing) by {
            reveal_with_fuel(opentide_semantics::function::all_texts, 2);
        }
    } else {
        assert(parts =~= kept.map_values(|t: Text| Value::Str(t)));
        lemma_all_texts(kept);
        lemma_joined_alike(kept, separator);
    }
}

proof fn lemma_all_texts(kept: Seq<Text>)
    ensures
        opentide_semantics::function::all_texts(kept.map_values(|t: Text| Value::Str(t)))
            == Some(kept),
    decreases kept.len(),
{
    let values = kept.map_values(|t: Text| Value::Str(t));
    reveal_with_fuel(opentide_semantics::function::all_texts, 2);
    if kept.len() > 0 {
        lemma_all_texts(kept.drop_last());
        assert(values.drop_last() =~= kept.drop_last().map_values(|t: Text| Value::Str(t)));
        assert(values.last() == Value::Str(kept.last()));
        assert(kept.drop_last().push(kept.last()) =~= kept);
    } else {
        assert(kept =~= Seq::empty());
    }
}

/// The two ways of saying texts with another between them say one text.
proof fn lemma_joined_alike(parts: Seq<Text>, by: Text)
    ensures
        opentide_semantics::text::joined(parts, by) == joined(parts, by),
    decreases parts.len(),
{
    let pieces = |of: Seq<Text>|
        Seq::new(
            of.len(),
            |i: int|
                if i == 0 {
                    of[i]
                } else {
                    by + of[i]
                },
        );
    assert(joined(parts, by) == pieces(parts).flatten());
    if parts.len() == 0 {
        assert(pieces(parts) =~= Seq::empty());
    } else if parts.len() == 1 {
        assert(pieces(parts) =~= seq![parts[0]]);
        pieces(parts).lemma_flatten_one_element();
    } else {
        let less = parts.drop_last();
        lemma_joined_alike(less, by);
        assert(joined(less, by) == pieces(less).flatten());
        assert(pieces(parts) =~= pieces(less).push(by + parts.last()));
        pieces(less).lemma_flatten_push(by + parts.last());
        assert(pieces(parts).flatten() =~= pieces(less).flatten() + by + parts.last());
    }
}

/// A column's term has what the row holds in it, where the row has the column.
pub proof fn lemma_column_term_worth(w: World, of: Term, s: Scope, name: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        holds(s.row, name),
    ensures
        worth(w, of, s, one(value_at(s.row, name))),
{
    assert(column(Value::Map(s.row), name) == value_at(s.row, name)) by {
        reveal(opentide_semantics::value::column);
    }
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        one(value_at(s.row, name)),
    ) by {
        lemma_plain_gives(w, x, s, one(value_at(s.row, name)));
    }
}

} // verus!
