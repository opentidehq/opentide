//! The module's `last` aggregate in the order of the events' times, as `selectLast()` writes
//! it for each field, says what `selectLast()` says ([`says_latest`]): of all rows
//! ([`lemma_says_latest`]) and of the rows of one group ([`lemma_in_latest`]). The time is the
//! column that the events came with, so it is for rows whose `@timestamp` no earlier stage set.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Site, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of, field, millis, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{latest_has, newer};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Events, there};
#[cfg(verus_keep_ghost)]
use super::aggregates::members::{places_in, said_in, says_in};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_extreme::lemma_order_covers;
#[cfg(verus_keep_ghost)]
use super::folds_latest::{lemma_latest, lemma_latest_event};
#[cfg(verus_keep_ghost)]
use super::folds_list::says_latest;
#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_millis;
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, events, fit, worth, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Choice, Order, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_aggregate_says, lemma_order, lemma_order_key, lemma_set,
    says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, group_at, group_own, lemma_read_order, read_order};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

verus! {

/// Whether an order is the events' own: by the time they came with, oldest first, and a row
/// with no time last.
pub open spec fn by_the_time(order: Order, time: Term) -> bool {
    &&& order.0@.len() == 1
    &&& order.0@[0].0 == time
    &&& order.0@[0].1.formal() == Dir::Asc.formal()
    &&& order.0@[0].2.formal() == Place::Last.formal()
}

/// Whether a term reads the column of the time that a row came with.
pub open spec fn reads_the_time(time: Term) -> bool {
    forall|q: Asked, w: World, here: Scope|
        q.row == here.row ==> #[trigger] worth(w, time, here, read(q, "$time"@))
}

/// The column of the time of a row that fits is what stands under its name.
proof fn lemma_read_time(g: Ground, s: Shape, row: Record)
    requires
        crate::cql::flow::sound(g, s.query, s.cols, row),
    ensures
        asked(g, s.query, s.cols, row).row == row,
        read(asked(g, s.query, s.cols, row), "$time"@) == value_at(row, "$time"@),
        super::a_time(value_at(row, "$time"@)),
{
    hide(crate::cql::flow::sound);
    reveal_strlit("$time");
    assert forall|c: Text| !super::own(c) implies super::flat(#[trigger] value_at(row, c)) by {
        reveal(crate::cql::flow::sound);
    }
    super::columns::lemma_reads(g, s.query, s.cols, row, "$time"@);
    assert(super::a_time(value_at(row, "$time"@))) by {
        reveal(crate::cql::flow::sound);
    }
    assert(one(value_at(row, "$time"@)) == value_at(row, "$time"@)) by {
        reveal_with_fuel(one, 2);
    }
}

/// What the latest value is read as: its name, its word, the term it reads and the order of
/// the time.
proof fn lemma_latest_aggregate(
    j: formal::Json,
    column: Text,
    of: Term,
    order: Choice<Order>,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(j, aggregate_json(column, Agg::Last(of, order))),
    ensures
        a.name == column,
        a.agg is Last,
        !a.each,
        a.condition is None,
        a.estimate is None,
        a.skip_missing == means::Choice::Set(true),
        a.of matches Some(x) && says_term(of.formal(), x),
        a.order matches Some(o) && says_order(order.formal(), o),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("last");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let agg = Agg::Last(of, order);
    let base = aggregate_json(column, agg);
    let head = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str("last"@))];
    let all = head.push(("of"@, of.formal())).push(("order"@, order.formal()));
    assert(agg.says().1 =~= seq![("order"@, order.formal())]);
    assert(agg.reads() == Some(of));
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    assert(get_none(base, "where"@));
    assert(get_none(base, "elements"@));
    assert(get_none(base, "max"@));
    assert(get_none(base, "estimate"@));
    assert(get_none(base, "empty"@));
    assert(get_none(base, "skip_missing"@));
    lemma_aggregate_says(j, a);
    assert(same_under(j, base, "name"@));
    assert(same_under(j, base, "agg"@));
    assert(same_under(j, base, "of"@));
    assert(same_under(j, base, "where"@));
    assert(same_under(j, base, "elements"@));
    assert(same_under(j, base, "order"@));
    assert(same_under(j, base, "estimate"@));
    assert(same_under(j, base, "skip_missing"@));
    reveal(opentide_semantics::form::agg);
}

spec fn get_none(j: formal::Json, name: Text) -> bool {
    opentide_semantics::canonical::get(j, name) is None
}

spec fn same_under(j: formal::Json, base: formal::Json, name: Text) -> bool {
    opentide_semantics::canonical::get(j, name) == opentide_semantics::canonical::get(base, name)
}

/// What the latest condition says of some events, it says of them in any order.
proof fn lemma_latest_arranged(read: Events, o: Seq<int>, f: Text, v: Value)
    requires
        is_order(o, read.len()),
        if forall|k: int| 0 <= k < read.len() ==> !there((#[trigger] read[k])(f)) {
            v is Missing
        } else {
            exists|i: int| #[trigger] latest_has(read, f, i) && v == read[i](f)
        },
    ensures
        ({
            let to = arranged(read, o);
            if forall|k: int| 0 <= k < to.len() ==> !there((#[trigger] to[k])(f)) {
                v is Missing
            } else {
                exists|i: int| #[trigger] latest_has(to, f, i) && v == to[i](f)
            }
        }),
{
    let to = arranged(read, o);
    let n = read.len();
    if forall|k: int| 0 <= k < n ==> !there((#[trigger] read[k])(f)) {
        assert forall|k: int| 0 <= k < to.len() implies !there((#[trigger] to[k])(f)) by {
            assert(0 <= o[k] < n);
            assert(to[k] == read[o[k]]);
        }
    } else {
        let i = choose|i: int| #[trigger] latest_has(read, f, i) && v == read[i](f);
        lemma_order_covers(o, n, i);
        let at = choose|at: int| 0 <= at < o.len() && o[at] == i;
        assert(to[at] == read[i]);
        assert forall|k: int| 0 <= k < to.len() && there((#[trigger] to[k])(f)) implies !newer(
            to[k],
            to[at],
        ) by {
            assert(0 <= o[k] < n);
            assert(to[k] == read[o[k]]);
        }
        assert(latest_has(to, f, at));
        assert(there(to[at](f)));
    }
}

/// The value that a row has for a field, and the time that it came with.
spec fn field_of(g: Ground, s: Shape, f: Text) -> spec_fn(Record) -> Value {
    |row: Record| field(asked(g, s.query, s.cols, row), f)
}

spec fn time_of() -> spec_fn(Record) -> Value {
    |row: Record| value_at(row, "$time"@)
}

/// The aggregate as it is read is `last` of the field in the order of the time.
#[verifier::spinoff_prover]
proof fn lemma_latest_made(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    time: Term,
    keys: Order,
    order_written: Choice<Order>,
    w: World,
    a: means::Aggregate,
    table: Table,
)
    requires
        dressed(j, aggregate_json(column, Agg::Last(term, order_written))),
        order_written.formal() == keys.formal(),
        by_the_time(keys, time),
        reads_the_time(time),
        worth_there(names, s.query, s.cols, term, |q: Asked| field(q, f)),
        has_plans(w, names),
        says_aggregate(j, a),
        forall|i: int| 0 <= i < table.len() ==> fit(ground(w), s, (#[trigger] table[i]).row),
    ensures
        a.name == column,
        a.estimate is None,
        super::folds_latest::last_by_time(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            field_of(ground(w), s, f),
            time_of(),
        ),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    hide(has_plans);
    let g0 = ground(w);
    let value = field_of(g0, s, f);
    let stamp = time_of();
    lemma_latest_aggregate(j, column, term, order_written, a);
    reveal_with_fuel(opentide_semantics::meaning::agg, 3);
    reveal_with_fuel(opentide_semantics::meaning::ordering, 3);
    reveal_with_fuel(opentide_semantics::meaning::by, 3);
    let made = opentide_semantics::meaning::agg(w, a);
    let written = a.order->Some_0;
    lemma_order(keys, written);
    let said = written->Set_0;
    lemma_order_key(keys.0@[0], said[0]);
    lemma_set::<Dir>(Dir::Asc, said[0].dir);
    lemma_set::<Place>(Place::Last, said[0].missing);
    let x = a.of->Some_0;
    let by = made.order->Some_0;
    assert(written == means::Choice::Set(said));
    assert(made.order == Some(opentide_semantics::meaning::by(w, said)));
    assert(said.len() == 1 && said[0].dir == means::Choice::Set(Dir::Asc) && said[0].missing
        == means::Choice::Set(Place::Last));
    assert(by.len() == 1);
    assert(by[0].dir is Asc);
    assert(by[0].missing is Last);
    assert forall|i: int| 0 <= i < table.len() implies super::a_time(
        stamp((#[trigger] table[i]).row),
    ) && crate::cql::flow::sound(g0, s.query, s.cols, table[i].row) by {
        assert(fit(g0, s, table[i].row));
        reveal(crate::cql::flow::sound);
    }
    assert forall|here: Scope, i: int|
        #![trigger (made.of->Some_0)(here), table[i]]
        0 <= i < table.len() && here.row == table[i].row implies (made.of->Some_0)(here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(value(table[i].row)) by {
        assert(crate::cql::flow::sound(g0, s.query, s.cols, table[i].row));
        assert(crate::cql::flow::sound(g0, s.query, s.cols, here.row));
        lemma_says_there(names, s, term, |q: Asked| field(q, f), w, here);
        assert(crate::told::gives(w, x, here, value(here.row)));
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    assert forall|here: Scope, i: int|
        #![trigger (by[0].term)(here), table[i]]
        0 <= i < table.len() && here.row == table[i].row implies (by[0].term)(here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(stamp(table[i].row)) by {
        assert(crate::cql::flow::sound(g0, s.query, s.cols, here.row));
        lemma_read_time(g0, s, here.row);
        let q = asked(g0, s.query, s.cols, here.row);
        assert(worth(w, time, here, read(q, "$time"@)));
        assert(crate::told::gives(w, said[0].by, here, value_at(here.row, "$time"@)));
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    assert(super::folds_latest::last_by_time(w.env, made, table, value, stamp)) by {
        assert(made.agg == a);
        assert(opentide_semantics::env::taken(w.env, made.agg.skip_missing));
        assert(made.condition is None) by {
            reveal_with_fuel(opentide_semantics::meaning::says, 3);
        }
        assert(made.of is Some);
        assert(made.order matches Some(order) && order.len() == 1);
        assert(made.order->Some_0[0].dir is Asc && made.order->Some_0[0].missing is Last);
        assert forall|i: int| 0 <= i < table.len() implies super::a_time(
            stamp((#[trigger] table[i]).row),
        ) by {}
    }
}

/// One reading of the aggregate over some rows of a table gives a value that says it of the
/// events of those rows, in any order of them.
#[verifier::spinoff_prover]
proof fn lemma_latest_run(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    time: Term,
    keys: Order,
    order_written: Choice<Order>,
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    at: Scope,
    o: Seq<int>,
)
    requires
        dressed(j, aggregate_json(column, Agg::Last(term, order_written))),
        order_written.formal() == keys.formal(),
        by_the_time(keys, time),
        reads_the_time(time),
        f.len() > 0,
        worth_there(names, s.query, s.cols, term, |q: Asked| field(q, f)),
        !s.cols.made.contains(column_of("@timestamp"@)),
        !s.cols.lists.contains(column_of("@timestamp"@)),
        has_plans(w, names),
        says_aggregate(j, a),
        forall|i: int| 0 <= i < table.len() ==> fit(ground(w), s, (#[trigger] table[i]).row),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < table.len(),
        is_order(o, members.len()),
    ensures
        a.name == column,
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            at,
        ) matches Ok(v) && says_latest(f)(
            w.env,
            arranged(events(ground(w), s, those(table, members)), o),
            v,
        ),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    hide(has_plans);
    let g0 = ground(w);
    lemma_latest_made(names, s, j, column, f, term, time, keys, order_written, w, a, table);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a) by {
        reveal(opentide_semantics::meaning::agg);
    }
    let value = field_of(g0, s, f);
    let stamp = time_of();
    let own = opentide_semantics::aggregate::own_scope(a, at);
    assert forall|i: int| 0 <= i < table.len() implies super::a_time(
        stamp((#[trigger] table[i]).row),
    ) && crate::cql::flow::sound(g0, s.query, s.cols, table[i].row) by {
        assert(fit(g0, s, table[i].row));
        reveal(crate::cql::flow::sound);
    }
    lemma_latest(w.env, made, table, members, value, stamp, turn, own);
    let v = opentide_semantics::aggregate::exact(w.env, made, table, members, turn, own)->Ok_0.0;
    let sub = those(table, members);
    let read = events(g0, s, sub);
    assert forall|k: int| 0 <= k < members.len() implies (#[trigger] read[k])(f) == one(
        value(table[members[k]].row),
    ) && one(value(table[members[k]].row)) == value(table[members[k]].row) && settled(
        value(table[members[k]].row),
    ) && crate::cql::seen::one_string(value(table[members[k]].row)) && (read[k])("@timestamp"@) == (
    if s.cols.no_time {
        Value::Missing
    } else {
        millis(stamp(table[members[k]].row))
    }) by {
        let row = table[members[k]].row;
        assert(0 <= members[k] < table.len());
        assert(sub[k] == table[members[k]]);
        assert(crate::cql::flow::sound(g0, s.query, s.cols, row));
        lemma_field_settled(g0, s.query, s.cols, row, f);
        lemma_time_field(g0, s, row);
        reveal_strlit("@timestamp");
        assert(read[k] == super::event_of(g0, s.query, s.cols, row));
        assert(value(row) == field(asked(g0, s.query, s.cols, row), f));
        assert(read[k](f) == value(row));
    }
    assert forall|i: int, k: int|
        0 <= i < members.len() && 0 <= k < members.len() && #[trigger] newer(
            read[i],
            read[k],
        ) implies super::folds_latest::rank(stamp(table[members[i]].row))
        > super::folds_latest::rank(stamp(table[members[k]].row)) by {
        assert((read[i])(f) == one(value(table[members[i]].row)));
        assert((read[k])(f) == one(value(table[members[k]].row)));
        assert(super::a_time(stamp(table[members[i]].row)));
        assert(super::a_time(stamp(table[members[k]].row)));
        lemma_newer_times(
            read[i],
            read[k],
            stamp(table[members[i]].row),
            stamp(table[members[k]].row),
        );
    }
    lemma_latest_event(table, members, value, stamp, read, f, v);
    assert(settled(v) && crate::cql::seen::one_string(v)) by {
        if !(v is Missing) {
            let k = choose|k: int|
                #![trigger members[k]]
                0 <= k < members.len() && v == one(value(table[members[k]].row));
            assert((read[k])(f) == one(value(table[members[k]].row)));
        }
    }
    lemma_latest_arranged(read, o, f, v);
}

/// What a term that says something of a row gives at a place of a row that fits.
pub(super) proof fn lemma_says_there(
    names: Names,
    s: Shape,
    term: Term,
    says: super::Says,
    w: World,
    here: Scope,
)
    requires
        has_plans(w, names),
        worth_there(names, s.query, s.cols, term, says),
        crate::cql::flow::sound(ground(w), s.query, s.cols, here.row),
    ensures
        worth(w, term, here, says(asked(ground(w), s.query, s.cols, here.row))),
{
    hide(has_plans);
    hide(crate::cql::flow::sound);
    hide(crate::cql::flow::asked);
    hide(worth);
}

/// What a row's event has for `@timestamp`, where no stage set one.
proof fn lemma_time_field(g: Ground, s: Shape, row: Record)
    requires
        crate::cql::flow::sound(g, s.query, s.cols, row),
        !s.cols.made.contains(column_of("@timestamp"@)),
        !s.cols.lists.contains(column_of("@timestamp"@)),
    ensures
        field(asked(g, s.query, s.cols, row), "@timestamp"@) == (if s.cols.no_time {
            Value::Missing
        } else {
            millis(value_at(row, "$time"@))
        }),
{
    hide(crate::cql::flow::sound);
    hide(millis);
    let q = asked(g, s.query, s.cols, row);
    lemma_read_time(g, s, row);
    reveal_strlit("@timestamp");
    assert(q.cols == s.cols);
    assert(s.cols.elements == Map::<Text, Text>::empty()) by {
        reveal(crate::cql::flow::sound);
    }
    assert("@timestamp"@.last() == 'p');
    assert(crate::cql::meaning::list_of(q, "@timestamp"@) is None);
}

/// An event that is more recent than another has a later time.
proof fn lemma_newer_times(
    a: crate::cql::stages::Event,
    b: crate::cql::stages::Event,
    ta: Value,
    tb: Value,
)
    requires
        newer(a, b),
        super::a_time(ta),
        super::a_time(tb),
        a("@timestamp"@) == millis(ta) || a("@timestamp"@) is Missing,
        b("@timestamp"@) == millis(tb) || b("@timestamp"@) is Missing,
    ensures
        super::folds_latest::rank(ta) > super::folds_latest::rank(tb),
{
    hide(millis);
    reveal_strlit("@timestamp");
    lemma_millis(ta);
    lemma_millis(tb);
    lemma_milliseconds(a("@timestamp"@), ta);
    lemma_milliseconds(b("@timestamp"@), tb);
    assert(ta is Time && tb is Time);
    assert(ta->Time_0 / 1_000_000 > tb->Time_0 / 1_000_000);
}

/// The number of a time in milliseconds is its whole milliseconds, and no value has none.
proof fn lemma_milliseconds(v: Value, time: Value)
    requires
        super::a_time(time),
        v == millis(time) || v is Missing,
    ensures
        there(crate::cql::stages::number_of(v)) ==> time is Time && v == Value::Int(
            time->Time_0 / 1_000_000,
        ) && crate::cql::stages::number_of(v) == v,
{
    if !(v is Missing) {
        assert(time != Value::Missing);
        assert(time == Value::Time(time->Time_0));
    }
}

/// The aggregate says the latest value of the field, of all rows.
pub proof fn lemma_says_latest(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    time: Term,
    keys: Order,
    written: Choice<Order>,
)
    requires
        dressed(j, aggregate_json(column, Agg::Last(term, written))),
        written.formal() == keys.formal(),
        by_the_time(keys, time),
        reads_the_time(time),
        f.len() > 0,
        worth_there(names, s.query, s.cols, term, |q: Asked| field(q, f)),
        !s.cols.made.contains(column_of("@timestamp"@)),
        !s.cols.lists.contains(column_of("@timestamp"@)),
    ensures
        says_of(names, s, j, column, says_latest(f)),
{
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_latest(f), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            let members = every(rows.len());
            let o = read_order(w.env, rows, at);
            lemma_read_order(w.env, rows, at);
            lemma_latest_run(
                names,
                s,
                j,
                column,
                f,
                term,
                time,
                keys,
                written,
                w,
                a,
                rows,
                members,
                group_at(at).site,
                group_own(at),
                o,
            );
            assert(those(rows, members) =~= rows);
        }
    }
}

/// The aggregate says the latest value of the field, of the rows of one group.
pub proof fn lemma_in_latest(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    time: Term,
    keys: Order,
    written: Choice<Order>,
)
    requires
        dressed(j, aggregate_json(column, Agg::Last(term, written))),
        written.formal() == keys.formal(),
        by_the_time(keys, time),
        reads_the_time(time),
        f.len() > 0,
        worth_there(names, s.query, s.cols, term, |q: Asked| field(q, f)),
        !s.cols.made.contains(column_of("@timestamp"@)),
        !s.cols.lists.contains(column_of("@timestamp"@)),
    ensures
        says_in(names, s, j, column, says_latest(f)),
{
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_latest(f), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            lemma_latest_run(
                names,
                s,
                j,
                column,
                f,
                term,
                time,
                keys,
                written,
                w,
                a,
                rows,
                members,
                turn,
                at,
                order,
            );
        }
    }
}

} // verus!
