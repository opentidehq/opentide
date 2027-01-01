//! What `first` and `last` in the order of a `sort` come to: the draft is read as an aggregate that
//! picks one value in that order, of which [`lemma_said_end`] says what [`drafted`] does.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Env, Scope, Table as Tuples, taken};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_semantics::words::{Dir, Word};
use vstd::prelude::*;

use super::agg_numbers_told::{is_draft, lemma_where};
use super::agg_picked_told::picks;
use super::flows::{
    self, Knows, Ordering, carries, flow_of, found_at, gives_kept, hunted, hunting, names_of,
    orders, plain, ways_of,
};
use super::group_told::{aggs_named, aggs_say, conditions_are, drafted, pushes};
use super::meaning::groups::time_ways;
use super::meaning::{Hunted, cell, second};
use super::order_told::{asked_ways, reads_column};
use super::said_told::{any_row, copied, end_rank, end_ways, lemma_said_end, met, takes_end};
use super::{Making, meaning};
use crate::form::{Agg, Aggregate, Order, Predicate, Term, Unknown, Value as _};
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_agg_plain, lemma_aggregate_says, lemma_order,
    lemma_order_key, says_aggregate,
};
use crate::made::{dressed, lemma_absent, lemma_there, open_json, put_in, says, says_term};
use crate::told::plans::ground;
use crate::told::rows::directions;
use crate::told::worth;

verus! {

/// `true` and `false` are read as themselves.
proof fn lemma_bool_word(b: bool)
    ensures
        form::word_of::<bool>(formal::Json::Bool(b)) == Some(b),
{
    let j = formal::Json::Bool(b);
    assert(opentide_semantics::json::value_of(j) == Value::Bool(b));
    assert(b.word() == Value::Bool(b));
    let w = choose|w: bool| #[trigger] w.word() == opentide_semantics::json::value_of(j);
    assert(w.word() == Value::Bool(w));
}

/// An option that is one of `true` and `false` is read as that.
proof fn lemma_open_bool(why: Unknown, a: bool, b: bool, c: means::Choice<bool>)
    requires
        form::option::<bool>(
            open_json(why, formal::Json::List(seq![formal::Json::Bool(a), formal::Json::Bool(b)])),
        ) == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if crate::told::second(e, why.name()) {
                b
            } else {
                a
            },
{
    reveal_strlit("open");
    reveal_strlit("id");
    reveal_strlit("reason");
    reveal_strlit("example");
    reveal_strlit("any");
    lemma_bool_word(a);
    lemma_bool_word(b);
    let j = open_json(why, formal::Json::List(seq![formal::Json::Bool(a), formal::Json::Bool(b)]));
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(form::word_of::<bool>(formal::Json::Bool(a)) == Some(a));
    assert(form::word_of::<bool>(formal::Json::Bool(b)) == Some(b));
}

/// A draft of `first` or `last`, with what it does of a null and its place, is read as an aggregate
/// of its name and order, over the rows that its draft says.
#[verifier::spinoff_prover]
proof fn lemma_end_reads(
    j0: formal::Json,
    j1: formal::Json,
    j: formal::Json,
    name: Text,
    of: Agg,
    value: Term,
    order: formal::Json,
    conditions: Seq<Predicate>,
    skips: formal::Json,
    m: means::Aggregate,
)
    requires
        (of matches Agg::First(v, c) && v == value && c.formal() == order) || (of matches Agg::Last(
            v,
            c,
        ) && v == value && c.formal() == order),
        is_draft(j0, name, of, conditions),
        put_in(j0, "skip_missing"@, skips, j1),
        dressed(j, j1),
        says_aggregate(j, m),
    ensures
        m.name == name,
        !m.each,
        m.estimate is None,
        of is First ==> m.agg is First,
        of is Last ==> m.agg is Last,
        m.of matches Some(x) && says_term(value.formal(), x),
        m.order matches Some(o) && crate::made::nodes::says_order(order, o),
        form::option::<bool>(skips) == Some(m.skip_missing),
        match get(j0, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
{
    lemma_aggregate_says(j, m);
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("empty");
    reveal_strlit("where");
    reveal_strlit("one");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "order"@.len() == 5);
    assert("max"@.len() == 3 && "estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("empty"@.len() == 5 && "where"@.len() == 5 && "one"@.len() == 3 && "at"@.len() == 2);
    assert("via"@.len() == 3 && "written"@.len() == 7 && "skip_missing"@.len() == 12);
    assert("agg"@[0] == 'a' && "max"@[0] == 'm' && "one"@[0] == 'o' && "via"@[0] == 'v');
    assert("order"@[0] == 'o' && "empty"@[0] == 'e' && "where"@[0] == 'w');
    assert("estimate"@[1] == 's' && "elements"@[1] == 'l');
    assert("name"@[0] == 'n' && "at"@[0] == 'a' && "of"@[0] == 'o');
    let all = aggregate_json(name, of)->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    assert forall|k: Text|
        k == "name"@ || k == "agg"@ || k == "of"@ || k == "order"@ || k == "estimate"@ || k
            == "elements"@ || k == "max"@ || k == "where"@ || k == "empty"@ implies #[trigger] get(
        j,
        k,
    ) == get(j0, k) by {
        assert(get(j, k) == get(j1, k));
    }
    assert(get(j, "skip_missing"@) == Some(skips)) by {
        assert(get(j, "skip_missing"@) == get(j1, "skip_missing"@));
    }
    assert(get(j0, "name"@) == get(aggregate_json(name, of), "name"@));
    assert(get(j0, "agg"@) == get(aggregate_json(name, of), "agg"@));
    assert(get(j0, "of"@) == get(aggregate_json(name, of), "of"@));
    assert(get(j0, "order"@) == get(aggregate_json(name, of), "order"@));
    assert(get(j0, "max"@) == get(aggregate_json(name, of), "max"@));
    assert(get(j0, "estimate"@) == get(aggregate_json(name, of), "estimate"@));
    assert(get(j0, "elements"@) == get(aggregate_json(name, of), "elements"@));
    assert(!has_key(j, "elements"@));
    lemma_agg_plain(j, m.agg, of.says().0);
    assert(of.says().0 == (if of is First {
        "first"@
    } else {
        "last"@
    }));
}

/// Whether the option on a null at an end is read as the meaning takes it.
proof fn lemma_end_skips(w: World, me: Making<'_, '_>, why: Unknown, m: means::Aggregate)
    requires
        carries(w, names_of(me)),
        why.name() == me.session.speaks() + seq![':'] + "null-as-end"@,
        form::option::<bool>(
            open_json(
                why,
                formal::Json::List(seq![formal::Json::Bool(true), formal::Json::Bool(false)]),
            ),
        ) == Some(m.skip_missing),
    ensures
        taken(w.env, m.skip_missing) == !second(hunted(ground(w), hunting(me)), "null-as-end"@),
{
    let s = hunted(ground(w), hunting(me));
    assert((names_of(me).given)(ground(w)));
    assert(me.session.speaks() == "powerquery"@);
    reveal_strlit("powerquery");
    reveal_strlit("null-as-end");
    reveal_strlit("powerquery:null-as-end");
    reveal_strlit("powerquery:");
    assert(why.name() =~= "powerquery:"@ + "null-as-end"@);
    lemma_open_bool(why, true, false, m.skip_missing);
}

/// The conditions of an aggregate are read as the rows that meet them.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_read_where(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    conditions: Seq<Predicate>,
    agg: hunt::Agg,
    found: Seq<Value>,
    j: formal::Json,
    m: means::Aggregate,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, agg.when@),
        super::agg_numbers_told::where_is(j, conditions),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
    ensures
        ({
            let only = met(hunted(ground(w), hunting(me)), agg.when@, found);
            match m.condition {
                Some(c) => forall|here: Scope|
                    plain(here) && any_row()(here.row) ==> #[trigger] crate::told::tells(
                        w,
                        c,
                        here,
                        only(here.row),
                    ),
                None => forall|row: Record| any_row()(row) ==> #[trigger] only(row),
            }
        }),
{
    let s = hunted(ground(w), hunting(me));
    let only = met(s, agg.when@, found);
    let hold = |i: int, row: Record|
        super::super::meaning::holds(meaning::on(s, row, found), agg.when@[i], false);
    assert forall|i: int, here: Scope|
        0 <= i < conditions.len() && plain(here) && any_row()(
            here.row,
        ) implies #[trigger] crate::told::true_when(w, conditions[i], here, hold(i, here.row)) by {
        assert(flows::meets(me, terms, conditions[i], agg.when@[i], false));
        assert(crate::told::true_when(
            w,
            conditions[i],
            here,
            super::super::meaning::holds(
                meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                agg.when@[i],
                false,
            ),
        ));
    }
    assert forall|row: Record| #[trigger]
        only(row) <==> forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row) by {
        if only(row) {
            assert forall|i: int| 0 <= i < conditions.len() implies #[trigger] hold(i, row) by {
                assert(super::super::meaning::holds(
                    meaning::on(s, row, found),
                    agg.when@[i],
                    false,
                ));
            }
        }
        if forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row) {
            assert forall|i: int| 0 <= i < agg.when@.len() implies super::super::meaning::holds(
                meaning::on(s, row, found),
                #[trigger] agg.when@[i],
                false,
            ) by {
                assert(hold(i, row));
            }
        }
    }
    lemma_where(w, j, conditions, m, hold, any_row(), only);
}

/// Whether an order is that of the table, or with `timed` that of the events' time: each key is read
/// as the value that a row stands by.
pub(in crate::s1ql) open spec fn stands_by(
    me: Making<'_, '_>,
    order: Order,
    k: Knows,
    timed: bool,
) -> bool {
    &&& forall|w: World, row: Record|
        (#[trigger] end_rank(hunted(ground(w), hunting(me)), k, timed)(row)).len() == order.0@.len()
    &&& forall|w: World, here: Scope, i: int|
        carries(w, names_of(me)) && 0 <= i < order.0@.len() ==> #[trigger] worth(
            w,
            order.0@[i].0,
            here,
            end_rank(hunted(ground(w), hunting(me)), k, timed)(here.row)[i],
        )
    &&& forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
        #![trigger carries(w, names_of(me)), crate::made::nodes::says_order(order.formal(), o)]
        carries(w, names_of(me)) && crate::made::nodes::says_order(order.formal(), o) ==> (
        o matches means::Choice::Set(keys) && directions(w.env, keys) == end_ways(
            hunted(ground(w), hunting(me)),
            k,
            timed,
        ))
}

/// The order of a table is one.
pub(in crate::s1ql) proof fn lemma_stands_by(me: Making<'_, '_>, order: Order, k: Knows)
    requires
        orders(order, names_of(me), hunting(me), k),
    ensures
        stands_by(me, order, k, false),
{
}

/// The order of the events' time is one: `order_of` the column that holds it.
pub(in crate::s1ql) proof fn lemma_stands_in_time(
    me: Making<'_, '_>,
    order: Order,
    time: Term,
    k: Knows,
)
    requires
        reads_column(time, "$time"@),
        order.0@.len() == 1,
        order.0@[0].0 == time,
        forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
            #![trigger carries(w, names_of(me)), crate::made::nodes::says_order(order.formal(), o)]
            carries(w, names_of(me)) && crate::made::nodes::says_order(order.formal(), o) ==> (
            o matches means::Choice::Set(keys) && directions(w.env, keys) == asked_ways(
                hunted(ground(w), hunting(me)),
                seq![(time, Dir::Asc)],
            )),
    ensures
        stands_by(me, order, k, true),
{
    assert forall|w: World, here: Scope, i: int|
        carries(w, names_of(me)) && 0 <= i < order.0@.len() implies #[trigger] worth(
        w,
        order.0@[i].0,
        here,
        end_rank(hunted(ground(w), hunting(me)), k, true)(here.row)[i],
    ) by {
        assert(worth(w, time, here, one(cell(here.row, "$time"@))));
    }
    assert forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
        #![trigger carries(w, names_of(me)), crate::made::nodes::says_order(order.formal(), o)]
        carries(w, names_of(me)) && crate::made::nodes::says_order(order.formal(), o) implies (
    o matches means::Choice::Set(keys) && directions(w.env, keys) == end_ways(
        hunted(ground(w), hunting(me)),
        k,
        true,
    )) by {
        let s = hunted(ground(w), hunting(me));
        assert(asked_ways(s, seq![(time, Dir::Asc)]) =~= time_ways(s));
    }
}

/// One reading of that aggregate says what is asked.
#[verifier::spinoff_prover]
proof fn lemma_one_end(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    last: bool,
    timed: bool,
    value: Term,
    order: Order,
    of: Agg,
    ordered: formal::Json,
    conditions: Seq<Predicate>,
    why: Unknown,
    j0: formal::Json,
    j1: formal::Json,
    j: formal::Json,
    m: means::Aggregate,
)
    requires
        takes_end(agg.gives, x, last, timed),
        super::group_told::is_allowed(k, agg),
        conditions_are(me, terms, conditions, agg.when@),
        gives_kept(me, terms, value, x),
        stands_by(me, order, k, timed),
        if last {
            of matches Agg::Last(v, c) && v == value && c.formal() == order.formal()
        } else {
            of matches Agg::First(v, c) && v == value && c.formal() == order.formal()
        },
        ordered == order.formal(),
        why.name() == me.session.speaks() + seq![':'] + "null-as-end"@,
        is_draft(j0, agg.column@, of, conditions),
        put_in(
            j0,
            "skip_missing"@,
            open_json(
                why,
                formal::Json::List(seq![formal::Json::Bool(true), formal::Json::Bool(false)]),
            ),
            j1,
        ),
        dressed(j, j1),
        says_aggregate(j, m),
        carries(w, names_of(me)),
        found_at(w, terms, found),
    ensures
        m.name == agg.column@,
        super::group_told::says_agg(
            w,
            hunted(ground(w), hunting(me)),
            k,
            agg,
            found,
            Seq::empty(),
            seq![m],
            None,
        ),
{
    hide(picks);
    hide(super::group_told::says_agg);
    hide(conditions_are);
    let s = hunted(ground(w), hunting(me));
    let skips = open_json(
        why,
        formal::Json::List(seq![formal::Json::Bool(true), formal::Json::Bool(false)]),
    );
    lemma_end_reads(j0, j1, j, agg.column@, of, value, ordered, conditions, skips, m);
    lemma_end_skips(w, me, why, m);
    let o = m.order->Some_0;
    assert(carries(w, names_of(me)) && crate::made::nodes::says_order(order.formal(), o));
    lemma_order(order, o);
    let keys = o->Set_0;
    let spot = end_rank(s, k, timed);
    let only = met(s, agg.when@, found);
    let val = copied(s, found, x);
    lemma_read_where(w, me, terms, conditions, agg, found, j0, m);
    let e = m.of->Some_0;
    assert forall|here: Scope|
        plain(here) && any_row()(here.row) implies #[trigger] crate::told::gives(
        w,
        e,
        here,
        val(here.row),
    ) by {
        assert(found_at(w, terms, found));
        assert(worth(
            w,
            value,
            here,
            super::super::meaning::kept(
                meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                x,
            ),
        ));
    }
    assert forall|here: Scope, v: Value, i: int|
        plain(here) && any_row()(here.row) && 0 <= i
            < keys.len() implies #[trigger] crate::told::gives(
        w,
        keys[i].by,
        here.element(0, "value"@, v),
        spot(here.row)[i],
    ) by {
        let there = here.element(0, "value"@, v);
        assert(there.row == here.row);
        lemma_order_key(order.0@[i], keys[i]);
        assert(worth(w, order.0@[i].0, there, spot(there.row)[i]));
    }
    assert(picks(w, m, keys, val, only, spot, any_row())) by {
        reveal(picks);
    }
    lemma_said_end(w, s, k, agg, found, m, keys, x, last, timed);
}

/// A `first` and a `last` are said of a table that a `sort` by a key has passed, an `oldest` and a
/// `newest` of the events.
pub proof fn lemma_ends_allowed(k: Knows, of: hunt::Agg)
    requires
        match of.gives {
            Gives::First(_) | Gives::Last(_) => k.sorted && (k.keys matches Ordering::By(keys)
                && keys.len() > 0),
            Gives::Oldest(_) | Gives::Newest(_) => !k.capped && !k.fresh,
            _ => false,
        },
    ensures
        super::group_told::is_allowed(k, of),
{
    assert forall|s: Hunted, rows: Tuples| super::meaning::groups::allowed(
        #[trigger] flow_of(s, k, rows),
        of,
    ) by {
        assert(k.keys matches Ordering::By(keys) ==> ways_of(s, k).len() == keys.len());
    }
}

/// The one aggregate that a `first` or a `last` in the order of a table, and an `oldest` or a
/// `newest`, puts is what [`drafted`] says.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_pushes_end(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    last: bool,
    timed: bool,
    value: Term,
    order: Order,
    of: Agg,
    ordered: formal::Json,
    conditions: Seq<Predicate>,
    why: Unknown,
    j0: formal::Json,
    j1: formal::Json,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        takes_end(agg.gives, x, last, timed),
        super::group_told::is_allowed(k, agg),
        conditions_are(me, terms, conditions, agg.when@),
        gives_kept(me, terms, value, x),
        stands_by(me, order, k, timed),
        if last {
            of matches Agg::Last(v, c) && v == value && c.formal() == order.formal()
        } else {
            of matches Agg::First(v, c) && v == value && c.formal() == order.formal()
        },
        ordered == order.formal(),
        why.name() == me.session.speaks() + seq![':'] + "null-as-end"@,
        is_draft(j0, agg.column@, of, conditions),
        put_in(
            j0,
            "skip_missing"@,
            open_json(
                why,
                formal::Json::List(seq![formal::Json::Bool(true), formal::Json::Bool(false)]),
            ),
            j1,
        ),
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        dressed(after.last().formal(), j1),
    ensures
        pushes(me, terms, k, agg, n, Seq::empty(), before, after, None),
{
    let tail = after.skip(before.len() as int);
    let set = Seq::<(String, Term)>::empty();
    assert(tail =~= seq![after.last()]);
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(tail, ms)]
        carries(w, names_of(me)) && found_at(w, terms, found) && aggs_say(tail, ms) implies {
        &&& forall|i: int|
            0 <= i < ms.len() ==> super::group_told::own_column(
                n,
                agg.column@,
                #[trigger] ms[i].name,
            )
        &&& aggs_named(ms).no_duplicates()
        &&& aggs_named(ms).contains(agg.column@)
        &&& super::group_told::says_agg(
            w,
            hunted(ground(w), hunting(me)),
            k,
            agg,
            found,
            set,
            ms,
            None,
        )
    } by {
        let m = ms[0];
        assert(says_aggregate(tail[0].formal(), m));
        lemma_one_end(
            w,
            me,
            terms,
            k,
            found,
            agg,
            x,
            last,
            timed,
            value,
            order,
            of,
            ordered,
            conditions,
            why,
            j0,
            j1,
            after.last().formal(),
            m,
        );
        assert(ms =~= seq![m]);
        assert(aggs_named(ms) =~= seq![agg.column@]);
        assert(aggs_named(ms)[0] == agg.column@);
    }
    assert(drafted(names_of(me), hunting(me), terms, k, agg, n, set, tail, None));
}

} // verus!
