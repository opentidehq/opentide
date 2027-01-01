//! What each aggregate of a query comes to ([`says_agg`]): the module's aggregates, read as their
//! drafts are, and the term after them give what `meaning::groups::gives` allows.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::env::{Scope, Site, Table as Tuples, is_order, taken};
use opentide_semantics::function::present;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Order, Record, Value, key, one, value_at};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::super::meaning::{holds, kept, value};
use super::agg_picked_told::{lemma_picked, picked_in, picks, turned_by};
use super::agg_told::{lemma_gave, reads, rows_read, said_in, says_of, values_read};
use super::flows::{Knows, flow_of, plain, rank_of, ways_of};
use super::group_told::{always_gives, gave, gave_at, read_off, read_rows, says_agg};
use super::meaning::groups::{
    allowed, computed_at, copied_at, counts, end_of, gives, in_this_turn, list_of, meets, precedes,
    ranks_at, time_ways, times_at,
};
use super::meaning::{Flow, Hunted, cell, keys_of, on, second};
use crate::form::Term;
use crate::told::groups::are_rows;
use crate::told::rows::{directions, lemma_stands_order, stands};
use crate::told::worth;

verus! {

/// Whether a row meets the conditions of an aggregate.
pub open spec fn met(s: Hunted, when: Seq<Part>, found: Seq<Value>) -> spec_fn(Record) -> bool {
    |row: Record| meets(s, when, found, row)
}

/// Every row.
pub open spec fn any_row() -> spec_fn(Record) -> bool {
    |row: Record| true
}

/// What an expression that is copied is on a row.
pub open spec fn copied(s: Hunted, found: Seq<Value>, x: Part) -> spec_fn(Record) -> Value {
    |row: Record| kept(on(s, row, found), x)
}

/// The same of one that is computed with.
pub open spec fn reckoned(s: Hunted, found: Seq<Value>, x: Part) -> spec_fn(Record) -> Value {
    |row: Record| value(on(s, row, found), x)
}

/// Two filters that agree on what is there keep the same.
proof fn lemma_same_filter(of: Seq<int>, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> f(#[trigger] of[k]) == g(of[k]),
    ensures
        of.filter(f) == of.filter(g),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let front = of.drop_last();
        assert forall|k: int| 0 <= k < front.len() implies f(#[trigger] front[k]) == g(
            front[k],
        ) by {
            assert(front[k] == of[k]);
        }
        lemma_same_filter(front, f, g);
        assert(f(of[of.len() - 1]) == g(of[of.len() - 1]));
    }
}

/// Where each that is read is a row of the table, and the values of the meaning are those of the
/// rows.
pub proof fn lemma_read(
    s: Hunted,
    k: Knows,
    when: Seq<Part>,
    found: Seq<Value>,
    rows: Tuples,
    members: Seq<int>,
    x: Part,
)
    requires
        are_rows(members, rows.len()),
    ensures
        ({
            let f = flow_of(s, k, rows);
            let read = rows_read(rows, members, met(s, when, found));
            &&& read_rows(s, when, found, f, members) == read
            &&& forall|j: int| 0 <= j < read.len() ==> 0 <= #[trigger] read[j] < rows.len()
            &&& copied_at(s, found, f, read, x) == values_read(rows, read, copied(s, found, x))
            &&& computed_at(s, found, f, read, x) == values_read(rows, read, reckoned(s, found, x))
        }),
{
    let f = flow_of(s, k, rows);
    let only = met(s, when, found);
    let read = rows_read(rows, members, only);
    let there = |i: int| only(rows[i].row);
    let here = |i: int| meets(s, when, found, f.rows[i].cols);
    assert forall|i: int| 0 <= i < members.len() implies there(#[trigger] members[i]) == here(
        members[i],
    ) by {
        assert(0 <= members[i] < rows.len());
    }
    lemma_same_filter(members, there, here);
    assert forall|j: int| 0 <= j < read.len() implies 0 <= #[trigger] read[j] < rows.len() by {
        members.lemma_filter_contains_rev(there, read[j]);
        assert(members.filter(there).contains(read[j]));
    }
    assert(copied_at(s, found, f, read, x) =~= values_read(rows, read, copied(s, found, x)));
    assert(computed_at(s, found, f, read, x) =~= values_read(rows, read, reckoned(s, found, x)));
}

// ---- `array_agg` and `array_agg_distinct`
/// A list of the values, or of those without repeats.
pub proof fn lemma_said_listed(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    m: means::Aggregate,
    x: Part,
    distinct: bool,
    most: Option<u32>,
)
    requires
        of.gives == (if distinct {
            Gives::Set(x, most)
        } else {
            Gives::List(x, most)
        }),
        m.name == of.column@,
        if distinct {
            m.agg is Distincts
        } else {
            m.agg is List
        },
        m.empty is None,
        m.estimate is None,
        match (m.max, most) {
            (None, None) => true,
            (Some(c), Some(n)) => taken(w.env, c) == n as nat,
            _ => false,
        },
        reads(w, m, reckoned(s, found, x), met(s, of.when@, found), any_row()),
    ensures
        says_agg(w, s, k, of, found, Seq::empty(), seq![m], None),
{
    let ms = seq![m];
    let set = Seq::<(String, Term)>::empty();
    let val = reckoned(s, found, x);
    let only = met(s, of.when@, found);
    assert forall|rows: Tuples, i: int| 0 <= i < ms.len() implies #[trigger] always_gives(
        w,
        ms[i],
        rows,
    ) by {
        lemma_gave(w, m, rows, val, only, any_row());
    }
    assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
        read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
        super::group_told::becomes(w, None, of.column@, row, v) && (allowed(flow_of(s, k, rows), of)
            ==> gives(
            s,
            of.gives,
            found,
            flow_of(s, k, rows),
            read_rows(s, of.when@, found, flow_of(s, k, rows), members),
            v,
        )) by {
        let v = value_at(row, of.column@);
        lemma_gave(w, m, rows, val, only, any_row());
        assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
        lemma_read(s, k, of.when@, found, rows, members, x);
        let read = values_read(rows, rows_read(rows, members, only), val);
        let (turn, exact) = choose|turn: Seq<int>, exact: Value| #[trigger]
            said_in(w.env, m, read, turn, exact) && (v == exact || (m.estimate is Some && exists|
                site: Site,
            | #[trigger]
                (w.env.estimates)(site, exact) == v));
        super::groups_told::lemma_list(w.env, m, read, turn, most);
        assert(list_of(read, distinct, most, v));
        assert(super::group_told::becomes(w, None, of.column@, row, v));
    }
}

// ---- `any_true` and `all_true`
/// Whether a count of the rows that meet an expression, or of those that do not, is what is asked.
pub open spec fn counting(
    s: Hunted,
    of: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    all: bool,
) -> spec_fn(Record) -> bool {
    |row: Record| meets(s, of.when@, found, row) && holds(on(s, row, found), x, false) != all
}

/// What is said of a count: that it is 0, or, unless `all`, that it is not.
pub open spec fn said_of_count(all: bool, c: nat) -> bool {
    if all {
        c == 0
    } else {
        c > 0
    }
}

/// A count of rows that is not 0, or, for `all`, is 0.
pub proof fn lemma_said_counted(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    m: means::Aggregate,
    x: Part,
    all: bool,
    term: Term,
    val: spec_fn(Record) -> Value,
)
    requires
        of.gives == (if all {
            Gives::AllTrue(x)
        } else {
            Gives::AnyTrue(x)
        }),
        m.agg is Count,
        m.of is None,
        m.estimate is None,
        reads(w, m, val, counting(s, of, found, x, all), any_row()),
        forall|here: Scope, c: nat|
            plain(here) && value_at(here.row, m.name) == Value::Int(c as int) ==> #[trigger] worth(
                w,
                term,
                here,
                Value::Bool(said_of_count(all, c)),
            ),
    ensures
        says_agg(w, s, k, of, found, Seq::empty(), seq![m], Some(term)),
{
    let ms = seq![m];
    let set = Seq::<(String, Term)>::empty();
    let only = counting(s, of, found, x, all);
    assert forall|rows: Tuples, i: int| 0 <= i < ms.len() implies #[trigger] always_gives(
        w,
        ms[i],
        rows,
    ) by {
        lemma_gave(w, m, rows, val, only, any_row());
    }
    assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
        read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
        super::group_told::becomes(w, Some(term), of.column@, row, v) && (allowed(
            flow_of(s, k, rows),
            of,
        ) ==> gives(
            s,
            of.gives,
            found,
            flow_of(s, k, rows),
            read_rows(s, of.when@, found, flow_of(s, k, rows), members),
            v,
        )) by {
        let n = value_at(row, m.name);
        lemma_gave(w, m, rows, val, only, any_row());
        assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
        lemma_read(s, k, of.when@, found, rows, members, x);
        let counted = rows_read(rows, members, only);
        let read = values_read(rows, counted, val);
        let (turn, exact) = choose|turn: Seq<int>, exact: Value| #[trigger]
            said_in(w.env, m, read, turn, exact) && (n == exact || (m.estimate is Some && exists|
                site: Site,
            | #[trigger]
                (w.env.estimates)(site, exact) == n));
        let c = counted.len();
        assert(n == Value::Int(c as int));
        let v = Value::Bool(said_of_count(all, c));
        assert(super::group_told::becomes(w, Some(term), of.column@, row, v)) by {
            assert forall|here: Scope| plain(here) && here.row == row implies #[trigger] worth(
                w,
                term,
                here,
                v,
            ) by {}
        }
        lemma_counted(s, k, of, found, x, all, rows, members);
        let f = flow_of(s, k, rows);
        let read_at = read_rows(s, of.when@, found, f, members);
        let holding = |i: int| holds(on(s, f.rows[read_at[i]].cols, found), x, false);
        assert(gives(s, of.gives, found, f, read_at, v)) by {
            if all {
                assert((forall|i: int|
                    0 <= i < read_at.len() ==> holds(
                        on(s, f.rows[#[trigger] read_at[i]].cols, found),
                        x,
                        false,
                    )) == (c == 0)) by {
                    if c == 0 {
                        assert forall|i: int| 0 <= i < read_at.len() implies holds(
                            on(s, f.rows[#[trigger] read_at[i]].cols, found),
                            x,
                            false,
                        ) by {
                            assert(holding(i));
                        }
                    } else {
                        let i = choose|i: int| 0 <= i < read_at.len() && !#[trigger] holding(i);
                        assert(!holds(on(s, f.rows[read_at[i]].cols, found), x, false));
                    }
                }
            } else {
                assert((exists|i: int|
                    0 <= i < read_at.len() && holds(
                        on(s, f.rows[#[trigger] read_at[i]].cols, found),
                        x,
                        false,
                    )) == (c > 0)) by {
                    if c > 0 {
                        let i = choose|i: int| 0 <= i < read_at.len() && #[trigger] holding(i);
                        assert(holds(on(s, f.rows[read_at[i]].cols, found), x, false));
                    }
                    if exists|i: int|
                        0 <= i < read_at.len() && holds(
                            on(s, f.rows[#[trigger] read_at[i]].cols, found),
                            x,
                            false,
                        ) {
                        let i = choose|i: int|
                            0 <= i < read_at.len() && holds(
                                on(s, f.rows[#[trigger] read_at[i]].cols, found),
                                x,
                                false,
                            );
                        assert(holding(i));
                    }
                }
            }
        }
        assert(super::group_told::becomes(w, Some(term), of.column@, row, v) && (allowed(f, of)
            ==> gives(s, of.gives, found, f, read_at, v)));
    }
}

proof fn lemma_counted(
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    all: bool,
    rows: Tuples,
    members: Seq<int>,
)
    requires
        are_rows(members, rows.len()),
    ensures
        ({
            let f = flow_of(s, k, rows);
            let read = read_rows(s, of.when@, found, f, members);
            let c = rows_read(rows, members, counting(s, of, found, x, all)).len();
            let holding = |i: int| holds(on(s, f.rows[read[i]].cols, found), x, false);
            if all {
                c == 0 <==> forall|i: int| 0 <= i < read.len() ==> #[trigger] holding(i)
            } else {
                c > 0 <==> exists|i: int| 0 <= i < read.len() && #[trigger] holding(i)
            }
        }),
{
    let f = flow_of(s, k, rows);
    let read = read_rows(s, of.when@, found, f, members);
    lemma_read(s, k, of.when@, found, rows, members, x);
    let only = counting(s, of, found, x, all);
    let there = |i: int| only(rows[i].row);
    let counted = rows_read(rows, members, only);
    assert(counted == members.filter(there));
    let meeting = |i: int| met(s, of.when@, found)(rows[i].row);
    assert(read == members.filter(meeting));
    let holding = |i: int| holds(on(s, f.rows[read[i]].cols, found), x, false);
    assert forall|i: int| 0 <= i < read.len() implies {
        #[trigger] holding(i) == all || counted.len() > 0
    } by {
        if holding(i) != all {
            let r = read[i];
            members.lemma_filter_contains_rev(meeting, r);
            members.lemma_filter_pred(meeting, i);
            assert(members.filter(meeting).contains(r));
            let j = choose|j: int| 0 <= j < members.len() && members[j] == r;
            members.lemma_filter_contains(there, j);
            assert(counted.contains(r));
        }
    }
    if counted.len() > 0 {
        let r = counted[0];
        members.lemma_filter_pred(there, 0);
        assert(counted.contains(r));
        members.lemma_filter_contains_rev(there, r);
        let j = choose|j: int| 0 <= j < members.len() && members[j] == r;
        members.lemma_filter_contains(meeting, j);
        assert(read.contains(r));
        let i = choose|i: int| 0 <= i < read.len() && read[i] == r;
        assert(holding(i) != all);
    }
}

// ---- `first` and `last`
/// The last of some that stays.
proof fn lemma_last_of(of: Seq<Value>, f: spec_fn(Value) -> bool) -> (k: int)
    requires
        of.filter(f).len() > 0,
    ensures
        0 <= k < of.len(),
        f(of[k]),
        of.filter(f).last() == of[k],
        forall|b: int| k < b < of.len() ==> !f(#[trigger] of[b]),
    decreases of.len(),
{
    reveal(Seq::filter);
    let front = of.drop_last();
    if f(of.last()) {
        of.len() - 1
    } else {
        assert(of.filter(f) =~= front.filter(f));
        let k = lemma_last_of(front, f);
        assert forall|b: int| k < b < of.len() implies !f(#[trigger] of[b]) by {
            if b < front.len() {
                assert(front[b] == of[b]);
            }
        }
        k
    }
}

/// Whether an aggregate gives the value of one end: the `last` or the first, in the order of the
/// table or in that of time.
pub open spec fn takes_end(of: Gives, x: Part, last: bool, timed: bool) -> bool {
    of == match (timed, last) {
        (false, false) => Gives::First(x),
        (false, true) => Gives::Last(x),
        (true, false) => Gives::Oldest(x),
        (true, true) => Gives::Newest(x),
    }
}

/// How what a row stands by is ordered.
pub open spec fn end_ways(s: Hunted, k: Knows, timed: bool) -> Seq<(Dir, Place)> {
    if timed {
        time_ways(s)
    } else {
        ways_of(s, k)
    }
}

/// What a row stands by.
pub open spec fn end_rank(s: Hunted, k: Knows, timed: bool) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        if timed {
            seq![one(cell(row, "$time"@))]
        } else {
            rank_of(s, k, row)
        }
}

/// The value of the first, or of the last, row that has one in such an order.
#[verifier::spinoff_prover]
pub proof fn lemma_said_end(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    m: means::Aggregate,
    keys: Seq<means::OrderKey>,
    x: Part,
    last: bool,
    timed: bool,
)
    requires
        takes_end(of.gives, x, last, timed),
        super::group_told::is_allowed(k, of),
        m.name == of.column@,
        if last {
            m.agg is Last
        } else {
            m.agg is First
        },
        directions(w.env, keys) == end_ways(s, k, timed),
        taken(w.env, m.skip_missing) == !second(s, "null-as-end"@),
        picks(
            w,
            m,
            keys,
            copied(s, found, x),
            met(s, of.when@, found),
            end_rank(s, k, timed),
            any_row(),
        ),
    ensures
        says_agg(w, s, k, of, found, Seq::empty(), seq![m], None),
{
    let ms = seq![m];
    let set = Seq::<(String, Term)>::empty();
    let val = copied(s, found, x);
    let only = met(s, of.when@, found);
    let spot = end_rank(s, k, timed);
    assert forall|rows: Tuples, i: int| 0 <= i < ms.len() implies #[trigger] always_gives(
        w,
        ms[i],
        rows,
    ) by {
        assert forall|members: Seq<int>, turn: Site, here: Scope|
            are_rows(members, rows.len()) && plain(
                here,
            ) implies #[trigger] opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, m),
            rows,
            members,
            turn,
            here,
        ) is Ok by {
            lemma_picked(w, m, keys, rows, members, turn, here, val, only, spot, any_row());
        }
    }
    assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
        read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
        super::group_told::becomes(w, None, of.column@, row, v) && (allowed(flow_of(s, k, rows), of)
            ==> gives(
            s,
            of.gives,
            found,
            flow_of(s, k, rows),
            read_rows(s, of.when@, found, flow_of(s, k, rows), members),
            v,
        )) by {
        let v = value_at(row, of.column@);
        assert(allowed(flow_of(s, k, rows), of));
        assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
        let (turn, here) = choose|turn: Site, here: Scope| #[trigger]
            gave_at(w, ms[0], rows, members, turn, here, v);
        let order = lemma_picked(w, m, keys, rows, members, turn, here, val, only, spot, any_row());
        lemma_read(s, k, of.when@, found, rows, members, x);
        let read_at = rows_read(rows, members, only);
        let read = values_read(rows, read_at, val);
        assert(v == picked_in(w.env, m, read, order));
        let ranks = Seq::new(read_at.len(), |j: int| spot(rows[read_at[j]].row));
        lemma_ended(s, end_ways(s, k, timed), rows, read_at, spot, read, order, last, m, w, v);
        let f = flow_of(s, k, rows);
        if timed {
            assert(ranks =~= times_at(f, read_at));
        } else {
            assert(ranks =~= ranks_at(f, read_at));
        }
        assert(super::group_told::becomes(w, None, of.column@, row, v));
    }
}

/// Whether the row at one place stands before that at another.
spec fn stood_before(ways: Seq<(Dir, Place)>, ranks: Seq<Seq<Value>>, a: int, b: int) -> bool {
    precedes(ways, ranks[a], ranks[b])
}

/// No row stands before itself.
proof fn lemma_not_before(ways: Seq<(Dir, Place)>, ranks: Seq<Seq<Value>>, i: int)
    ensures
        !stood_before(ways, ranks, i, i),
{
    lemma_stands_order(ways, keys_of(ranks[i]), keys_of(ranks[i]), keys_of(ranks[i]));
}

/// The first of the values that count, in an order of their rows.
proof fn lemma_least(
    ways: Seq<(Dir, Place)>,
    ranks: Seq<Seq<Value>>,
    read: Seq<Value>,
    order: Seq<int>,
    count: spec_fn(Value) -> bool,
    some: int,
) -> (i: int)
    requires
        is_order(order, read.len()),
        forall|a: int, b: int|
            0 <= a < b < order.len() ==> !#[trigger] stood_before(ways, ranks, order[b], order[a]),
        0 <= some < read.len(),
        count(read[some]),
    ensures
        0 <= i < read.len(),
        count(read[i]),
        in_this_turn(read, order).filter(count).len() > 0,
        in_this_turn(read, order).filter(count)[0] == read[i],
        forall|j: int|
            0 <= j < read.len() && count(#[trigger] read[j]) ==> !stood_before(ways, ranks, j, i),
{
    hide(stood_before);
    let before = |a: int, b: int| stood_before(ways, ranks, a, b);
    assert forall|i: int| !#[trigger] before(i, i) by {
        lemma_not_before(ways, ranks, i);
    }
    let i = super::groups_told::lemma_first_counting(read, order, count, before);
    assert forall|j: int| 0 <= j < read.len() && count(#[trigger] read[j]) implies !stood_before(
        ways,
        ranks,
        j,
        i,
    ) by {
        assert(!before(j, i));
    }
    i
}

/// The last of them.
proof fn lemma_greatest(
    ways: Seq<(Dir, Place)>,
    ranks: Seq<Seq<Value>>,
    read: Seq<Value>,
    order: Seq<int>,
    count: spec_fn(Value) -> bool,
    some: int,
) -> (i: int)
    requires
        is_order(order, read.len()),
        forall|a: int, b: int|
            0 <= a < b < order.len() ==> !#[trigger] stood_before(ways, ranks, order[b], order[a]),
        0 <= some < read.len(),
        count(read[some]),
    ensures
        0 <= i < read.len(),
        count(read[i]),
        in_this_turn(read, order).filter(count).len() > 0,
        in_this_turn(read, order).filter(count).last() == read[i],
        forall|j: int|
            0 <= j < read.len() && count(#[trigger] read[j]) ==> !stood_before(ways, ranks, i, j),
{
    hide(stood_before);
    let every = in_this_turn(read, order);
    crate::told::lemma_is_order(order, read.len());
    assert(every.filter(count).len() > 0) by {
        assert(order.contains(some));
        let b = choose|b: int| 0 <= b < order.len() && order[b] == some;
        assert(every[b] == read[some]);
        every.lemma_filter_contains(count, b);
    }
    let at = lemma_last_of(every, count);
    let i = order[at];
    assert forall|j: int| 0 <= j < read.len() && count(#[trigger] read[j]) implies !stood_before(
        ways,
        ranks,
        i,
        j,
    ) by {
        assert(order.contains(j));
        let b = choose|b: int| 0 <= b < order.len() && order[b] == j;
        assert(every[b] == read[j]);
        assert(count(every[b]));
        assert(b <= at);
        if b < at {
            assert(!stood_before(ways, ranks, order[at], order[b]));
        } else {
            lemma_not_before(ways, ranks, i);
        }
    }
    i
}

/// What an aggregate that takes an end of the rows gives is that end.
proof fn lemma_ended(
    s: Hunted,
    ways: Seq<(Dir, Place)>,
    rows: Tuples,
    read_at: Seq<int>,
    spot: spec_fn(Record) -> Seq<Value>,
    read: Seq<Value>,
    order: Seq<int>,
    last: bool,
    m: means::Aggregate,
    w: World,
    v: Value,
)
    requires
        if last {
            m.agg is Last
        } else {
            m.agg is First
        },
        taken(w.env, m.skip_missing) == !second(s, "null-as-end"@),
        forall|j: int| 0 <= j < read_at.len() ==> 0 <= #[trigger] read_at[j] < rows.len(),
        read.len() == read_at.len(),
        turned_by(ways, rows, read_at, spot, order),
        v == picked_in(w.env, m, read, order),
    ensures
        end_of(
            s,
            ways,
            Seq::new(read_at.len(), |j: int| spot(rows[read_at[j]].row)),
            read,
            last,
            v,
        ),
{
    let ranks = Seq::new(read_at.len(), |j: int| spot(rows[read_at[j]].row));
    let every = in_this_turn(read, order);
    let count = |v: Value| counts(s, v);
    let there = |v: Value| !(v is Missing);
    let skip = !second(s, "null-as-end"@);
    let from = if skip {
        present(every)
    } else {
        every
    };
    assert(from == every.filter(count)) by {
        if skip {
            assert(there =~= count);
        } else {
            lemma_all_counted(every, count);
        }
    }
    assert(v == if from.len() == 0 {
        Value::Missing
    } else if !last {
        from[0]
    } else {
        from.last()
    });
    if exists|i: int| 0 <= i < read.len() && counts(s, #[trigger] read[i]) {
        let some = choose|i: int| 0 <= i < read.len() && counts(s, #[trigger] read[i]);
        assert(count(read[some]));
        assert forall|a: int, b: int| 0 <= a < b < order.len() implies !#[trigger] stood_before(
            ways,
            ranks,
            order[b],
            order[a],
        ) by {
            assert(0 <= order[a] < read_at.len() && 0 <= order[b] < read_at.len());
        }
        let i = if last {
            lemma_greatest(ways, ranks, read, order, count, some)
        } else {
            lemma_least(ways, ranks, read, order, count, some)
        };
        assert(0 <= i < read.len() && counts(s, read[i]) && v == read[i]);
        assert forall|j: int| 0 <= j < read.len() && counts(s, #[trigger] read[j]) implies !(
        if last {
            precedes(ways, ranks[i], ranks[j])
        } else {
            precedes(ways, ranks[j], ranks[i])
        }) by {
            assert(count(read[j]));
        }
    } else {
        assert(every.filter(count).len() == 0) by {
            if every.filter(count).len() > 0 {
                let u = every.filter(count)[0];
                every.lemma_filter_pred(count, 0);
                every.lemma_filter_contains_rev(count, u);
                let b = choose|b: int| 0 <= b < every.len() && every[b] == u;
                crate::told::lemma_is_order(order, read.len());
                assert(every[b] == read[order[b]]);
            }
        }
    }
}

/// A filter of which all pass keeps them all.
proof fn lemma_all_counted(of: Seq<Value>, f: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] f(v),
    ensures
        of.filter(f) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_all_counted(of.drop_last(), f);
        assert(f(of.last()));
        assert(of.drop_last().push(of.last()) =~= of);
    } else {
        assert(of.filter(f) =~= of);
    }
}

} // verus!
