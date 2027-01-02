//! What `min_by` and `max_by` come to: the draft is read as the first value in the order of the
//! second argument, of the rows that have both, and that is what [`drafted`] says.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Scope, Site, Table as Tuples, is_order, taken};
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Key, Order as Stood, Record, Text, Value, key, keys, lemma_one_is_the_same_key, one, value_at,
};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::agg_numbers_told::{is_draft, lemma_where};
use super::agg_picked_told::{lemma_picked, picked_in, picks, turned_by};
use super::agg_told::{rows_read, values_read};
use super::flows::{
    self, Knows, carries, flow_of, found_at, gives_kept, hunted, hunting, names_of, nth_name, plain,
};
use super::group_told::{
    aggs_named, aggs_say, all_set, always_gives, conditions_are, drafted, gave, gave_at, has_set,
    is_kept, pushes, read_off, read_rows, says_agg, says_written,
};
use super::meaning::groups::{allowed, as_it_is, by_of, copied_at, gives, has_both, in_this_turn};
use super::meaning::{Hunted, cell, second};
use super::order_told::asked_ways;
use super::said_told::{any_row, copied, lemma_read, met};
use super::{Making, meaning};
use crate::form::{Agg, Aggregate, Order, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_agg_plain, lemma_aggregate_says, lemma_order,
    lemma_order_key, says_aggregate, says_order,
};
use crate::made::{lemma_absent, lemma_there, says, says_term};
use crate::tested::lemma_there_if_empty_tells;
use crate::told::groups::are_rows;
use crate::told::plans::ground;
use crate::told::rows::{directions, lemma_stands_order, stands};
use crate::told::{true_when, worth};

verus! {

// ---- What the aggregate gives
/// Whether a row meets the conditions and has a value of both arguments.
pub open spec fn met_both(
    s: Hunted,
    when: Seq<Part>,
    found: Seq<Value>,
    x: Part,
    y: Part,
) -> spec_fn(Record) -> bool {
    |row: Record|
        met(s, when, found)(row) && !(copied(s, found, x)(row) is Missing) && !(copied(s, found, y)(
            row,
        ) is Missing)
}

/// What a row stands by: the second argument.
pub open spec fn by_rank(s: Hunted, found: Seq<Value>, y: Part) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| seq![copied(s, found, y)(row)]
}

/// Which of two values that are there stands first, by their order alone.
proof fn lemma_two(dir: Dir, place: Place, a: Value, b: Value)
    requires
        super::meaning::groups::is_sized(one(a)),
        super::meaning::groups::is_sized(one(b)),
    ensures
        stands(seq![(dir, place)], as_keys(seq![a]), as_keys(seq![b]), 1) == if dir is Desc {
            opentide_semantics::value::turned(keys(key(one(a)), key(one(b))))
        } else {
            keys(key(one(a)), key(one(b)))
        },
{
    lemma_one_is_the_same_key(a);
    lemma_one_is_the_same_key(b);
    let by = seq![(dir, place)];
    let (ka, kb) = (as_keys(seq![a]), as_keys(seq![b]));
    assert(ka[0] == key(a) && kb[0] == key(b));
    assert(!(key(one(a)) is Missing) && !(key(one(b)) is Missing));
    reveal_with_fuel(stands, 2);
}

/// The first value in the order of the second argument is the one that the query asks for.
#[verifier::spinoff_prover]
proof fn lemma_by(
    w: World,
    s: Hunted,
    m: means::Aggregate,
    when: Seq<Part>,
    found: Seq<Value>,
    x: Part,
    y: Part,
    least: bool,
    place: Place,
    rows: Tuples,
    members: Seq<int>,
    order: Seq<int>,
    v: Value,
)
    requires
        m.agg is First,
        taken(w.env, m.skip_missing),
        are_rows(members, rows.len()),
        turned_by(
            seq![
                (
                    if least {
                        Dir::Asc
                    } else {
                        Dir::Desc
                    },
                    place,
                ),
            ],
            rows,
            rows_read(rows, members, met_both(s, when, found, x, y)),
            by_rank(s, found, y),
            order,
        ),
        v == picked_in(
            w.env,
            m,
            values_read(
                rows,
                rows_read(rows, members, met_both(s, when, found, x, y)),
                copied(s, found, x),
            ),
            order,
        ),
    ensures
        ({
            let read = rows_read(rows, members, met(s, when, found));
            by_of(
                values_read(rows, read, copied(s, found, x)),
                Seq::new(read.len(), |j: int| copied(s, found, y)(rows[read[j]].row)),
                !least,
                v,
            )
        }),
{
    let (val, by) = (copied(s, found, x), copied(s, found, y));
    let (few, all) = (met_both(s, when, found, x, y), met(s, when, found));
    let (some, read) = (rows_read(rows, members, few), rows_read(rows, members, all));
    let (mine, theirs) = (values_read(rows, some, val), values_read(rows, read, val));
    let seconds = Seq::new(read.len(), |j: int| by(rows[read[j]].row));
    let dir = if least {
        Dir::Asc
    } else {
        Dir::Desc
    };
    let ways = seq![(dir, place)];
    let spot = by_rank(s, found, y);
    let fa = |i: int| few(rows[i].row);
    let fb = |i: int| all(rows[i].row);
    let there = |v: Value| !(v is Missing);
    let stood = |a: int, b: int|
        stands(ways, as_keys(spot(rows[some[a]].row)), as_keys(spot(rows[some[b]].row)), 1);
    let before = |a: int, b: int| a != b && stood(a, b) is Before;
    let every = in_this_turn(mine, order);
    assert(present(every) == every.filter(there));
    // Each row that counts is one of the few, and the other way round.
    assert forall|j: int|
        0 <= j < read.len() && has_both(#[trigger] theirs[j], seconds[j]) implies exists|i: int|
        0 <= i < some.len() && some[i] == read[j] && there(#[trigger] mine[i]) by {
        let r = read[j];
        members.lemma_filter_contains_rev(fb, r);
        members.lemma_filter_pred(fb, j);
        let c = choose|c: int| 0 <= c < members.len() && members[c] == r;
        assert(fa(r));
        members.lemma_filter_contains(fa, c);
        let i = choose|i: int| 0 <= i < some.len() && some[i] == r;
        assert(mine[i] == theirs[j]);
    }
    assert forall|i: int| 0 <= i < some.len() && there(#[trigger] mine[i]) implies exists|j: int|
        0 <= j < read.len() && read[j] == some[i] && has_both(#[trigger] theirs[j], seconds[j])
            && theirs[j] == mine[i] by {
        let r = some[i];
        assert(some.contains(r));
        members.lemma_filter_contains_rev(fa, r);
        members.lemma_filter_pred(fa, i);
        let c = choose|c: int| 0 <= c < members.len() && members[c] == r;
        assert(fb(r));
        members.lemma_filter_contains(fb, c);
        let j = choose|j: int| 0 <= j < read.len() && read[j] == r;
        assert(theirs[j] == mine[i]);
        assert(seconds[j] == by(rows[r].row));
    }
    if exists|i: int| 0 <= i < mine.len() && there(#[trigger] mine[i]) {
        assert forall|a: int, b: int| 0 <= a < b < order.len() implies !#[trigger] before(
            order[b],
            order[a],
        ) by {}
        let i = super::groups_told::lemma_first_counting(mine, order, there, before);
        assert(v == mine[i]);
        let j = choose|j: int|
            0 <= j < read.len() && read[j] == some[i] && has_both(#[trigger] theirs[j], seconds[j])
                && theirs[j] == mine[i];
        assert forall|o: int|
            0 <= o < theirs.len() && has_both(#[trigger] theirs[o], seconds[o])
                && super::meaning::groups::all_sized(theirs, seconds) implies keys(
            key(one(seconds[o])),
            key(one(seconds[j])),
        ) != if !least {
            Stood::After
        } else {
            Stood::Before
        } by {
            let p = choose|p: int|
                0 <= p < some.len() && some[p] == read[o] && there(#[trigger] mine[p]);
            assert(!before(p, i));
            let (kp, ki) = (as_keys(spot(rows[some[p]].row)), as_keys(spot(rows[some[i]].row)));
            lemma_stands_order(ways, kp, kp, kp);
            assert(!(stood(p, i) is Before));
            assert(spot(rows[some[p]].row) =~= seq![seconds[o]]);
            assert(spot(rows[some[i]].row) =~= seq![seconds[j]]);
            lemma_two(dir, place, seconds[o], seconds[j]);
        }
        assert(has_both(theirs[j], seconds[j]));
    } else {
        assert(every.filter(there).len() == 0) by {
            if every.filter(there).len() > 0 {
                let u = every.filter(there)[0];
                every.lemma_filter_pred(there, 0);
                every.lemma_filter_contains_rev(there, u);
                let b = choose|b: int| 0 <= b < every.len() && every[b] == u;
                crate::told::lemma_is_order(order, mine.len());
                assert(every[b] == mine[order[b]]);
            }
        }
        assert(v is Missing);
    }
}

/// The value of the row with the least, or the greatest, second argument.
#[verifier::spinoff_prover]
proof fn lemma_said_by(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    m: means::Aggregate,
    at: Seq<means::OrderKey>,
    x: Part,
    y: Part,
    least: bool,
    place: Place,
    by: Term,
    n: nat,
    set: Seq<(String, Term)>,
)
    requires
        of.gives == if least {
            Gives::MinBy(x, y)
        } else {
            Gives::MaxBy(x, y)
        },
        m.name == of.column@,
        m.agg is First,
        taken(w.env, m.skip_missing),
        directions(w.env, at) == seq![
            (
                if least {
                    Dir::Asc
                } else {
                    Dir::Desc
                },
                place,
            ),
        ],
        picks(
            w,
            m,
            at,
            copied(s, found, x),
            met_both(s, of.when@, found, x, y),
            set_rank(n),
            |row: Record| has_set(w, set, row),
        ),
        set_aside(set, by, n),
        forall|here: Scope|
            plain(here) ==> #[trigger] worth(w, by, here, copied(s, found, y)(here.row)),
    ensures
        says_agg(w, s, k, of, found, set, seq![m], None),
{
    let ms = seq![m];
    let val = copied(s, found, x);
    let only = met_both(s, of.when@, found, x, y);
    let spot = set_rank(n);
    let good = |row: Record| has_set(w, set, row);
    assert forall|rows: Tuples, i: int|
        0 <= i < ms.len() && all_set(w, set, rows) implies #[trigger] always_gives(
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
            lemma_picked(w, m, at, rows, members, turn, here, val, only, spot, good);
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
        assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
        let (turn, here) = choose|turn: Site, here: Scope| #[trigger]
            gave_at(w, ms[0], rows, members, turn, here, v);
        let order = lemma_picked(w, m, at, rows, members, turn, here, val, only, spot, good);
        lemma_read(s, k, of.when@, found, rows, members, x);
        lemma_turned_alike(
            w,
            set,
            by,
            n,
            copied(s, found, y),
            directions(w.env, at),
            rows,
            members,
            only,
            order,
        );
        lemma_by(w, s, m, of.when@, found, x, y, least, place, rows, members, order, v);
        let f = flow_of(s, k, rows);
        let read = rows_read(rows, members, met(s, of.when@, found));
        assert(as_it_is(s, found, f, read, y) =~= Seq::new(
            read.len(),
            |j: int| copied(s, found, y)(rows[read[j]].row),
        ));
        assert(super::group_told::becomes(w, None, of.column@, row, v));
    }
}

/// Rows that stand by the column stand by the second argument.
#[verifier::spinoff_prover]
proof fn lemma_turned_alike(
    w: World,
    set: Seq<(String, Term)>,
    by: Term,
    n: nat,
    other: spec_fn(Record) -> Value,
    ways: Seq<(Dir, Place)>,
    rows: Tuples,
    members: Seq<int>,
    only: spec_fn(Record) -> bool,
    turn: Seq<int>,
)
    requires
        set_aside(set, by, n),
        all_set(w, set, rows),
        are_rows(members, rows.len()),
        forall|here: Scope| plain(here) ==> #[trigger] worth(w, by, here, other(here.row)),
        turned_by(ways, rows, rows_read(rows, members, only), set_rank(n), turn),
    ensures
        turned_by(ways, rows, rows_read(rows, members, only), |row: Record| seq![other(row)], turn),
{
    hide(stands);
    let of = rows_read(rows, members, only);
    let spot = |row: Record| seq![other(row)];
    super::agg_picked_told::lemma_rows_read(rows, members, only);
    assert forall|a: int| 0 <= a < turn.len() implies as_keys(
        #[trigger] set_rank(n)(rows[of[turn[a]]].row),
    ) == as_keys(spot(rows[of[turn[a]]].row)) by {
        let i = of[turn[a]];
        assert(0 <= turn[a] < of.len());
        assert(0 <= i < rows.len());
        assert(has_set(w, set, rows[i].row));
        lemma_held(w, set, by, n, other, rows[i].row);
    }
    assert forall|a: int, b: int| 0 <= a < b < turn.len() implies !(stands(
        ways,
        as_keys(spot(rows[of[#[trigger] turn[b]]].row)),
        as_keys(spot(rows[of[#[trigger] turn[a]]].row)),
        ways.len(),
    ) is Before) by {
        assert(as_keys(set_rank(n)(rows[of[turn[a]]].row)) == as_keys(spot(rows[of[turn[a]]].row)));
        assert(as_keys(set_rank(n)(rows[of[turn[b]]].row)) == as_keys(spot(rows[of[turn[b]]].row)));
    }
}

// ---- What the draft is read as
/// The first value in an order, which passes over what is missing.
#[verifier::spinoff_prover]
proof fn lemma_first_reads(
    j: formal::Json,
    name: Text,
    value: Term,
    of: Agg,
    order: formal::Json,
    conditions: Seq<Predicate>,
    m: means::Aggregate,
)
    requires
        of matches Agg::First(v, c) && v == value && c.formal() == order,
        is_draft(j, name, of, conditions),
        says_aggregate(j, m),
    ensures
        m.name == name,
        !m.each,
        m.estimate is None,
        m.agg is First,
        m.of matches Some(x) && says_term(value.formal(), x),
        m.order matches Some(o) && says_order(order, o),
        m.skip_missing == means::Choice::Set(true),
        match get(j, "where"@) {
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
    assert(get(j, "name"@) == get(aggregate_json(name, of), "name"@));
    assert(get(j, "agg"@) == get(aggregate_json(name, of), "agg"@));
    assert(get(j, "of"@) == get(aggregate_json(name, of), "of"@));
    assert(get(j, "order"@) == get(aggregate_json(name, of), "order"@));
    assert(get(j, "max"@) == get(aggregate_json(name, of), "max"@));
    assert(get(j, "estimate"@) == get(aggregate_json(name, of), "estimate"@));
    assert(get(j, "elements"@) == get(aggregate_json(name, of), "elements"@));
    assert(get(j, "skip_missing"@) == get(aggregate_json(name, of), "skip_missing"@));
    assert(!has_key(j, "elements"@));
    lemma_agg_plain(j, m.agg, of.says().0);
    assert(of.says().0 == "first"@);
}

/// Whether a predicate says that a term has a value, an empty list being one.
pub open spec fn says_there(p: Predicate, of: Term) -> bool {
    forall|q: means::Predicate| #[trigger]
        says(p.formal(), q) ==> (q matches means::Predicate::Present(x, empty) && says_term(
            of.formal(),
            x,
        ) && empty == means::Choice::Set(true))
}

/// Then it is true where the term is worth something.
proof fn lemma_says_there(w: World, p: Predicate, of: Term, here: Scope, v: Value)
    requires
        says_there(p, of),
        worth(w, of, here, v),
    ensures
        true_when(w, p, here, !(v is Missing)),
{
    assert forall|q: means::Predicate| #[trigger] says(p.formal(), q) implies crate::told::tells(
        w,
        q,
        here,
        !(v is Missing),
    ) by {
        lemma_there_if_empty_tells(w, q->Present_0, here, v);
    }
}

/// The conditions of `min_by` and `max_by` are read as the rows that meet those of the query and
/// have both values.
#[verifier::spinoff_prover]
proof fn lemma_both_read(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    agg: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    y: Part,
    value: Term,
    by: Term,
    conditions: Seq<Predicate>,
    first: Predicate,
    then: Predicate,
    j: formal::Json,
    m: means::Aggregate,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, agg.when@),
        says_there(first, value),
        says_there(then, by),
        forall|here: Scope|
            plain(here) ==> #[trigger] worth(
                w,
                value,
                here,
                copied(hunted(ground(w), hunting(me)), found, x)(here.row),
            ),
        forall|here: Scope|
            plain(here) ==> #[trigger] worth(
                w,
                by,
                here,
                copied(hunted(ground(w), hunting(me)), found, y)(here.row),
            ),
        super::agg_numbers_told::where_is(j, conditions.push(first).push(then)),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
    ensures
        ({
            let only = met_both(hunted(ground(w), hunting(me)), agg.when@, found, x, y);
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
    let all = conditions.push(first).push(then);
    let val = copied(s, found, x);
    let other = copied(s, found, y);
    let only = met_both(s, agg.when@, found, x, y);
    let size = conditions.len() as int;
    let hold = |i: int, row: Record|
        if i < size {
            super::super::meaning::holds(meaning::on(s, row, found), agg.when@[i], false)
        } else if i == size {
            !(val(row) is Missing)
        } else {
            !(other(row) is Missing)
        };
    assert forall|i: int, here: Scope|
        0 <= i < all.len() && plain(here) && any_row()(here.row) implies #[trigger] true_when(
        w,
        all[i],
        here,
        hold(i, here.row),
    ) by {
        assert(worth(w, value, here, val(here.row)));
        if i < size {
            assert(all[i] == conditions[i]);
            assert(flows::meets(me, terms, conditions[i], agg.when@[i], false));
            assert(true_when(
                w,
                conditions[i],
                here,
                super::super::meaning::holds(
                    meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                    agg.when@[i],
                    false,
                ),
            ));
        } else if i == size {
            lemma_says_there(w, first, value, here, val(here.row));
        } else {
            lemma_says_there(w, then, by, here, other(here.row));
        }
    }
    assert forall|row: Record| #[trigger]
        only(row) <==> forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) by {
        if only(row) {
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] hold(i, row) by {
                if i < size {
                    assert(met(s, agg.when@, found)(row));
                    assert(super::super::meaning::holds(
                        meaning::on(s, row, found),
                        agg.when@[i],
                        false,
                    ));
                }
            }
        }
        if forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) {
            assert(hold(size, row) && hold(size + 1, row));
            assert forall|i: int| 0 <= i < agg.when@.len() implies super::super::meaning::holds(
                meaning::on(s, row, found),
                #[trigger] agg.when@[i],
                false,
            ) by {
                assert(hold(i, row));
            }
            assert(met(s, agg.when@, found)(row));
        }
    }
    lemma_where(w, j, all, m, hold, any_row(), only);
}

/// The value that is copied and the value that orders are worth what the query's parts are.
#[verifier::spinoff_prover]
proof fn lemma_copied_worth(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    found: Seq<Value>,
    x: Part,
    value: Term,
)
    requires
        gives_kept(me, terms, value, x),
        carries(w, names_of(me)),
        found_at(w, terms, found),
    ensures
        forall|here: Scope|
            plain(here) ==> #[trigger] worth(
                w,
                value,
                here,
                copied(hunted(ground(w), hunting(me)), found, x)(here.row),
            ),
{
    let s = hunted(ground(w), hunting(me));
    let val = copied(s, found, x);
    assert forall|here: Scope| plain(here) implies #[trigger] worth(
        w,
        value,
        here,
        val(here.row),
    ) by {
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
}

/// What a row stands by: the column that holds the second argument.
pub open spec fn set_rank(n: nat) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| seq![one(cell(row, nth_name("$value"@, n)))]
}

/// Whether the second argument is set in a column before the node.
pub open spec fn set_aside(set: Seq<(String, Term)>, by: Term, n: nat) -> bool {
    set.len() == 1 && set[0].1 == by && set[0].0@ == nth_name("$value"@, n)
}

/// The column holds the second argument.
proof fn lemma_held(
    w: World,
    set: Seq<(String, Term)>,
    by: Term,
    n: nat,
    other: spec_fn(Record) -> Value,
    row: Record,
)
    requires
        set_aside(set, by, n),
        has_set(w, set, row),
        forall|here: Scope| plain(here) ==> #[trigger] worth(w, by, here, other(here.row)),
    ensures
        as_keys(set_rank(n)(row)) == as_keys(seq![other(row)]),
{
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    let column = nth_name("$value"@, n);
    assert(plain(here));
    assert(super::group_told::is_read(set[0].1));
    assert(worth(w, set[0].1, here, value_at(row, set[0].0@)));
    assert(worth(w, by, here, other(row)));
    super::agg_numbers_told::lemma_fed_row(w, by, row, n, other(row));
    let held = one(cell(row, column));
    lemma_one_is_the_same_key(held);
    lemma_one_is_the_same_key(other(row));
    assert(as_keys(seq![held]) =~= as_keys(seq![other(row)]));
}

/// The order of that aggregate is read as one key, the column.
#[verifier::spinoff_prover]
proof fn lemma_by_keys(
    w: World,
    me: Making<'_, '_>,
    n: nat,
    least: bool,
    read: Term,
    order: Order,
    o: means::Choice<Seq<means::OrderKey>>,
)
    requires
        super::order_told::reads_column(read, nth_name("$value"@, n)),
        order.0@.len() == 1,
        order.0@[0].0 == read,
        forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
            #![trigger carries(w, names_of(me)), says_order(order.formal(), o)]
            carries(w, names_of(me)) && says_order(order.formal(), o) ==> (
            o matches means::Choice::Set(at) && directions(w.env, at) == asked_ways(
                hunted(ground(w), hunting(me)),
                seq![
                    (
                        read,
                        if least {
                            Dir::Asc
                        } else {
                            Dir::Desc
                        },
                    ),
                ],
            )),
        carries(w, names_of(me)),
        says_order(order.formal(), o),
    ensures
        o matches means::Choice::Set(at) && at.len() == 1 && directions(w.env, at) == seq![
            (
                if least {
                    Dir::Asc
                } else {
                    Dir::Desc
                },
                super::meaning::rows::null_place(
                    hunted(ground(w), hunting(me)),
                    if least {
                        Dir::Asc
                    } else {
                        Dir::Desc
                    },
                ),
            ),
        ],
        forall|here: Scope, i: int|
            0 <= i < o->Set_0.len() ==> #[trigger] crate::told::gives(
                w,
                o->Set_0[i].by,
                here,
                set_rank(n)(here.row)[i],
            ),
{
    let s = hunted(ground(w), hunting(me));
    lemma_order(order, o);
    let at = o->Set_0;
    let dir = if least {
        Dir::Asc
    } else {
        Dir::Desc
    };
    let place = super::meaning::rows::null_place(s, dir);
    assert(asked_ways(s, seq![(read, dir)]) =~= seq![(dir, place)]);
    assert forall|here: Scope, i: int| 0 <= i < at.len() implies #[trigger] crate::told::gives(
        w,
        at[i].by,
        here,
        set_rank(n)(here.row)[i],
    ) by {
        lemma_order_key(order.0@[i], at[i]);
        assert(worth(w, read, here, one(cell(here.row, nth_name("$value"@, n)))));
    }
}

/// One reading of that aggregate says what is asked.
#[verifier::spinoff_prover]
proof fn lemma_one_by(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    y: Part,
    least: bool,
    value: Term,
    by: Term,
    read: Term,
    n: nat,
    set: Seq<(String, Term)>,
    order: Order,
    of: Agg,
    conditions: Seq<Predicate>,
    first: Predicate,
    then: Predicate,
    j: formal::Json,
    m: means::Aggregate,
)
    requires
        agg.gives == if least {
            Gives::MinBy(x, y)
        } else {
            Gives::MaxBy(x, y)
        },
        conditions_are(me, terms, conditions, agg.when@),
        gives_kept(me, terms, value, x),
        gives_kept(me, terms, by, y),
        says_there(first, value),
        says_there(then, by),
        order.0@.len() == 1,
        order.0@[0].0 == read,
        super::order_told::reads_column(read, nth_name("$value"@, n)),
        set_aside(set, by, n),
        forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
            #![trigger carries(w, names_of(me)), says_order(order.formal(), o)]
            carries(w, names_of(me)) && says_order(order.formal(), o) ==> (
            o matches means::Choice::Set(at) && directions(w.env, at) == asked_ways(
                hunted(ground(w), hunting(me)),
                seq![
                    (
                        read,
                        if least {
                            Dir::Asc
                        } else {
                            Dir::Desc
                        },
                    ),
                ],
            )),
        of matches Agg::First(v, c) && v == value && c.formal() == order.formal(),
        is_draft(j, agg.column@, of, conditions.push(first).push(then)),
        says_aggregate(j, m),
        carries(w, names_of(me)),
        found_at(w, terms, found),
    ensures
        m.name == agg.column@,
        says_agg(w, hunted(ground(w), hunting(me)), k, agg, found, set, seq![m], None),
{
    hide(picks);
    hide(says_agg);
    hide(says_there);
    hide(conditions_are);
    hide(gives_kept);
    let all = conditions.push(first).push(then);
    let s = hunted(ground(w), hunting(me));
    lemma_first_reads(j, agg.column@, value, of, order.formal(), all, m);
    let o = m.order->Some_0;
    lemma_by_keys(w, me, n, least, read, order, o);
    let at = o->Set_0;
    let dir = if least {
        Dir::Asc
    } else {
        Dir::Desc
    };
    let place = super::meaning::rows::null_place(s, dir);
    let val = copied(s, found, x);
    let other = copied(s, found, y);
    let only = met_both(s, agg.when@, found, x, y);
    let spot = set_rank(n);
    let good = |row: Record| has_set(w, set, row);
    lemma_copied_worth(w, me, terms, found, x, value);
    lemma_copied_worth(w, me, terms, found, y, by);
    lemma_both_read(w, me, terms, agg, found, x, y, value, by, conditions, first, then, j, m);
    let e = m.of->Some_0;
    assert forall|here: Scope| plain(here) && good(here.row) implies #[trigger] crate::told::gives(
        w,
        e,
        here,
        val(here.row),
    ) by {
        assert(worth(w, value, here, val(here.row)));
    }
    assert(picks(w, m, at, val, only, spot, good)) by {
        reveal(picks);
        assert forall|here: Scope, v: Value, i: int|
            plain(here) && good(here.row) && 0 <= i
                < at.len() implies #[trigger] crate::told::gives(
            w,
            at[i].by,
            here.element(0, "value"@, v),
            spot(here.row)[i],
        ) by {
            let there = here.element(0, "value"@, v);
            assert(there.row == here.row);
            assert(crate::told::gives(w, o->Set_0[i].by, there, set_rank(n)(there.row)[i]));
        }
        if m.condition is Some {
            let c = m.condition->Some_0;
            assert forall|here: Scope|
                plain(here) && good(here.row) implies #[trigger] crate::told::tells(
                w,
                c,
                here,
                only(here.row),
            ) by {
                assert(any_row()(here.row));
            }
        }
        assert(m.condition is None ==> forall|row: Record| good(row) ==> #[trigger] only(row)) by {
            if m.condition is None {
                assert forall|row: Record| good(row) implies #[trigger] only(row) by {
                    assert(any_row()(row));
                }
            }
        }
    }
    lemma_said_by(w, s, k, agg, found, m, at, x, y, least, place, by, n, set);
}

/// The one aggregate that `min_by` or `max_by` puts is what [`drafted`] says.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_pushes_by(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    y: Part,
    least: bool,
    value: Term,
    by: Term,
    read: Term,
    set: Seq<(String, Term)>,
    order: Order,
    of: Agg,
    conditions: Seq<Predicate>,
    first: Predicate,
    then: Predicate,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        agg.gives == if least {
            Gives::MinBy(x, y)
        } else {
            Gives::MaxBy(x, y)
        },
        conditions_are(me, terms, conditions, agg.when@),
        gives_kept(me, terms, value, x),
        gives_kept(me, terms, by, y),
        flows::reads_written(y),
        says_there(first, value),
        says_there(then, by),
        order.0@.len() == 1,
        order.0@[0].0 == read,
        super::order_told::reads_column(read, nth_name("$value"@, n)),
        set_aside(set, by, n),
        forall|w: World, o: means::Choice<Seq<means::OrderKey>>|
            #![trigger carries(w, names_of(me)), says_order(order.formal(), o)]
            carries(w, names_of(me)) && says_order(order.formal(), o) ==> (
            o matches means::Choice::Set(at) && directions(w.env, at) == asked_ways(
                hunted(ground(w), hunting(me)),
                seq![
                    (
                        read,
                        if least {
                            Dir::Asc
                        } else {
                            Dir::Desc
                        },
                    ),
                ],
            )),
        of matches Agg::First(v, c) && v == value && c.formal() == order.formal(),
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        is_draft(after.last().formal(), agg.column@, of, conditions.push(first).push(then)),
    ensures
        pushes(me, terms, k, agg, n, set, before, after, None),
{
    let tail = after.skip(before.len() as int);
    let j = after.last().formal();
    let all = conditions.push(first).push(then);
    assert(tail =~= seq![after.last()]);
    assert(says_written(names_of(me), hunting(me), terms, by)) by {
        assert(is_kept(names_of(me), hunting(me), terms, by, y));
    }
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
        &&& says_agg(w, hunted(ground(w), hunting(me)), k, agg, found, set, ms, None)
    } by {
        let m = ms[0];
        assert(says_aggregate(tail[0].formal(), m));
        lemma_one_by(
            w,
            me,
            terms,
            k,
            found,
            agg,
            x,
            y,
            least,
            value,
            by,
            read,
            n,
            set,
            order,
            of,
            conditions,
            first,
            then,
            j,
            m,
        );
        assert(ms =~= seq![m]);
        assert(aggs_named(ms) =~= seq![agg.column@]);
        assert(aggs_named(ms)[0] == agg.column@);
    }
    assert(drafted(names_of(me), hunting(me), terms, k, agg, n, set, tail, None));
}

} // verus!
