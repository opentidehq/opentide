//! What `estimate_distinct` comes to: the draft counts the different values, a second aggregate the
//! rows without one, and the term after them adds 1 where there is such a row.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Scope, Site, Table as Tuples};
use opentide_semantics::function::{different, present};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

use super::super::kind::Kind;
use super::super::meaning::{core, holds, kind_of};
use super::Making;
use super::agg_numbers_told::{
    counted_above, is_draft, lemma_cell_one, lemma_draft_reads, lemma_fed_set, lemma_not_put,
    lemma_where, not_put, where_is,
};
use super::agg_told::{lemma_gave, reads, rows_read, said_in, says_of, values_read};
use super::ends_told::lemma_read_where;
use super::flows::{
    self, Knows, carries, flow_of, found_at, gives_value, hunted, hunting, names_of, nth_name,
    plain,
};
use super::group_told::{
    aggs_named, aggs_say, all_set, always_gives, becomes, conditions_are, drafted, gave, has_set,
    own_column, pushes, read_off, read_rows, says_agg,
};
use super::meaning::groups::{
    computed_at, estimated_at, gives, in_this_turn, is_estimate, with_null,
};
use super::meaning::{Hunted, cell, on};
use super::numbers_told::{lemma_read_settled, lemma_some_left};
use super::said_told::{any_row, lemma_read, met, reckoned};
use crate::form::{Agg, Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_agg_plain, lemma_aggregate_says, says_aggregate,
};
use crate::made::{dressed, lemma_absent, lemma_dressed, lemma_there, says, says_term};
use crate::tested::lemma_there_if_empty_tells;
use crate::told::groups::are_rows;
use crate::told::plans::ground;
use crate::told::{lemma_not_tells, true_when, worth};

verus! {

// ---- The value
/// Whether a term is worth the value of a part, a list of one being its element, on each row that has
/// the columns set.
pub(in crate::s1ql) open spec fn settles(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    t: Term,
    x: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && has_set(w, set, here.row) && #[trigger] found_at(
            w,
            terms,
            found,
        ) ==> #[trigger] worth(
            w,
            t,
            here,
            one(reckoned(hunted(ground(w), hunting(me)), found, x)(here.row)),
        )
}

/// The value of a field or of a column does, and so does a read of the column that holds any other.
pub(in crate::s1ql) proof fn lemma_settles(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    value: Term,
    t: Term,
    x: Part,
    n: nat,
)
    requires
        gives_value(me, terms, value, x),
        (t == value && set.len() == 0 && (x.says is Field || x.says is Column) && kind_of(x)
            != Some(Kind::Time)) || {
            &&& set.len() == 1
            &&& set[0].1 == value
            &&& set[0].0@ == nth_name("$value"@, n)
            &&& super::order_told::reads_column(t, nth_name("$value"@, n))
        },
    ensures
        settles(me, terms, set, t, x),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && has_set(w, set, here.row) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] worth(
        w,
        t,
        here,
        one(reckoned(hunted(ground(w), hunting(me)), found, x)(here.row)),
    ) by {
        let s = hunted(ground(w), hunting(me));
        let g = reckoned(s, found, x);
        assert forall|there: Scope| plain(there) implies #[trigger] worth(
            w,
            value,
            there,
            g(there.row),
        ) by {
            assert(worth(
                w,
                value,
                there,
                super::super::meaning::value(
                    on(hunted(ground(w), hunting(me)), there.row, found),
                    x,
                ),
            ));
        }
        if set.len() == 0 {
            lemma_read_settled(s, x, found, true, here.row);
            assert(one(g(here.row)) == g(here.row));
            assert(worth(w, value, here, g(here.row)));
        } else {
            let column = nth_name("$value"@, n);
            lemma_fed_set(w, set, value, t, g, n);
            let f = |row: Record| one(cell(row, column));
            assert(one(f(here.row)) == one(g(here.row)));
            opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
            assert(worth(w, t, here, one(cell(here.row, column))));
        }
    }
}

// ---- The predicate
/// Whether a predicate says that a term has no value, an empty list being one.
pub open spec fn says_nothing(p: Predicate, of: Term) -> bool {
    forall|w: World, here: Scope, v: Value|
        #![trigger worth(w, of, here, v), true_when(w, p, here, v is Missing)]
        worth(w, of, here, v) ==> true_when(w, p, here, v is Missing)
}

/// The same condition once more is met by the same rows.
pub(in crate::s1ql) proof fn lemma_meets_again(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    one: Predicate,
    again: Predicate,
    of: Part,
)
    requires
        flows::meets(me, terms, one, of, false),
        again.formal() == one.formal(),
    ensures
        flows::meets(me, terms, again, of, false),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] true_when(
        w,
        again,
        here,
        holds(on(hunted(ground(w), hunting(me)), here.row, found), of, false),
    ) by {
        assert(true_when(
            w,
            one,
            here,
            holds(on(hunted(ground(w), hunting(me)), here.row, found), of, false),
        ));
    }
}

/// `not` of the settled test for a value does.
pub proof fn lemma_says_nothing(
    of: Term,
    there: Predicate,
    placed: Predicate,
    settled: Predicate,
    set: Predicate,
    turned: Predicate,
    r: Predicate,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(true)),
        dressed(placed.formal(), there.formal()),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                placed.formal(),
                *q,
            )),
        dressed(set.formal(), settled.formal()),
        forall|p: means::Predicate| #[trigger]
            says(turned.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                set.formal(),
                *q,
            )),
        dressed(r.formal(), turned.formal()),
    ensures
        says_nothing(r, of),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger worth(w, of, here, v), true_when(w, r, here, v is Missing)]
        worth(w, of, here, v) implies true_when(w, r, here, v is Missing) by {
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies crate::told::tells(w, p, here, v is Missing) by {
            lemma_dressed(r.formal(), turned.formal(), p);
            let q = *p->Not_0;
            lemma_dressed(set.formal(), settled.formal(), q);
            let t = *q->Settle_0;
            lemma_dressed(placed.formal(), there.formal(), t);
            lemma_there_if_empty_tells(w, t->Present_0, here, v);
            lemma_not_tells(w, t, here, !(v is Missing));
            assert(p == means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(t)))));
        }
    }
}

// ---- The estimate
/// Whether a draft is an estimate of how many different values the term has on the rows that meet the
/// conditions.
pub open spec fn is_estimated(
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
) -> bool {
    &&& j is Object
    &&& forall|k: Text|
        not_put(k) && k != "estimate"@ ==> #[trigger] get(j, k) == get(aggregate_json(name, of), k)
    &&& get(j, "empty"@) is None
    &&& get(j, "estimate"@) is Some
    &&& where_is(j, conditions)
}

/// A draft with what is said of its estimate is one, wherever it is written.
pub proof fn lemma_estimated(
    bare: formal::Json,
    says: formal::Json,
    whole: formal::Json,
    r: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
)
    requires
        is_draft(bare, name, of, conditions),
        !(of is Sum),
        crate::made::put_in(bare, "estimate"@, says, whole),
        dressed(r, whole),
    ensures
        is_estimated(r, name, of, conditions),
{
    lemma_not_put();
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("where");
    reveal_strlit("empty");
    reveal_strlit("estimate");
    assert("empty"@.len() == 5 && "where"@.len() == 5 && "estimate"@.len() == 8);
    assert("at"@.len() == 2 && "via"@.len() == 3 && "written"@.len() == 7);
    assert(get(whole, "estimate"@) == Some(says));
    assert(get(whole, "where"@) == get(bare, "where"@));
    assert(get(whole, "empty"@) == get(bare, "empty"@));
    assert(get(r, "estimate"@) == get(whole, "estimate"@));
    assert(get(r, "where"@) == get(whole, "where"@));
    assert(get(r, "empty"@) == get(whole, "empty"@));
    assert forall|k: Text| not_put(k) && k != "estimate"@ implies #[trigger] get(r, k) == get(
        aggregate_json(name, of),
        k,
    ) by {
        assert(get(r, k) == get(whole, k));
        assert(get(whole, k) == get(bare, k));
    }
}

/// What such a draft is read as.
#[verifier::spinoff_prover]
proof fn lemma_estimate_reads(
    j: formal::Json,
    name: Text,
    value: Term,
    conditions: Seq<Predicate>,
    m: means::Aggregate,
)
    requires
        is_estimated(j, name, Agg::Distinct(value), conditions),
        says_aggregate(j, m),
    ensures
        m.name == name,
        !m.each,
        m.order is None,
        m.estimate is Some,
        m.agg is Distinct,
        m.of matches Some(x) && says_term(value.formal(), x),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
{
    let of = Agg::Distinct(value);
    lemma_aggregate_says(j, m);
    lemma_not_put();
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("order");
    reveal_strlit("estimate");
    reveal_strlit("elements");
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "order"@.len() == 5);
    assert("estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("estimate"@[1] == 's' && "elements"@[1] == 'l');
    let all = aggregate_json(name, of)->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "name"@) == get(aggregate_json(name, of), "name"@));
    assert(get(j, "agg"@) == get(aggregate_json(name, of), "agg"@));
    assert(get(j, "of"@) == get(aggregate_json(name, of), "of"@));
    assert(get(j, "order"@) == get(aggregate_json(name, of), "order"@));
    assert(get(j, "elements"@) == get(aggregate_json(name, of), "elements"@));
    assert(!has_key(j, "elements"@));
    lemma_agg_plain(j, m.agg, "distinct"@);
}

/// Whether a value estimates how many different values a part has on the rows of a group that an
/// aggregate reads.
pub open spec fn estimates(
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
) -> bool {
    let f = flow_of(s, k, rows);
    let read = computed_at(s, found, f, read_rows(s, of.when@, found, f, members), x);
    is_estimate(s, Value::Int(different(present(read)).len() as int), v)
}

/// Whether a number is above 0 where the part has no value on a row that is read.
pub open spec fn tells_null(
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
) -> bool {
    let f = flow_of(s, k, rows);
    let read = computed_at(s, found, f, read_rows(s, of.when@, found, f, members), x);
    v is Int && v->Int_0 >= 0 && (v->Int_0 > 0 <==> exists|i: int|
        0 <= i < read.len() && (#[trigger] read[i]) is Missing)
}

/// The estimate says that.
#[verifier::spinoff_prover]
proof fn lemma_estimates(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    value: Term,
    conditions: Seq<Predicate>,
    name: Text,
    j: formal::Json,
    m: means::Aggregate,
    rows: Tuples,
    set: Seq<(String, Term)>,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, agg.when@),
        settles(me, terms, set, value, x),
        all_set(w, set, rows),
        is_estimated(j, name, Agg::Distinct(value), conditions),
        says_aggregate(j, m),
    ensures
        m.name == name,
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> estimates(
                hunted(ground(w), hunting(me)),
                k,
                agg,
                found,
                x,
                rows,
                members,
                v,
            ),
{
    let s = hunted(ground(w), hunting(me));
    lemma_estimate_reads(j, name, value, conditions, m);
    lemma_read_where(w, me, terms, conditions, agg, found, j, m);
    let val = |row: Record| one(reckoned(s, found, x)(row));
    let good = |row: Record| has_set(w, set, row);
    let only = met(s, agg.when@, found);
    let e = m.of->Some_0;
    assert forall|here: Scope| plain(here) && good(here.row) implies #[trigger] crate::told::gives(
        w,
        e,
        here,
        val(here.row),
    ) by {
        assert(worth(
            w,
            value,
            here,
            one(reckoned(hunted(ground(w), hunting(me)), found, x)(here.row)),
        ));
    }
    assert(reads(w, m, val, only, good)) by {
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
        assert forall|row: Record| good(row) && m.condition is None implies #[trigger] only(
            row,
        ) by {
            assert(any_row()(row));
        }
    }
    lemma_gave(w, m, rows, val, only, good);
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) implies estimates(
        s,
        k,
        agg,
        found,
        x,
        rows,
        members,
        v,
    ) by {
        lemma_read(s, k, agg.when@, found, rows, members, x);
        let read = values_read(rows, rows_read(rows, members, only), val);
        lemma_read_once(rows, rows_read(rows, members, only), reckoned(s, found, x));
        assert(says_of(w.env, m, read, v));
        let (turn, exact) = choose|turn: Seq<int>, exact: Value| #[trigger]
            said_in(w.env, m, read, turn, exact) && (v == exact || (m.estimate is Some && exists|
                site: Site,
            | #[trigger]
                (w.env.estimates)(site, exact) == v));
        super::groups_told::lemma_distinct_turned(read, turn);
        assert(exact == Value::Int(different(present(read)).len() as int));
        if v != exact {
            let site = choose|site: Site| #[trigger] (w.env.estimates)(site, exact) == v;
            assert(s.env == w.env);
            assert(estimated_at(s, site, exact, v));
        }
    }
}

/// Its conditions are read as the rows that the aggregate reads and that have no value.
#[verifier::spinoff_prover]
proof fn lemma_nulls_where(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    value: Term,
    conditions: Seq<Predicate>,
    p: Predicate,
    j: formal::Json,
    m: means::Aggregate,
    only: spec_fn(Record) -> bool,
    set: Seq<(String, Term)>,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, agg.when@),
        settles(me, terms, set, value, x),
        says_nothing(p, value),
        where_is(j, conditions.push(p)),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
        forall|row: Record| #[trigger]
            only(row) <==> met(hunted(ground(w), hunting(me)), agg.when@, found)(row) && one(
                reckoned(hunted(ground(w), hunting(me)), found, x)(row),
            ) is Missing,
    ensures
        match m.condition {
            Some(c) => forall|here: Scope|
                plain(here) && has_set(w, set, here.row) ==> #[trigger] crate::told::tells(
                    w,
                    c,
                    here,
                    only(here.row),
                ),
            None => forall|row: Record| has_set(w, set, row) ==> #[trigger] only(row),
        },
{
    let s = hunted(ground(w), hunting(me));
    let when = agg.when@;
    let all = conditions.push(p);
    let val = |row: Record| one(reckoned(s, found, x)(row));
    let good = |row: Record| has_set(w, set, row);
    let holding = met(s, when, found);
    let nothing = |row: Record| val(row) is Missing;
    let hold = |i: int, row: Record|
        if i < when.len() {
            holds(on(s, row, found), when[i], false)
        } else {
            nothing(row)
        };
    assert forall|i: int, here: Scope|
        0 <= i < all.len() && plain(here) && good(here.row) implies #[trigger] true_when(
        w,
        all[i],
        here,
        hold(i, here.row),
    ) by {
        if i < when.len() {
            assert(all[i] == conditions[i]);
            assert(flows::meets(me, terms, conditions[i], when[i], false));
            assert(true_when(
                w,
                conditions[i],
                here,
                holds(on(hunted(ground(w), hunting(me)), here.row, found), when[i], false),
            ));
        } else {
            assert(worth(
                w,
                value,
                here,
                one(reckoned(hunted(ground(w), hunting(me)), found, x)(here.row)),
            ));
            assert(true_when(w, p, here, val(here.row) is Missing));
        }
    }
    assert forall|row: Record| #[trigger]
        only(row) <==> forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) by {
        if only(row) {
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] hold(i, row) by {
                if i < when.len() {
                    assert(holds(on(s, row, found), when[i], false));
                }
            }
        }
        if forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) {
            assert(hold(when.len() as int, row));
            assert forall|c: int| 0 <= c < when.len() implies holds(
                on(s, row, found),
                #[trigger] when[c],
                false,
            ) by {
                assert(hold(c, row));
            }
        }
    }
    lemma_where(w, j, all, m, hold, good, only);
    assert forall|row: Record| has_set(w, set, row) implies #[trigger] good(row) by {}
}

/// Whether an aggregate reads a row and finds no value there.
pub open spec fn lacks(s: Hunted, agg: hunt::Agg, found: Seq<Value>, x: Part) -> spec_fn(
    Record,
) -> bool {
    |row: Record| met(s, agg.when@, found)(row) && one(reckoned(s, found, x)(row)) is Missing
}

/// The count beside it says whether there is a null.
#[verifier::spinoff_prover]
proof fn lemma_nulls(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    value: Term,
    conditions: Seq<Predicate>,
    p: Predicate,
    name: Text,
    j: formal::Json,
    m: means::Aggregate,
    rows: Tuples,
    set: Seq<(String, Term)>,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, agg.when@),
        settles(me, terms, set, value, x),
        all_set(w, set, rows),
        says_nothing(p, value),
        is_draft(j, name, Agg::Rows, conditions.push(p)),
        says_aggregate(j, m),
    ensures
        m.name == name,
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> tells_null(
                hunted(ground(w), hunting(me)),
                k,
                agg,
                found,
                x,
                rows,
                members,
                v,
            ),
{
    hide(tells_null);
    hide(conditions_are);
    let s = hunted(ground(w), hunting(me));
    let all = conditions.push(p);
    lemma_draft_reads(j, name, Agg::Rows, all, m);
    lemma_agg_plain(j, m.agg, "count"@);
    let only = lacks(s, agg, found, x);
    lemma_nulls_where(w, me, terms, found, agg, x, value, conditions, p, j, m, only, set);
    let good = |row: Record| has_set(w, set, row);
    let none = |row: Record| Value::Missing;
    assert(reads(w, m, none, only, good));
    lemma_gave(w, m, rows, none, only, good);
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) implies tells_null(
        s,
        k,
        agg,
        found,
        x,
        rows,
        members,
        v,
    ) by {
        let counted = rows_read(rows, members, only);
        let mine = values_read(rows, counted, none);
        assert(says_of(w.env, m, mine, v));
        assert(v == Value::Int(counted.len() as int));
        lemma_nulls_counted(s, k, agg, found, x, rows, members, v);
    }
}

/// The number of rows that an aggregate reads and that have no value says whether it reads a null.
#[verifier::spinoff_prover]
proof fn lemma_nulls_counted(
    s: Hunted,
    k: Knows,
    agg: hunt::Agg,
    found: Seq<Value>,
    x: Part,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
)
    requires
        are_rows(members, rows.len()),
        v == Value::Int(rows_read(rows, members, lacks(s, agg, found, x)).len() as int),
    ensures
        tells_null(s, k, agg, found, x, rows, members, v),
{
    hide(met);
    hide(reckoned);
    hide(lacks);
    hide(computed_at);
    hide(read_rows);
    hide(flow_of);
    hide(rows_read);
    hide(values_read);
    let (holding, val) = (met(s, agg.when@, found), reckoned(s, found, x));
    lemma_read(s, k, agg.when@, found, rows, members, x);
    lemma_lack_says(s, agg, found, x);
    lemma_lacking(rows, members, holding, val, lacks(s, agg, found, x));
}

/// What such a row is.
proof fn lemma_lack_says(s: Hunted, agg: hunt::Agg, found: Seq<Value>, x: Part)
    ensures
        forall|row: Record| #[trigger]
            lacks(s, agg, found, x)(row) <==> met(s, agg.when@, found)(row) && one(
                reckoned(s, found, x)(row),
            ) is Missing,
{
}

/// Once read, a list of one is its element.
proof fn lemma_read_once(rows: Tuples, read: Seq<int>, val: spec_fn(Record) -> Value)
    ensures
        values_read(rows, read, |row: Record| one(val(row))) == values_read(rows, read, val),
{
    assert forall|i: int| 0 <= i < read.len() implies one(one(val(rows[#[trigger] read[i]].row)))
        == one(val(rows[read[i]].row)) by {
        opentide_semantics::value::lemma_one_is_settled(val(rows[read[i]].row));
    }
    assert(values_read(rows, read, |row: Record| one(val(row))) =~= values_read(rows, read, val));
}

/// So it does of any condition and any value.
#[verifier::spinoff_prover]
proof fn lemma_lacking(
    rows: Tuples,
    members: Seq<int>,
    holding: spec_fn(Record) -> bool,
    val: spec_fn(Record) -> Value,
    only: spec_fn(Record) -> bool,
)
    requires
        forall|row: Record| #[trigger] only(row) <==> holding(row) && one(val(row)) is Missing,
    ensures
        rows_read(rows, members, only).len() > 0 <==> exists|i: int|
            0 <= i < values_read(rows, rows_read(rows, members, holding), val).len() && (
            #[trigger] values_read(rows, rows_read(rows, members, holding), val)[i]) is Missing,
{
    let nothing = |row: Record| one(val(row)) is Missing;
    let counted = rows_read(rows, members, only);
    let read = rows_read(rows, members, holding);
    let values = values_read(rows, read, val);
    let a = |i: int| holding(rows[i].row);
    let b = |i: int| nothing(rows[i].row);
    let both = |i: int| only(rows[i].row);
    assert(read == members.filter(a));
    assert(counted == members.filter(both));
    lemma_some_left(members, a, b, both);
    if exists|q: int| 0 <= q < read.len() && b(#[trigger] read[q]) {
        let q = choose|q: int| 0 <= q < read.len() && b(#[trigger] read[q]);
        assert(values[q] is Missing);
    }
    if exists|q: int| 0 <= q < values.len() && (#[trigger] values[q]) is Missing {
        let q = choose|q: int| 0 <= q < values.len() && (#[trigger] values[q]) is Missing;
        assert(b(read[q]));
    }
}

// ---- The term after them
/// What the two columns come to: one more where the second is above 0.
pub open spec fn one_more(w: World, count: Value, nulls: Value) -> Value {
    core(
        w.env,
        means::Function::Add,
        seq![
            count,
            Value::Int(
                if counted_above(nulls) {
                    1
                } else {
                    0
                },
            ),
        ],
    )
}

/// Whether a term is worth that.
pub open spec fn adds_null(term: Term, count: Text, nulls: Text) -> bool {
    forall|w: World, here: Scope|
        #![trigger worth(
            w,
            term,
            here,
            one_more(w, one(cell(here.row, count)), one(cell(here.row, nulls))),
        )]
        one(cell(here.row, nulls)) is Int && one(cell(here.row, nulls))->Int_0 >= 0 ==> worth(
            w,
            term,
            here,
            one_more(w, one(cell(here.row, count)), one(cell(here.row, nulls))),
        )
}

/// The two aggregates that `estimate_distinct` puts, and the term after them, are what [`drafted`]
/// says.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_pushes_distinct(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    value: Term,
    set: Seq<(String, Term)>,
    conditions: Seq<Predicate>,
    again: Seq<Predicate>,
    p: Predicate,
    before: Seq<Aggregate>,
    first: Seq<Aggregate>,
    after: Seq<Aggregate>,
    r: Term,
)
    requires
        agg.gives == Gives::Distinct(x),
        conditions_are(me, terms, conditions, agg.when@),
        conditions_are(me, terms, again, agg.when@),
        settles(me, terms, set, value, x),
        super::numbers_told::set_once(names_of(me), hunting(me), terms, n, set),
        says_nothing(p, value),
        first.len() == before.len() + 1,
        first.take(before.len() as int) == before,
        is_estimated(
            first.last().formal(),
            nth_name("$distinct"@, n),
            Agg::Distinct(value),
            conditions,
        ),
        after.len() == first.len() + 1,
        after.take(first.len() as int) == first,
        is_draft(after.last().formal(), nth_name("$null"@, n), Agg::Rows, again.push(p)),
        adds_null(r, nth_name("$distinct"@, n), nth_name("$null"@, n)),
    ensures
        pushes(me, terms, k, agg, n, set, before, after, Some(r)),
{
    hide(is_draft);
    hide(is_estimated);
    hide(says_nothing);
    hide(adds_null);
    hide(one_more);
    hide(estimates);
    hide(tells_null);
    hide(with_null);
    let (count, nulls) = (nth_name("$distinct"@, n), nth_name("$null"@, n));
    let tail = after.skip(before.len() as int);
    assert(first[before.len() as int] == after.take(first.len() as int)[before.len() as int]);
    assert(tail =~= seq![first.last(), after.last()]);
    assert(after.take(before.len() as int) =~= before) by {
        assert forall|i: int| 0 <= i < before.len() implies after[i] == before[i] by {
            assert(first[i] == after.take(first.len() as int)[i]);
            assert(before[i] == first.take(before.len() as int)[i]);
        }
    }
    assert(count != nulls) by {
        reveal_strlit("$distinct");
        reveal_strlit("$null");
        assert(count[1] == 'd' && nulls[1] == 'n');
    }
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(tail, ms)]
        carries(w, names_of(me)) && found_at(w, terms, found) && aggs_say(tail, ms) implies {
        &&& forall|i: int| 0 <= i < ms.len() ==> own_column(n, agg.column@, #[trigger] ms[i].name)
        &&& aggs_named(ms).no_duplicates()
        &&& says_agg(w, hunted(ground(w), hunting(me)), k, agg, found, set, ms, Some(r))
    } by {
        let s = hunted(ground(w), hunting(me));
        let (number, beside) = (ms[0], ms[1]);
        assert(says_aggregate(tail[0].formal(), number) && says_aggregate(
            tail[1].formal(),
            beside,
        ));
        assert forall|rows: Tuples|
            #![trigger always_gives(w, number, rows)]
            #![trigger always_gives(w, beside, rows)]
            #![trigger flow_of(s, k, rows)]
            all_set(w, set, rows) implies {
            &&& always_gives(w, number, rows)
            &&& always_gives(w, beside, rows)
            &&& forall|members: Seq<int>, v: Value|
                are_rows(members, rows.len()) && #[trigger] gave(w, number, rows, members, v)
                    ==> estimates(s, k, agg, found, x, rows, members, v)
            &&& forall|members: Seq<int>, v: Value|
                are_rows(members, rows.len()) && #[trigger] gave(w, beside, rows, members, v)
                    ==> tells_null(s, k, agg, found, x, rows, members, v)
        } by {
            lemma_estimates(
                w,
                me,
                terms,
                k,
                found,
                agg,
                x,
                value,
                conditions,
                count,
                tail[0].formal(),
                number,
                rows,
                set,
            );
            lemma_nulls(
                w,
                me,
                terms,
                k,
                found,
                agg,
                x,
                value,
                again,
                p,
                nulls,
                tail[1].formal(),
                beside,
                rows,
                set,
            );
        }
        lemma_estimates(
            w,
            me,
            terms,
            k,
            found,
            agg,
            x,
            value,
            conditions,
            count,
            tail[0].formal(),
            number,
            Seq::empty(),
            set,
        );
        lemma_nulls(
            w,
            me,
            terms,
            k,
            found,
            agg,
            x,
            value,
            again,
            p,
            nulls,
            tail[1].formal(),
            beside,
            Seq::empty(),
            set,
        );
        let named = aggs_named(ms);
        assert(named.len() == 2 && named[0] == count && named[1] == nulls);
        assert forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, set, rows) implies #[trigger] always_gives(
            w,
            ms[i],
            rows,
        ) by {
            assert(i == 0 || i == 1);
        }
        assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
            read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
            becomes(w, Some(r), agg.column@, row, v) && gives(
                s,
                agg.gives,
                found,
                flow_of(s, k, rows),
                read_rows(s, agg.when@, found, flow_of(s, k, rows), members),
                v,
            ) by {
            let (e, c) = (value_at(row, count), value_at(row, nulls));
            assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
            assert(gave(w, ms[1], rows, members, value_at(row, ms[1].name)));
            assert(always_gives(w, number, rows));
            assert(estimates(s, k, agg, found, x, rows, members, e));
            assert(tells_null(s, k, agg, found, x, rows, members, c));
            lemma_cell_one(row, count);
            lemma_cell_one(row, nulls);
            reveal(tells_null);
            reveal(estimates);
            assert(one(c) == c);
            let v = one_more(w, one(e), c);
            assert(becomes(w, Some(r), agg.column@, row, v)) by {
                reveal(adds_null);
                assert forall|here: Scope| plain(here) && here.row == row implies #[trigger] worth(
                    w,
                    r,
                    here,
                    v,
                ) by {
                    assert(worth(
                        w,
                        r,
                        here,
                        one_more(w, one(cell(here.row, count)), one(cell(here.row, nulls))),
                    ));
                }
            }
            let f = flow_of(s, k, rows);
            let read = computed_at(s, found, f, read_rows(s, agg.when@, found, f, members), x);
            assert(with_null(s, read, e, v)) by {
                reveal(with_null);
                reveal(one_more);
            }
            assert(is_estimate(s, Value::Int(different(present(read)).len() as int), e));
        }
    }
    assert(drafted(names_of(me), hunting(me), terms, k, agg, n, set, tail, Some(r)));
}

} // verus!
