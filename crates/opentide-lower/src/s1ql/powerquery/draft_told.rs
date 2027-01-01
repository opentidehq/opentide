//! What the draft that `over` makes is read as, for the aggregates that are a list, a set or a
//! count: its names, and the condition of the rows that it reads.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::Scope;
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

use super::agg_told::reads;
use super::flows::{Knows, carries, found_at, gives_value, hunted, hunting, names_of, plain};
use super::group_told::{aggs_named, aggs_say, conditions_are, drafted, pushes};
use super::flows;
use super::meaning::groups::meets;
use super::said_told::{
    any_row, counting, lemma_said_counted, lemma_said_listed, met, reckoned, said_of_count,
};
use super::{Making, meaning};
use crate::form::{Agg, Aggregate, Op, Predicate, Term, Value as _};
use crate::made::{
    Reads, compares, constant_says, dressed, lemma_dressed, lemma_dressed_term, lemma_usual,
};
use crate::words::Truth;
use crate::told::plans::ground;
use crate::told::worth;
use crate::made::nodes::{aggregate_json, aggregate_says, lemma_agg_plain, lemma_aggregate_says,
    says_aggregate};
use crate::made::{each_says, lemma_absent, lemma_there, put_in, says, says_term};
use crate::told::{
    lemma_all_tells, lemma_not_tells, lemma_plain_gives, lemma_test_tells, tells, true_when, usual,
};

verus! {

// ---- What `over` makes
/// The names that `over` and what comes after it may put in an aggregate.
pub open spec fn not_put(k: Text) -> bool {
    &&& k != "where"@
    &&& k != "empty"@
    &&& k != "one"@
    &&& k != "at"@
    &&& k != "via"@
    &&& k != "written"@
}

/// Whether the conditions of an aggregate are these: none, the one, or all of them.
pub open spec fn where_is(j: formal::Json, conditions: Seq<Predicate>) -> bool {
    if conditions.len() == 0 {
        get(j, "where"@) is None
    } else if conditions.len() == 1 {
        get(j, "where"@) == Some(conditions[0].formal())
    } else {
        get(j, "where"@) matches Some(v) && forall|p: means::Predicate| #[trigger]
            says(v, p) ==> (p matches means::Predicate::All(ps) && each_says(conditions, ps))
    }
}

/// Whether a draft is the aggregate `of` under a name, of the rows that meet the conditions; a sum
/// of nothing is 0.
pub open spec fn is_draft(
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
) -> bool {
    &&& j is Object
    &&& forall|k: Text| not_put(k) ==> #[trigger] get(j, k) == get(aggregate_json(name, of), k)
    &&& get(j, "empty"@) == if of is Sum {
        Some(formal::Json::Int(0))
    } else {
        None::<formal::Json>
    }
    &&& where_is(j, conditions)
}

// ---- The conditions
/// Whether each condition is true of the rows that it says, among those that are `good`.
pub open spec fn conds_hold(
    w: World,
    conditions: Seq<Predicate>,
    hold: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
) -> bool {
    forall|i: int, here: Scope|
        0 <= i < conditions.len() && plain(here) && good(here.row) ==> #[trigger] true_when(
            w,
            conditions[i],
            here,
            hold(i, here.row),
        )
}

/// The condition that a draft is read with is true of the rows of which each of its conditions is.
pub proof fn lemma_where(
    w: World,
    j: formal::Json,
    conditions: Seq<Predicate>,
    m: means::Aggregate,
    hold: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
    only: spec_fn(Record) -> bool,
)
    requires
        where_is(j, conditions),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
        conds_hold(w, conditions, hold, good),
        forall|row: Record| #[trigger]
            only(row) <==> forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row),
    ensures
        match m.condition {
            Some(c) => forall|here: Scope|
                plain(here) && good(here.row) ==> #[trigger] tells(w, c, here, only(here.row)),
            None => forall|row: Record| good(row) ==> #[trigger] only(row),
        },
{
    match m.condition {
        Some(c) => {
            assert forall|here: Scope| plain(here) && good(here.row) implies #[trigger] tells(
                w,
                c,
                here,
                only(here.row),
            ) by {
                let row = here.row;
                if conditions.len() == 1 {
                    assert(true_when(w, conditions[0], here, hold(0, row)));
                    assert(says(conditions[0].formal(), c));
                    assert(only(row) == hold(0, row));
                } else {
                    let v = get(j, "where"@)->Some_0;
                    assert(says(v, c));
                    let ps = c->All_0;
                    let holds = Seq::new(conditions.len(), |i: int| hold(i, row));
                    assert forall|i: int| 0 <= i < ps.len() implies tells(
                        w,
                        #[trigger] ps[i],
                        here,
                        holds[i],
                    ) by {
                        assert(says(conditions[i].formal(), ps[i]));
                        assert(true_when(w, conditions[i], here, hold(i, row)));
                    }
                    lemma_all_tells(w, ps, here, holds);
                    assert(only(row) == forall|i: int| 0 <= i < holds.len() ==> holds[i]) by {
                        if only(row) {
                            assert forall|i: int| 0 <= i < holds.len() implies holds[i] by {
                                assert(hold(i, row));
                            }
                        }
                        if forall|i: int| 0 <= i < holds.len() ==> holds[i] {
                            assert forall|i: int| 0 <= i < conditions.len() implies #[trigger] hold(
                                i,
                                row,
                            ) by {
                                assert(holds[i]);
                            }
                        }
                    }
                }
            }
        },
        None => {
            assert forall|row: Record| good(row) implies #[trigger] only(row) by {
                assert(conditions.len() == 0);
            }
        },
    }
}

// ---- What a list or a count is read as
/// A draft of a count, a list or a set, with no more than a `max` put in it and its place, is read
/// as an aggregate of its name, of what it reads, over the rows that its draft says.
#[verifier::spinoff_prover]
pub proof fn lemma_listed_reads(
    j0: formal::Json,
    j1: formal::Json,
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
    most: Option<u32>,
    m: means::Aggregate,
)
    requires
        is_draft(j0, name, of, conditions),
        match most {
            Some(n) => put_in(j0, "max"@, formal::Json::Int(n as int), j1),
            None => j1 == j0,
        },
        dressed(j, j1),
        says_aggregate(j, m),
        of is Rows || of is List || of is Set,
    ensures
        m.name == name,
        !m.each,
        m.order is None,
        m.estimate is None,
        match (m.max, most) {
            (None, None) => true,
            (Some(c), Some(n)) => c == means::Choice::Set(n as nat),
            _ => false,
        },
        of is Rows ==> m.agg is Count && m.of is None,
        of is List ==> m.agg is List && m.empty is None,
        of is Set ==> m.agg is Distincts && m.empty is None,
        match of.reads() {
            Some(t) => m.of matches Some(x) && says_term(t.formal(), x),
            None => m.of is None,
        },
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
    reveal_strlit("empty");
    reveal_strlit("where");
    reveal_strlit("one");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "order"@.len() == 5);
    assert("max"@.len() == 3 && "estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("empty"@.len() == 5 && "where"@.len() == 5 && "one"@.len() == 3 && "at"@.len() == 2);
    assert("via"@.len() == 3 && "written"@.len() == 7);
    assert("agg"@[0] == 'a' && "max"@[0] == 'm' && "one"@[0] == 'o' && "via"@[0] == 'v');
    assert("order"@[0] == 'o' && "empty"@[0] == 'e' && "where"@[0] == 'w');
    assert("estimate"@[1] == 's' && "elements"@[1] == 'l');
    assert("name"@[0] == 'n' && "at"@[0] == 'a' && "of"@[0] == 'o');
    let all = aggregate_json(name, of)->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    if all.len() > 2 {
        lemma_there(all, 2);
    }
    assert forall|k: Text|
        k == "name"@ || k == "agg"@ || k == "of"@ || k == "order"@ || k == "estimate"@ || k
            == "elements"@ || k == "where"@ || k == "empty"@ implies #[trigger] get(j, k) == get(
        j0,
        k,
    ) by {
        assert(get(j, k) == get(j1, k));
    }
    assert(get(j, "max"@) == match most {
        Some(n) => Some(formal::Json::Int(n as int)),
        None => get(j0, "max"@),
    });
    assert(get(j0, "name"@) == get(aggregate_json(name, of), "name"@));
    assert(get(j0, "agg"@) == get(aggregate_json(name, of), "agg"@));
    assert(get(j0, "of"@) == get(aggregate_json(name, of), "of"@));
    assert(get(j0, "order"@) == get(aggregate_json(name, of), "order"@));
    assert(get(j0, "max"@) == get(aggregate_json(name, of), "max"@));
    assert(get(j0, "estimate"@) == get(aggregate_json(name, of), "estimate"@));
    assert(get(j0, "elements"@) == get(aggregate_json(name, of), "elements"@));
    assert(!has_key(j, "elements"@));
    lemma_agg_plain(j, m.agg, of.says().0);
    assert(of.says().0 == (if of is Rows {
        "count"@
    } else if of is List {
        "list"@
    } else {
        "set"@
    }));
    if most matches Some(n) {
        reveal(form::count);
    }
}

// ---- `array_agg` and `array_agg_distinct`
/// The one aggregate that a list or a set puts is what [`drafted`] says.
pub(in crate::s1ql) proof fn lemma_pushes_listed(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    distinct: bool,
    most: Option<u32>,
    value: Term,
    conditions: Seq<Predicate>,
    j0: formal::Json,
    j1: formal::Json,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        agg.gives == (if distinct {
            Gives::Set(x, most)
        } else {
            Gives::List(x, most)
        }),
        conditions_are(me, terms, conditions, agg.when@),
        gives_value(me, terms, value, x),
        is_draft(
            j0,
            agg.column@,
            if distinct {
                Agg::Set(value)
            } else {
                Agg::List(value)
            },
            conditions,
        ),
        match most {
            Some(most) => put_in(j0, "max"@, formal::Json::Int(most as int), j1),
            None => j1 == j0,
        },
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
            0 <= i < ms.len() ==> super::group_told::own_column(n, agg.column@, #[trigger] ms[i].name)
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
        let s = hunted(ground(w), hunting(me));
        let m = ms[0];
        let of = if distinct {
            Agg::Set(value)
        } else {
            Agg::List(value)
        };
        assert(says_aggregate(tail[0].formal(), m));
        lemma_listed_reads(j0, j1, after.last().formal(), agg.column@, of, conditions, most, m);
        lemma_reads_of(w, me, terms, found, m, x, value, conditions, j0, agg.when@);
        lemma_said_listed(w, s, k, agg, found, m, x, distinct, most);
        assert(ms =~= seq![m]);
        assert(aggs_named(ms) =~= seq![agg.column@]);
        assert(aggs_named(ms)[0] == agg.column@);
    }
    assert(drafted(names_of(me), hunting(me), terms, k, agg, n, set, tail, None));
}

/// What is read of an aggregate whose value is computed and whose condition is its draft's.
proof fn lemma_reads_of(
    w: World,
    me: Making<'_, '_>,
    terms: Seq<Term>,
    found: Seq<Value>,
    m: means::Aggregate,
    x: Part,
    value: Term,
    conditions: Seq<Predicate>,
    j0: formal::Json,
    when: Seq<Part>,
)
    requires
        carries(w, names_of(me)),
        found_at(w, terms, found),
        conditions_are(me, terms, conditions, when),
        gives_value(me, terms, value, x),
        where_is(j0, conditions),
        !m.each,
        m.order is None,
        m.of matches Some(e) && says_term(value.formal(), e),
        match get(j0, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
    ensures
        ({
            let s = hunted(ground(w), hunting(me));
            reads(w, m, reckoned(s, found, x), met(s, when, found), any_row())
        }),
{
    let s = hunted(ground(w), hunting(me));
    let val = reckoned(s, found, x);
    let only = met(s, when, found);
    let hold = |i: int, row: Record|
        super::super::meaning::holds(meaning::on(s, row, found), when[i], false);
    assert forall|i: int, here: Scope|
        0 <= i < conditions.len() && plain(here) && any_row()(here.row) implies #[trigger] true_when(
        w,
        conditions[i],
        here,
        hold(i, here.row),
    ) by {
        assert(super::flows::meets(me, terms, conditions[i], when[i], false));
        assert(found_at(w, terms, found));
    }
    assert forall|row: Record| #[trigger] only(row) <==> forall|i: int|
        0 <= i < conditions.len() ==> #[trigger] hold(i, row) by {
        if only(row) {
            assert forall|i: int| 0 <= i < conditions.len() implies #[trigger] hold(i, row) by {}
        }
        if forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row) {
            assert forall|i: int| 0 <= i < when.len() implies super::super::meaning::holds(
                meaning::on(s, row, found),
                #[trigger] when[i],
                false,
            ) by {
                assert(hold(i, row));
            }
        }
    }
    lemma_where(w, j0, conditions, m, hold, any_row(), only);
    let e = m.of->Some_0;
    assert forall|here: Scope| plain(here) && any_row()(here.row) implies #[trigger] crate::told::gives(
        w,
        e,
        here,
        val(here.row),
    ) by {
        assert(found_at(w, terms, found));
        assert(worth(w, value, here, val(here.row)));
    }
}

// ---- `any_true` and `all_true`
/// Whether a row is one of those that are counted: the expression is true of it, or, for `all`, is
/// not.
pub(in crate::s1ql) open spec fn told_of(
    w: World,
    me: Making<'_, '_>,
    found: Seq<Value>,
    x: Part,
    all: bool,
    row: Record,
) -> bool {
    super::super::meaning::holds(
        meaning::on(hunted(ground(w), hunting(me)), row, found),
        x,
        false,
    ) != all
}

/// The condition of the rows that an expression is not true of: not what it is, settled.
pub(in crate::s1ql) proof fn lemma_unmet(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    x: Part,
    base: Predicate,
    settled: Predicate,
    placed: Predicate,
    negated: Predicate,
    last: Predicate,
)
    requires
        flows::meets(me, terms, base, x, false),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                base.formal(),
                *q,
            )),
        dressed(placed.formal(), settled.formal()),
        forall|p: means::Predicate| #[trigger]
            says(negated.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                placed.formal(),
                *q,
            )),
        dressed(last.formal(), negated.formal()),
    ensures
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] true_when(w, last, here, told_of(w, me, found, x, true, here.row)),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] true_when(w, last, here, told_of(w, me, found, x, true, here.row)) by {
        let h = super::super::meaning::holds(
            meaning::on(hunted(ground(w), hunting(me)), here.row, found),
            x,
            false,
        );
        assert(flows::meets(me, terms, base, x, false));
        assert(found_at(w, terms, found));
        assert(true_when(
            w,
            base,
            here,
            super::super::meaning::holds(
                super::meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                x,
                false,
            ),
        ));
        assert forall|p: means::Predicate| #[trigger] says(last.formal(), p) implies tells(
            w,
            p,
            here,
            !h,
        ) by {
            lemma_dressed(last.formal(), negated.formal(), p);
            let q = *p->Not_0;
            lemma_dressed(placed.formal(), settled.formal(), q);
            let r = *q->Settle_0;
            assert(tells(w, r, here, h));
            lemma_not_tells(w, r, here, h);
        }
    }
}

/// The condition of an expression is that of the rows that are counted for `any_true`.
pub(in crate::s1ql) proof fn lemma_met(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    x: Part,
    base: Predicate,
)
    requires
        flows::meets(me, terms, base, x, false),
    ensures
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] true_when(w, base, here, told_of(w, me, found, x, false, here.row)),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] true_when(w, base, here, told_of(w, me, found, x, false, here.row)) by {
        let h = super::super::meaning::holds(
            meaning::on(hunted(ground(w), hunting(me)), here.row, found),
            x,
            false,
        );
        assert(flows::meets(me, terms, base, x, false));
        assert(found_at(w, terms, found));
        assert(true_when(
            w,
            base,
            here,
            super::super::meaning::holds(
                super::meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                x,
                false,
            ),
        ));
        assert(told_of(w, me, found, x, false, here.row) == h);
    }
}

/// A test with the defaults is `true` or `false` as a value.
proof fn lemma_test_gives(w: World, t: means::Test, at: Scope, holds: bool)
    requires
        usual(t),
        tells(w, means::Predicate::Test(t), at, holds),
    ensures
        crate::told::gives(
            w,
            means::Term::Bool(Box::new(means::Predicate::Test(t))),
            at,
            Value::Bool(holds),
        ),
{
    reveal(tells);
    reveal(crate::told::gives);
    reveal(opentide_semantics::test::test);
    let p = means::Predicate::Test(t);
    let x = means::Term::Bool(Box::new(p));
    assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == Value::Bool(holds)) by {
        opentide_semantics::spelled::lemma_bool(w, Box::new(p), here);
        opentide_semantics::spelled::lemma_pred(w, p, here);
    }
}

/// A power of two is more than 0.
proof fn lemma_two_positive(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(opentide_semantics::value::two_to, 2);
    if n > 0 {
        lemma_two_positive((n - 1) as nat);
    }
}

/// Whether a count is 0, or, unless `all`, that it is not, is what the test after the `group` says.
#[verifier::spinoff_prover]
proof fn lemma_count_test(
    w: World,
    here: Scope,
    column: Text,
    all: bool,
    c: nat,
    field: Term,
    count: Term,
    nought: Term,
    zero: Term,
    op: Op,
    test: Predicate,
    placed: Predicate,
    said: Term,
    made: Term,
)
    requires
        value_at(here.row, column) == Value::Int(c as int),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
        dressed(count.formal(), field.formal()),
        forall|x: means::Term| #[trigger]
            says_term(nought.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                crate::form::Constant::Int(0).says(),
                v,
            )),
        dressed(zero.formal(), nought.formal()),
        if all {
            op matches Op::Eq(None)
        } else {
            op is Gt
        },
        compares(
            test.formal(),
            count.formal(),
            op,
            formal::Json::List(seq![zero.formal()]),
            Truth::False.formal(),
        ),
        dressed(placed.formal(), test.formal()),
        forall|x: means::Term| #[trigger]
            says_term(said.formal(), x) ==> (x matches means::Term::Bool(p) && says(
                placed.formal(),
                *p,
            )),
        dressed(made.formal(), said.formal()),
    ensures
        worth(w, made, here, Value::Bool(said_of_count(all, c))),
{
    let holds = said_of_count(all, c);
    assert forall|x: means::Term| #[trigger]
        says_term(made.formal(), x) implies crate::told::gives(w, x, here, Value::Bool(holds)) by {
        lemma_dressed_term(made.formal(), said.formal(), x);
        let q = *x->Bool_0;
        lemma_dressed(placed.formal(), test.formal(), q);
        let values = formal::Json::List(seq![zero.formal()]);
        lemma_usual(test.formal(), count.formal(), op, values, Truth::False.formal(), q);
        Truth::False.lemma_reads();
        let t = q->Test_0;
        assert(usual(t));
        assert(values->List_0[0] == zero.formal());
        assert(t.values.len() == 1 && says_term(zero.formal(), t.values[0]));
        lemma_dressed_term(count.formal(), field.formal(), t.test);
        lemma_dressed_term(zero.formal(), nought.formal(), t.values[0]);
        let n = Value::Int(c as int);
        assert(opentide_semantics::value::holds(here.row, column));
        assert(opentide_semantics::value::column(Value::Map(here.row), column) == n) by {
            reveal(opentide_semantics::value::column);
        }
        lemma_plain_gives(w, t.test, here, n);
        let none = Value::Int(0);
        assert(t.values[0] == means::Term::Const(none)) by {
            reveal(opentide_semantics::form::constant);
        }
        lemma_plain_gives(w, t.values[0], here, none);
        let values = seq![none];
        lemma_test_tells(w, t, here, n, values);
        assert(opentide_semantics::value::listed(one(n)) =~= seq![n]);
        assert(if all {
            t.op is Eq
        } else {
            t.op is Gt
        });
        assert(t.case == means::Choice::Set(opentide_semantics::words::Case::Exact));
        let met = crate::told::meets(w, t, n, none);
        assert(met == holds) by {
            reveal(opentide_semantics::test::compare);
            reveal_with_fuel(opentide_semantics::value::key, 2);
            reveal_with_fuel(opentide_semantics::value::keys, 2);
            assert(one(n) == n && one(none) == none);
            lemma_two_positive(1074);
            let unit = opentide_semantics::value::two_to(1074) as int;
            assert((c * unit == 0) == (c == 0)) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            assert((c * unit > 0) == (c > 0)) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
        }
        let some = exists|i: int, j: int|
            0 <= i < opentide_semantics::value::listed(one(n)).len() && 0 <= j < values.len()
                && #[trigger] crate::told::meets(
                w,
                t,
                opentide_semantics::value::listed(one(n))[i],
                values[j],
            );
        assert(some == met) by {
            if met {
                assert(crate::told::meets(
                    w,
                    t,
                    opentide_semantics::value::listed(one(n))[0],
                    values[0],
                ));
            }
        }
        lemma_test_gives(w, t, here, holds);
    }
}

/// The count of the rows that meet an expression, or of those that do not, and the test after it
/// are what [`drafted`] says.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_pushes_counted(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    all: bool,
    first: Predicate,
    conditions: Seq<Predicate>,
    column: Text,
    j0: formal::Json,
    field: Term,
    count: Term,
    nought: Term,
    zero: Term,
    op: Op,
    test: Predicate,
    placed: Predicate,
    said: Term,
    made: Term,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        agg.gives == (if all {
            Gives::AllTrue(x)
        } else {
            Gives::AnyTrue(x)
        }),
        conditions_are(me, terms, conditions, agg.when@),
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] true_when(w, first, here, told_of(w, me, found, x, all, here.row)),
        column == flows::nth_name("$met"@, n),
        is_draft(j0, column, Agg::Rows, conditions.insert(0, first)),
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        dressed(after.last().formal(), j0),
        forall|y: means::Term| #[trigger]
            says_term(field.formal(), y) ==> y == means::Term::Field(column, None),
        dressed(count.formal(), field.formal()),
        forall|y: means::Term| #[trigger]
            says_term(nought.formal(), y) ==> (y matches means::Term::Const(v) && constant_says(
                crate::form::Constant::Int(0).says(),
                v,
            )),
        dressed(zero.formal(), nought.formal()),
        if all {
            op matches Op::Eq(None)
        } else {
            op is Gt
        },
        compares(
            test.formal(),
            count.formal(),
            op,
            formal::Json::List(seq![zero.formal()]),
            Truth::False.formal(),
        ),
        dressed(placed.formal(), test.formal()),
        forall|y: means::Term| #[trigger]
            says_term(said.formal(), y) ==> (y matches means::Term::Bool(p) && says(
                placed.formal(),
                *p,
            )),
        dressed(made.formal(), said.formal()),
    ensures
        pushes(me, terms, k, agg, n, Seq::empty(), before, after, Some(made)),
{
    let tail = after.skip(before.len() as int);
    let set = Seq::<(String, Term)>::empty();
    let all_of = conditions.insert(0, first);
    assert(tail =~= seq![after.last()]);
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(tail, ms)]
        carries(w, names_of(me)) && found_at(w, terms, found) && aggs_say(tail, ms) implies {
        &&& forall|i: int|
            0 <= i < ms.len() ==> super::group_told::own_column(n, agg.column@, #[trigger] ms[i].name)
        &&& aggs_named(ms).no_duplicates()
        &&& super::group_told::says_agg(
            w,
            hunted(ground(w), hunting(me)),
            k,
            agg,
            found,
            set,
            ms,
            Some(made),
        )
    } by {
        let s = hunted(ground(w), hunting(me));
        let m = ms[0];
        assert(says_aggregate(tail[0].formal(), m));
        lemma_listed_reads(j0, j0, after.last().formal(), column, Agg::Rows, all_of, None, m);
        let hold = |i: int, row: Record|
            if i == 0 {
                super::super::meaning::holds(meaning::on(s, row, found), x, false) != all
            } else {
                super::super::meaning::holds(meaning::on(s, row, found), agg.when@[i - 1], false)
            };
        let only = counting(s, agg, found, x, all);
        assert forall|i: int, here: Scope|
            0 <= i < all_of.len() && plain(here) && any_row()(here.row) implies #[trigger] true_when(
            w,
            all_of[i],
            here,
            hold(i, here.row),
        ) by {
            assert(found_at(w, terms, found));
            if i > 0 {
                assert(all_of[i] == conditions[i - 1]);
                assert(flows::meets(me, terms, conditions[i - 1], agg.when@[i - 1], false));
                assert(true_when(
                    w,
                    conditions[i - 1],
                    here,
                    super::super::meaning::holds(
                        meaning::on(hunted(ground(w), hunting(me)), here.row, found),
                        agg.when@[i - 1],
                        false,
                    ),
                ));
            } else {
                assert(all_of[i] == first);
                assert(true_when(w, first, here, told_of(w, me, found, x, all, here.row)));
            }
        }
        assert forall|row: Record| #[trigger] only(row) <==> forall|i: int|
            0 <= i < all_of.len() ==> #[trigger] hold(i, row) by {
            if only(row) {
                assert forall|i: int| 0 <= i < all_of.len() implies #[trigger] hold(i, row) by {
                    if i > 0 {
                        assert(super::super::meaning::holds(
                            meaning::on(s, row, found),
                            agg.when@[i - 1],
                            false,
                        ));
                    }
                }
            }
            if forall|i: int| 0 <= i < all_of.len() ==> #[trigger] hold(i, row) {
                assert(hold(0, row));
                assert forall|i: int| 0 <= i < agg.when@.len() implies super::super::meaning::holds(
                    meaning::on(s, row, found),
                    #[trigger] agg.when@[i],
                    false,
                ) by {
                    assert(hold(i + 1, row));
                }
            }
        }
        lemma_where(w, j0, all_of, m, hold, any_row(), only);
        let val = |row: Record| Value::Missing;
        assert(reads(w, m, val, only, any_row()));
        assert forall|here: Scope, c: nat|
            plain(here) && value_at(here.row, m.name) == Value::Int(c as int) implies #[trigger] worth(
            w,
            made,
            here,
            Value::Bool(said_of_count(all, c)),
        ) by {
            lemma_count_test(
                w,
                here,
                column,
                all,
                c,
                field,
                count,
                nought,
                zero,
                op,
                test,
                placed,
                said,
                made,
            );
        }
        lemma_said_counted(w, s, k, agg, found, m, x, all, made, val);
        assert(ms =~= seq![m]);
        assert(aggs_named(ms) =~= seq![column]);
    }
    assert(drafted(names_of(me), hunting(me), terms, k, agg, n, set, tail, Some(made)));
}

} // verus!
