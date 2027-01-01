//! Whether any row of a plan passes a test that is told some values of the row that asks: a
//! `scalar` that counts the rows which pass.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, as_map, each, each_row, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{filter_is, saying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self, all_rows, passing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::sets;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one, over};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::applied::lemma_with_map;
#[cfg(verus_keep_ghost)]
use super::lookup::{counts, lemma_group_count, rows_are};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Op;
#[cfg(verus_keep_ghost)]
use crate::made::{self, lemma_absent, lemma_read_term, lemma_there};
#[cfg(verus_keep_ghost)]
use crate::tested::{How, lemma_passes, made_so};

verus! {

// ---- What is passed in
/// Whether a place is told each of some values under its name.
pub open spec fn told_each(at: Scope, given: Seq<(Text, Value)>) -> bool {
    forall|i: int|
        0 <= i < given.len() ==> at.params.contains_pair((#[trigger] given[i]).0, given[i].1)
}

/// Whether no name is there twice.
pub open spec fn once_each(given: Seq<(Text, Value)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < given.len() ==> (#[trigger] given[i]).0 != (#[trigger] given[j]).0
}

/// What is set under names that are there once is under them.
proof fn lemma_over_once(given: Seq<(Text, Value)>)
    requires
        once_each(given),
    ensures
        forall|i: int|
            0 <= i < given.len() ==> as_map(over(Seq::empty(), given)).contains_pair(
                (#[trigger] given[i]).0,
                given[i].1,
            ),
    decreases given.len(),
{
    if given.len() > 0 {
        let less = given.drop_last();
        lemma_over_once(less);
        lemma_with_map(over(Seq::empty(), less), given.last().0, given.last().1);
        assert forall|i: int| 0 <= i < given.len() implies as_map(
            over(Seq::empty(), given),
        ).contains_pair((#[trigger] given[i]).0, given[i].1) by {
            if i < less.len() {
                assert(less[i] == given[i]);
                assert(given[i].0 != given[given.len() - 1].0);
            }
        }
    }
}

/// The terms that are passed in are given under their names.
proof fn lemma_sets(
    w: World,
    params: Seq<(Text, means::Term)>,
    at: Scope,
    given: Seq<(Text, Value)>,
)
    requires
        params.len() == given.len(),
        forall|i: int|
            0 <= i < params.len() ==> (#[trigger] params[i]).0 == given[i].0 && gives(
                w,
                params[i].1,
                at,
                given[i].1,
            ),
    ensures
        keys::set(Seq::empty(), sets(w, params), at) == Ok::<Record, Stop>(
            over(Seq::empty(), given),
        ),
{
    reveal(gives);
    reveal(term);
    reveal(sets);
    let all = sets(w, params);
    let read = all.map_values(|s: (Text, keys::Reads)| s.1);
    let f = |i: int| (read[i])(at.part(i as nat));
    lemma_each(read.len(), f);
    assert forall|i: int| 0 <= i < read.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        given[i].1,
    ) by {
        let here = at.part(i as nat);
        assert(alike(here, at));
        assert(params[i].0 == given[i].0);
        assert((all[i].1)(here) == term(w, params[i].1, here));
    }
    let values = each(read.len(), f)->Ok_0;
    assert(Seq::new(all.len(), |i: int| (all[i].0, values[i])) =~= given) by {
        assert forall|i: int| 0 <= i < all.len() implies (all[i].0, values[i])
            == #[trigger] given[i] by {
            assert(f(i) == Ok::<Value, Stop>(values[i]));
            assert(params[i].0 == given[i].0);
        }
    }
}

// ---- The rows that pass
/// A filter keeps a row exactly when one passes, where its test is told some values.
pub proof fn lemma_some_pass(
    w: World,
    p: means::Plan,
    at: Scope,
    given: Seq<(Text, Value)>,
    rows: Table,
    passes: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { input, condition } && table(w, *input, at.part(0)) == Ok::<
            Table,
            Stop,
        >(rows) && forall|here: Scope, i: int|
            #![trigger tells(w, condition, here, passes(rows[i].row))]
            0 <= i < rows.len() && here.row == rows[i].row && told_each(here, given) ==> tells(
                w,
                condition,
                here,
                passes(rows[i].row),
            ),
        told_each(at, given),
    ensures
        table(w, p, at) matches Ok(left) && (left.len() > 0 <==> exists|i: int|
            0 <= i < rows.len() && passes((#[trigger] rows[i]).row)),
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        let (all, says) = (all_rows(rows), saying(w, condition));
        let f = |k: int|
            match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                Ok(Truth::True) => Ok(seq![all[k]]),
                Ok(_) => Ok(Seq::empty()),
                Err(stop) => Err(stop),
            };
        assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
            if passes(rows[k].row) {
                seq![k]
            } else {
                Seq::empty()
            },
        ) by {
            let here = at.part(9).on(k as nat, rows[k].row);
            assert(told_each(here, given)) by {
                assert(here.params == at.params);
            }
            assert(tells(w, condition, here, passes(rows[k].row)));
            reveal(tells);
            assert(alike(here, here));
        }
        lemma_some_found(f, rows, passes, rows.len());
        assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
        reveal(opentide_semantics::nodes::filter);
    }
}

/// Of the first `n` rows some are found exactly when one passes.
proof fn lemma_some_found(
    f: spec_fn(int) -> Fate<Seq<int>>,
    rows: Table,
    passes: spec_fn(Record) -> bool,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if passes(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) matches Ok(of) && (of.len() > 0 <==> exists|i: int|
            0 <= i < n && passes((#[trigger] rows[i]).row)),
    decreases n,
{
    if n > 0 {
        lemma_some_found(f, rows, passes, (n - 1) as nat);
        assert(f(n - 1) == Ok::<Seq<int>, Stop>(
            if passes(rows[n - 1].row) {
                seq![n - 1]
            } else {
                Seq::empty()
            },
        ));
        if passes(rows[n - 1].row) {
            assert(0 <= n - 1 < n);
        }
    }
}

// ---- The scalar
/// A term is worth the same in a scope that holds the same.
proof fn lemma_worth_alike(w: World, x: means::Term, a: Scope, b: Scope, v: Value)
    requires
        gives(w, x, a, v),
        alike(b, a),
    ensures
        gives(w, x, b, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, b) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        assert(alike(here, a));
    }
}

/// Whether a plan has a row wherever it is told some values, or never has one there.
pub open spec fn has_some(
    w: World,
    p: means::Plan,
    given: Seq<(Text, Value)>,
    holds: bool,
) -> bool {
    forall|at: Scope| #[trigger]
        told_each(at, given) ==> (table(w, p, at) matches Ok(rows) && (rows.len() > 0) == holds)
}

/// A scalar of a counting plan is above 0 exactly when the plan that it counts has a row, where
/// what it passes in is worth the same wherever it is read. How many rows there are may differ
/// from one place to another.
#[verifier::spinoff_prover]
proof fn lemma_scalar_counts(
    w: World,
    x: means::Term,
    here: Scope,
    given: Seq<(Text, Value)>,
    holds: bool,
)
    requires
        once_each(given),
        x matches means::Term::Scalar(p, c, params) && c == "n"@ && counts(*p) && params.len()
            == given.len() && (forall|i: int|
            0 <= i < params.len() ==> (#[trigger] params[i]).0 == given[i].0 && gives(
                w,
                params[i].1,
                here,
                given[i].1,
            )) && has_some(w, *p->Group_input, given, holds),
    ensures
        term(w, x, here) matches Ok(Value::Int(n)) && (n > 0) == holds && n >= 0,
{
    reveal(term);
    reveal(table);
    if let means::Term::Scalar(p, c, params) = x {
        let set = over(Seq::empty(), given);
        let first = here.part(0);
        assert(alike(first, here));
        assert forall|i: int| 0 <= i < params.len() implies (#[trigger] params[i]).0 == given[i].0
            && gives(w, params[i].1, first, given[i].1) by {
            lemma_worth_alike(w, params[i].1, here, first, given[i].1);
        }
        lemma_sets(w, params, first, given);
        let sc = Scope { row: Seq::empty(), ..here.part(1).given(set) };
        lemma_over_once(given);
        assert(told_each(sc.part(0), given));
        let n = table(w, *p->Group_input, sc.part(0))->Ok_0.len();
        assert(rows_are(w, *p->Group_input, sc.part(0), n));
        lemma_group_count(w, *p, sc, n);
        let got = table(w, *p, sc)->Ok_0;
        let site = here.site.at(Crumb::Part(2));
        let order = picked(w.env, site, 1);
        assert(order.len() == 1 && order[0] == 0);
        let row = got[0].row;
        assert(shuffled(w.env, site, got)[0] == got[0]);
        super::lookup::lemma_only_column(row, Value::Int(n as int));
        assert(one(Value::Int(n as int)) == Value::Int(n as int));
    }
}

/// So a test of that scalar tells whether the plan has a row.
#[verifier::spinoff_prover]
pub proof fn lemma_some_tells(
    w: World,
    p: means::Predicate,
    count: Term,
    zero: Term,
    at: Scope,
    given: Seq<(Text, Value)>,
    holds: bool,
)
    requires
        made_so(p, count, Op::Gt, seq![zero], usual_how()),
        worth(w, zero, at, Value::Int(0)),
        once_each(given),
        p matches means::Predicate::Test(t) && (t.test matches means::Term::Scalar(q, c, params)
            && c == "n"@ && counts(*q) && params.len() == given.len() && (forall|i: int|
            0 <= i < params.len() ==> (#[trigger] params[i]).0 == given[i].0 && gives(
                w,
                params[i].1,
                at,
                given[i].1,
            )) && has_some(w, *q->Group_input, given, holds)),
    ensures
        tells(w, p, at, holds),
{
    let t = p->Test_0;
    let params = t.test->Scalar_2;
    reveal(tells);
    assert(gives(w, t.values[0], at, Value::Int(0))) by {
        assert(says_term(seq![zero][0].formal(), t.values[0]));
    }
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(s)
        && (s is True <==> holds)) by {
        lemma_pred(w, p, here);
        let first = here.part(0);
        assert(alike(first, at));
        assert forall|i: int| 0 <= i < params.len() implies (#[trigger] params[i]).0 == given[i].0
            && gives(w, params[i].1, first, given[i].1) by {
            lemma_worth_alike(w, params[i].1, at, first, given[i].1);
        }
        lemma_scalar_counts(w, t.test, first, given, holds);
        let n = term(w, t.test, first)->Ok_0->Int_0;
        let (v, values) = (Value::Int(n), seq![Value::Int(0)]);
        crate::lookup::lemma_above_zero(w, usual_how(), n as nat);
        lemma_passes(w.env, w.module.tokenizers, t, usual_how(), v, values);
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(f(0) == Ok::<Value, Stop>(Value::Int(0))) by {
            reveal(gives);
            assert(alike(here.part(1).part(0), at));
        }
        if let Ok(all) = each(1, f) {
            assert(all =~= values);
        }
    }
}

/// How a count is beside 0.
pub open spec fn usual_how() -> How {
    How { all: false, every: None, converted: None, negated: false, missing: Truth::False }
}

// ---- What is made
/// The JSON of what is passed in: each name with its term.
pub open spec fn passed_in(j: formal::Json, names: Seq<Text>, of: Seq<formal::Json>) -> bool {
    j matches formal::Json::List(items) && items.len() == names.len() && names.len() == of.len()
        && forall|i: int|
        0 <= i < items.len() ==> #[trigger] items[i] == formal::Json::List(
            seq![formal::Json::Str(names[i]), of[i]],
        )
}

/// A scalar with terms passed in is read as that.
#[verifier::spinoff_prover]
pub proof fn lemma_scalar_passes(
    plan: formal::Json,
    column: Text,
    given: formal::Json,
    names: Seq<Text>,
    of: Seq<formal::Json>,
    x: means::Term,
)
    requires
        passed_in(given, names, of),
        says_term(
            formal::Json::Object(
                seq![("scalar"@, plan), ("column"@, formal::Json::Str(column)), ("params"@, given)],
            ),
            x,
        ),
    ensures
        x matches means::Term::Scalar(p, c, params) && made::says_plan(plan, *p) && c == column
            && params.len() == names.len() && forall|i: int|
            0 <= i < params.len() ==> (#[trigger] params[i]).0 == names[i] && says_term(
                of[i],
                params[i].1,
            ),
{
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("choose");
    reveal_strlit("bool");
    reveal_strlit("scalar");
    reveal_strlit("column");
    reveal_strlit("params");
    let has = seq![("scalar"@, plan), ("column"@, formal::Json::Str(column)), ("params"@, given)];
    let j = formal::Json::Object(has);
    let deep = lemma_read_term(j, x);
    lemma_absent(has);
    lemma_there(has, 0);
    lemma_there(has, 1);
    lemma_there(has, 2);
    assert(get(j, "field"@) is None);
    assert(get(j, "const"@) is None);
    assert(get(j, "call"@) is None);
    assert(get(j, "choose"@) is None);
    assert(get(j, "bool"@) is None);
    assert(get(j, "scalar"@) == Some(plan));
    reveal(form::term_form);
    let r = opentide_semantics::form::readers(deep);
    let params = x->Scalar_2;
    reveal(made::says_term);
    reveal(made::says_plan);
    assert((r.plan)(plan) == Some(*x->Scalar_0));
    assert forall|i: int| 0 <= i < params.len() implies (#[trigger] params[i]).0 == names[i]
        && says_term(of[i], params[i].1) by {
        let one = given->List_0[i];
        assert(one == formal::Json::List(seq![formal::Json::Str(names[i]), of[i]]));
        assert((r.term)(of[i]) == Some(params[i].1));
    }
}

} // verus!
