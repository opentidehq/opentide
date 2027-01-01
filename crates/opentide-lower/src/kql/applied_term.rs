//! The list that `mv-apply` makes rows of, from a column (#5243).

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::form::{Constant, Op, Predicate, Term, list};
use crate::words::Truth;

#[cfg(verus_keep_ghost)]
use super::texts::reads::{lemma_made_slice, lemma_made_to_json};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each as each_written, lemma_usual, says_term};

verus! {

/// Whether a test asks if the JSON of this column is that of an empty bag.
pub(super) open spec fn asks_empty_bag(p: means::Test, name: Text) -> bool {
    &&& p.test matches means::Term::Call(f, args, false) && f == means::Function::ToJson
        && args.len() == 1 && args[0] == means::Term::Field(name, None)
    &&& p.values.len() == 1 && p.values[0] == means::Term::Const(Value::Str("{}"@))
    &&& p.op is Eq && p.case == means::Choice::Set(opentide_semantics::words::Case::Exact)
    &&& p.convert is None
    &&& p.elements == means::Choice::Set(opentide_semantics::words::Elements::Any)
    &&& p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any)
    &&& p.negated == means::Choice::Set(false)
    &&& p.missing == means::Choice::Set(opentide_semantics::truth::Truth::False)
    &&& p.both_missing == p.missing
}

/// Whether a term is `slice` from 0 of the column, or of no element where the column is an
/// empty bag.
pub(super) open spec fn is_listed_term(x: means::Term, name: Text) -> bool {
    x matches means::Term::Call(f, args, false) && f == means::Function::Slice && args.len() == 2
        && args[1] == means::Term::Const(Value::Int(0)) && (args[0] matches means::Term::Choose(
        cases,
        Some(other),
    ) && *other == means::Term::Field(name, None) && cases.len() == 1 && cases[0].1
        == means::Term::Const(Value::List(Seq::empty())) && (
    cases[0].0 matches means::Predicate::Test(p) && asks_empty_bag(p, name)))
}

} // verus!
/// A column's elements as a list: what [`super::convert::elements_of`] makes of a field,
/// which is never exact, taken whole. `of` is that field, with the place in the query that it
/// has.
#[verus_verify]
#[verus_spec(r =>
    requires
        forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> x == means::Term::Field(
            name@,
            None,
        ),
    ensures
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> is_listed_term(x, name@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        reason = "the proof's name for the column that `of` reads"
    )
)]
pub(super) fn listed_column(of: Term, name: &str) -> Term {
    let asked = vec![of.again()];
    proof_decl! { let ghost looked = asked@; }
    let json = Term::call("to_json", asked);
    let bag = Term::text("{}");
    let values = vec![bag];
    proof_decl! {
        let ghost test_of = json;
        let ghost compared = values@;
    }
    let empty = Predicate::test(json, Op::Eq(None), values, Truth::False);
    let nothing = list(Vec::new());
    let none = Term::constant(Constant::Json(nothing));
    let cases = vec![(empty, none)];
    proof_decl! { let ghost taken = cases@; }
    let chosen = Term::choose(cases, Some(of));
    let zero = Term::constant(Constant::Int(0));
    let args = vec![chosen, zero];
    proof_decl! { let ghost given = args@; }
    let r = Term::call("slice", args);
    proof! {
        lemma_made_to_json(test_of, looked);
        lemma_made_slice(r, given);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies is_listed_term(
            x,
            name@,
        ) by {
            let all = each_written(given)->List_0;
            assert(all[0] == given[0].formal());
            assert(all[1] == given[1].formal());
            if let means::Term::Call(_, xs, _) = x {
                assert(says_term(all[0], xs[0]));
                assert(says_term(all[1], xs[1]));
                if let means::Term::Choose(ps, Some(other)) = xs[0] {
                    assert(says_term(taken[0].1.formal(), ps[0].1));
                    let t = ps[0].0;
                    lemma_usual(
                        empty.formal(),
                        test_of.formal(),
                        Op::Eq(None),
                        each_written(compared),
                        crate::words::Truth::False.formal(),
                        t,
                    );
                    crate::words::Truth::False.lemma_reads();
                    assert(t is Test);
                    let asks = t->Test_0;
                    assert(says_term(each_written(compared)->List_0[0], asks.values[0]));
                    assert(each_written(compared)->List_0[0] == compared[0].formal());
                    assert(says_term(each_written(looked)->List_0[0], asks.test->Call_1[0]));
                    assert(asks.values.len() == 1);
                    assert(asks.values[0] == means::Term::Const(Value::Str("{}"@)));
                    assert(asks.test->Call_1.len() == 1);
                    assert(asks.test->Call_1[0] == means::Term::Field(name@, None));
                    assert(asks_empty_bag(asks, name@));
                    assert(*other == means::Term::Field(name@, None));
                    assert(ps.len() == 1);
                    assert(ps[0].1 is Const && ps[0].1->Const_0 is List);
                    assert(ps[0].1->Const_0->List_0 =~= Seq::empty());
                }
                assert(xs[0] is Choose);
                assert(xs[1] == means::Term::Const(Value::Int(0)));
                assert(xs.len() == 2);
            }
            assert(x is Call);
        }
    }
    r
}
