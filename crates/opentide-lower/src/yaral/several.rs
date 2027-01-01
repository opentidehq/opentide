//! `any of [..]`, `all of [..]` and `2 of [..]`.
//!
//! What is proved: such a part holds where as many of its parts hold as it asks for.
//! `all` and `any` are lowered as `and` and `or`; else the parts that hold are counted.
//! A list of more than [`PARTS`] parts is a box as a whole.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use opentide_yaral::reading::{Kind, Least, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::{box_value, lemma_box_value};
#[cfg(verus_keep_ghost)]
use super::expr::{covered_truth, gives_truth, test_ready, tests_at};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, proved_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{each_of, enough, holds, tally};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below};
use super::{Ctx, Lowering};
use crate::called::count_of;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, counted, counts, holding};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::lookup::at_least;
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_plain_gives, lemma_settled_gives,
    lemma_truth_tells, tells, true_when, worth,
};

/// The most parts of `any of [..]` that are lowered.
#[verus_verify]
const PARTS: usize = 100;

/// The parts of `any of [..]`, and how many have to hold. A number past every
/// list is more than it has.
#[verus_spec(r =>
    ensures
        match r {
            Some((least, parts)) => of.is matches Kind::Of(asked, inner) && parts@ == inner@
                && least == (match asked {
                    Least::Any => 1,
                    Least::All => parts@.len(),
                    Least::Number(n) => n as nat,
                    Least::Past => usize::MAX as nat,
                })
                && forall|found: nat| found <= parts@.len() <= 100 ==> #[trigger] enough(asked, found, parts@.len()) == (found >= least),
            None => !(of.is is Of),
        },
)]
pub(super) fn some_of(of: &Part) -> Option<(usize, &[Part])> {
    let Kind::Of(least, parts) = &of.is else {
        return None;
    };
    let least = match *least {
        Least::Any => 1,
        Least::All => parts.len(),
        Least::Number(n) => n,
        Least::Past => usize::MAX,
    };
    Some((least, parts.as_slice()))
}

verus! {

/// Whether each test tells whether one of these answers is `true`.
spec fn each_holds(w: World, tests: Seq<Predicate>, s: Scope, hold: Seq<bool>) -> bool {
    &&& tests.len() == hold.len()
    &&& forall|i: int| 0 <= i < tests.len() ==> true_when(w, #[trigger] tests[i], s, hold[i])
}

/// The answers as values.
spec fn as_values(hold: Seq<bool>) -> Seq<Value> {
    hold.map_values(|b: bool| Value::Bool(b))
}

/// None of the answers is left out, and as many are `true` as hold.
proof fn lemma_tallied(hold: Seq<bool>)
    ensures
        present(as_values(hold)) == as_values(hold),
        holding(as_values(hold), |v: Value| v == Value::Bool(true)) == tally(hold),
        tally(hold) <= hold.len(),
    decreases hold.len(),
{
    reveal(Seq::filter);
    if hold.len() == 0 {
        assert(present(as_values(hold)) =~= as_values(hold));
    } else {
        lemma_tallied(hold.drop_last());
        assert(as_values(hold).drop_last() =~= as_values(hold.drop_last()));
        assert(as_values(hold).last() == Value::Bool(hold.last()));
        assert(present(as_values(hold)) =~= as_values(hold));
    }
}

/// All of the answers are `true` where as many are as there are, and one is where
/// one or more are.
proof fn lemma_all_or_one(hold: Seq<bool>)
    ensures
        tally(hold) <= hold.len(),
        (tally(hold) >= hold.len()) == (forall|i: int| 0 <= i < hold.len() ==> hold[i]),
        (tally(hold) >= 1) == (exists|i: int| 0 <= i < hold.len() && hold[i]),
    decreases hold.len(),
{
    if hold.len() > 0 {
        let rest = hold.drop_last();
        lemma_all_or_one(rest);
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == hold[i] by {}
        if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
            assert(forall|i: int| 0 <= i < rest.len() ==> rest[i]);
        }
        if exists|i: int| 0 <= i < hold.len() && hold[i] {
            let i = choose|i: int| 0 <= i < hold.len() && hold[i];
            assert(i < rest.len() ==> rest[i]);
        }
        if tally(rest) >= 1 {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i];
            assert(hold[i]);
        }
    }
}

} // verus!

/// Whether at least so many of some tests hold, which counts those that do.
#[verus_spec(r =>
    requires
        tests@.len() <= 100,
    ensures
        forall|w: World, s: Scope, hold: Seq<bool>| #[trigger] each_holds(w, tests@, s, hold)
            ==> true_when(w, r, s, tally(hold) >= least),
)]
#[expect(clippy::cast_possible_wrap, reason = "it is not past 101")]
fn as_many(tests: &[Predicate], least: usize) -> Predicate {
    proof_decl! { let ghost asked_for = least; }
    let mut values: Vec<Term> = Vec::with_capacity(tests.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tests@.len(),
            values@.len() == i,
            forall|k: int, w: World, s: Scope, so: bool|
                #![trigger true_when(w, tests@[k], s, so)]
                0 <= k < i && true_when(w, tests@[k], s, so) ==> worth(w, values@[k], s, Value::Bool(so)),
        decreases tests@.len() - i,
    ))]
    while i < tests.len() {
        let test = tests[i].again();
        proof_decl! { let ghost asked = test; let ghost was = values@; }
        let one = settled_value(test);
        values.push(one);
        proof! {
            assert forall|k: int, w: World, s: Scope, so: bool|
                #![trigger true_when(w, tests@[k], s, so)]
                0 <= k < i + 1 && true_when(w, tests@[k], s, so) implies worth(w, values@[k], s, Value::Bool(so)) by {
                if k == i {
                    assert(true_when(w, asked, s, so));
                } else {
                    assert(values@[k] == was[k]);
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost given = values@; }
    let element = Term::element("$held");
    proof_decl! { let ghost held = element; }
    let holds = Predicate::truth(element);
    proof_decl! { let ghost asked = holds; }
    let count = count_of(values, "$held", holds);
    proof_decl! { let ghost number = count; }
    // More than there are parts is as good as any more.
    let least = if least > 100 { 101 } else { least };
    let r = at_least(count, least as i64);
    proof! {
        assert forall|w: World, s: Scope, hold: Seq<bool>| #[trigger] each_holds(w, tests@, s, hold)
            implies true_when(w, r, s, tally(hold) >= asked_for) by {
            let vs = as_values(hold);
            let so = |v: Value| v == Value::Bool(true);
            lemma_tallied(hold);
            assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], s, vs[k]) by {
                assert(true_when(w, tests@[k], s, hold[k]));
            }
            assert(all_worth(w, given, s, vs));
            assert forall|k: int| 0 <= k < present(vs).len() implies true_when(
                w,
                asked,
                s.element(0, "$held"@, #[trigger] present(vs)[k]),
                so(present(vs)[k]),
            ) by {
                let v = vs[k];
                let there = s.element(0, "$held"@, v);
                lemma_plain_gives(w, means::Term::Element("$held"@), there, v);
                assert forall|p: means::Predicate| #[trigger] says(asked.formal(), p) implies tells(w, p, there, so(v)) by {
                    lemma_truth_tells(w, p->Truth_0, there, v);
                }
            }
            assert(counted(w, given, "$held"@, asked, s, vs, so));
            assert(worth(w, number, s, int_value(tally(hold) as int)));
            assert(worth(w, number, s, Value::Int(tally(hold) as int)));
        }
    }
    r
}

/// A test as a value that is `true` or `false`, also where the test is undecided.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, so: bool| #[trigger] true_when(w, of, s, so) ==> worth(w, r, s, Value::Bool(so)),
)]
fn settled_value(of: Predicate) -> Term {
    proof_decl! { let ghost asked = of; }
    let settled = Predicate::settle(of);
    let r = Term::bool(settled);
    proof! {
        assert forall|w: World, s: Scope, so: bool| #[trigger] true_when(w, asked, s, so) implies worth(w, r, s, Value::Bool(so)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, Value::Bool(so)) by {
                let p = *x->Bool_0;
                let inner = *p->Settle_0;
                assert(says(asked.formal(), inner));
                lemma_settled_gives(w, inner, s, so);
            }
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `any of [..]`, `all of [..]` and `2 of [..]`.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is is Of,
        ensures
            covered_truth(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 7nat,
    )]
    pub(super) fn of_truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let Some((least, parts)) = some_of(expr) else {
            return self.boxed_truth(expr, ctx);
        };
        // One of more parts is a box as a whole, with its text: never a test
        // of the first of them.
        let all = parts.len();
        if all > PARTS {
            let r = self.boxed_truth(expr, ctx);
            proof! {
                if covered_truth(*expr, depth as nat) && proved_in(*old(self)) {
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                        fits(*self, ctx, q, w, s) && test_ready(*old(self), ctx, q, *expr, depth as nat)
                            implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                        lemma_box_value(q, "yaral"@, *expr, false);
                        let v = box_value(q, "yaral"@, *expr, false);
                        assert(true_when(w, r, s, opentide_semantics::value::one(v) == Value::Bool(true)));
                    }
                }
            }
            return r;
        }
        let tests = self.truths(expr, ctx, depth);
        proof_decl! { let ghost each = tests@; }
        // `all` and `any` where they say the same. Else the parts that hold are
        // counted, which for none asked is always enough, and for more than
        // there are never.
        let r = if all > 0 && least == all {
            Predicate::all(tests)
        } else if all > 0 && least == 1 {
            Predicate::some_of(tests)
        } else {
            as_many(tests.as_slice(), least)
        };
        proof! {
            if covered_truth(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                let of = children(*expr);
                assert forall|i: int| 0 <= i < of.len() implies covered_truth(#[trigger] of[i], below) by {
                    lemma_child_below(*expr, i);
                }
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && test_ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    let hold = Seq::new(of.len(), |i: int| holds(q, of[i], below));
                    assert forall|i: int| 0 <= i < of.len() implies true_when(w, #[trigger] each[i], s, hold[i]) by {
                        lemma_child_below(*expr, i);
                        assert(tests_at(*expr, i));
                        assert(test_ready(*old(self), ctx, q, of[i], below));
                        assert(holds(q, of[i], below) == hold[i]);
                    }
                    assert(each_holds(w, each, s, hold));
                    lemma_all_or_one(hold);
                    lemma_enough(q, *expr, depth as nat, hold, least as int);
                    if of.len() > 0 && (least == of.len() || least == 1) {
                        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                            implies tells(w, p, s, tally(hold) >= least) by {
                            if least == of.len() {
                                let ps = p->All_0;
                                assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
                                    assert(true_when(w, each[i], s, hold[i]));
                                }
                                lemma_all_tells(w, ps, s, hold);
                            } else {
                                let ps = p->Any_0;
                                assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
                                    assert(true_when(w, each[i], s, hold[i]));
                                }
                                lemma_any_tells(w, ps, s, hold);
                            }
                        }
                    }
                }
            }
        }
        r
    }
}

verus! {

/// The meaning of such a part: as many of the answers are `true` as it asks for.
proof fn lemma_enough(q: Asked, part: Part, depth: nat, hold: Seq<bool>, least: int)
    requires
        part.is matches Kind::Of(asked, parts) && parts@.len() <= 100 && (forall|found: nat|
            found <= parts@.len() ==> #[trigger] enough(asked, found, parts@.len()) == (found
                >= least)),
        depth < super::meaning::depth_limit(),
        hold == Seq::new(children(part).len(), |i: int| holds(q, children(part)[i], depth + 1)),
    ensures
        holds(q, part, depth) == (tally(hold) >= least),
{
    if let Kind::Of(asked, parts) = part.is {
        lemma_all_or_one(hold);
        let each = each_of(q, parts@, depth + 1);
        assert forall|i: int| 0 <= i < parts@.len() implies each[i] == hold[i] by {
            assert(children(part)[i] == parts@[i]);
        }
        assert(each =~= hold);
    }
}

} // verus!
