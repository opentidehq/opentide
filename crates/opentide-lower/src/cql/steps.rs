//! What a stage writes: a column, a filter, an order. Each is one node on top of the
//! plan there is, and says what it made of the events.
use opentide_core::ByteSpan;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
use crate::form::{Plan, Term, under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_plan, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::plans::table_of;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};

#[cfg(verus_keep_ghost)]
use super::flow::columns::{can_set, lemma_field_settled, set_in, settled};
#[cfg(verus_keep_ghost)]
use super::flow::sets::*;
#[cfg(verus_keep_ghost)]
use super::flow::{self, asked, assigns, each_by, sound};
#[cfg(verus_keep_ghost)]
use super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, column_of, field, is_number};
use super::{Columns, Flow, Lowerer};

/// Whether a term is a constant that is there.
#[verus_spec(r =>
    ensures
        r ==> forall|x: means::Term| #[trigger] says_term(term.formal(), x) ==> (
            x matches means::Term::Const(v) && !(v is Missing)),
)]
fn is_there(term: &Term) -> bool {
    let r = match under(term.draft(), "const") {
        Some(of) if under(term.draft(), "field").is_none() => {
            matches!(of.kind, Is::Str(_) | Is::Bool(_) | Is::Int(_) | Is::Real(_))
        }
        _ => false,
    };
    proof! {
        if r {
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies (
                x matches means::Term::Const(v) && !(v is Missing)) by {
                lemma_a_constant(term.formal(), x);
            }
        }
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// The column that holds a field, and whether it is a number.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            flow::worth_there(self.plans(), self.query@, cols.layout(), r.0, |q: Asked| field(q, name@)),
            forall|q: Asked| q.cols == cols.layout() && r.1 ==> #[trigger] is_number(q, name@),
    )]
    pub(super) fn field(&self, name: &str, cols: &Columns, at: ByteSpan) -> (Term, bool) {
        self.read(name, cols, at)
    }

    /// The plan with one more node on top of it, at its place.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_plan(plan.formal(), p),
    )]
    fn placed(&self, plan: Plan, at: ByteSpan) -> Plan {
        placed::plan(&self.s, plan, at)
    }

    /// `field := value`: a column that keeps what it held where there is no value.
    #[verus_spec(
        with Ghost(says): Ghost<flow::Says>
        requires
            old(flow).told(self.query@, self.plans()),
            can_set(old(flow).cols.layout(), name@),
            flow::apart_from(old(flow).said@.by, column_of(name@)),
            flow::worth_there(self.plans(), self.query@, old(flow).cols.layout(), value, says),
            flow::holds_field(self.plans(), self.query@, old(flow).cols.layout(), says, number),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), each_by(assigns(name@, says))),
    )]
    pub(super) fn set(&self, flow: &mut Flow, at: ByteSpan, name: &str, value: Term, number: bool) {
        let mut number = number;
        proof_decl! {
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost is = |q: Asked| or_else(says(q), field(q, name@));
        }
        proof_decl! { let ghost given = value; }
        let constant = is_there(&value);
        let value = if constant {
            proof! {
                lemma_there_stays(plans, query, cols, value, says, name@);
            }
            value
        } else {
            let (old, was) = self.field(name, &flow.cols, at);
            number = number && was;
            let r = Term::call("coalesce", vec![value, old]);
            proof! {
                lemma_either(plans, query, cols, r, value, old, says, name@);
            }
            let made = r.written(":=");
            proof! {
                assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies says_term(r.formal(), x) by {
                    lemma_dressed_term(made.formal(), r.formal(), x);
                }
                lemma_as_worth(plans, query, cols, made, r, is);
            }
            made
        };
        let set = vec![(stored(name), placed::term(&self.s, value, at))];
        proof! {
            lemma_as_worth(plans, query, cols, set@[0].1, value, is);
            if exists|x: means::Term| #[trigger] says_term(set@[0].1.formal(), x) {
                let x = choose|x: means::Term| #[trigger] says_term(set@[0].1.formal(), x);
                assert(says_term(value.formal(), x));
                lemma_or_else(plans, query, cols, given, says, name@, number, constant);
            }
        }
        proof_decl! { let ghost was = *flow; }
        flow.cols.set(name, number);
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let node = input.map(set);
        flow.plan = self.placed(node, at);
        proof! {
            let made = flow::behind(was.said@.may, each_by(assigns(name@, says)));
            lemma_assign_flows(node.formal(), input.formal(), set@, plans, was.shape(query), was.said@.may, name@, number, says);
            flow.said@ = flow::Said { may: made, by: was.said@.by };
            lemma_as_flows(flow.plan.formal(), node.formal(), plans, flow.shape(query), made);
        }
    }
}
