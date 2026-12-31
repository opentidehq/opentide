//! What a stage writes: a column, a filter, an order. Each is one node on top of the
//! plan there is, and says what it made of the events.
use opentide_core::ByteSpan;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
use crate::form::{Plan, Term, under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_plan, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::flow::fields::*;
#[cfg(verus_keep_ghost)]
use super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::flow::sets::*;
#[cfg(verus_keep_ghost)]
use super::flow::{self, assigns, each_by};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, column_of, field};
#[cfg(verus_keep_ghost)]
use super::stages::Event;
use super::{Flow, Lowerer};

mod assigns;
mod boxes;
#[cfg(verus_keep_ghost)]
pub(super) use boxes::lemma_writable_set;
mod calls;
pub(in crate::cql) use calls::bind_field;
#[cfg(verus_keep_ghost)]
pub(super) use filters::named_groups;
mod chain;
mod defaults;
mod drops;
mod fields;
mod filters;
mod folds;
mod keeps;
mod renames;
pub(super) mod sorts;
pub(super) mod written;

#[cfg(verus_keep_ghost)]
pub(super) use chain::staged;
pub(super) use fields::{all_free, by_bit, flags_given, own_names_all, widths_given};
#[cfg(verus_keep_ghost)]
pub(super) use fields::{as_flags, as_widths, flag_open};
pub(super) use written::{
    each_once, field_written, given, items_in, names_written, switched, text_written,
};

verus! {

/// Whether what this crate still says without a proof holds: the contracts of
/// `steps/calls/pending`, and those of the values, conditions and boxes that a stage asks for.
///
/// Nothing defines it, and nothing proves it. A function that asks for it is proved only as
/// far as those contracts are true, and one that does not is proved outright. It goes, with
/// the last of those contracts, in #5245.
pub uninterp spec fn pending_holds() -> bool;

} // verus!
/// A field that a stage sets.
#[verus_verify]
pub(super) struct Field {
    pub name: String,
    pub value: Term,
    /// Whether every value of it is a number.
    pub number: bool,
}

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
    /// The plan with one more node on top of it, at its place.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_plan(plan.formal(), p),
    )]
    fn plan_placed(&self, plan: Plan, at: ByteSpan) -> Plan {
        placed::plan(&self.s, plan, at)
    }

    /// Sets some fields, and columns of the module's own beside them, all from what the
    /// rows held before.
    #[verus_spec(
        with
            Ghost(values): Ghost<flow::Each>,
            Ghost(does): Ghost<flow::Does>,
        requires
            old(flow).told(self.query@, self.plans()),
            may_put(old(flow).shape(self.query@), old(flow).cols.kept(), fields@, own@),
            put_says(self.plans(), old(flow).shape(self.query@), fields@, own@, values, does),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), each_by(does)),
            final(flow).cols.layout() == sets_in(old(flow).cols.layout(), fields_of(fields@)),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
            forall|n: Text| #[trigger]
                final(flow).cols.kept().0.contains(n) <==> old(flow).cols.kept().0.contains(n)
                    && (forall|i: int| 0 <= i < fields@.len() ==> (#[trigger] fields@[i]).name@ != n),
    )]
    pub(super) fn put(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        fields: Vec<Field>,
        mut own: Vec<(String, Term)>,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (all, more) = (fields@, own@);
            let ghost to = fields_of(all);
        }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(fields.len());
        proof! {
            assert(to.take(0) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == all,
                to == fields_of(all),
                flow.plan == was.plan,
                flow.said == was.said,
                set@.len() == it.index@,
                forall|i: int| 0 <= i < set@.len() ==> (#[trigger] set@[i]).0@ == column_of(all[i].name@)
                    && set@[i].1 == all[i].value,
                flow.cols.layout() == sets_in(was.cols.layout(), to.take(it.index@ as int)),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
                forall|n: Text| #[trigger]
                    flow.cols.kept().0.contains(n) <==> was.cols.kept().0.contains(n)
                        && (forall|i: int| 0 <= i < it.index@ ==> (#[trigger] all[i]).name@ != n),
        ))]
        for field in fields {
            proof! {
                let i = it.index@ as int;
                assert(to.take(i + 1).drop_last() =~= to.take(i));
                assert(to.take(i + 1).last() == (all[i].name@, all[i].number));
            }
            flow.cols.set(&field.name, field.number);
            set.push((stored(&field.name), field.value));
        }
        set.append(&mut own);
        proof! { assert(to.take(all.len() as int) =~= to); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            lemma_put(node.formal(), input.formal(), set@, all, more, self.plans(), was.shape(self.query@),
                was.cols.kept(), flow.cols.kept(), was.said@, values, does);
            let made = flow::behind(was.said@, each_by(does));
            flow.said@ = made;
            lemma_as_flows(flow.plan.formal(), node.formal(), self.plans(), flow.shape(self.query@), made);
        }
    }

    /// `field := value`: a column that keeps what it held where there is no value.
    #[verus_spec(
        with Ghost(says): Ghost<flow::Says>
        requires
            old(flow).told(self.query@, self.plans()),
            can_set(old(flow).cols.layout(), name@),
            flow::worth_there(self.plans(), self.query@, old(flow).cols.layout(), value, says),
            flow::holds_field(self.plans(), self.query@, old(flow).cols.layout(), says, number),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), each_by(assigns(name@, says))),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.layout().elements == old(flow).cols.layout().elements,
    )]
    pub(super) fn set(&self, flow: &mut Flow, at: ByteSpan, name: &str, value: Term, number: bool) {
        let mut number = number;
        proof_decl! {
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost is = |q: Asked| or_else(says(q), field(q, name@));
            let ghost given = value;
        }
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
        let one = Field {
            name: name.to_owned(),
            value: placed::term(&self.s, value, at),
            number,
        };
        proof! {
            lemma_as_worth(plans, query, cols, one.value, value, is);
            if exists|x: means::Term| #[trigger] says_term(one.value.formal(), x) {
                let x = choose|x: means::Term| #[trigger] says_term(one.value.formal(), x);
                assert(says_term(value.formal(), x));
                lemma_or_else(plans, query, cols, given, says, name@, number, constant);
            }
            lemma_assigned(plans, flow.shape(query), flow.cols.kept(), one, says);
        }
        let fields = vec![one];
        let own = Vec::new();
        proof! {
            assert(fields@ =~= seq![one]);
            assert(own@ =~= Seq::empty());
        }
        proof_with! { Ghost(flow::fields::alone(is)), Ghost(assigns(name@, says)) }
        self.put(flow, at, fields, own);
        proof! { flow::filters::lemma_sets_elements(cols, fields_of(seq![one])); }
    }
}
