//! A filter as a step: one node on top of the plan there is, and a column for each
//! named group of its expressions.
use opentide_core::ByteSpan;
use opentide_cql::reading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::super::flow::filters::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::{
    lemma_as_flows, lemma_as_worth, lemma_either, lemma_or_else, or_else,
};
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::lemma_by_keys;
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, holds_field, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{Captures, Test, and_captured, passing, takes};
use super::super::{Columns, Flow, Lowerer};
use super::Field;

#[verus_verify]
impl Lowerer<'_> {
    /// Keeps the rows that a predicate is true of: `says` is what it asks of an event.
    #[verus_spec(
        with Ghost(says): Ghost<Test>
        requires
            old(flow).told(self.query@, self.plans()),
            true_there(self.plans(), self.query@, old(flow).cols.layout(), test, says),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), passing(self.query@, old(flow).cols.layout(), says)),
            final(flow).cols == old(flow).cols,
            final(flow).aggregated == old(flow).aggregated,
    )]
    pub(in crate::cql) fn filter(&self, flow: &mut Flow, at: ByteSpan, test: Predicate) {
        proof_decl! { let ghost was = *flow; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let node = input.filter(test);
        flow.plan = self.placed(node, at);
        proof! {
            lemma_by_keys(was.cols.kept().1, false);
            let (query, cols) = (self.query@, was.cols.layout());
            lemma_filtered(node.formal(), input.formal(), self.plans(), was.shape(query), was.said@, test, says);
            let made = flow::behind(was.said@, passing(query, cols, says));
            flow.said@ = made;
            lemma_as_flows(flow.plan.formal(), node.formal(), self.plans(), flow.shape(query), made);
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A stage that is a filter.
    #[verus_verify(external)]
    pub(in crate::cql) fn filter_step(&mut self, filter: &reading::Filter, flow: &mut Flow) {
        let at = filter.at;
        let cond = self.tested(filter, &flow.cols);
        self.filter(flow, at, cond.test);
        self.extract(flow, cond.extracts, at);
    }

    /// The columns of named groups, added to each row. A field that has the name of a
    /// group holds what the group takes, and what it held where the group takes nothing.
    #[verus_spec(
        with Ghost(of): Ghost<Captures>
        requires
            old(flow).told(self.query@, self.plans()),
            captures_fit(self.plans(), self.query@, old(flow).cols.layout(), extracts@, of),
            forall|i: int| 0 <= i < of.len() ==> can_set(old(flow).cols.layout(), (#[trigger] of[i]).0),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == and_captured(old(flow).may(), self.query@, old(flow).cols.layout(), of),
            final(flow).cols.layout().elements == old(flow).cols.layout().elements,
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
    )]
    pub(in crate::cql) fn extract(
        &self,
        flow: &mut Flow,
        extracts: Vec<(String, Term)>,
        at: ByteSpan,
    ) {
        if extracts.is_empty() {
            return;
        }
        proof_decl! {
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
        }
        proof_with! { Ghost(cols), Ghost(of) }
        let set = self.each_name_once(extracts, at);
        proof_decl! {
            let ghost one = choose|one: Captures| as_one(one, of) && #[trigger] captures_fit(plans, query, cols, set@, one);
        }
        proof_with! { Ghost(one), Ghost(of) }
        let fields = self.group_fields(&flow.cols, set, at);
        let own = Vec::new();
        proof_decl! {
            let ghost values = group_values(one);
            let ghost does = takes(query, cols, of);
        }
        proof! {
            assert(own@ =~= Seq::empty());
            assert(of.len() > 0);
            lemma_group_put(plans, flow.shape(query), flow.cols.kept(), fields@, one, of);
            lemma_sets_elements(cols, fields_of(fields@));
        }
        proof_with! { Ghost(values), Ghost(does) }
        self.put(flow, at, fields, own);
    }

    /// The field of each name, from what its group takes and what it held.
    #[verus_spec(r =>
        with Ghost(one): Ghost<Captures>, Ghost(of): Ghost<Captures>
        requires
            captures_fit(self.plans(), self.query@, cols.layout(), set@, one),
            as_one(one, of),
            forall|i: int| 0 <= i < of.len() ==> can_set(cols.layout(), (#[trigger] of[i]).0),
        ensures
            r@.len() == one.len(),
            forall|i: int| 0 <= i < r@.len() ==> {
                &&& (#[trigger] r@[i]).name@ == one[i].0
                &&& !r@[i].number
                &&& can_set(cols.layout(), one[i].0)
                &&& worth_there(self.plans(), self.query@, cols.layout(), r@[i].value, group_says(one)[i])
                &&& holds_field(self.plans(), self.query@, cols.layout(), group_says(one)[i], false)
            },
    )]
    fn group_fields(&self, cols: &Columns, set: Vec<(String, Term)>, at: ByteSpan) -> Vec<Field> {
        proof_decl! {
            let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout());
            let ghost all = set@;
            let ghost says = group_says(one);
        }
        let mut fields: Vec<Field> = Vec::with_capacity(set.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == all,
                cols.layout() == layout,
                plans == self.plans(),
                query == self.query@,
                captures_fit(plans, query, layout, all, one),
                as_one(one, of),
                forall|i: int| 0 <= i < of.len() ==> can_set(layout, (#[trigger] of[i]).0),
                says.len() == one.len(),
                forall|i: int| 0 <= i < one.len() ==> #[trigger] says[i] == (|q: Asked| or_else(one[i].1(q), field(q, one[i].0))),
                fields@.len() == it.index@,
                forall|i: int| 0 <= i < fields@.len() ==> {
                    &&& (#[trigger] fields@[i]).name@ == one[i].0
                    &&& !fields@[i].number
                    &&& can_set(layout, one[i].0)
                    &&& worth_there(plans, query, layout, fields@[i].value, says[i])
                    &&& holds_field(plans, query, layout, says[i], false)
                },
        ))]
        for (name, term) in set {
            proof_decl! { let ghost i = it.index@ as int; }
            proof! {
                assert(all[i].0@ == one[i].0);
                let k = choose|k: int| 0 <= k < of.len() && of[k].0 == (#[trigger] one[i]).0;
                assert(can_set(layout, of[k].0));
            }
            let (old, _) = self.field(&name, cols, at);
            let value = Term::call("coalesce", vec![term, old]);
            proof! {
                lemma_either(plans, query, layout, value, term, old, one[i].1, name@);
                lemma_or_else(plans, query, layout, term, one[i].1, name@, false, false);
                assert(says[i] == (|q: Asked| or_else(one[i].1(q), field(q, one[i].0))));
            }
            proof_decl! { let ghost made = value; }
            let value = placed::term(&self.s, value, at);
            proof! { lemma_as_worth(plans, query, layout, value, made, says[i]); }
            fields.push(Field {
                name,
                value,
                number: false,
            });
        }
        fields
    }

    /// Each name once, with what the first of its terms to give a value gives.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<Layout>, Ghost(of): Ghost<Captures>
        requires
            captures_fit(self.plans(), self.query@, cols, extracts@, of),
        ensures
            exists|one: Captures| as_one(one, of) && #[trigger] captures_fit(self.plans(), self.query@, cols, r@, one),
    )]
    fn each_name_once(&self, extracts: Vec<(String, Term)>, at: ByteSpan) -> Vec<(String, Term)> {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost all = extracts@;
            let ghost mut one: Captures = Seq::empty();
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        proof! { assert(of.take(0) =~= one); }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == all,
                plans == self.plans(),
                query == self.query@,
                captures_fit(plans, query, cols, all, of),
                captures_fit(plans, query, cols, set@, one),
                as_one(one, of.take(it.index@ as int)),
        ))]
        for (name, term) in extracts {
            proof_decl! {
                let ghost i = it.index@ as int;
                let ghost more = of[i];
                let ghost (before, had) = (set@, one);
            }
            proof! {
                assert(of.take(i + 1) =~= of.take(i).push(more));
                assert(all[i].0@ == more.0);
            }
            let mut found = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    found <= set@.len(),
                    forall|k: int| 0 <= k < found ==> (#[trigger] set@[k]).0@ != name@,
                decreases set@.len() - found,
            ))]
            while found < set.len() && set[found].0.as_str() != name.as_str() {
                found += 1;
            }
            if found < set.len() {
                let (kept, first) = set.remove(found);
                proof_decl! { let ghost firstly = first; }
                let either = Term::call("coalesce", vec![first, term]);
                proof_decl! {
                    let ghost k = found as int;
                    let ghost (a, b) = (had[k].1, more.1);
                    let ghost both = |q: Asked| or_else(a(q), b(q));
                    let ghost made = either;
                }
                proof! {
                    assert(before[k].0@ == had[k].0);
                    lemma_coalesce(plans, query, cols, either, firstly, term, a, b);
                    assert(holds_field(plans, query, cols, both, false));
                }
                let either = placed::term(&self.s, either, at);
                proof! { lemma_as_worth(plans, query, cols, either, made, both); }
                set.insert(found, (kept, either));
                proof! {
                    one = had.update(k, (had[k].0, both));
                    lemma_as_one_more(had, of.take(i), more, k, one);
                    assert(set@ =~= before.update(k, (kept, either)));
                    assert forall|n: int| 0 <= n < one.len() implies {
                        &&& (#[trigger] set@[n]).0@ == one[n].0
                        &&& worth_there(plans, query, cols, set@[n].1, one[n].1)
                        &&& holds_field(plans, query, cols, one[n].1, false)
                    } by {
                        assert(before[n].0@ == had[n].0);
                    }
                }
            } else {
                set.push((name, term));
                proof! {
                    assert forall|n: int| 0 <= n < had.len() implies (#[trigger] had[n]).0 != more.0 by {
                        assert(before[n].0@ == had[n].0);
                    }
                    lemma_as_one_new(had, of.take(i), more);
                    one = had.push(more);
                    assert forall|n: int| 0 <= n < one.len() implies {
                        &&& (#[trigger] set@[n]).0@ == one[n].0
                        &&& worth_there(plans, query, cols, set@[n].1, one[n].1)
                        &&& holds_field(plans, query, cols, one[n].1, false)
                    } by {
                        if n < had.len() {
                            assert(before[n].0@ == had[n].0);
                        } else {
                            assert(all[i].0@ == of[i].0);
                        }
                    }
                }
            }
        }
        proof! { assert(of.take(of.len() as int) =~= of); }
        set
    }
}
