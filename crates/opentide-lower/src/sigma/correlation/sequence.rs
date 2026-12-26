//! The occurrences of a correlation that looks for events near each other.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{Rules, near};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::{are_plans, gives_occurrences};
use super::{FIRST, LAST, Whole, by, missing_key};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Limit, Order, Plan, Sequence, Step, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::{Dir, Edge, PickKind, Place, StepTies};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

impl Whole<'_> {
    /// A row for each time that every rule matched within the time frame.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            self.of.rules@.len() > 0,
            inputs@.len() == self.of.rules@.len(),
        ensures
            forall|rules: Rules, p: means::Plan| #[trigger] is_whole(*self, rules)
                && near(self.kind@) && #[trigger] says_plan(r.formal(), p)
                    ==> exists|qs: Seq<means::Plan>| #[trigger] are_plans(inputs@, qs)
                        && gives_occurrences(rules, *self.of, self.inner, qs, p),
    )]
    pub(super) fn sequence(&self, inputs: Vec<Plan>) -> Plan {
        let keys = self.keys();
        let steps = inputs
            .into_iter()
            .enumerate()
            .map(|(n, plan)| {
                let key = keys
                    .iter()
                    .map(|k| Term::field(&by(&k.text), None))
                    .collect();
                Step::new(&(n + 1).to_string(), plan, key)
            })
            .collect();
        let ordered = self.kind == "temporal_ordered";
        let edge = Choice::open(&unknown("edge"), Edge::Stays, Edge::Splits);
        let plan = Plan::sequence(
            steps,
            Sequence {
                order: Order(vec![(self.time(), Dir::Asc.into(), Place::Last.into())]),
                ties: if ordered {
                    let why = unknown("same_time");
                    Choice::open(&why, StepTies::Apart, StepTies::Together)
                } else {
                    StepTies::Together.into()
                },
                within: Some((Limit::stated(self.within), edge)),
                pick: Choice::open(&unknown("occurrences"), PickKind::Every, PickKind::One),
                missing_key: (!keys.is_empty()).then(|| missing_key()),
            },
        );
        let plan = if ordered {
            let why = unknown("same_event");
            plan.with("reuse", Choice::open(&why, false, true))
        } else {
            plan.with("in_order", false).with("reuse", true)
        };
        if !self.inner {
            return plan;
        }
        let mut set: Vec<(String, Term)> = keys
            .iter()
            .map(|k| {
                let name = by(&k.text);
                let of = Term::field(&format!("1.{name}"), None);
                (name, of)
            })
            .collect();
        set.push((FIRST.to_owned(), Term::field("first", None)));
        set.push((LAST.to_owned(), Term::field("last", None)));
        plan.map(set)
    }
}
