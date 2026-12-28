//! The occurrences of a correlation that looks for events near each other.
//!
//! A `sequence` has a step for each rule, so that its rows are the occurrences: one row of each
//! step, of one key and near each other. The key has the group and, where the time frames of the
//! product lie on a grid, the part of it that the row is in (`frame`). A `keep` over it gives each
//! occurrence, or one for each group and time frame (`kept`). That they are those of the
//! correlation is proved in `node`, `rows`, `picked` and `plan`.
use vstd::prelude::*;

mod frame;
mod kept;
#[cfg(verus_keep_ghost)]
pub(super) mod node;
#[cfg(verus_keep_ghost)]
mod picked;
#[cfg(verus_keep_ghost)]
mod plan;
#[cfg(verus_keep_ghost)]
pub(super) mod rows;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{Rules, near};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::grid::{is_width, width_of};
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::{are_plans, gives_occurrences};
#[cfg(verus_keep_ghost)]
use super::windows::drafted::{lemma_span, time_of};
use super::{FIRST, LAST, Whole, by, missing_key};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Duration, Limit, Order, Plan, Sequence, Step, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::words::{Dir, Edge, MissingKey, PickKind, Place, StepTies};
#[cfg(verus_keep_ghost)]
use frame::lemma_zero;
#[cfg(verus_keep_ghost)]
use node::{
    is_looked_for, is_mark, is_step, lemma_first_members, lemma_looked_for, lemma_put_in_order,
    lemma_put_reuse, lemma_reads_bool, lemma_reads_either, lemma_reads_open, lemma_reads_set,
    lemma_step, reach, texts_of,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
use opentide_sigma::rule::Word;
#[cfg(verus_keep_ghost)]
use plan::{lemma_correlation, lemma_mapped};

/// The name of a step: the number of its rule, from 1.
#[verus_spec(r =>
    ensures
        r@ == decimal(n as nat),
    decreases n,
)]
fn step_name(n: u64) -> String {
    let mut out = if n >= 10 {
        step_name(n / 10)
    } else {
        String::new()
    };
    out.push((48 + (n % 10) as u8) as char);
    proof! { assert(out@ =~= decimal(n as nat)); }
    out
}

/// The terms of a step's key.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|j: int, x: means::Term|
            0 <= j < r@.len() && #[trigger] says_term(r@[j].formal(), x) ==> x == means::Term::Field(
                super::says::by_column(keys@[j].text@),
                None,
            ),
)]
fn key_terms(keys: &[&Word]) -> Vec<Term> {
    let mut all: Vec<Term> = Vec::with_capacity(keys.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq().map_values(|w: &&Word| *w) == keys@,
            all@.len() == iter.index(),
            forall|j: int, x: means::Term|
                0 <= j < all@.len() && #[trigger] says_term(all@[j].formal(), x) ==> x
                    == means::Term::Field(super::says::by_column(keys@[j].text@), None),
    ))]
    for key in keys {
        let name = by(&key.text);
        all.push(Term::field(&name, None));
    }
    all
}

/// The column of a key in the row of the first step, which has the keys of all.
#[verus_spec(r =>
    ensures
        r@ == "1."@ + super::says::by_column(key.text@),
)]
fn of_first(key: &Word) -> String {
    let mut name = "1.".to_owned();
    name.push_str(&by(&key.text));
    name
}

/// The columns that a correlation gives to another one that names it: its keys, which the rows of
/// the first step have, and the times of its first and its last event.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len() + 2,
        forall|j: int| 0 <= j < r@.len() ==> is_mark(#[trigger] r@[j], j, texts_of(keys@)),
)]
fn marks(keys: &[&Word]) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq().map_values(|w: &&Word| *w) == keys@,
            set@.len() == iter.index(),
            forall|j: int| 0 <= j < set@.len() ==> is_mark(#[trigger] set@[j], j, texts_of(keys@)),
    ))]
    for key in keys {
        let name = by(&key.text);
        let of = Term::field(&of_first(key), None);
        set.push((name, of));
    }
    set.push((FIRST.to_owned(), Term::field("first", None)));
    set.push((LAST.to_owned(), Term::field("last", None)));
    set
}

impl Whole<'_> {
    /// A step for each rule's rows, named by its number.
    #[verus_spec(r =>
        ensures
            r@.len() == inputs@.len(),
            is_width(width_of(*self)) ==> forall|n: int, s: means::Step|
                0 <= n < r@.len() && #[trigger] crate::made::nodes::says_step(r@[n].formal(), s)
                    ==> is_step(s, n, inputs@[n], texts_of(keys@), time_of(self.nested),
                        width_of(*self)),
    )]
    fn steps(&self, keys: &[&Word], inputs: Vec<Plan>) -> Vec<Step> {
        proof_decl! {
            let ghost all = inputs@;
            let ghost (names, time, longest) = (texts_of(keys@), time_of(self.nested), width_of(*self));
        }
        let total = inputs.len();
        let mut out: Vec<Step> = Vec::with_capacity(total);
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == all,
                total == all.len(),
                names == texts_of(keys@),
                time == time_of(self.nested),
                longest == width_of(*self),
                out@.len() == iter.index(),
                is_width(longest) ==> forall|n: int, s: means::Step|
                    0 <= n < out@.len() && #[trigger] crate::made::nodes::says_step(out@[n].formal(), s)
                        ==> is_step(s, n, all[n], names, time, longest),
        ))]
        for plan in inputs {
            let n = out.len();
            let name = step_name(n as u64 + 1);
            let mut key = key_terms(keys);
            let no_frame = Term::constant(Constant::Int(0));
            proof! { lemma_zero(no_frame); }
            key.push(self.frame(no_frame, self.time_column()));
            proof_decl! { let ghost (terms, input) = (key@, plan); }
            let step = Step::new(&name, plan, key);
            proof! {
                assert forall|s: means::Step| is_width(longest) && #[trigger] crate::made::nodes::says_step(step.formal(), s)
                    implies is_step(s, n as int, input, names, time, longest) by {
                    lemma_step(step, name@, input, terms, names, time, longest, n as int, s);
                }
            }
            out.push(step);
        }
        out
    }

    /// The longest from the first row of an occurrence to the last: the `timespan`. A part of a
    /// grid of months can be longer than the mean months of the `timespan` are, so where time frames
    /// lie on a grid it is the longest time there is, and the key of the grid alone holds them in.
    #[verus_spec(r =>
        ensures
            !(r.formal() is Null),
            forall|c: means::Choice<int>| #[trigger] opentide_semantics::form::lasting(r.formal())
                == Some(c) ==> c == reach(self.within.0 as int, width_of(*self)),
    )]
    fn longest(&self) -> Limit<Duration> {
        if self.months.is_none() {
            let r = Limit::stated(self.within);
            proof! {
                assert forall|c: means::Choice<int>| #[trigger]
                    opentide_semantics::form::lasting(r.formal()) == Some(c) implies c == reach(
                    self.within.0 as int,
                    width_of(*self),
                ) by {
                    crate::made::nodes::lemma_lasting(self.within, c);
                }
            }
            return r;
        }
        let why = unknown("time_frame");
        let most = Duration(i64::MAX);
        proof_decl! { let ghost given = why; }
        let r = Limit::open(&why, self.within, most);
        proof! {
            assert(given.name() == "sigma:"@ + "time_frame"@);
            assert forall|c: means::Choice<int>| #[trigger]
                opentide_semantics::form::lasting(r.formal()) == Some(c) implies c == reach(
                self.within.0 as int,
                width_of(*self),
            ) by {
                crate::made::nodes::lemma_lasting_either(given, self.within, most, c);
            }
        }
        r
    }

    /// The `sequence` of the steps.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> is_looked_for(
                    p,
                    steps@,
                    time_of(self.nested),
                    self.within.0 as int,
                    width_of(*self),
                    keyed,
                    ordered,
                ),
    )]
    fn looked_for(&self, steps: Vec<Step>, keyed: bool, ordered: bool) -> Plan {
        proof_decl! {
            let ghost all = steps@;
            let ghost time = time_of(self.nested);
        }
        let why = unknown("edge");
        let edge = Choice::open(&why, Edge::Stays, Edge::Splits);
        proof! { lemma_reads_open(why, "edge"@, Edge::Stays, Edge::Splits); }
        let ties = if ordered {
            let why = unknown("same_time");
            proof! { lemma_reads_open(why, "same_time"@, StepTies::Apart, StepTies::Together); }
            Choice::open(&why, StepTies::Apart, StepTies::Together)
        } else {
            proof! { lemma_reads_set(StepTies::Together); }
            Choice::of(StepTies::Together)
        };
        let pick = Choice::of(PickKind::Every);
        proof! { lemma_reads_set(PickKind::Every); }
        let missing = if keyed {
            missing_key()
        } else {
            proof! { lemma_reads_set(MissingKey::Same); }
            Choice::of(MissingKey::Same)
        };
        let order = Order(vec![(
            self.time(),
            Choice::of(Dir::Asc),
            Choice::of(Place::Last),
        )]);
        let within = self.longest();
        proof_decl! {
            let ghost length = self.within.0 as int;
            let ghost width = width_of(*self);
        }
        proof_decl! {
            let ghost order_is = order;
            let ghost written = seq![
                crate::made::each(all),
                order.formal(),
                ties.formal(),
                pick.formal(),
                within.formal(),
                edge.formal(),
            ];
            let ghost missing_is = Some(missing.formal());
        }
        let plan = Plan::sequence(
            steps,
            Sequence {
                order,
                ties,
                within: Some((within, edge)),
                pick,
                missing_key: Some(missing),
            },
        );
        proof_decl! { let ghost first = plan.formal(); }
        proof! { lemma_first_members(first, written, missing_is); }
        if ordered {
            let why = unknown("same_event");
            let reuse = Choice::open(&why, false, true);
            proof_decl! { let ghost reuse_is = reuse.formal(); }
            let made = plan.with("reuse", reuse);
            proof! {
                lemma_reads_either(why, "same_event"@);
                lemma_put_reuse(first, made.formal(), reuse_is, written, missing_is, None);
                assert forall|p: means::Plan| #[trigger] says_plan(made.formal(), p)
                    implies is_looked_for(p, all, time, length, width, keyed, ordered) by {
                    lemma_looked_for(made.formal(), p, all, order_is, within.formal(), length,
                        width, written,
                        missing_is, None, reuse_is, time, keyed, ordered);
                }
            }
            made
        } else {
            let one = plan.with("in_order", false);
            proof_decl! { let ghost second = one.formal(); }
            let made = one.with("reuse", true);
            proof! {
                lemma_reads_bool(false);
                lemma_reads_bool(true);
                let (no, yes) = (false.formal(), true.formal());
                lemma_put_in_order(first, second, no, written, missing_is);
                lemma_put_reuse(second, made.formal(), yes, written, missing_is, Some(no));
                assert forall|p: means::Plan| #[trigger] says_plan(made.formal(), p)
                    implies is_looked_for(p, all, time, length, width, keyed, ordered) by {
                    lemma_looked_for(made.formal(), p, all, order_is, within.formal(), length,
                        width, written,
                        missing_is, Some(no), yes, time, keyed, ordered);
                }
            }
            made
        }
    }

    /// A row for each time that every rule matched within the time frame.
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
        proof_decl! { let ghost all = inputs@; }
        let keys = self.keys();
        let steps = self.steps(&keys, inputs);
        proof_decl! { let ghost made = steps@; }
        let ordered = self.kind == "temporal_ordered";
        let found = self.looked_for(steps, !keys.is_empty(), ordered);
        proof_decl! { let ghost every = found; }
        let plan = self.kept(found, &keys);
        if !self.inner {
            proof! {
                assert forall|rules: Rules, p: means::Plan| #[trigger] is_whole(*self, rules)
                    && near(self.kind@) && #[trigger] says_plan(plan.formal(), p)
                    implies exists|qs: Seq<means::Plan>| #[trigger] are_plans(all, qs)
                        && gives_occurrences(rules, *self.of, self.inner, qs, p) by {
                    lemma_span(*self.of);
                    lemma_correlation(*self, rules, p, every, all, made, keys@, ordered);
                }
            }
            return plan;
        }
        let set = marks(&keys);
        proof_decl! { let ghost (marked, below) = (set@, plan); }
        let r = plan.map(set);
        proof! {
            assert forall|rules: Rules, p: means::Plan| #[trigger] is_whole(*self, rules)
                && near(self.kind@) && #[trigger] says_plan(r.formal(), p)
                implies exists|qs: Seq<means::Plan>| #[trigger] are_plans(all, qs)
                    && gives_occurrences(rules, *self.of, self.inner, qs, p) by {
                lemma_span(*self.of);
                lemma_mapped(*self, rules, p, r.formal(), below, every, all, made, keys@, marked, ordered);
            }
        }
        r
    }
}
