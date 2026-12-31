//! EQL's pipes, `| head 5` and `| tail 5`: what they keep, from the rows before them.
//! What they mean is `meaning::pipes`.
//!
//! The decision, which pipe is a `keep`, which skips places and which is asked, is proved to be
//! the meaning's `run`: [`decide`]. So is what the nodes that skip places and that ask give of
//! the rows before them: `Work::after_place` and `boxed`. The chain of them is not yet (pending
//! #5241).
use opentide_eql::reading::{Events, Pipe};

use super::Work;
use super::condition::Settled;
#[cfg(verus_keep_ghost)]
use super::meaning::pipes::{
    Found, computed, counted as is_counted, found as found_of, run, run_after, turns,
};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Frame, Keys, Limit, Op, Order, Plan, Term,
    Why,
};
use crate::index::test;
use crate::words::{BoxRows, Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod after;
#[cfg(verus_keep_ghost)]
mod asked;
#[cfg(verus_keep_ghost)]
mod chain;
#[cfg(verus_keep_ghost)]
mod kept;
#[cfg(verus_keep_ghost)]
mod link;
#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
mod multi;
#[cfg(verus_keep_ghost)]
mod order;
#[cfg(verus_keep_ghost)]
mod rows;
mod said;
#[cfg(verus_keep_ghost)]
mod segment;
#[cfg(verus_keep_ghost)]
mod settle;
#[cfg(verus_keep_ghost)]
use self::after::{lemma_skips_toward, skips_toward};
#[cfg(verus_keep_ghost)]
use self::asked::{asks_pipe, lemma_asks_pipe, writes_text};
#[cfg(verus_keep_ghost)]
use self::model::{applied, cut, from_latest, lemma_decided, states};
#[cfg(verus_keep_ghost)]
use self::order::order_toward;
use self::said::settled_here;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, says_order};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// What a pipe reads.
#[verus_verify]
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Rows {
    Sequences,
    Events,
    /// The events of a query that asks for no category and nothing else.
    Everything,
    /// The events of one of which it isn't said whether it does.
    Unsure,
}

verus! {

impl Rows {
    /// What the meaning calls it.
    pub(super) open(super) spec fn found(self) -> Found {
        match self {
            Rows::Sequences => Found::Sequences,
            Rows::Events => Found::Events,
            Rows::Everything => Found::Everything,
            Rows::Unsure => Found::Unsure,
        }
    }
}

} // verus!

/// Whether an event query asks for anything: `any where true` does not. A mark that says it does
/// (`No`, `Is(false)`) or does not (`Is(true)`) is what the meaning says of the query, as far as
/// the pipes can tell; `Unsure` claims nothing, and then every pipe is asked.
#[verus_spec(r =>
    ensures
        r matches Settled::Is(b) ==> if b {
            found_of(Asks::Events(*events)) is Everything
        } else {
            found_of(Asks::Events(*events)) is Events
        },
        r is No ==> found_of(Asks::Events(*events)) is Events,
)]
pub(super) fn asks(events: &Events) -> Settled {
    if events.category.is_some() {
        return Settled::No;
    }
    match &events.condition {
        Some(condition) => settled_here(condition),
        None => Settled::Unsure,
    }
}

/// What the pipes before one leave to it.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) struct Run {
    /// A pipe before was a box, or the rows are not known: every later pipe is one.
    pub(super) boxed: bool,
    /// Whether the first pipe is a `tail`.
    pub(super) kind: Option<bool>,
    /// The first pipe's end, and how many places are left of its window.
    pub(super) first: Option<(bool, u32)>,
    /// Whether the last pipe was a `tail`.
    pub(super) last: Option<bool>,
    /// Whether a pipe has already counted from the other end than the one before.
    pub(super) turned: bool,
}

/// What one pipe does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Step {
    /// The first `count` rows from an end.
    Keep { count: u32, latest: bool },
    /// Every row but the first `skip` from an end.
    After { skip: u32, latest: bool },
    /// What Elasticsearch is asked.
    Box,
}

verus! {

/// What `step` does, as a function: the step it takes and what it leaves for the next.
pub(super) open(super) spec fn step_spec(run: Run, of: Rows, pipe: Pipe) -> (Step, Run) {
    if !is_counted(pipe) || run.boxed || of is Unsure {
        (Step::Box, Run { boxed: true, ..run })
    } else {
        let count = pipe.count->0;
        let tail = pipe.name@ == "tail"@;
        let turns = run.last is Some && run.last->0 != tail;
        if of is Sequences && turns && run.turned {
            (Step::Box, Run { boxed: true, ..run })
        } else {
            let run = Run { last: Some(tail), turned: run.turned || turns, ..run };
            if of is Sequences {
                (Step::Keep { count, latest: tail }, run)
            } else {
                let same = match run.kind {
                    Some(kind) => kind == tail,
                    None => true,
                };
                let run = Run {
                    kind: Some(
                        if run.kind is Some {
                            run.kind->0
                        } else {
                            tail
                        },
                    ),
                    ..run
                };
                match run.first {
                    Some((latest, most)) if !same && count < most => (
                        Step::After { skip: (most - count) as u32, latest },
                        Run { first: Some((latest, count)), ..run },
                    ),
                    _ => {
                        let latest = if of is Everything {
                            same
                        } else {
                            tail
                        };
                        let (end, most) = match run.first {
                            Some((end, most)) => (end, most),
                            None => (latest, count),
                        };
                        (
                            Step::Keep { count, latest },
                            Run {
                                first: Some(
                                    (
                                        end,
                                        if most < count {
                                            most
                                        } else {
                                            count
                                        },
                                    ),
                                ),
                                ..run
                            },
                        )
                    },
                }
            }
        }
    }
}

} // verus!

/// Whether a pipe is `head <count>` or `tail <count>`, with one argument that
/// Elasticsearch takes: its count is of 31 bits, at most 2147483647.
#[verus_spec(r =>
    ensures
        r is Some <==> is_counted(*pipe),
        r matches Some(count) ==> pipe.count == Some(count),
)]
fn counted(pipe: &Pipe) -> Option<u32> {
    proof! {
        reveal_strlit("head");
        reveal_strlit("tail");
    }
    let keeps = pipe.name.as_str() == "head" || pipe.name.as_str() == "tail";
    match pipe.count {
        Some(count) if keeps && pipe.args.len() == 1 && count <= 2_147_483_647 => Some(count),
        _ => None,
    }
}

/// What a pipe does, and what is left for the next one. Of events, a pipe that
/// is not of the first one's kind counts from where the first would have stopped,
/// also where there are fewer events: `head 10 | tail 2` is the ninth and the
/// tenth. Where the query asks for nothing, the first pipe keeps the latest events
/// whichever it is. Of sequences, Elasticsearch keeps one window of places and moves
/// it back inside the rows at the end: what a `keep` of each pipe gives is the same
/// until a pipe turns twice from one end to the other (`head 13 | tail 4 | head 1`
/// of eleven sequences is the tenth, and three `keep`s give the eighth), so that
/// pipe, and all after it, are asked.
#[verus_spec(r =>
    ensures
        r is Box <==> (old(run).boxed || of is Unsure
            || !computed(of.found(), old(run).last, old(run).turned, *pipe)),
        final(run).boxed == (old(run).boxed || r is Box),
        !(r is Box) ==> final(run).last == Some(pipe.name@ == "tail"@)
            && final(run).turned == (old(run).turned || turns(old(run).last, *pipe)),
        r matches Step::Keep { count, .. } ==> pipe.count == Some(count),
        r matches Step::After { skip, .. } ==> skip > 0,
        (r, *final(run)) == step_spec(*old(run), of, *pipe),
)]
fn step(run: &mut Run, of: Rows, pipe: &Pipe) -> Step {
    let Some(count) = counted(pipe) else {
        run.boxed = true;
        return Step::Box;
    };
    if run.boxed || matches!(of, Rows::Unsure) {
        run.boxed = true;
        return Step::Box;
    }
    proof! { reveal_strlit("tail"); }
    let tail = pipe.name.as_str() == "tail";
    let turns = match run.last {
        Some(last) => last != tail,
        None => false,
    };
    if matches!(of, Rows::Sequences) && turns && run.turned {
        run.boxed = true;
        return Step::Box;
    }
    run.last = Some(tail);
    run.turned = run.turned || turns;
    if matches!(of, Rows::Sequences) {
        return Step::Keep {
            count,
            latest: tail,
        };
    }
    let same = match run.kind {
        Some(kind) => kind == tail,
        None => {
            run.kind = Some(tail);
            true
        }
    };
    #[expect(clippy::collapsible_if, reason = "Verus reads no let chain")]
    if let Some((latest, most)) = run.first {
        if !same && count < most {
            run.first = Some((latest, count));
            return Step::After {
                skip: most - count,
                latest,
            };
        }
    }
    let latest = if matches!(of, Rows::Everything) {
        same
    } else {
        tail
    };
    let most = match run.first {
        Some((_, most)) => most,
        None => {
            run.first = Some((latest, count));
            count
        }
    };
    if let Some((end, _)) = run.first {
        run.first = Some((end, if most < count { most } else { count }));
    }
    Step::Keep { count, latest }
}

/// What each pipe does, from the first: the pipes that the meaning computes are kept or
/// skip places, and each one after them is asked.
#[verus_spec(r =>
    ensures
        r@.len() == pipes@.len(),
        forall|i: int|
            0 <= i < pipes@.len() ==> ((#[trigger] r@[i]) is Box <==> i >= run(of.found(), pipes@) as int),
        run(of.found(), pipes@) >= 1 ==> forall|line: Table|
            #[trigger] applied(r@.take(run(of.found(), pipes@) as int), from_latest(of, pipes@), line)
                =~= cut(of.found(), pipes@.take(run(of.found(), pipes@) as int), line),
)]
fn decide(of: Rows, pipes: &[Pipe]) -> Vec<Step> {
    let mut state = Run {
        boxed: false,
        kind: None,
        first: None,
        last: None,
        turned: false,
    };
    let mut steps = Vec::new();
    proof_decl! {
        let ghost total = run(of.found(), pipes@) as int;
        let ghost found = of.found();
    }
    proof! {
        lemma_run_ends(found, pipes@);
        assert(pipes@.skip(0) =~= pipes@);
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= pipes@.len(),
            steps@.len() == n,
            total == run(found, pipes@) as int,
            found == of.found(),
            state.boxed == (n > total),
            !(found is Unsure) && n <= total ==> run_after(found, state.last, state.turned, pipes@.skip(n as int)) as int == total - n,
            found is Unsure ==> total == 0,
            forall|i: int| 0 <= i < n ==> ((#[trigger] steps@[i]) is Box <==> i >= total),
            state == states(of, pipes@, n as nat).1,
            steps@ =~= states(of, pipes@, n as nat).0,
        decreases pipes@.len() - n,
    ))]
    while n < pipes.len() {
        proof_decl! { let ghost before = state; }
        let one = step(&mut state, of, &pipes[n]);
        proof! {
            let rest = pipes@.skip(n as int);
            assert(rest[0] == pipes@[n as int]);
            assert(rest.drop_first() =~= pipes@.skip(n as int + 1));
            if !(found is Unsure) && n <= total {
                lemma_run_after_ends(found, before.last, before.turned, rest);
            }
            reveal_with_fuel(states, 2);
            assert((one, state) == step_spec(before, of, pipes@[n as int]));
        }
        steps.push(one);
        proof! { assert(steps@ =~= states(of, pipes@, n as nat + 1).0); }
        n += 1;
    }
    proof! {
        if total >= 1 {
            assert forall|line: Table| #[trigger] applied(
                steps@.take(total),
                from_latest(of, pipes@),
                line,
            ) =~= cut(found, pipes@.take(total), line) by {
                lemma_decided(of, pipes@, line);
            }
        }
    }
    steps
}

verus! {

/// Where nothing is known of what is found, none is computed.
proof fn lemma_run_ends(found: Found, pipes: Seq<Pipe>)
    ensures
        run(found, pipes) <= pipes.len(),
        found is Unsure ==> run(found, pipes) == 0,
{
    crate::eql::meaning::pipes::lemma_run_after(found, None, false, pipes);
}

/// A run after a pipe that is computed, is one fewer on the pipes after it.
proof fn lemma_run_after_ends(found: Found, last: Option<bool>, turned: bool, pipes: Seq<Pipe>)
    ensures
        run_after(found, last, turned, pipes) > 0 ==> computed(found, last, turned, pipes[0])
            && run_after(found, last, turned, pipes) == 1 + run_after(
            found,
            Some(pipes[0].name@ == "tail"@),
            turned || turns(last, pipes[0]),
            pipes.drop_first(),
        ),
{
    crate::eql::meaning::pipes::lemma_run_after(found, last, turned, pipes);
}

} // verus!

#[verus_verify]
impl Work<'_, '_> {
    /// The order of events, or the same from the latest.
    #[verus_spec(r =>
        ensures
            forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) ==> o == means::Choice::Set(order_toward(self.context, latest)),
    )]
    pub(super) fn towards(&self, latest: bool) -> Order {
        let (dir, place) = if latest {
            (Dir::Desc, Place::Last)
        } else {
            (Dir::Asc, Place::First)
        };
        let mut keys = vec![(
            Term::field(&self.time(), None),
            Choice::of(dir),
            Choice::of(place),
        )];
        if let Some(name) = self.breaker() {
            let by = Term::field(&name, None);
            keys.push((by, Choice::of(dir), Choice::of(place)));
        }
        let r = Order(keys);
        proof! {
            assert forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) implies o == means::Choice::Set(order_toward(self.context, latest)) by {
                order::lemma_order_toward(r, self.context, latest, o);
            }
        }
        r
    }
}

impl Work<'_, '_> {
    /// `| head 5` and `| tail 5`.
    // unproved(pending #5241)
    pub(super) fn pipes(&mut self, mut plan: Plan, of: Rows, pipes: &[Pipe]) -> Plan {
        let steps = decide(of, pipes);
        for (pipe, step) in pipes.iter().zip(steps) {
            let next = match step {
                Step::Keep { count, latest } => {
                    let order = if matches!(of, Rows::Sequences) {
                        let by = Term::field("last", None);
                        let place = if latest { Place::Last } else { Place::First };
                        Order(vec![(by, towards(latest).into(), place.into())])
                    } else {
                        self.towards(latest)
                    };
                    plan.keep(Limit::stated(count), Keys::None, order)
                }
                Step::After { skip, latest } => self.after_place(plan, latest, skip),
                Step::Box => boxed(plan, pipe),
            };
            plan = self.placed(next, pipe.at);
            plan = self.lower.s.eased(plan);
        }
        plan
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The events after the first `skip`.
    #[verus_spec(r =>
        ensures
            skips_toward(plan.formal(), r.formal(), self.context, latest, skip),
    )]
    fn after_place(&self, plan: Plan, latest: bool, skip: u32) -> Plan {
        const PLACE: &str = "$place";
        proof_decl! { let ghost input = plan.formal(); }
        let place = Aggregate::new(PLACE, Agg::RowNumber);
        let order = self.towards(latest);
        proof_decl! { let ghost by = order.formal(); }
        let aggs_of = vec![place];
        proof_decl! { let ghost aggs = aggs_of@; }
        let place = plan.window(Keys::None, order, Frame::All, aggs_of);
        proof_decl! { let ghost window = place.formal(); }
        let of = Term::field(PLACE, None);
        let count = Term::constant(Constant::Int(i64::from(skip)));
        proof_decl! { let ghost (place_of, past) = (of, count); }
        let after = test(of, Op::Gt, vec![count]);
        proof_decl! { let ghost meets = after; }
        let rest = place.filter(after);
        proof_decl! { let ghost filter = rest.formal(); }
        let drop = vec![PLACE.to_owned()];
        proof_decl! { let ghost dropped = drop@; }
        let r = rest.without(drop);
        proof! {
            let ones = seq![aggregate_json("$place"@, Agg::RowNumber)];
            assert(each(aggs)->List_0 =~= ones);
            assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
            assert(each_pair(Seq::empty())->List_0 =~= Seq::empty());
            assert(each(dropped)->List_0 =~= seq![formal::Json::Str("$place"@)]);
            let nothing = formal::Json::List(Seq::empty());
            let (every, only) = (Frame::All.formal(), formal::Json::List(ones));
            assert(seq![("input"@, input), ("partition"@, nothing)] + Seq::empty() + seq![("order"@, by)]
                + seq![("frame"@, every)] + seq![("aggs"@, only)] =~= seq![
                ("input"@, input), ("partition"@, nothing), ("order"@, by), ("frame"@, every), ("aggs"@, only),
            ]);
            lemma_skips_toward(
                r.formal(), filter, window, input, by, meets, place_of, past, self.context, latest, skip,
            );
        }
        r
    }
}

/// A pipe that is not lowered.
#[verus_verify]
#[verus_spec(r =>
    ensures
        asks_pipe(plan.formal(), r.formal(), *pipe),
)]
fn boxed(plan: Plan, pipe: &Pipe) -> Plan {
    proof_decl! { let ghost input = plan; }
    let mut args: Vec<Argument> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= pipe.args@.len(),
            args@.len() == n,
            forall|i: int| 0 <= i < n ==> writes_text(#[trigger] args@[i], pipe.args@[i].text@),
        decreases pipe.args@.len() - n,
    ))]
    while n < pipe.args.len() {
        args.push(Argument::Of(Term::text(&pipe.args[n].text)));
        n += 1;
    }
    let of = Boxed::new(&pipe.name, Why::Unsupported, args);
    proof_decl! { let ghost called = of; }
    let inputs = vec![plan];
    proof_decl! { let ghost over = inputs@; }
    let r = Plan::boxed(of, inputs, BoxRows::Any);
    proof! {
        assert(over =~= seq![input]);
        lemma_asks_pipe(called, input, r.formal(), *pipe);
    }
    r
}

const fn towards(latest: bool) -> Dir {
    if latest { Dir::Desc } else { Dir::Asc }
}
