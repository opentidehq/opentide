//! EQL's pipes, `| head 5` and `| tail 5`: what they keep, from the rows before them.
//! What they mean is `meaning::pipes`.
//!
//! Verus: pending #5241
use opentide_eql::reading::{Events, Pipe};

use super::Work;
use super::condition::{Settled, settled};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Frame, Keys, Limit, Op, Order, Plan, Predicate,
    Term, Why,
};
use crate::words::{BoxRows, Dir, Place, Truth};

/// What a pipe reads.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Rows {
    Sequences,
    Events,
    /// The events of a query that asks for no category and nothing else.
    Everything,
    /// The events of one of which it isn't said whether it does.
    Unsure,
}

/// Whether an event query asks for anything: `any where true` does not.
// unproved(pending #5241)
pub(super) fn asks(events: &Events) -> Settled {
    if events.category.is_some() {
        return Settled::No;
    }
    events.condition.as_ref().map_or(Settled::Is(true), settled)
}

/// The largest count Elasticsearch takes: it reads a 32-bit signed integer.
const MOST: u32 = i32::MAX as u32;

/// What the pipes before one leave to it.
#[derive(Clone, Copy, Default)]
struct Run {
    /// A pipe before was a box, or the rows are not known: every later pipe is one.
    boxed: bool,
    /// The name of the first pipe, whether it is `tail`.
    kind: Option<bool>,
    /// The first pipe's end, and how many places are left of its window.
    first: Option<(bool, u32)>,
    /// Of sequences, whether the last pipe was a `tail`.
    last: Option<bool>,
    /// Of sequences, whether a pipe has already counted from the other end than the one before.
    turned: bool,
}

/// What one pipe does.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Step {
    /// The first `count` rows from an end.
    Keep { count: u32, latest: bool },
    /// Every row but the first `skip` from an end.
    After { skip: u32, latest: bool },
    /// What Elasticsearch is asked.
    Box,
}

/// Whether a pipe is `head <count>` or `tail <count>`, with one argument that
/// Elasticsearch takes: its count is of 31 bits.
fn counted(pipe: &Pipe) -> Option<u32> {
    let keeps = pipe.name == "head" || pipe.name == "tail";
    pipe.count
        .filter(|count| keeps && pipe.args.len() == 1 && *count <= MOST)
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
fn step(run: &mut Run, of: Rows, pipe: &Pipe) -> Step {
    let Some(count) = counted(pipe) else {
        run.boxed = true;
        return Step::Box;
    };
    if run.boxed || of == Rows::Unsure {
        run.boxed = true;
        return Step::Box;
    }
    let tail = pipe.name == "tail";
    if of == Rows::Sequences {
        if run.last.is_some_and(|last| last != tail) {
            if run.turned {
                run.boxed = true;
                return Step::Box;
            }
            run.turned = true;
        }
        run.last = Some(tail);
        return Step::Keep {
            count,
            latest: tail,
        };
    }
    let same = *run.kind.get_or_insert(tail) == tail;
    if let Some((latest, most)) = run.first
        && !same
        && count < most
    {
        run.first = Some((latest, count));
        return Step::After {
            skip: most - count,
            latest,
        };
    }
    let latest = if of == Rows::Everything { same } else { tail };
    let (_, most) = *run.first.get_or_insert((latest, count));
    run.first = run.first.map(|(latest, _)| (latest, most.min(count)));
    Step::Keep { count, latest }
}

impl Work<'_, '_> {
    /// `| head 5` and `| tail 5`.
    // unproved(pending #5241)
    pub(super) fn pipes(&mut self, mut plan: Plan, of: Rows, pipes: &[Pipe]) -> Plan {
        let mut run = Run::default();
        for pipe in pipes {
            let next = match step(&mut run, of, pipe) {
                Step::Keep { count, latest } => {
                    let order = if of == Rows::Sequences {
                        let by = Term::field("last", None);
                        Order(vec![(by, towards(latest).into(), Place::Last.into())])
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

    /// The order of events, or the same from the latest.
    // unproved(pending #5241)
    fn towards(&self, latest: bool) -> Order {
        let mut order = self.ordered(Place::First);
        for (_, dir, place) in &mut order.0 {
            *dir = towards(latest).into();
            *place = if latest { Place::Last } else { Place::First }.into();
        }
        order
    }

    /// The events after the first `skip`.
    // unproved(pending #5241)
    fn after_place(&self, plan: Plan, latest: bool, skip: u32) -> Plan {
        const PLACE: &str = "$place";
        let place = Aggregate::new(PLACE, Agg::RowNumber);
        let place = plan.window(Keys::None, self.towards(latest), Frame::All, vec![place]);
        let of = Term::field(PLACE, None);
        let skip = Term::constant(Constant::Int(i64::from(skip)));
        let after = Predicate::test(of, Op::Gt, vec![skip], Truth::False);
        place.filter(after).without(vec![PLACE.to_owned()])
    }
}

/// A pipe that is not lowered.
// unproved(pending #5241)
fn boxed(plan: Plan, pipe: &Pipe) -> Plan {
    let args = pipe.args.iter();
    let args = args.map(|arg| Argument::Of(Term::text(&arg.text)));
    let of = Boxed::new(&pipe.name, Why::Unsupported, args.collect());
    Plan::boxed(of, vec![plan], BoxRows::Any)
}

const fn towards(latest: bool) -> Dir {
    if latest { Dir::Desc } else { Dir::Asc }
}
