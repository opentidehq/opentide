//! What makes Splunk refuse the window of a search, so that the run gives nothing: a value that it
//! reads as no time, a time that it does not hold, and a start after the end.

use super::Lowering;
use super::plain::When;
use super::time::{Step, Unit, characters, cut_behind, digits_from, number, step};
use crate::form::{Constant, Keys, Limit, Op, Order, Plan, Predicate, Term};
use crate::index::beside;
use crate::words::{PastKeep, Truth};
use vstd::prelude::*;

/// The last second that a time of Splunk holds, 2038-01-19T03:14:07Z.
pub(super) const LAST: i64 = 2_147_483_647;

/// Seconds that a value may go back and surely stay after the epoch: a run starts later than 2^30
/// seconds after it, in January 2004, and this is half of that.
const NEAR: i64 = 536_870_912;

/// A day, in seconds.
const DAY: i64 = 86_400;

/// Whether Splunk refuses something.
pub(super) enum Refusal {
    /// In no run.
    Never,
    /// In every run.
    Always,
    /// Where this is true, which goes by when the run starts.
    When(Predicate),
}

/// How far before the start of the run a time is, in seconds: from `least` to `most`.
#[derive(Clone, Copy)]
struct Back {
    least: i64,
    most: i64,
}

/// Whether a value ends in an offset, behind which Splunk lets white space be.
pub(super) fn ends_in_offset(of: &[char]) -> bool {
    let mut to = of.len();
    while to > 0 {
        to -= 1;
        if of[to] == '@' {
            return false;
        }
        if of[to] == '+' || of[to] == '-' {
            return true;
        }
    }
    false
}

/// How far back one part of a modifier goes. `None` for one that goes ahead.
fn back_by(part: Step) -> Option<Back> {
    match part {
        Step::Snap(Unit::Seconds(each)) => Some(Back { least: 0, most: each }),
        Step::Snap(Unit::Days(_)) => Some(Back {
            least: 0,
            most: 2 * DAY,
        }),
        Step::Snap(_) => Some(Back {
            least: 0,
            most: 367 * DAY,
        }),
        Step::Move {
            minus: true,
            many,
            by,
        } => {
            let each = match by {
                Unit::Seconds(each) => each,
                Unit::Days(each) => each * DAY,
                _ => return None,
            };
            if many > NEAR / each {
                return None;
            }
            let by = many * each;
            Some(Back {
                least: by,
                most: by,
            })
        }
        Step::Move { .. } => None,
    }
}

/// How far back a value goes from the start of the run, where it only goes back, and not far.
fn back(of: &str) -> Option<Back> {
    if of == "now" || of == "now()" {
        return Some(Back { least: 0, most: 0 });
    }
    let mut text = String::new();
    text.push_str(of);
    let all = characters(of);
    if all.len() > 1 && all[0] == '-' && digits_from(&all, 1) {
        text.push('s');
    }
    let all = characters(&text);
    if all.is_empty() {
        return None;
    }
    let mut total = Back { least: 0, most: 0 };
    let mut at = 0;
    while at < all.len() {
        let (part, next) = step(&all, at, all.len())?;
        let by = back_by(part)?;
        total = Back {
            least: total.least + by.least,
            most: total.most + by.most,
        };
        if total.most > NEAR {
            return None;
        }
        at = next;
    }
    Some(total)
}

/// Whether a length is one that 64 bits of nanoseconds do not hold: 292 years.
fn too_long(many: i64, by: Unit) -> bool {
    let each = match by {
        Unit::Seconds(1) => return false,
        Unit::Seconds(each) => each,
        Unit::Days(each) => each * DAY,
        _ => return false,
    };
    many > i64::MAX / 1_000_000_000 / each
}

/// Whether a value goes so far that its time is one no run has.
fn far(of: &str) -> bool {
    let all = characters(of);
    let mut at = 0;
    while at < all.len() {
        let Some((part, next)) = step(&all, at, all.len()) else {
            return false;
        };
        match part {
            Step::Snap(Unit::Days(7)) | Step::Move { by: Unit::Month | Unit::Year, .. } => {
                return false;
            }
            Step::Move { many, by, .. } if too_long(many, by) => return true,
            _ => {}
        }
        at = next;
    }
    false
}

/// The whole number of seconds that a value is, where it is digits alone.
fn whole(of: &str) -> Option<i64> {
    let all = characters(of);
    if all.is_empty() || !digits_from(&all, 0) {
        return None;
    }
    number(&all)
}

/// A term that is before another.
fn is_before(one: &Term, other: Term) -> Predicate {
    beside(one, Op::Lt, other)
}

/// A term that stops the run where a condition holds, and else has the value of another. The
/// condition is one of the run and not of an event: it is asked over a row of its own, which the
/// run fails on as it does on one row too many.
pub(super) fn stopped(on: Predicate, of: Term) -> Term {
    let row = Plan::values(
        vec!["one".to_owned()],
        vec![vec![Term::constant(Constant::Bool(true))]],
    );
    let none = row
        .filter(on)
        .keep(Limit::stated(0), Keys::None, Order(Vec::new()))
        .past(PastKeep::Fail);
    Term::call("coalesce", vec![Term::scalar(none, "one"), of])
}

/// One refusal for both.
pub(super) fn either(one: Refusal, other: Refusal) -> Refusal {
    match (one, other) {
        (Refusal::Always, _) | (_, Refusal::Always) => Refusal::Always,
        (Refusal::Never, one) | (one, Refusal::Never) => one,
        (Refusal::When(one), Refusal::When(other)) => {
            Refusal::When(Predicate::some_of(vec![one, other]))
        }
    }
}

/// What the run fails on, as a condition. `None` where it never does.
pub(super) fn condition(of: Refusal) -> Option<Predicate> {
    match of {
        Refusal::Never => None,
        Refusal::Always => Some(Predicate::literal(Truth::True)),
        Refusal::When(p) => Some(p),
    }
}

impl Lowering<'_> {
    /// When Splunk refuses the value of a word of the window.
    fn refusal(&mut self, of: &When) -> Refusal {
        let cut = cut_behind(&of.value);
        let written = characters(&cut);
        if cut != of.value && !ends_in_offset(&written) {
            return Refusal::Always;
        }
        if !written.is_empty() && digits_from(&written, 0) {
            return match number(&written) {
                Some(seconds) if seconds <= LAST => Refusal::Never,
                _ => Refusal::Always,
            };
        }
        if back(&cut).is_some() {
            return Refusal::Never;
        }
        match self.moment(&of.value) {
            Some(at) => {
                let first = is_before(&at, Term::constant(Constant::Time(0)));
                let last = Term::constant(Constant::Time(LAST * 1_000_000_000));
                Refusal::When(Predicate::some_of(vec![first, is_before(&last, at)]))
            }
            None if far(&cut) => Refusal::Always,
            None => Refusal::Never,
        }
    }

    /// When Splunk refuses one of the values.
    pub(super) fn refusals(&mut self, times: &[When]) -> Refusal {
        let mut all = Refusal::Never;
        let mut i = 0;
        while i < times.len() {
            let one = self.refusal(&times[i]);
            all = either(all, one);
            i += 1;
        }
        all
    }

    /// When a start is after an end, which is the start of the run where it is not written.
    pub(super) fn disorder(&mut self, from: &When, to: Option<&When>) -> Refusal {
        let start = cut_behind(&from.value);
        let end = match to {
            Some(to) => cut_behind(&to.value),
            None => "now".to_owned(),
        };
        if let (Some(from), Some(to)) = (back(&start), back(&end)) {
            if from.least >= to.most {
                return Refusal::Never;
            }
            if from.most < to.least {
                return Refusal::Always;
            }
        }
        if let Some(from) = whole(&start) {
            if from <= NEAR && back(&end).is_some() {
                return Refusal::Never;
            }
            if let Some(to) = whole(&end) {
                return if from > to {
                    Refusal::Always
                } else {
                    Refusal::Never
                };
            }
        }
        let Some(from) = self.moment(&from.value) else {
            return Refusal::Never;
        };
        let to = match to {
            Some(to) => self.moment(&to.value),
            None => Some(Term::now()),
        };
        match to {
            Some(to) => Refusal::When(is_before(&to, from)),
            None => Refusal::Never,
        }
    }
}
