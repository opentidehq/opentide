//! Splunk's words for times: `-1d@d`, `now`, `1h`.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning::terms;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, zone_of};
#[cfg(verus_keep_ghost)]
use super::times::{
    a_unit, after_part, along, asked, asked_time, carries, counted, first_part, gives_up, is_mark,
    lemma_along_end, lemma_along_given_up, lemma_along_start, lemma_along_step, lemma_along_unread,
    lemma_bin_step, lemma_dates, lemma_day_step, lemma_digits_word, lemma_format_worth,
    lemma_from_now, lemma_leading_is, lemma_move_step, lemma_no_space, lemma_now_worth,
    lemma_one_digit, lemma_parse_worth, lemma_past, lemma_seconds_off, lemma_step_read,
    lemma_unmarked_is, no_step, on_way, says_step, small, stands, start_in, step_of,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::format_time;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Held};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::within_a_day;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;

#[verus_verify]
const DAY: i64 = 86_400;

/// A unit, as a length where it always has one.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Unit {
    Seconds(i64),
    /// A day of the calendar, or seven.
    Days(i64),
    Month,
    Year,
}

#[verus_spec(r =>
    ensures
        match r {
            Some(by) => terms::unit(of@) == Some(step_of(by)) && a_unit(by),
            None => terms::unit(of@) is None,
        },
)]
fn unit(of: &str) -> Option<Unit> {
    if of == "s" || of == "sec" || of == "secs" || of == "second" || of == "seconds" {
        Some(Unit::Seconds(1))
    } else if of == "m" || of == "min" || of == "mins" || of == "minute" || of == "minutes" {
        Some(Unit::Seconds(60))
    } else if of == "h" || of == "hr" || of == "hrs" || of == "hour" || of == "hours" {
        Some(Unit::Seconds(3600))
    } else if of == "d" || of == "day" || of == "days" {
        Some(Unit::Days(1))
    } else if of == "w" || of == "week" || of == "weeks" {
        Some(Unit::Days(7))
    } else if of == "mon" || of == "month" || of == "months" {
        Some(Unit::Month)
    } else if of == "y" || of == "yr" || of == "yrs" || of == "year" || of == "years" {
        Some(Unit::Year)
    } else {
        None
    }
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn characters(of: &str) -> Vec<char> {
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ == of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        out.push(c);
        proof! { assert(out@ =~= of@.take(iter.index() as int + 1)); }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Some characters as a text, with `A` to `Z` small. A unit is of small ASCII letters, and no
/// other letter has one of those as its small letter but the Kelvin sign, `k`, which no unit
/// has: so this names the unit that all of Unicode's small letters would.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == small(of@.subrange(from as int, to as int)),
)]
fn lowered(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == small(of@.subrange(from as int, i as int)),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i].to_ascii_lowercase());
        i += 1;
        proof! { assert(out@ =~= small(of@.subrange(from as int, i as int))); }
    }
    out
}

/// `15m`: how many, and of what.
#[verus_spec(r =>
    ensures
        match r {
            Some((many, by)) => {
                &&& many == counted(of@)
                &&& terms::unit(small(of@.skip(leading(of@) as int))) == Some(step_of(by))
                &&& a_unit(by)
            },
            None => counted(of@) > i64::MAX || terms::unit(
                small(of@.skip(leading(of@) as int)),
            ) is None,
        },
)]
#[expect(
    clippy::question_mark,
    reason = "a proof stands between the test and the return"
)]
fn amount(of: &str) -> Option<(i64, Unit)> {
    let of_chars = characters(of);
    let mut digits = 0;
    let mut many: i64 = 0;
    proof! { assert(of@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of_chars@ == of@,
            digits <= of@.len(),
            forall|i: int| 0 <= i < digits ==>
                vstd::std_specs::char::is_ascii_digit(#[trigger] of@[i]),
            many == digits_value(of@.take(digits as int)),
        decreases of@.len() - digits,
    ))]
    while digits < of_chars.len() && of_chars[digits].is_ascii_digit() {
        proof! { lemma_one_digit(of@, digits as int); }
        let digit = i64::from(of_chars[digits] as u32 - 48);
        let Some(shifted) = many.checked_mul(10) else {
            proof! { lemma_past(of@, digits as int); }
            return None;
        };
        let Some(next) = shifted.checked_add(digit) else {
            proof! { lemma_past(of@, digits as int); }
            return None;
        };
        many = next;
        digits += 1;
    }
    proof! { lemma_leading_is(of@, digits as int); }
    if digits == 0 {
        many = 1;
    }
    let rest = lowered(&of_chars, digits, of_chars.len());
    proof! { assert(of@.subrange(digits as int, of@.len() as int) =~= of@.skip(digits as int)); }
    Some((many, unit(&rest)?))
}

/// A length of time: `15m`, `1d`, or a number of seconds. A day is of the
/// calendar, which the second value says.
// unproved(pending #5244)
pub(super) fn span(of: &str) -> Option<(Duration, bool)> {
    if let Ok(seconds) = of.parse::<i64>() {
        return (seconds > 0).then(|| (Duration::seconds(seconds), false));
    }
    if !of.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    match amount(of)? {
        (n @ 1.., Unit::Seconds(each)) => Some((Duration::seconds(n.checked_mul(each)?), false)),
        (n @ 1.., Unit::Days(each)) => Some((
            Duration::seconds(n.checked_mul(each)?.checked_mul(DAY)?),
            true,
        )),
        _ => None,
    }
}

/// One part of a modifier: a snap to a unit, or so many of one away.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum Step {
    Snap(Unit),
    Move { minus: bool, many: i64, by: Unit },
}

/// Some characters as a text.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn between(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == of@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
        proof! { assert(out@ =~= of@.subrange(from as int, i as int)); }
    }
    out
}

/// The part of a modifier that starts at `at`, before `to`: what it says, and where the next
/// one starts.
#[verus_spec(r =>
    requires
        at < to <= of@.len(),
    ensures
        ({
            let s = of@.subrange(at as int, to as int);
            match r {
                Some((step, next)) => {
                    &&& at < next <= to
                    &&& of@.subrange(next as int, to as int) == after_part(s)
                    &&& says_step(step, s[0], first_part(s))
                },
                None => no_step(s[0], first_part(s)),
            }
        }),
)]
fn step(of: &[char], at: usize, to: usize) -> Option<(Step, usize)> {
    let sign = of[at];
    let mut end = at + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < end <= to <= of@.len(),
            forall|i: int| at < i < end ==> !is_mark(#[trigger] of@[i]),
        decreases to - end,
    ))]
    while end < to && !(of[end] == '+' || of[end] == '-' || of[end] == '@') {
        end += 1;
    }
    proof! {
        let s = of@.subrange(at as int, to as int);
        let body = s.skip(1);
        assert forall|i: int| 0 <= i < end - at - 1 implies !is_mark(#[trigger] body[i]) by {
            assert(body[i] == of@[at + 1 + i]);
        }
        lemma_unmarked_is(body, end - at - 1);
        assert(first_part(s) =~= of@.subrange(at + 1, end as int));
        assert(after_part(s) =~= of@.subrange(end as int, to as int));
    }
    let part = between(of, at + 1, end);
    let step = if sign == '@' {
        let name = lowered(of, at + 1, end);
        let by = unit(&name)?;
        Step::Snap(by)
    } else if sign == '+' || sign == '-' {
        let (many, by) = amount(&part)?;
        Step::Move {
            minus: sign == '-',
            many,
            by,
        }
    } else {
        return None;
    };
    Some((step, end))
}

/// Where the text of a modifier is without the white space around it.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= of@.len(),
        (forall|i: int| 0 <= i < of@.len() ==> !is_white_space(#[trigger] of@[i])) ==> r.0 == 0
            && r.1 == of@.len(),
)]
fn trimmed(of: &[char]) -> (usize, usize) {
    let mut from = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= of@.len(),
            (forall|i: int| 0 <= i < of@.len() ==> !is_white_space(#[trigger] of@[i])) ==> from
                == 0,
        decreases of@.len() - from,
    ))]
    while from < of.len() && of[from].is_whitespace() {
        from += 1;
    }
    let mut to = of.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= of@.len(),
            (forall|i: int| 0 <= i < of@.len() ==> !is_white_space(#[trigger] of@[i])) ==> to
                == of@.len(),
        decreases to,
    ))]
    while to > from && of[to - 1].is_whitespace() {
        to -= 1;
    }
    (from, to)
}

#[verus_verify]
impl Lowering<'_> {
    /// The start of the day, the month or the year a time is in, where the user
    /// is.
    #[verus_spec(r =>
        requires
            format@ == "%Y-%m-%d"@ || format@ == "%Y-%m-01"@ || format@ == "%Y-01-01"@,
        ensures
            forall|on: On, w: World, sc: Scope, t: int|
                #![trigger self.timely(on, w), worth(w, of, sc, Held::Time(t))]
                self.timely(on, w) && worth(w, of, sc, Held::Time(t)) && fits(t) && within_a_day(
                    terms::ahead_at(on, t),
                ) && fits(start_in(zone_of(on), format@, t)) ==> worth(
                    w,
                    r,
                    sc,
                    Held::Time(start_in(zone_of(on), format@, t)),
                ),
    )]
    pub(super) fn day(&self, of: Term, format: &str) -> Term {
        proof_decl! { let ghost given = of; }
        let args = vec![of];
        proof! { assert(args@ =~= seq![given]); }
        let call = Term::call("format_time", args);
        proof_decl! { let ghost c1 = call.formal(); }
        let first = call.with("format", format);
        proof_decl! { let ghost f1 = first.formal(); }
        let text = self.zoned(first);
        proof_decl! { let ghost t1 = text.formal(); }
        proof_decl! { let ghost read = text; }
        let args = vec![text];
        proof! { assert(args@ =~= seq![read]); }
        let call = Term::call("parse_time", args);
        proof_decl! { let ghost c2 = call.formal(); }
        let second = call.with("format", "%Y-%m-%d");
        proof_decl! { let ghost f2 = second.formal(); }
        let r = self.zoned(second);
        proof! {
            let zj1 = choose|j: formal::Json|
                #[trigger] self.writes_zone(j) && put_in(f1, "zone"@, j, t1);
            let zj2 = choose|j: formal::Json|
                #[trigger] self.writes_zone(j) && put_in(f2, "zone"@, j, r.formal());
            assert forall|on: On, w: World, sc: Scope, t: int|
                #![trigger self.timely(on, w), worth(w, given, sc, Held::Time(t))]
                self.timely(on, w) && worth(w, given, sc, Held::Time(t)) && fits(t) && within_a_day(
                    terms::ahead_at(on, t),
                ) && fits(start_in(zone_of(on), format@, t)) implies worth(
                w,
                r,
                sc,
                Held::Time(start_in(zone_of(on), format@, t)),
            ) by {
                let zone = zone_of(on);
                let shown = format_time(format@, zone, t);
                lemma_format_worth(*self, on, w, sc, given, c1, f1, zj1, read, format@, t);
                lemma_dates(zone, format@, t);
                lemma_parse_worth(
                    *self,
                    on,
                    w,
                    sc,
                    read,
                    c2,
                    f2,
                    zj2,
                    r,
                    shown,
                    start_in(zone, format@, t),
                );
            }
        }
        r
    }

    /// A time so many away, and cut down: `-1d@d`. `None` for what this does
    /// not read.
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World, sc: Scope, start: int|
                #[trigger] asked(*old(self), on, w, sc, from, modifier@, start) ==> (r matches Some(
                    term,
                ) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::relative(on, modifier@, start, false)->0),
                )),
    )]
    pub(super) fn relative(&mut self, from: Term, modifier: &str) -> Option<Term> {
        proof_decl! {
            let ghost me = *self;
            let ghost origin = from;
        }
        let mut at = from;
        let of = characters(modifier);
        let (mut next, end) = trimmed(&of);
        proof! {
            assert forall|on: On, w: World, sc: Scope, start: int|
                #[trigger] asked(me, on, w, sc, origin, modifier@, start) implies next == 0 && end
                == of@.len() by {
                lemma_no_space(on, modifier@, start, false);
            }
        }
        if next == end {
            return None;
        }
        proof! {
            lemma_along_start(me, origin, modifier@);
            if next == 0 && end == of@.len() {
                assert(of@.subrange(next as int, end as int) =~= modifier@);
            }
        }
        proof_decl! { let ghost whole = next == 0 && end == of@.len(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                me == *old(self),
                origin == from,
                self.stays(me),
                next <= end <= of@.len(),
                of@ == modifier@,
                whole ==> along(me, origin, modifier@, at, of@.subrange(next as int, end as int)),
                !whole ==> forall|on: On, w: World, sc: Scope, start: int|
                    !#[trigger] asked(me, on, w, sc, origin, modifier@, start),
            decreases end - next,
        ))]
        while next < end {
            proof_decl! {
                let ghost rest = of@.subrange(next as int, end as int);
                let ghost before = at;
                let ghost now = *self;
            }
            proof! { assert(rest[0] == of@[next as int]); }
            let Some((part, after)) = step(&of, next, end) else {
                proof! {
                    if whole {
                        lemma_along_unread(me, origin, modifier@, before, rest);
                    }
                }
                return None;
            };
            next = after;
            let Some(made) = self.one_step(at, part) else {
                proof! {
                    if whole {
                        lemma_along_given_up(
                            me,
                            *self,
                            origin,
                            modifier@,
                            before,
                            rest,
                            part,
                        );
                    }
                }
                return None;
            };
            at = made;
            proof! {
                if whole {
                    lemma_along_step(me, now, origin, modifier@, before, rest, part, at);
                }
            }
        }
        proof! {
            if whole {
                assert(of@.subrange(next as int, end as int) =~= Seq::empty());
                lemma_along_end(me, origin, modifier@, at);
            }
        }
        Some(at)
    }

    /// The term after one part of a modifier. `None` for what this does not read.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof of each arm")]
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            match r {
                Some(term) => carries(*old(self), at, part, term),
                None => gives_up(*final(self), at, part),
            },
    )]
    fn one_step(&mut self, at: Term, part: Step) -> Option<Term> {
        proof_decl! {
            let ghost me = *self;
            let ghost before = at;
        }
        match part {
            Step::Snap(Unit::Seconds(each)) => {
                let width = Duration::seconds(each);
                let args = vec![at];
                proof! { assert(args@ =~= seq![before]); }
                let call = Term::call("bin", args);
                proof_decl! { let ghost c = call.formal(); }
                let made = call.with("width", width);
                proof! {
                    reveal(carries);
                    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                        #![trigger me.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                        me.timely(on, w) && on_way(on, w, sc, before, rest, goal) && rest.len() > 0
                            && says_step(part, rest[0], first_part(rest)) implies on_way(
                        on,
                        w,
                        sc,
                        made,
                        after_part(rest),
                        goal,
                    ) by {
                        lemma_bin_step(on, w, sc, before, c, made, rest, width, goal);
                    }
                }
                Some(made)
            }
            Step::Snap(Unit::Days(each)) => {
                if each != 1 {
                    proof! {
                        reveal(gives_up);
                        assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                            #![trigger self.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                            !(self.timely(on, w) && on_way(on, w, sc, before, rest, goal)
                                && rest.len() > 0 && says_step(
                                part,
                                rest[0],
                                first_part(rest),
                            )) by {
                            if on_way(on, w, sc, before, rest, goal) && rest.len() > 0 && says_step(
                                part,
                                rest[0],
                                first_part(rest),
                            ) {
                                lemma_step_read(on, w, sc, before, rest, goal);
                            }
                        }
                    }
                    return None;
                }
                let made = self.day(at, "%Y-%m-%d");
                proof! {
                    reveal(carries);
                    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                        #![trigger me.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                        me.timely(on, w) && on_way(on, w, sc, before, rest, goal) && rest.len() > 0
                            && says_step(part, rest[0], first_part(rest)) implies on_way(
                        on,
                        w,
                        sc,
                        made,
                        after_part(rest),
                        goal,
                    ) by {
                        lemma_day_step(
                            *self, on, w, sc, before, made, rest, "%Y-%m-%d"@,
                            terms::Unit::Days(1), goal,
                        );
                    }
                }
                Some(made)
            }
            Step::Snap(Unit::Month) => {
                let made = self.day(at, "%Y-%m-01");
                proof! {
                    reveal(carries);
                    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                        #![trigger me.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                        me.timely(on, w) && on_way(on, w, sc, before, rest, goal) && rest.len() > 0
                            && says_step(part, rest[0], first_part(rest)) implies on_way(
                        on,
                        w,
                        sc,
                        made,
                        after_part(rest),
                        goal,
                    ) by {
                        lemma_day_step(
                            *self, on, w, sc, before, made, rest, "%Y-%m-01"@,
                            terms::Unit::Months(1), goal,
                        );
                    }
                }
                Some(made)
            }
            Step::Snap(Unit::Year) => {
                let made = self.day(at, "%Y-01-01");
                proof! {
                    reveal(carries);
                    assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                        #![trigger me.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                        me.timely(on, w) && on_way(on, w, sc, before, rest, goal) && rest.len() > 0
                            && says_step(part, rest[0], first_part(rest)) implies on_way(
                        on,
                        w,
                        sc,
                        made,
                        after_part(rest),
                        goal,
                    ) by {
                        lemma_day_step(
                            *self, on, w, sc, before, made, rest, "%Y-01-01"@,
                            terms::Unit::Months(12), goal,
                        );
                    }
                }
                Some(made)
            }
            Step::Move { minus, many, by } => self.offset(at, minus, many, by),
        }
    }

    /// The term so many of a unit later, or earlier. `None` for months, and for what
    /// does not fit 64 bits.
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            match r {
                Some(term) => carries(*old(self), at, Step::Move { minus, many, by }, term),
                None => gives_up(*final(self), at, Step::Move { minus, many, by }),
            },
    )]
    fn offset(&mut self, at: Term, minus: bool, many: i64, by: Unit) -> Option<Term> {
        proof_decl! {
            let ghost before = at;
            let ghost part = Step::Move { minus, many, by };
        }
        let length = match by {
            Unit::Seconds(each) => many.checked_mul(each),
            Unit::Days(each) => {
                let utc = match &self.zone {
                    Some(zone) => zone.as_str() == "UTC",
                    None => false,
                };
                if !utc {
                    self.clocks();
                }
                match many.checked_mul(each) {
                    Some(days) => days.checked_mul(DAY),
                    None => None,
                }
            }
            _ => None,
        };
        let Some(length) = length else {
            proof! {
                reveal(gives_up);
                assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                    #![trigger self.timely(on, w), on_way(on, w, sc, before, rest, goal)]
                    !(self.timely(on, w) && on_way(on, w, sc, before, rest, goal)
                        && rest.len() > 0 && says_step(part, rest[0], first_part(rest))) by {
                    if on_way(on, w, sc, before, rest, goal) && rest.len() > 0 && says_step(
                        part,
                        rest[0],
                        first_part(rest),
                    ) {
                        lemma_step_read(on, w, sc, before, rest, goal);
                    }
                }
            }
            return None;
        };
        proof_decl! { let ghost count = length; }
        let length = Duration::seconds(length);
        let constant = Constant::Duration(length);
        proof_decl! { let ghost written = constant; }
        let span = Term::constant(constant);
        proof_decl! { let ghost given = span; }
        let way = if minus { "subtract" } else { "add" };
        let args = vec![at, span];
        proof! { assert(args@ =~= seq![before, given]); }
        let made = Term::call(way, args);
        proof! {
            reveal(carries);
            assert forall|on: On, w: World, sc: Scope, rest: Text, goal: int|
                #![trigger old(self).timely(on, w), on_way(on, w, sc, before, rest, goal)]
                old(self).timely(on, w)
                    && on_way(on, w, sc, before, rest, goal)
                    && rest.len() > 0
                    && says_step(
                    part,
                    rest[0],
                    first_part(rest),
                ) implies on_way(on, w, sc, made, after_part(rest), goal) by {
                lemma_step_read(on, w, sc, before, rest, goal);
                lemma_move_step(
                    on, w, sc, before, given, made, rest, written, minus, many, by, length, goal,
                );
            }
        }
        Some(made)
    }

    #[verus_spec(
        ensures
            final(self).stays(*old(self)),
    )]
    fn clocks(&mut self) {
        self.note(
            "clock changes",
            0,
            "A day of `-1d` is one of the calendar where the user is: 23 or 25 hours when the \
             clocks change in it (measured over New York's change of November 2026). The module \
             has 24.",
        );
    }
}

/// Whether every character from `from` on is a digit `0` to `9`.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r <==> forall|i: int|
            from <= i < of@.len() ==> vstd::std_specs::char::is_ascii_digit(#[trigger] of@[i]),
)]
fn digits_from(of: &[char], from: usize) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            forall|k: int|
                from <= k < i ==> vstd::std_specs::char::is_ascii_digit(#[trigger] of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !of[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    true
}

/// The number that some digits write, where 64 bits hold it.
#[verus_spec(r =>
    requires
        forall|i: int|
            0 <= i < of@.len() ==> vstd::std_specs::char::is_ascii_digit(#[trigger] of@[i]),
    ensures
        match r {
            Some(n) => n == digits_value(of@) && n >= 0,
            None => digits_value(of@) > i64::MAX,
        },
)]
#[expect(
    clippy::question_mark,
    reason = "a proof stands between the test and the return"
)]
fn number(of: &[char]) -> Option<i64> {
    let mut i = 0;
    let mut n: i64 = 0;
    proof! {
        assert(of@.take(0) =~= Seq::empty());
        lemma_leading_is(of@, of@.len() as int);
        assert(of@.take(of@.len() as int) =~= of@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            leading(of@) == of@.len(),
            of@.take(of@.len() as int) == of@,
            forall|k: int|
                0 <= k < of@.len() ==> vstd::std_specs::char::is_ascii_digit(#[trigger] of@[k]),
            n == digits_value(of@.take(i as int)),
            n >= 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_one_digit(of@, i as int); }
        let digit = i64::from(of[i] as u32 - 48);
        let Some(shifted) = n.checked_mul(10) else {
            proof! { lemma_past(of@, i as int); }
            return None;
        };
        let Some(next) = shifted.checked_add(digit) else {
            proof! { lemma_past(of@, i as int); }
            return None;
        };
        n = next;
        i += 1;
    }
    Some(n)
}

#[verus_verify]
impl Lowering<'_> {
    /// The time `earliest=` or `latest=` gives.
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, of@) ==> (
                    r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::moment(on, of@)->0),
                )),
    )]
    pub(super) fn moment(&mut self, of: &str) -> Option<Term> {
        proof_decl! { let ghost me = *self; }
        let written = characters(of);
        let signed = !written.is_empty() && (written[0] == '+' || written[0] == '-');
        // With a sign and no unit, it is so many seconds from now.
        if signed && written.len() > 1 && digits_from(&written, 1) {
            let mut seconds = String::new();
            seconds.push_str(of);
            seconds.push('s');
            let now = Term::now();
            proof_decl! { let ghost from = now; }
            proof! { assert(seconds@ =~= of@.push('s')); }
            let r = self.relative(now, &seconds);
            proof! {
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, of@) implies (
                        r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::moment(on, of@)->0),
                )) by {
                    lemma_now_worth(w, from, sc);
                    lemma_seconds_off(me, on, w, sc, from, of@);
                }
            }
            return r;
        }
        if !signed && !written.is_empty() && digits_from(&written, 0) {
            proof! { lemma_leading_is(of@, of@.len() as int); }
            // `earliest=1` is the usual way to write "from the start".
            if let Some(seconds) = number(&written) {
                let Some(at) = seconds.checked_mul(1_000_000_000) else {
                    proof! {
                        assert forall|on: On, w: World, sc: Scope|
                            !#[trigger] asked_time(me, on, w, sc, of@) by {
                            lemma_digits_word(of@);
                        }
                    }
                    return None;
                };
                let constant = Constant::Time(at);
                proof_decl! { let ghost said = constant; }
                let term = Term::constant(constant);
                proof! {
                    assert forall|on: On, w: World, sc: Scope|
                        #[trigger] asked_time(me, on, w, sc, of@) implies worth(
                        w,
                        term,
                        sc,
                        Held::Time(terms::moment(on, of@)->0),
                    ) by {
                        lemma_digits_word(of@);
                        lemma_constant_worth(w, said, term, sc);
                    }
                }
                return Some(term);
            }
        }
        if of == "now" || of == "now()" {
            let now = Term::now();
            proof! {
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, of@) implies worth(
                    w,
                    now,
                    sc,
                    Held::Time(terms::moment(on, of@)->0),
                ) by {
                    lemma_now_worth(w, now, sc);
                    terms::lemma_whole_run(on);
                }
            }
            Some(now)
        } else {
            let now = Term::now();
            proof_decl! { let ghost from = now; }
            let r = self.relative(now, of);
            proof! {
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, of@) implies (
                        r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::moment(on, of@)->0),
                )) by {
                    lemma_now_worth(w, from, sc);
                    lemma_from_now(me, on, w, sc, from, of@);
                }
            }
            r
        }
    }
}

/// So many seconds.
pub(super) fn length(seconds: i64) -> Term {
    Term::constant(Constant::Duration(Duration::seconds(seconds)))
}

/// A number of seconds as a length of time.
pub(super) fn lasting(of: Term) -> Term {
    Term::call("cast", vec![of])
        .with("to", "duration")
        .with("unit", "1s")
}

/// `strftime`'s format in the module's letters: `None` where it has a letter
/// the module does not, or one Splunk was not asked about.
// unproved(pending #5244)
pub(super) fn format(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = of;
    while let Some(at) = rest.find('%') {
        out.push_str(rest.get(..at)?);
        let after = rest.get(at + 1..)?;
        let (letters, taken) = [
            ("3N", "%3f"),
            ("6N", "%6f"),
            ("9N", "%9f"),
            ("3Q", "%3f"),
            ("6Q", "%6f"),
            ("9Q", "%9f"),
            ("N", "%9f"),
            ("Q", "%3f"),
            ("f", "%6f"),
            ("F", "%Y-%m-%d"),
            ("T", "%H:%M:%S"),
            ("Y", "%Y"),
            ("m", "%m"),
            ("d", "%d"),
            ("H", "%H"),
            ("I", "%I"),
            ("M", "%M"),
            ("S", "%S"),
            ("p", "%p"),
            ("y", "%y"),
            ("j", "%j"),
            ("a", "%a"),
            ("A", "%A"),
            ("b", "%b"),
            ("B", "%B"),
            ("z", "%z"),
            ("%", "%%"),
        ]
        .into_iter()
        .find(|(letters, _)| after.starts_with(letters))?;
        out.push_str(taken);
        rest = after.get(letters.len()..)?;
    }
    out.push_str(rest);
    // A format of no letters has no word in a module.
    if out.is_empty() {
        return None;
    }
    Some(out)
}
