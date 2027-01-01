//! Splunk's words for times: `-1d@d`, `now`, `1h`.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Span, time_span};
#[cfg(verus_keep_ghost)]
use super::meaning::terms;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, zone_of};
use super::refused::{LAST, ends_in_offset};
#[cfg(verus_keep_ghost)]
use super::times::{
    a_unit, after_part, along, asked, asked_time, carries, counted, digits_alone, first_part,
    gives_up, is_mark, lemma_along_end, lemma_along_given_up, lemma_along_start, lemma_along_step,
    lemma_along_unread, lemma_bin_carries, lemma_cut_moment, lemma_cut_once, lemma_dates,
    lemma_day_carries, lemma_digits_word, lemma_fold_small, lemma_format_none, lemma_format_worth,
    lemma_from_now, lemma_gives_up, lemma_leading_is, lemma_move_carries, lemma_not_digits,
    lemma_now_worth, lemma_one_digit, lemma_parse_none, lemma_parse_worth, lemma_past,
    lemma_read_value, lemma_seconds_off, lemma_signed_digits, lemma_step_parses, lemma_too_many,
    lemma_unit_starts, lemma_unmarked_is, lemma_whole_digits, lemma_wide, no_step, parses,
    past_digits, reachable, says_step, small, start_in, step_of, takes, white_refused,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, put_in, says_term};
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
use opentide_semantics::text::{digits_value, fits, fold, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Held};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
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
    requires
        fold(Case::Ascii, of@) == of@,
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
pub(super) fn characters(of: &str) -> Vec<char> {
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

/// Some characters as a text, with `A` to `Z` small. That finds the same units as Unicode's
/// small letters: beyond ASCII only the Kelvin sign and `İ` become ASCII letters, and no unit
/// has either.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == small(of@.subrange(from as int, to as int)),
)]
pub(super) fn lowered(of: &[char], from: usize, to: usize) -> String {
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
                &&& terms::unit(of@.skip(leading(of@) as int)) == Some(step_of(by))
                &&& a_unit(by)
            },
            None => counted(of@) > i64::MAX || terms::unit(of@.skip(leading(of@) as int)) is None,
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
    proof! {
        assert(of@.subrange(digits as int, of@.len() as int) =~= of@.skip(digits as int));
        lemma_fold_small(of@.skip(digits as int));
    }
    Some((many, unit(&rest)?))
}

/// The length of a `span` of `_time`: `15m`, `1d`, `h`, or a number of seconds. A day is of the
/// calendar, which the second value says. None where the meaning has none, and where 64 bits do
/// not hold its nanoseconds.
#[verus_spec(r =>
    ensures
        match r {
            Some((width, false)) => time_span(of@) == Some(Span::Fixed(width.0 as int)),
            Some((width, true)) => time_span(of@) matches Some(Span::Days(many))
                && width.0 == many * 86_400 * 1_000_000_000,
            None => match time_span(of@) {
                Some(Span::Fixed(width)) => width > i64::MAX,
                Some(Span::Days(many)) => many * 86_400 * 1_000_000_000 > i64::MAX,
                _ => true,
            },
        },
)]
#[expect(
    clippy::question_mark,
    reason = "a proof stands between the test and the return"
)]
pub(super) fn span(of: &str) -> Option<(Duration, bool)> {
    let all = characters(of);
    if !all.is_empty() && digits_from(&all, 0) {
        proof! {
            lemma_leading_is(of@, of@.len() as int);
            assert(of@.skip(of@.len() as int) =~= Seq::empty());
        }
        let Some(seconds) = number(&all) else {
            return None;
        };
        if seconds == 0 {
            return None;
        }
        let Some(width) = seconds.checked_mul(1_000_000_000) else {
            return None;
        };
        return Some((Duration(width), false));
    }
    proof! {
        lemma_not_digits(of@);
        lemma_unit_starts(of@.skip(leading(of@) as int));
    }
    let Some((many, by)) = amount(of) else {
        proof! {
            if counted(of@) > i64::MAX {
                lemma_too_many(of@.skip(leading(of@) as int), counted(of@));
            }
        }
        return None;
    };
    if many <= 0 {
        return None;
    }
    let (each, days) = match by {
        Unit::Seconds(each) => (each, false),
        Unit::Days(1) => (DAY, true),
        _ => return None,
    };
    proof! { lemma_wide(many as int, each as int); }
    let Some(seconds) = many.checked_mul(each) else {
        return None;
    };
    let Some(width) = seconds.checked_mul(1_000_000_000) else {
        return None;
    };
    Some((Duration(width), days))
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
pub(super) fn between(of: &[char], from: usize, to: usize) -> String {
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
pub(super) fn step(of: &[char], at: usize, to: usize) -> Option<(Step, usize)> {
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
        proof! { lemma_fold_small(of@.subrange(at + 1, end as int)); }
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

/// A text without the white space behind it: Splunk reads `"-1d "` as `-1d`, and says
/// that white space in front is an error.
#[verus_spec(r =>
    ensures
        r@ == terms::without_white_behind(of@),
)]
pub(super) fn cut_behind(of: &str) -> String {
    let all = characters(of);
    let mut to = all.len();
    proof! { assert(of@.take(to as int) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            to <= of@.len(),
            terms::without_white_behind(of@.take(to as int)) == terms::without_white_behind(of@),
        decreases to,
    ))]
    while to > 0 && all[to - 1].is_whitespace() {
        proof! { assert(of@.take(to as int).drop_last() =~= of@.take(to - 1)); }
        to -= 1;
    }
    let r = between(&all, 0, to);
    proof! { assert(of@.subrange(0, to as int) =~= of@.take(to as int)); }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// The start of the day, the month or the year a time is in, where the user
    /// is.
    #[verus_spec(r =>
        requires
            format@ == "%Y-%m-%d"@ || format@ == "%Y-%m-01"@ || format@ == "%Y-01-01"@,
        ensures
            plainly(r.formal()),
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
            forall|on: On, w: World, sc: Scope|
                #![trigger self.timely(on, w), worth(w, of, sc, Held::Missing)]
                self.timely(on, w) && worth(w, of, sc, Held::Missing) ==> worth(
                    w,
                    r,
                    sc,
                    Held::Missing,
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
            assert forall|on: On, w: World, sc: Scope|
                #![trigger self.timely(on, w), worth(w, given, sc, Held::Missing)]
                self.timely(on, w) && worth(w, given, sc, Held::Missing) implies worth(
                w,
                r,
                sc,
                Held::Missing,
            ) by {
                lemma_format_none(*self, on, w, sc, given, c1, f1, zj1, read, format@);
                lemma_parse_none(*self, on, w, sc, read, c2, f2, zj2, r);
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
            r is Some ==> modifier@.len() > 0 && is_mark(modifier@[0]) && parses(modifier@),
            r matches Some(term) ==> plainly(term.formal()),
            forall|on: On, w: World, sc: Scope, start: int|
                #[trigger] asked(*old(self), on, w, sc, from, modifier@, start) ==> (r matches Some(
                    term,
                ) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::relative(on, modifier@, start)->0),
                )),
    )]
    pub(super) fn relative(&mut self, from: Term, modifier: &str) -> Option<Term> {
        proof_decl! {
            let ghost me = *self;
            let ghost origin = from;
        }
        let mut at = from;
        let of = characters(modifier);
        let mut next = 0;
        if of.is_empty() {
            return None;
        }
        proof! {
            lemma_along_start(me, origin, modifier@);
            assert(of@.skip(0) =~= modifier@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                me == *old(self),
                origin == from,
                self.stays(me),
                next <= of@.len(),
                of@ == modifier@,
                of@.len() > 0,
                next > 0 ==> is_mark(modifier@[0]) && plainly(at.formal()),
                parses(of@.skip(next as int)) ==> parses(modifier@),
                along(me, origin, modifier@, at, of@.skip(next as int)),
            decreases of@.len() - next,
        ))]
        while next < of.len() {
            proof_decl! {
                let ghost rest = of@.skip(next as int);
                let ghost before = at;
                let ghost now = *self;
            }
            proof! {
                assert(rest[0] == of@[next as int]);
                assert(of@.subrange(next as int, of@.len() as int) =~= rest);
            }
            let Some((part, after)) = step(&of, next, of.len()) else {
                proof! { lemma_along_unread(me, origin, modifier@, before, rest); }
                return None;
            };
            proof! {
                assert(of@.subrange(after as int, of@.len() as int) =~= of@.skip(after as int));
            }
            next = after;
            let Some(made) = self.one_step(at, part) else {
                proof! {
                    lemma_along_given_up(me, *self, origin, modifier@, before, rest, part);
                }
                return None;
            };
            at = made;
            proof! {
                lemma_along_step(me, now, origin, modifier@, before, rest, part, at);
                if parses(after_part(rest)) {
                    lemma_step_parses(rest, part);
                }
            }
        }
        proof! {
            assert(of@.skip(next as int) =~= Seq::empty());
            lemma_along_end(me, origin, modifier@, at);
        }
        Some(at)
    }

    /// The term after one part of a modifier. `None` for what this does not read.
    #[verus_spec(r =>
        requires
            part matches Step::Move { many, .. } ==> many >= 0,
        ensures
            final(self).stays(*old(self)),
            match r {
                Some(term) => plainly(term.formal()) && takes(part) && carries(
                    *old(self),
                    at,
                    part,
                    term,
                ),
                None => gives_up(*final(self), at, part),
            },
    )]
    fn one_step(&mut self, at: Term, part: Step) -> Option<Term> {
        proof_decl! { let ghost before = at; }
        match part {
            Step::Snap(Unit::Seconds(each)) => {
                let width = Duration::seconds(each);
                let args = vec![at];
                proof! { assert(args@ =~= seq![before]); }
                let call = Term::call("bin", args);
                proof_decl! { let ghost c = call.formal(); }
                let made = call.with("width", width);
                proof! { lemma_bin_carries(*self, before, c, made, each, width); }
                Some(made)
            }
            Step::Snap(Unit::Days(each)) => {
                if each != 1 {
                    proof! { lemma_gives_up(*self, before, part); }
                    return None;
                }
                let made = self.day(at, "%Y-%m-%d");
                proof! { lemma_day_carries(*self, before, made, Unit::Days(1), "%Y-%m-%d"@); }
                Some(made)
            }
            Step::Snap(Unit::Month) => {
                let made = self.day(at, "%Y-%m-01");
                proof! { lemma_day_carries(*self, before, made, Unit::Month, "%Y-%m-01"@); }
                Some(made)
            }
            Step::Snap(Unit::Year) => {
                let made = self.day(at, "%Y-01-01");
                proof! { lemma_day_carries(*self, before, made, Unit::Year, "%Y-01-01"@); }
                Some(made)
            }
            Step::Move { minus, many, by } => self.offset(at, minus, many, by),
        }
    }

    /// The term so many of a unit later, or earlier. `None` for months, and for a length
    /// that 64 bits of nanoseconds do not hold.
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    #[verus_spec(r =>
        requires
            many >= 0,
        ensures
            final(self).stays(*old(self)),
            match r {
                Some(term) => plainly(term.formal()) && takes(Step::Move { minus, many, by }) && carries(
                    *old(self),
                    at,
                    Step::Move { minus, many, by },
                    term,
                ),
                None => gives_up(*final(self), at, Step::Move { minus, many, by }),
            },
    )]
    fn offset(&mut self, at: Term, minus: bool, many: i64, by: Unit) -> Option<Term> {
        proof_decl! {
            let ghost before = at;
            let ghost part = Step::Move { minus, many, by };
            let ghost written_many = many;
        }
        // Splunk reads an amount of seconds in 32 bits (measured).
        let many = if let Unit::Seconds(1) = by {
            let held = many % 4_294_967_296;
            if held >= 2_147_483_648 {
                proof! { lemma_gives_up(*self, before, part); }
                return None;
            }
            held
        } else {
            many
        };
        let seconds = match by {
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
        // A length is kept in nanoseconds.
        let length = match seconds {
            Some(seconds) if seconds.checked_mul(1_000_000_000).is_some() => Some(seconds),
            _ => None,
        };
        let Some(length) = length else {
            proof! {
                if a_unit(by) && many >= 0 {
                    match by {
                        Unit::Seconds(each) => {
                            assert(many * each >= 0) by (nonlinear_arith)
                                requires
                                    many >= 0,
                                    each >= 0,
                            ;
                        }
                        Unit::Days(each) => {
                            assert(0 <= many * each <= many * each * 86400) by (nonlinear_arith)
                                requires
                                    many >= 0,
                                    each >= 0,
                            ;
                        }
                        _ => {}
                    }
                }
                lemma_gives_up(*self, before, part);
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
            lemma_move_carries(*old(self), before, given, made, written, minus, written_many, by, length, many as int);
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
pub(super) fn digits_from(of: &[char], from: usize) -> bool {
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
pub(super) fn number(of: &[char]) -> Option<i64> {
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
    /// The time that a value of `earliest=` or `latest=` is written for: `None` for every value
    /// that the meaning does not read, and for a second after the last one that Splunk has.
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            forall|on: On| #[trigger] terms::written_at(on, of@) is None ==> r is None,
            past_digits(of@) ==> r is None,
            forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, of@) && terms::written_at(on, of@) is Some
                    && !past_digits(of@) ==> (r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::written_at(on, of@)->0),
                )),
    )]
    pub(super) fn moment(&mut self, of: &str) -> Option<Term> {
        proof_decl! {
            let ghost me = *self;
            let ghost raw = of@;
        }
        let original = of;
        let cut = cut_behind(of);
        let of = cut.as_str();
        let written = characters(of);
        proof! {
            lemma_cut_once(raw);
            lemma_whole_digits(of@);
            assert forall|on: On| white_refused(raw) implies #[trigger] terms::written_at(on, raw)
                is None by {
                lemma_cut_moment(on, raw);
            }
        }
        // Splunk refuses white space behind all but an offset: `earliest="1 "` is an error.
        if of != original && !ends_in_offset(&written) {
            return None;
        }
        proof! {
            assert forall|on: On| #[trigger] terms::written_at(on, raw) == terms::written_at(on, of@) by {
                lemma_cut_moment(on, raw);
            }
            assert forall|on: On| #[trigger] reachable(on, raw) == reachable(on, of@) by {
                lemma_cut_moment(on, raw);
            }
            assert(past_digits(raw) == past_digits(of@));
        }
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
                lemma_signed_digits(of@);
                if r is Some {
                    lemma_read_value(of@);
                }
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, raw) && terms::written_at(on, raw) is Some
                        implies (r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::written_at(on, raw)->0),
                )) by {
                    assert(asked_time(me, on, w, sc, of@));
                    lemma_now_worth(w, from, sc);
                    lemma_seconds_off(me, on, w, sc, from, of@);
                }
            }
            return r;
        }
        if !written.is_empty() && digits_from(&written, 0) {
            proof! { lemma_digits_word(of@); }
            // `earliest=1` is the usual way to write "from the start".
            let Some(seconds) = number(&written) else {
                return None;
            };
            if seconds > LAST {
                return None;
            }
            let constant = Constant::Time(seconds * 1_000_000_000);
            proof_decl! { let ghost said = constant; }
            let term = Term::constant(constant);
            proof! {
                lemma_read_value(of@);
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, raw) implies worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::written_at(on, raw)->0),
                ) by {
                    lemma_constant_worth(w, said, term, sc);
                }
            }
            return Some(term);
        }
        if of == "now" || of == "now()" {
            let now = Term::now();
            proof! {
                lemma_read_value(of@);
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, raw) implies worth(
                    w,
                    now,
                    sc,
                    Held::Time(terms::written_at(on, raw)->0),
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
                if r is Some {
                    lemma_read_value(of@);
                }
                if of@.len() > 1 && (of@[0] == '+' || of@[0] == '-') {
                    lemma_signed_digits(of@);
                }
                assert forall|on: On, w: World, sc: Scope|
                    #[trigger] asked_time(me, on, w, sc, raw) && terms::written_at(on, raw) is Some
                        implies (r matches Some(term) && worth(
                    w,
                    term,
                    sc,
                    Held::Time(terms::written_at(on, raw)->0),
                )) by {
                    assert(asked_time(me, on, w, sc, of@));
                    lemma_now_worth(w, from, sc);
                    lemma_from_now(me, on, w, sc, from, of@);
                }
            }
            r
        }
    }
}

/// So many seconds: as many as a length of time holds where that is too many.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        i64::MIN <= seconds * 1_000_000_000 <= i64::MAX ==> forall|w: World, at: Scope| #[trigger]
            worth(w, r, at, Held::Duration(seconds * 1_000_000_000)),
)]
pub(super) fn length(seconds: i64) -> Term {
    let of = Constant::Duration(Duration::seconds(seconds));
    proof_decl! { let ghost says = of; }
    let r = Term::constant(of);
    proof! {
        if i64::MIN <= seconds * 1_000_000_000 <= i64::MAX {
            assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Held::Duration(seconds * 1_000_000_000)) by {
                lemma_constant_worth(w, says, r, at);
            }
        }
    }
    r
}

/// A number of seconds as a length of time.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Held| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, crate::words::Kind::Duration, Some(1_000_000_000int))),
)]
pub(super) fn lasting(of: Term) -> Term {
    as_a(
        of,
        crate::words::Kind::Duration,
        Some(Duration(1_000_000_000)),
    )
}
