//! `time:weekOfYear()`: the week of ISO 8601, that of the Thursday of the same week,
//! counted in the year the Thursday is in.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_part, function, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, fraction, modulo, number, ratio};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{civil, date, day_number, fits, month_days};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Quotient, Whole};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says, says_term, terms_say};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_known, lemma_tests_tell, one_meets, plain, true_when, worth};
use crate::words::DatePart;

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{week_of_year, zone_of as zone_named};
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::made::{lemma_open_zone, lemma_set_zone, reads_as};
use super::part_term;
#[cfg(verus_keep_ghost)]
use super::shown::timed_at;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A comparison of two whole numbers.
#[derive(Clone, Copy)]
enum Against {
    /// The first is less.
    Below,
    /// The first is greater.
    Above,
    /// They are equal.
    Same,
}

/// The zone that is written, or none for the query's.
pub(in crate::cql) open spec fn written_view(written: Option<String>) -> Option<Text> {
    match written {
        Some(zone) => Some(zone@),
        None => None,
    }
}

/// The same of one that is lent.
pub(in crate::cql) open spec fn seen(written: Option<&String>) -> Option<Text> {
    match written {
        Some(zone) => Some(zone@),
        None => None,
    }
}

/// The zone that a time is read in: the written one, or the one the run has for the query's.
pub(in crate::cql) open spec fn target_of(w: World, written: Option<Text>) -> Text {
    match written {
        Some(zone) => zone,
        None => taken(
            w.env,
            means::Choice::Open(
                means::Open::<Text> { id: open_name("time_zone"@), candidates: None },
            ),
        ),
    }
}

// ---- The calendar
/// Whether a year has 366 days.
spec fn leap(year: int) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// The days of a year.
spec fn year_days(year: int) -> int {
    if leap(year) {
        366
    } else {
        365
    }
}

/// The day of the epoch that a year starts on.
spec fn start_of(year: int) -> int {
    day_number(year, 1, 1)
}

/// A year starts so many days after the one before it as that one has.
proof fn lemma_next_year(year: int)
    ensures
        start_of(year + 1) - start_of(year) == year_days(year),
{
    // One of each division at a time, which the solver finds its way through.
    assert(year / 4 - (year - 1) / 4 == if year % 4 == 0 {
        1int
    } else {
        0int
    });
    assert(year / 100 - (year - 1) / 100 == if year % 100 == 0 {
        1int
    } else {
        0int
    });
    assert(year / 400 - (year - 1) / 400 == if year % 400 == 0 {
        1int
    } else {
        0int
    });
}

/// A later year starts no earlier.
proof fn lemma_later(a: int, b: int)
    requires
        a <= b,
    ensures
        start_of(a) <= start_of(b),
    decreases b - a,
{
    if a < b {
        lemma_later(a, b - 1);
        lemma_next_year(b - 1);
    }
}

/// 400 years on is 146097 days on.
#[verifier::spinoff_prover]
proof fn lemma_eras(year: int, month: int, day: int, era: int)
    ensures
        day_number(year + 400 * era, month, day) == day_number(year, month, day) + 146097 * era,
{
    let y = if month <= 2 {
        year - 1
    } else {
        year
    };
    assert((y + 400 * era) / 4 == y / 4 + 100 * era);
    assert((y + 400 * era) / 100 == y / 100 + 4 * era);
    assert((y + 400 * era) / 400 == y / 400 + era);
}

/// The date of a day is that of the same day of the first 400 years, so many years on.
#[verifier::spinoff_prover]
proof fn lemma_date_era(days: int)
    ensures
        ({
            let era = (days + 719468) / 146097;
            let within = (days + 719468) % 146097 - 719468;
            &&& days == within + 146097 * era
            &&& date(days) == (date(within).0 + 400 * era, date(within).1, date(within).2)
        }),
{
    let era = (days + 719468) / 146097;
    let within = (days + 719468) % 146097 - 719468;
    assert((within + 719468) % 146097 == (days + 719468) % 146097);
    assert((within + 719468) / 146097 == 0);
}

/// A date of a month and a day that there are lies in its year.
#[verifier::spinoff_prover]
proof fn lemma_within_year(year: int, month: int, day: int)
    requires
        1 <= month <= 12,
        1 <= day <= month_days(year, month),
    ensures
        start_of(year) <= day_number(year, month, day) < start_of(year + 1),
{
    lemma_next_year(year);
}

/// The calendar repeats every 400 years: the date of a day is one, and lies in its year.
#[verifier::spinoff_prover]
proof fn lemma_day(days: int)
    ensures
        day_number(date(days).0, date(days).1, date(days).2) == days,
        start_of(date(days).0) <= days < start_of(date(days).0 + 1),
{
    hide(date);
    hide(day_number);
    let era = (days + 719468) / 146097;
    let within = (days + 719468) % 146097 - 719468;
    lemma_date_era(days);
    crate::clock::lemma_date(within);
    let (year, month, day) = date(within);
    lemma_eras(year, month, day, era);
    lemma_within_year(year, month, day);
    lemma_eras(year, 1, 1, era);
    lemma_eras(year + 1, 1, 1, era);
    assert(year + 1 + 400 * era == year + 400 * era + 1);
}

/// A day from the start of a year to the next one is in that year.
proof fn lemma_in_year(days: int, year: int)
    requires
        start_of(year) <= days < start_of(year + 1),
    ensures
        date(days).0 == year,
{
    lemma_day(days);
    let of = date(days).0;
    if of < year {
        lemma_later(of + 1, year);
    } else if year < of {
        lemma_later(year + 1, of);
    }
}

/// The day of the year that the week's Thursday has, in the year of the time.
spec fn thursday_of(at: int, zone: Text) -> int {
    date_part(at, DatePart::Yearday, zone) - date_part(at, DatePart::Weekday, zone) + 4
}

/// The week that a day of a year is in, where weeks are counted from its first day.
spec fn week_from(day: int) -> int {
    (day - 1) / 7 + 1
}

/// The week of ISO 8601, by the day of the year that the week's Thursday has and the days
/// of the year of the time and of the one before it.
spec fn week_by(thursday: int, before: int, own: int) -> int {
    if thursday < 1 {
        week_from(thursday + before)
    } else if thursday > own {
        1
    } else {
        week_from(thursday)
    }
}

/// It is the week the meaning says.
proof fn lemma_week(at: int, zone: Text)
    ensures
        ({
            let c = civil(zone, at);
            let year = date_part(at, DatePart::Year, zone);
            let thursday = thursday_of(at, zone);
            &&& -10 <= thursday <= 400
            &&& week_of_year(day_number(c.year, c.month, c.day)) == week_by(
                thursday,
                year_days(year - 1),
                year_days(year),
            )
        }),
{
    let c = civil(zone, at);
    let wall = at / opentide_semantics::text::second() + opentide_semantics::zone::ahead(
        zone,
        at / opentide_semantics::text::second(),
    );
    let days = wall / 86400;
    lemma_day(days);
    assert(day_number(c.year, c.month, c.day) == days);
    let year = c.year;
    lemma_next_year(year - 1);
    lemma_next_year(year);
    lemma_next_year(year + 1);
    let monday_is_0 = (days + 3) % 7;
    let fourth = days - monday_is_0 + 3;
    let thursday = thursday_of(at, zone);
    assert(thursday == fourth - start_of(year) + 1);
    if thursday < 1 {
        lemma_in_year(fourth, year - 1);
        assert(fourth - start_of(year - 1) == thursday + year_days(year - 1) - 1);
    } else if thursday > year_days(year) {
        lemma_in_year(fourth, year + 1);
        assert(0 <= fourth - start_of(year + 1) < 7);
    } else {
        lemma_in_year(fourth, year);
    }
}

/// A year has the days of the one that many years into its 400.
proof fn lemma_cycle(year: int, before: int)
    ensures
        leap(year % 400 - before) == leap(year - before),
{
    let k = year / 400;
    assert(year % 400 - before == year - before - 400 * k);
    let of = year - before;
    lemma_mod_multiples_vanish(-100 * k, of, 4);
    lemma_mod_multiples_vanish(-4 * k, of, 100);
    lemma_mod_multiples_vanish(-k, of, 400);
    assert(4 * (-100 * k) + of == of - 400 * k);
    assert(100 * (-4 * k) + of == of - 400 * k);
    assert(400 * (-k) + of == of - 400 * k);
}

// ---- What the module's functions give of whole numbers
/// `add` and `subtract` of two values.
#[verifier::spinoff_prover]
proof fn lemma_added(
    e: Env,
    adds: bool,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        adds ==> function(e, means::Function::Add, args, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Add, args[0], args[1]),
        ),
        !adds ==> function(e, means::Function::Subtract, args, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Subtract, args[0], args[1]),
        ),
{
    reveal(function);
}

/// The sum or the difference of two whole numbers that are small.
#[verifier::spinoff_prover]
proof fn lemma_sum(e: Env, adds: bool, a: int, b: int)
    requires
        -100_000 <= a <= 100_000,
        -100_000 <= b <= 100_000,
    ensures
        comes_out(
            e,
            if adds {
                means::Function::Add
            } else {
                means::Function::Subtract
            },
            seq![Value::Int(a), Value::Int(b)],
            Value::Int(
                if adds {
                    a + b
                } else {
                    a - b
                },
            ),
        ),
{
    let args = seq![Value::Int(a), Value::Int(b)];
    let f = if adds {
        means::Function::Add
    } else {
        means::Function::Subtract
    };
    let sum = Value::Int(
        if adds {
            a + b
        } else {
            a - b
        },
    );
    assert(arithmetic(
        if adds {
            Operation::Add
        } else {
            Operation::Subtract
        },
        args[0],
        args[1],
    ) == sum);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(sum) by {
        lemma_added(e, adds, args, inner);
        reveal(call);
        assert(args.map_values(|v: Value| one(v)) =~= args);
        assert(!some_missing(args));
    }
}

/// A power of two is positive.
proof fn lemma_power(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_power((n - 1) as nat);
    }
}

/// A comparison of two whole numbers holds as the numbers stand.
pub(super) proof fn lemma_stand(e: Env, own: Map<Text, Text>, op: means::Op, a: int, b: int)
    requires
        op is Eq || op is Lt || op is Gt,
    ensures
        one_meets(e, own, op, Case::Exact, Value::Int(a), seq![Value::Int(b)]) == (if op is Eq {
            a == b
        } else if op is Lt {
            a < b
        } else {
            a > b
        }),
{
    let same = plain(op, Case::Exact);
    let holds = if op is Eq {
        a == b
    } else if op is Lt {
        a < b
    } else {
        a > b
    };
    lemma_power(1074);
    let unit = two_to(1074) as int;
    assert((a * unit == b * unit) == (a == b)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert((a * unit < b * unit) == (a < b)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert((a * unit > b * unit) == (a > b)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(compare(e, own, same, Value::Int(a), Value::Int(b)) is True == holds);
    let values = seq![Value::Int(b)];
    assert(opentide_semantics::value::listed(one(Value::Int(a))) =~= seq![Value::Int(a)]);
    if holds {
        assert(compare(
            e,
            own,
            same,
            opentide_semantics::value::listed(one(Value::Int(a)))[0],
            values[0],
        ) is True);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The zone of a part of a time: the written one, or the query's, which is left open.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
        ensures
            forall|w: World| #[trigger] reads_as(w, r.formal(), target_of(w, seen(written))),
    )]
    pub(super) fn zone_choice(&self, written: Option<&String>) -> Choice<String> {
        match written {
            Some(zone) => {
                let r = Choice::of(zone.clone());
                proof! {
                    assert forall|w: World| #[trigger] reads_as(w, r.formal(), target_of(w, seen(written))) by {
                        lemma_set_zone(w, zone@);
                    }
                }
                r
            }
            None => {
                let why = self.unknown("time_zone");
                let r = Choice::any(&why);
                proof! {
                    assert forall|w: World| #[trigger] reads_as(w, r.formal(), target_of(w, seen(written))) by {
                        lemma_open_zone(w, why);
                    }
                }
                r
            }
        }
    }

    /// A part of the date of a time that is there.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
        ensures
            forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) ==> worth(w, r, s, Value::Int(
                    date_part(millis * 1_000_000, part, target_of(w, seen(written))))),
    )]
    fn date_of(&self, of: &Term, part: DatePart, written: Option<&String>, at: ByteSpan) -> Term {
        let copy = of.again();
        let zone = self.zone_choice(written);
        proof_decl! {
            let ghost asked = copy;
            let ghost zone_json = zone.formal();
        }
        let r = term(&self.s, part_term(copy, part, zone), at);
        proof! {
            assert forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) implies worth(w, r, s, Value::Int(
                    date_part(millis * 1_000_000, part, target_of(w, seen(written))))) by {
                assert(reads_as(w, zone_json, target_of(w, seen(written))));
                assert(worth(w, asked, s, timed_at(millis)));
            }
        }
        r
    }

    /// The sum of two whole numbers, or their difference.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: int, y: int|
                #![trigger worth(w, a, s, Value::Int(x)), worth(w, b, s, Value::Int(y))]
                worth(w, a, s, Value::Int(x)) && worth(w, b, s, Value::Int(y)) && -100_000 <= x <= 100_000
                    && -100_000 <= y <= 100_000 ==> worth(w, r, s, Value::Int(if adds { x + y } else { x - y })),
    )]
    pub(super) fn moved_by(&self, adds: bool, a: Term, b: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (x_term, y_term) = (a, b); }
        let name = if adds { "add" } else { "subtract" };
        let r = self.two(name, a, b, at);
        proof! {
            letters!["add" "subtract"];
            let f = if adds { means::Function::Add } else { means::Function::Subtract };
            let both = seq![x_term, y_term];
            assert(made_call(r, f, both)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(both), xs)) by {
                    lemma_known(name@, each(both), x->Call_0);
                }
            }
            assert forall|w: World, s: Scope, x: int, y: int|
                #![trigger worth(w, x_term, s, Value::Int(x)), worth(w, y_term, s, Value::Int(y))]
                worth(w, x_term, s, Value::Int(x)) && worth(w, y_term, s, Value::Int(y)) && -100_000 <= x <= 100_000
                    && -100_000 <= y <= 100_000 implies worth(w, r, s, Value::Int(if adds { x + y } else { x - y })) by {
                lemma_sum(w.env, adds, x, y);
                lemma_call_worth(w, r, f, both, s, seq![Value::Int(x), Value::Int(y)], Value::Int(if adds { x + y } else { x - y }));
            }
        }
        r
    }

    /// Whether a whole number stands so against another that is written.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: int, y: int|
                #![trigger worth(w, a, s, Value::Int(x)), worth(w, b, s, Value::Int(y))]
                worth(w, a, s, Value::Int(x)) && worth(w, b, s, Value::Int(y)) ==> true_when(w, r, s,
                    match against { Against::Below => x < y, Against::Above => x > y, Against::Same => x == y }),
    )]
    fn stands(&self, a: Term, against: Against, b: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (x_term, y_term) = (a, b); }
        let op = match against {
            Against::Below => Op::Lt,
            Against::Above => Op::Gt,
            Against::Same => Op::Eq(None),
        };
        proof_decl! { let ghost asked = op; }
        let r = self.holds(a, op, b, at);
        proof! {
            assert forall|w: World, s: Scope, x: int, y: int|
                #![trigger worth(w, x_term, s, Value::Int(x)), worth(w, y_term, s, Value::Int(y))]
                worth(w, x_term, s, Value::Int(x)) && worth(w, y_term, s, Value::Int(y)) implies true_when(w, r, s,
                    match against { Against::Below => x < y, Against::Above => x > y, Against::Same => x == y }) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                    crate::told::tells(w, p, s,
                        match against { Against::Below => x < y, Against::Above => x > y, Against::Same => x == y }) by {
                    lemma_tests_tell(w, p, x_term, asked, seq![y_term], s, Value::Int(x), seq![Value::Int(y)]);
                    let t = p->Test_0;
                    assert(taken(w.env, t.case) == Case::Exact);
                    lemma_stand(w.env, w.module.tokenizers, t.op, x, y);
                }
            }
        }
        r
    }

    /// The day of the year that the week's Thursday has.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
        ensures
            forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) ==> worth(w, r, s, Value::Int(
                    thursday_of(millis * 1_000_000, target_of(w, seen(written))))),
    )]
    fn thursday(&self, of: &Term, written: Option<&String>, at: ByteSpan) -> Term {
        let day = self.date_of(of, DatePart::Yearday, written, at);
        let weekday = self.date_of(of, DatePart::Weekday, written, at);
        proof_decl! { let ghost (first, second) = (day, weekday); }
        let less = self.moved_by(false, day, weekday, at);
        let four = self.whole(4, at);
        proof_decl! { let ghost (third, fourth) = (less, four); }
        let r = self.moved_by(true, less, four, at);
        proof! {
            assert forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) implies worth(w, r, s, Value::Int(
                    thursday_of(millis * 1_000_000, target_of(w, seen(written))))) by {
                let at = millis * 1_000_000;
                let zone = target_of(w, seen(written));
                let x = date_part(at, DatePart::Yearday, zone);
                let y = date_part(at, DatePart::Weekday, zone);
                lemma_week(at, zone);
                assert(1 <= y <= 7);
                assert(worth(w, first, s, Value::Int(x)));
                assert(worth(w, second, s, Value::Int(y)));
                assert(worth(w, third, s, Value::Int(x - y)));
                assert(worth(w, fourth, s, Value::Int(4)));
            }
        }
        r
    }

    /// Whether the year, within its 400, so many before is a multiple of a number.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
            0 <= before <= 1,
            by == 4 || by == 100 || by == 400,
        ensures
            forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) ==> true_when(w, r, s,
                    (date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written))) % 400 - before)
                        % (by as int) == 0),
    )]
    fn divides(
        &self,
        of: &Term,
        written: Option<&String>,
        before: i64,
        by: i64,
        at: ByteSpan,
    ) -> Predicate {
        let year = self.date_of(of, DatePart::Year, written, at);
        proof_decl! { let ghost first = year; }
        let within = self.remainder(year, 400, at);
        let less = self.whole(before, at);
        proof_decl! { let ghost (second, third) = (within, less); }
        let shifted = self.moved_by(false, within, less, at);
        proof_decl! { let ghost fourth = shifted; }
        let rest = self.remainder(shifted, by, at);
        let nought = self.whole(0, at);
        proof_decl! { let ghost (fifth, sixth) = (rest, nought); }
        let r = self.stands(rest, Against::Same, nought, at);
        proof! {
            assert forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) implies true_when(w, r, s,
                    (date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written))) % 400 - before)
                        % (by as int) == 0) by {
                let y = date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written)));
                assert(worth(w, first, s, Value::Int(y)));
                lemma_rest(y, 400);
                assert(worth(w, second, s, Value::Int(y % 400)));
                assert(worth(w, third, s, Value::Int(before as int)));
                assert(worth(w, fourth, s, Value::Int(y % 400 - before)));
                lemma_rest(y % 400 - before, by as int);
                assert(worth(w, fifth, s, Value::Int((y % 400 - before) % (by as int))));
                assert(worth(w, sixth, s, Value::Int(0)));
            }
        }
        r
    }

    /// The days of the year so many before that of a time.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
            0 <= before <= 1,
        ensures
            forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) ==> worth(w, r, s, Value::Int(year_days(
                    date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written))) - before))),
    )]
    fn days_of(&self, of: &Term, written: Option<&String>, before: i64, at: ByteSpan) -> Term {
        let four = self.divides(of, written, before, 4, at);
        let hundred = self.divides(of, written, before, 100, at);
        let all = self.divides(of, written, before, 400, at);
        let (long, short) = (self.whole(366, at), self.whole(365, at));
        proof_decl! { let ghost (a, b, c, long_term, short_term) = (four, hundred, all, long, short); }
        let by_four = term(&self.s, chosen_if(four, long, short), at);
        let short_again = self.whole(365, at);
        proof_decl! { let ghost (inner, other) = (by_four, short_again); }
        let by_hundred = term(&self.s, chosen_if(hundred, short_again, by_four), at);
        let long_again = self.whole(366, at);
        proof_decl! { let ghost (middle, longest) = (by_hundred, long_again); }
        let r = term(&self.s, chosen_if(all, long_again, by_hundred), at);
        proof! {
            assert forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) implies worth(w, r, s, Value::Int(year_days(
                    date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written))) - before))) by {
                let year = date_part(millis * 1_000_000, DatePart::Year, target_of(w, seen(written)));
                let m = year % 400 - before;
                lemma_cycle(year, before as int);
                let four_of = m % 4 == 0;
                let hundred_of = m % 100 == 0;
                let all_of = m % 400 == 0;
                assert(true_when(w, a, s, four_of));
                assert(true_when(w, b, s, hundred_of));
                assert(true_when(w, c, s, all_of));
                assert(worth(w, long_term, s, Value::Int(366)));
                assert(worth(w, short_term, s, Value::Int(365)));
                let first = Value::Int(if four_of { 366 } else { 365 });
                assert(worth(w, inner, s, first));
                assert(worth(w, other, s, Value::Int(365)));
                let second = if hundred_of { Value::Int(365) } else { first };
                assert(worth(w, middle, s, second));
                assert(worth(w, longest, s, Value::Int(366)));
            }
        }
        r
    }

    /// The week of a day of a year, counted from its first day.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: int|
                #![trigger worth(w, day, s, Value::Int(x))]
                worth(w, day, s, Value::Int(x)) && -1_000 <= x <= 1_000 ==> worth(w, r, s, Value::Int(week_from(x))),
    )]
    fn weeks_to(&self, day: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost asked = day; }
        let one = self.whole(1, at);
        proof_decl! { let ghost first = one; }
        let from = self.moved_by(false, day, one, at);
        let seven = self.whole(7, at);
        proof_decl! { let ghost (second, third) = (from, seven); }
        let weeks = self.quotient(from, seven, at);
        let one = self.whole(1, at);
        proof_decl! { let ghost (fourth, fifth) = (weeks, one); }
        let r = self.moved_by(true, weeks, one, at);
        proof! {
            assert forall|w: World, s: Scope, x: int|
                #![trigger worth(w, asked, s, Value::Int(x))]
                worth(w, asked, s, Value::Int(x)) && -1_000 <= x <= 1_000 implies worth(w, r, s, Value::Int(week_from(x))) by {
                assert(worth(w, first, s, Value::Int(1)));
                assert(worth(w, second, s, Value::Int(x - 1)));
                assert(worth(w, third, s, Value::Int(7)));
                lemma_sevenths(x - 1);
                assert(worth(w, fourth, s, Value::Int((x - 1) / 7)));
                assert(worth(w, fifth, s, Value::Int(1)));
            }
        }
        r
    }

    /// The week of the year of a time that is there.
    #[verus_spec(r =>
        requires
            written matches Some(zone) ==> zone@.len() > 0,
        ensures
            forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) ==> worth(w, r, s, Value::Int(
                    iso_week(millis * 1_000_000, target_of(w, seen(written))))),
    )]
    pub(super) fn week_term(&self, of: &Term, written: Option<&String>, at: ByteSpan) -> Term {
        let tested = self.thursday(of, written, at);
        let one = self.whole(1, at);
        proof_decl! { let ghost (a, b) = (tested, one); }
        let early = self.stands(tested, Against::Below, one, at);
        let tested = self.thursday(of, written, at);
        let own = self.days_of(of, written, 0, at);
        proof_decl! { let ghost (c, d) = (tested, own); }
        let late = self.stands(tested, Against::Above, own, at);
        let thursday = self.thursday(of, written, at);
        let before = self.days_of(of, written, 1, at);
        proof_decl! { let ghost (e, f) = (thursday, before); }
        let last = self.moved_by(true, thursday, before, at);
        proof_decl! { let ghost g = last; }
        let in_last = self.weeks_to(last, at);
        let thursday = self.thursday(of, written, at);
        proof_decl! { let ghost h = thursday; }
        let in_own = self.weeks_to(thursday, at);
        let first = self.whole(1, at);
        proof_decl! { let ghost (i, j, k) = (in_last, in_own, first); }
        let later = term(&self.s, chosen_if(late, first, in_own), at);
        proof_decl! { let ghost l = later; }
        let r = term(&self.s, chosen_if(early, in_last, later), at);
        proof! {
            assert forall|w: World, s: Scope, millis: int|
                #![trigger worth(w, *of, s, timed_at(millis))]
                worth(w, *of, s, timed_at(millis)) implies worth(w, r, s, Value::Int(
                    iso_week(millis * 1_000_000, target_of(w, seen(written))))) by {
                let at = millis * 1_000_000;
                let zone = target_of(w, seen(written));
                let t = thursday_of(at, zone);
                let year = date_part(at, DatePart::Year, zone);
                let (was, is) = (year_days(year - 1), year_days(year - 0));
                lemma_week(at, zone);
                assert(worth(w, a, s, Value::Int(t)));
                assert(worth(w, b, s, Value::Int(1)));
                assert(true_when(w, early, s, t < 1));
                assert(worth(w, c, s, Value::Int(t)));
                assert(worth(w, d, s, Value::Int(is)));
                assert(true_when(w, late, s, t > is));
                assert(worth(w, e, s, Value::Int(t)));
                assert(worth(w, f, s, Value::Int(was)));
                assert(worth(w, g, s, Value::Int(t + was)));
                assert(worth(w, i, s, Value::Int(week_from(t + was))));
                assert(worth(w, h, s, Value::Int(t)));
                assert(worth(w, j, s, Value::Int(week_from(t))));
                assert(worth(w, k, s, Value::Int(1)));
                assert(worth(w, l, s, Value::Int(if t > is { 1 } else { week_from(t) })));
            }
        }
        r
    }
}

verus! {

/// The week of the year that the meaning says of a time.
pub(in crate::cql) open spec fn iso_week(at: int, zone: Text) -> int {
    let c = civil(zone, at);
    week_of_year(day_number(c.year, c.month, c.day))
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// A whole number by seven, rounded down.
proof fn lemma_sevenths(x: int)
    requires
        -10_000 <= x <= 10_000,
    ensures
        divide(Value::Int(x), Value::Int(7), Quotient::Floor) == Value::Int(x / 7),
{
    assert(number(Value::Int(x)) == Some(Value::Int(x)));
    assert(number(Value::Int(7)) == Some(Value::Int(7)));
    assert(fraction(Value::Int(x)) == (x, 1int));
    assert(fraction(Value::Int(7)) == (7int, 1int));
    assert(ratio(Value::Int(x), Value::Int(7)) == (x, 7int));
}

/// The remainder of a whole number by a number above 0.
proof fn lemma_rest(y: int, by: int)
    requires
        0 < by <= 1_000,
    ensures
        modulo(Value::Int(y), Value::Int(by), Whole::Floor) == Value::Int(y % by),
{
    assert(y - (y / by) * by == y % by) by (nonlinear_arith)
        requires
            by > 0,
    ;
    assert(0 <= y % by < by);
}

} // verus!
