//! The parts of a time: a part of a date, the English name of its day or month, and its
//! millisecond (`time:dayOfWeekName()`, `time:monthName()`, `time:millisecond()` and
//! the functions of one number).

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_part, function, get, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast, fraction, modulo, number, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{civil, fits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{
    dated::{day_name, month_name},
    words::Whole,
};
use vstd::prelude::*;

use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
use crate::cast::count as count_of;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_term, terms_say};
use crate::placed::{plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_known, lemma_text_worth, worth};
use crate::words::{DatePart, Fraction};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::elements::lemma_list;
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{TimePart, part_of, part_value};
#[cfg(verus_keep_ghost)]
use super::super::terms::by_name;
#[cfg(verus_keep_ghost)]
use super::made::reads_as;
use super::part_term;
#[cfg(verus_keep_ghost)]
use super::{lemma_part_of, time_part};

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What a function of one part of a time shows.
#[derive(Clone, Copy)]
pub(in crate::cql) enum Shown {
    /// A number that is a part of a date.
    Date(DatePart),
    /// `time:dayOfWeekName()`.
    DayName,
    /// `time:monthName()`.
    MonthName,
    /// `time:millisecond()`.
    Millisecond,
}

/// The part of a time that is shown.
pub(in crate::cql) open spec fn shown_part(shown: Shown) -> TimePart {
    match shown {
        Shown::Date(part) => time_part(part),
        Shown::DayName => TimePart::DayName,
        Shown::MonthName => TimePart::MonthName,
        Shown::Millisecond => TimePart::Millisecond,
    }
}

/// The time of some whole milliseconds.
pub(in crate::cql) open spec fn timed_at(millis: int) -> Value {
    Value::Time(millis * 1_000_000)
}

/// How many names there are: of the months, or of the days.
spec fn names_count(month: bool) -> int {
    if month {
        12
    } else {
        7
    }
}

/// The name of a month, or of a day of the week.
spec fn name_of(month: bool, k: int) -> Text {
    if month {
        month_name(k, false)
    } else {
        day_name(k, false)
    }
}

/// The names as values.
spec fn names(month: bool) -> Seq<Value> {
    Seq::new(names_count(month) as nat, |i: int| Value::Str(name_of(month, i + 1)))
}

/// Whether a term is read as one text.
spec fn says_only(of: Term, text: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(text))
}

/// Whether each term is the name at its place.
#[verifier::opaque]
spec fn all_named(of: Seq<Term>, month: bool) -> bool {
    &&& of.len() <= names_count(month)
    &&& forall|i: int| 0 <= i < of.len() ==> says_only(#[trigger] of[i], name_of(month, i + 1))
}

proof fn lemma_none_named(month: bool)
    ensures
        all_named(Seq::empty(), month),
{
    reveal(all_named);
}

proof fn lemma_one_named(of: Seq<Term>, month: bool, one: Term)
    requires
        all_named(of, month),
        of.len() < names_count(month),
        says_only(one, name_of(month, of.len() as int + 1)),
    ensures
        all_named(of.push(one), month),
{
    reveal(all_named);
}

/// The list of terms that are all the names is worth the names.
proof fn lemma_names_list(w: World, r: Term, of: Seq<Term>, month: bool, s: Scope)
    requires
        all_named(of, month),
        of.len() == names_count(month),
        made_call(r, means::Function::List, of),
    ensures
        worth(w, r, s, Value::List(names(month))),
{
    reveal(all_named);
    let values = names(month);
    assert forall|i: int| 0 <= i < of.len() implies worth(w, #[trigger] of[i], s, values[i]) by {
        lemma_text_worth(w, of[i], s, name_of(month, i + 1));
    }
    lemma_list(w.env, values);
    lemma_all_present(values);
    lemma_call_worth(w, r, means::Function::List, of, s, values, Value::List(values));
}

/// A list without a missing value is all there.
proof fn lemma_all_present(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !(#[trigger] values[i] is Missing),
    ensures
        opentide_semantics::function::present(values) == values,
    decreases values.len(),
{
    reveal(Seq::filter);
    if values.len() > 0 {
        lemma_all_present(values.drop_last());
        assert(values.drop_last().push(values.last()) =~= values);
    } else {
        assert(opentide_semantics::function::present(values) =~= values);
    }
}

/// `get` of two values.
#[verifier::spinoff_prover]
proof fn lemma_get(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Get, args, inner) == Ok::<Value, Stop>(get(args[0], args[1])),
{
    reveal(function);
}

/// `get` of the names by a place in them.
proof fn lemma_get_name(e: Env, month: bool, k: int)
    requires
        0 <= k < names_count(month),
    ensures
        comes_out(
            e,
            means::Function::Get,
            seq![Value::List(names(month)), Value::Int(k)],
            Value::Str(name_of(month, k + 1)),
        ),
{
    let args = seq![Value::List(names(month)), Value::Int(k)];
    assert(get(args[0], args[1]) == Value::Str(name_of(month, k + 1))) by {
        assert(number(Value::Int(k)) == Some(Value::Int(k)));
        assert(whole(Value::Int(k)) == Some(k)) by {
            assert(fraction(Value::Int(k)) == (k, 1int));
            assert(k % 1 == 0 && k / 1 == k);
        }
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(
            Value::Str(name_of(month, k + 1)),
        ) by {
        lemma_get(e, args, inner);
        reveal(call);
        assert(!(args[0] is Missing) && !(args[1] is Missing));
    }
}

/// `subtract` of two values.
#[verifier::spinoff_prover]
proof fn lemma_subtract(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Subtract, args, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Subtract, args[0], args[1]),
        ),
{
    reveal(function);
}

/// A whole number less one.
#[verifier::spinoff_prover]
proof fn lemma_one_less(e: Env, k: int)
    requires
        1 <= k <= 12,
    ensures
        comes_out(
            e,
            means::Function::Subtract,
            seq![Value::Int(k), Value::Int(1)],
            Value::Int(k - 1),
        ),
{
    let args = seq![Value::Int(k), Value::Int(1)];
    assert(arithmetic(Operation::Subtract, args[0], args[1]) == Value::Int(k - 1));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Subtract, args, false, inner) == Ok::<Value, Stop>(
            Value::Int(k - 1),
        ) by {
        lemma_subtract(e, args, inner);
        reveal(call);
        assert(args.map_values(|v: Value| one(v)) =~= args);
        assert(!some_missing(args));
    }
}

/// The month of a time is one of twelve, in any zone: it comes of the day in
/// its era of 400 years.
proof fn lemma_a_month(at: int, zone: Text)
    ensures
        1 <= date_part(at, DatePart::Month, zone) <= 12,
{
    let wall = at / opentide_semantics::text::second() + opentide_semantics::zone::ahead(
        zone,
        at / opentide_semantics::text::second(),
    );
    let days = wall / 86400;
    let within = (days + 719468) % 146097 - 719468;
    assert((within + 719468) % 146097 == (days + 719468) % 146097);
    crate::clock::lemma_date(within);
    assert(opentide_semantics::text::date(within).1 == opentide_semantics::text::date(days).1);
}

/// The names are those of a day of the week and of a month.
proof fn lemma_shown_name(millis: int, month: bool, zone: Text)
    ensures
        ({
            let at = millis * 1_000_000;
            let part = if month {
                DatePart::Month
            } else {
                DatePart::Weekday
            };
            let k = date_part(at, part, zone);
            &&& 1 <= k <= names_count(month)
            &&& part_of(
                if month {
                    TimePart::MonthName
                } else {
                    TimePart::DayName
                },
                millis,
                zone,
            ) == Value::Str(name_of(month, k))
        }),
{
    if month {
        lemma_a_month(millis * 1_000_000, zone);
    }
}

/// The millisecond of a time is what is left of its milliseconds by a thousand.
proof fn lemma_millisecond(millis: int, zone: Text)
    requires
        fits(millis * 1_000_000),
    ensures
        cast(
            timed_at(millis),
            opentide_semantics::words::Kind::Int,
            Some(1_000_000int),
            Fraction::Floor,
        ) == Value::Int(millis),
        modulo(Value::Int(millis), Value::Int(1000), Whole::Floor) == part_of(
            TimePart::Millisecond,
            millis,
            zone,
        ),
{
    assert((millis * 1_000_000) / 1_000_000 == millis);
    assert(cast(
        timed_at(millis),
        opentide_semantics::words::Kind::Int,
        Some(1_000_000int),
        Fraction::Floor,
    ) == Value::Int(millis)) by {
        reveal(cast);
    }
    assert(millis - (millis / 1000) * 1000 == millis % 1000);
}

} // verus!

/// The name of a month, or of a day of the week, from 0.
#[verus_spec(r =>
    requires
        k < names_count(month),
    ensures
        r@ == name_of(month, k + 1),
)]
fn english_name(month: bool, k: usize) -> &'static str {
    if month {
        match k {
            0 => "January",
            1 => "February",
            2 => "March",
            3 => "April",
            4 => "May",
            5 => "June",
            6 => "July",
            7 => "August",
            8 => "September",
            9 => "October",
            10 => "November",
            _ => "December",
        }
    } else {
        match k {
            0 => "Monday",
            1 => "Tuesday",
            2 => "Wednesday",
            3 => "Thursday",
            4 => "Friday",
            5 => "Saturday",
            _ => "Sunday",
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The list of the names of the months, or of the days of the week.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(names(month))),
    )]
    fn names_list(&self, month: bool, at: ByteSpan) -> Term {
        let many: usize = if month { 12 } else { 7 };
        let mut all: Vec<Term> = Vec::new();
        proof! { lemma_none_named(month); }
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                many == names_count(month),
                k <= many,
                all@.len() == k,
                all_named(all@, month),
            decreases many - k,
        ))]
        while k < many {
            let text = Term::text(english_name(month, k));
            proof_decl! { let ghost written = text; }
            let placed = plain_term(&self.s, text, at);
            proof! {
                assert(says_only(written, name_of(month, k + 1)));
                lemma_one_named(all@, month, placed);
            }
            all.push(placed);
            k += 1;
        }
        proof_decl! { let ghost of = all@; }
        let made = plain_call("list", all);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            letters!["split" "join" "size" "list" "get" "concat"];
            assert(made_call(first, means::Function::List, of));
            assert(made_call(r, means::Function::List, of));
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::List(names(month))) by {
                lemma_names_list(w, r, of, month, s);
            }
        }
        r
    }

    /// The name that a number from 1 picks of the names.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, k: int|
                #![trigger worth(w, number, s, Value::Int(k))]
                worth(w, number, s, Value::Int(k)) && 1 <= k <= names_count(month) ==>
                    worth(w, r, s, Value::Str(name_of(month, k))),
    )]
    fn picked_name(&self, number: Term, month: bool, at: ByteSpan) -> Term {
        proof_decl! { let ghost asked = number; }
        let one = self.whole(1, at);
        proof_decl! { let ghost first = one; }
        let index = self.two("subtract", number, one, at);
        proof_decl! { let ghost place = index; }
        let all = self.names_list(month, at);
        proof_decl! { let ghost listed = all; }
        let args = vec![all, index];
        proof_decl! { let ghost given = args@; }
        let made = plain_call("get", args);
        proof_decl! { let ghost got = made; }
        let r = term(&self.s, made, at);
        proof! {
            letters!["split" "join" "size" "list" "get" "concat" "type_of" "add" "subtract"];
            assert(given =~= seq![listed, place]);
            assert(made_call(got, means::Function::Get, given));
            assert(made_call(r, means::Function::Get, given));
            assert forall|w: World, s: Scope, k: int|
                #![trigger worth(w, asked, s, Value::Int(k))]
                worth(w, asked, s, Value::Int(k)) && 1 <= k <= names_count(month) implies
                    worth(w, r, s, Value::Str(name_of(month, k))) by {
                let subtract = means::Function::Subtract;
                let both = seq![asked, first];
                assert(made_call(place, subtract, both)) by {
                    assert forall|x: means::Term| #[trigger] says_term(place.formal(), x) implies (
                    x matches means::Term::Call(g, xs, false) && g == subtract && terms_say(each(both), xs)) by {
                        lemma_known("subtract"@, each(both), x->Call_0);
                    }
                }
                assert(worth(w, first, s, Value::Int(1)));
                lemma_one_less(w.env, k);
                lemma_call_worth(w, place, subtract, both, s, seq![Value::Int(k), Value::Int(1)], Value::Int(k - 1));
                assert(worth(w, listed, s, Value::List(names(month))));
                lemma_get_name(w.env, month, k - 1);
                lemma_call_worth(w, r, means::Function::Get, given, s, seq![Value::List(names(month)), Value::Int(k - 1)], Value::Str(name_of(month, k)));
            }
        }
        r
    }

    /// What a function shows of a time that is there, in the zone that an option names.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, millis: int, target: Text|
                #![trigger worth(w, of, s, timed_at(millis)), reads_as(w, zone.formal(), target)]
                reads_as(w, zone.formal(), target) && worth(w, of, s, timed_at(millis))
                    && fits(millis * 1_000_000) ==> worth(w, r, s, part_of(shown_part(shown), millis, target)),
    )]
    pub(super) fn shown_term(
        &self,
        of: Term,
        shown: Shown,
        zone: Choice<String>,
        at: ByteSpan,
    ) -> Term {
        proof_decl! {
            let ghost asked = of;
            let ghost zone_json = zone.formal();
        }
        match shown {
            Shown::Date(part) => {
                let r = part_term(of, part, zone);
                proof! {
                    assert forall|w: World, s: Scope, millis: int, target: Text|
                        #![trigger worth(w, asked, s, timed_at(millis)), reads_as(w, zone_json, target)]
                        reads_as(w, zone_json, target) && worth(w, asked, s, timed_at(millis))
                            && fits(millis * 1_000_000) implies worth(w, r, s, part_of(shown_part(shown), millis, target)) by {
                        lemma_part_of(part, millis, target);
                        assert(worth(w, r, s, part_value(timed_at(millis), part, target)));
                    }
                }
                r
            }
            Shown::DayName | Shown::MonthName => {
                let (month, part) = match shown {
                    Shown::MonthName => (true, DatePart::Month),
                    _ => (false, DatePart::Weekday),
                };
                let number = term(&self.s, part_term(of, part, zone), at);
                proof_decl! { let ghost counted = number; }
                let r = self.picked_name(number, month, at);
                proof! {
                    assert forall|w: World, s: Scope, millis: int, target: Text|
                        #![trigger worth(w, asked, s, timed_at(millis)), reads_as(w, zone_json, target)]
                        reads_as(w, zone_json, target) && worth(w, asked, s, timed_at(millis))
                            && fits(millis * 1_000_000) implies worth(w, r, s, part_of(shown_part(shown), millis, target)) by {
                        let k = date_part(millis * 1_000_000, part, target);
                        assert(worth(w, counted, s, part_value(timed_at(millis), part, target)));
                        lemma_shown_name(millis, month, target);
                        assert(worth(w, counted, s, Value::Int(k)));
                    }
                }
                r
            }
            Shown::Millisecond => {
                let millis = term(
                    &self.s,
                    count_of(of, Duration(1_000_000), Fraction::Floor),
                    at,
                );
                proof_decl! { let ghost counted = millis; }
                let r = self.remainder(millis, 1000, at);
                proof! {
                    assert forall|w: World, s: Scope, millis: int, target: Text|
                        #![trigger worth(w, asked, s, timed_at(millis)), reads_as(w, zone_json, target)]
                        reads_as(w, zone_json, target) && worth(w, asked, s, timed_at(millis))
                            && fits(millis * 1_000_000) implies worth(w, r, s, part_of(shown_part(shown), millis, target)) by {
                        lemma_millisecond(millis, target);
                        assert(worth(w, counted, s, Value::Int(millis)));
                    }
                }
                r
            }
        }
    }
}
