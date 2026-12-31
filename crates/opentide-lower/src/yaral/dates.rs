//! `timestamp.get_date`, `get_hour`, `get_minute`, `get_day_of_week`, `get_week` and `get_timestamp`: what
//! a clock and a calendar show at a second.
//!
//! What is proved: each term is worth what `meaning::functions` says of a whole number of
//! seconds, in a zone that the lowering writes as one with the same clocks (`reads_zone`), and
//! what the vendor answers of another value.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, all_written, format_time, lettered, pieces, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_part, function, some_list, some_missing, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Civil, civil, date, day_number, fits, fixed_offset, last_digits, second,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Quotient};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::ahead;
use opentide_yaral::reading::Operator;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::coded::terms_of;
use super::math::operate;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, clock_text, date_text, element_text, formatted, hour_text, local, minute_text, stamp,
    supported_zone, text_or, time_part, week, zone_ahead,
};
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, plainly, put_in, says, says_function, says_term, terms_say,
};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_known, lemma_tests_tell, lemma_text_worth, lemma_type_gives,
    one_meets, plain, tells, true_when, type_said, worth,
};
use crate::words::{DatePart, Kind};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
            "call" "args" "lists" "field" "const"
        ]
    };
}

/// The names of the functions of a time that are made here.
#[cfg(verus_keep_ghost)]
macro_rules! time_letters {
    () => {
        letters![
            "timestamp.get_date" "timestamp.get_hour" "timestamp.get_minute"
            "timestamp.get_day_of_week" "timestamp.get_week" "timestamp.get_timestamp"
        ]
    };
}

verus! {

/// Whether a function of a time is made here.
pub(super) open spec fn is_dated(name: Text) -> bool {
    name == "timestamp.get_date"@ || name == "timestamp.get_hour"@ || name
        == "timestamp.get_minute"@ || name == "timestamp.get_day_of_week"@ || name
        == "timestamp.get_week"@ || name == "timestamp.get_timestamp"@
}

/// Which argument of it is the zone.
pub(super) open spec fn zone_at(name: Text) -> int {
    if name == "timestamp.get_timestamp"@ {
        2
    } else {
        1
    }
}

/// The zone as the module names it, of one that the query writes: what
/// [`super::times::zone_of`] answers.
pub(super) uninterp spec fn zone_text(zone: Text) -> Option<Text>;

/// Whether the vendor takes the zone, and the module's has the same clocks.
pub(super) open spec fn reads_zone(zone: Text, by: Text) -> bool {
    &&& by.len() > 0
    &&& supported_zone(zone)
    &&& forall|at: int| #[trigger] ahead(by, at) == zone_ahead(zone, at)
}

/// Whether a letter after a `%` is an element that is known here.
pub(super) open spec fn is_known(c: char) -> bool {
    c == 'a' || c == 'A' || c == 'b' || c == 'B' || c == 'd' || c == 'e' || c == 'F' || c == 'H'
        || c == 'I' || c == 'j' || c == 'm' || c == 'M' || c == 'p' || c == 'R' || c == 'S' || c
        == 'T' || c == 'u' || c == 'U' || c == 'w' || c == 'W' || c == 'y' || c == 'Y' || c == '%'
}

/// Whether each element of a format is one that is known here.
pub(super) open spec fn is_shown(format: Text) -> bool
    decreases format.len(),
{
    if format.len() == 0 {
        true
    } else if format[0] == '%' {
        format.len() >= 2 && is_known(format[1]) && is_shown(format.skip(2))
    } else {
        is_shown(format.skip(1))
    }
}

/// Whether a function of a time counts days: its answer is of a week.
pub(super) open spec fn counts_days(name: Text, said: Text) -> bool {
    name == "timestamp.get_week"@ || (name == "timestamp.get_timestamp"@ && said == "WEEK"@)
}

/// Whether the clocks of a zone are never more than a day from those of UTC.
pub(super) open spec fn is_near(by: Text) -> bool {
    forall|at: int| -86400 <= #[trigger] ahead(by, at) <= 86400
}

/// Whether the clocks of a zone never change.
pub(super) open spec fn is_steady(by: Text) -> bool {
    forall|at: int| #[trigger] ahead(by, at) == ahead(by, 0)
}

/// Whether the name of a zone is one whose clocks never change.
pub(super) open spec fn names_steady(by: Text) -> bool {
    by == "UTC"@ || by == "GMT"@ || fixed_offset(by) is Some
}

/// Whether the six days before a number of seconds are times of the module too.
pub(super) open spec fn is_early(values: Seq<Value>) -> bool {
    argument(values, 0) matches Value::Int(at) ==> fits(at * second() - 6 * 86400 * second())
}

/// What an answer of a week asks of the zone and the time.
pub(super) open spec fn takes_week(name: Text, said: Text, values: Seq<Value>, by: Text) -> bool {
    counts_days(name, said) ==> is_near(by) && (name == "timestamp.get_timestamp"@ ==> is_steady(by)
        && is_early(values))
}

/// The format of a granularity, and any other text as it is.
pub(super) open spec fn format_text(said: Text) -> Text {
    if said == "SECOND"@ {
        "%F %T"@
    } else if said == "MINUTE"@ {
        "%F %H:%M"@
    } else if said == "HOUR"@ {
        "%F %H"@
    } else if said == "DATE"@ {
        "%F"@
    } else if said == "MONTH"@ {
        "%Y-%m"@
    } else if said == "YEAR"@ {
        "%Y"@
    } else {
        said
    }
}

/// Whether what `timestamp.get_timestamp` is told to write is `WEEK`, or a format each of whose
/// elements is known here. The module takes no empty format.
pub(super) open spec fn is_written(said: Text) -> bool {
    said == "WEEK"@ || (said.len() > 0 && is_shown(format_text(said)))
}

/// Whether such a function is asked of what its page speaks of: a number of seconds that is a
/// time of the module, or one value of another type.
pub(super) open spec fn is_second(values: Seq<Value>) -> bool {
    &&& values.len() > 0
    &&& !(values[0] is List)
    &&& argument(values, 0) matches Value::Int(at) ==> fits(at * second())
}

/// Whether it is asked of these values, by the module's zone and format.
pub(super) open spec fn dated(name: Text, values: Seq<Value>, zone: Text, format: Text) -> bool {
    &&& is_second(values)
    &&& reads_zone(text_or(values, zone_at(name), "GMT"@), zone)
    &&& name == "timestamp.get_timestamp"@ ==> is_written(text_or(values, 1, "%F %T"@)) && format
        == format_text(text_or(values, 1, "%F %T"@))
    &&& takes_week(name, format, values, zone)
}

/// What two runs of parts write is one after the other.
proof fn lemma_written_on(a: Seq<Piece>, b: Seq<Piece>, n: nat, c: Civil, far: int)
    requires
        n <= b.len(),
    ensures
        all_written(a + b, (a.len() + n) as nat, c, far) == all_written(a, a.len(), c, far)
            + all_written(b, n, c, far),
    decreases n,
{
    if n == 0 {
        lemma_written_first(a, b, a.len(), c, far);
        assert(all_written(a, a.len(), c, far) + all_written(b, 0, c, far) =~= all_written(
            a,
            a.len(),
            c,
            far,
        ));
    } else {
        lemma_written_on(a, b, (n - 1) as nat, c, far);
        assert((a + b)[a.len() + n - 1] == b[n - 1]);
        assert(all_written(a + b, (a.len() + n) as nat, c, far) =~= all_written(a, a.len(), c, far)
            + all_written(b, n, c, far));
    }
}

/// What the first parts write does not depend on those after them.
proof fn lemma_written_first(a: Seq<Piece>, b: Seq<Piece>, n: nat, c: Civil, far: int)
    requires
        n <= a.len(),
    ensures
        all_written(a + b, n, c, far) == all_written(a, n, c, far),
    decreases n,
{
    if n > 0 {
        lemma_written_first(a, b, (n - 1) as nat, c, far);
        assert((a + b)[n - 1] == a[n - 1]);
    }
}

/// An element is written as the page shows it.
#[verifier::spinoff_prover]
proof fn lemma_element(rest: Text, c: Civil, far: int)
    requires
        rest.len() > 0,
        is_shown(seq!['%'] + rest),
    ensures
        lettered(rest) matches Some((made, many)) && many == 1 && element_text(c, rest[0]) == Some(
            all_written(made, made.len(), c, far),
        ),
{
    let format = seq!['%'] + rest;
    assert(format[1] == rest[0]);
    let (made, many) = lettered(rest)->0;
    reveal_with_fuel(all_written, 7);
    lemma_days_of_week(day_number(c.year, c.month, c.day), day_number(c.year, 1, 1));
    assert(element_text(c, rest[0])->0 =~= all_written(made, made.len(), c, far));
}

/// A format whose elements the page shows is written as the page says.
proof fn lemma_formatted(format: Text, c: Civil, far: int)
    requires
        is_shown(format),
    ensures
        pieces(format) matches Some(ps) && formatted(c, format) == Some(
            all_written(ps, ps.len(), c, far),
        ),
    decreases format.len(),
{
    reveal_with_fuel(pieces, 2);
    if format.len() == 0 {
    } else if format[0] == '%' {
        let rest = format.skip(1);
        assert(seq!['%'] + rest =~= format);
        lemma_element(rest, c, far);
        lemma_formatted(format.skip(2), c, far);
        let made = (lettered(rest)->0).0;
        let more = pieces(format.skip(2))->0;
        assert(rest[0] == format[1]);
        lemma_written_on(made, more, more.len(), c, far);
        assert(pieces(format) == Some(made + more));
    } else {
        lemma_formatted(format.skip(1), c, far);
        let made = seq![Piece::Plain(format[0])];
        let more = pieces(format.skip(1))->0;
        lemma_written_on(made, more, more.len(), c, far);
        reveal_with_fuel(all_written, 2);
        assert(all_written(made, 1, c, far) =~= seq![format[0]]);
        assert(pieces(format) == Some(made + more));
    }
}

/// A format that begins with an element of the page.
proof fn lemma_begins(of: Civil, element: char, rest: Text)
    requires
        element == 'Y' || element == 'm' || element == 'd' || element == 'F' || element == 'H'
            || element == 'M' || element == 'S' || element == 'T',
        is_shown(rest),
        formatted(of, rest) is Some,
    ensures
        is_shown(seq!['%', element] + rest),
        formatted(of, seq!['%', element] + rest) == Some(
            element_text(of, element)->0 + formatted(of, rest)->0,
        ),
{
    let format = seq!['%', element] + rest;
    assert(format.skip(2) =~= rest);
    assert(format[0] == '%' && format[1] == element);
}

/// A format that begins with a sign between two elements.
proof fn lemma_between(of: Civil, sign: char, rest: Text)
    requires
        sign != '%',
        is_shown(rest),
        formatted(of, rest) is Some,
    ensures
        is_shown(seq![sign] + rest),
        formatted(of, seq![sign] + rest) == Some(seq![sign] + formatted(of, rest)->0),
{
    let format = seq![sign] + rest;
    assert(format.skip(1) =~= rest);
    assert(format[0] == sign);
}

/// One element alone.
proof fn lemma_only(of: Civil, element: char)
    requires
        element == 'Y' || element == 'm' || element == 'd' || element == 'F' || element == 'H'
            || element == 'M' || element == 'S' || element == 'T',
    ensures
        is_shown(seq!['%', element]),
        formatted(of, seq!['%', element]) == element_text(of, element),
{
    let none = Seq::<char>::empty();
    lemma_begins(of, element, none);
    assert(seq!['%', element] + none =~= seq!['%', element]);
    assert(element_text(of, element)->0 + none =~= element_text(of, element)->0);
}

/// Two elements with a sign between them.
proof fn lemma_pair(of: Civil, a: char, sign: char, b: char)
    requires
        a == 'Y' || a == 'F' || a == 'H' || a == 'm',
        b == 'm' || b == 'd' || b == 'H' || b == 'M' || b == 'T',
        sign != '%',
    ensures
        is_shown(seq!['%', a, sign, '%', b]),
        formatted(of, seq!['%', a, sign, '%', b]) == Some(
            element_text(of, a)->0 + (seq![sign] + element_text(of, b)->0),
        ),
{
    lemma_only(of, b);
    lemma_between(of, sign, seq!['%', b]);
    lemma_begins(of, a, seq![sign] + seq!['%', b]);
    assert(seq!['%', a] + (seq![sign] + seq!['%', b]) =~= seq!['%', a, sign, '%', b]);
}

/// Three of them.
proof fn lemma_triple(of: Civil, a: char, first: char, b: char, sign: char, c: char)
    requires
        a == 'Y' || a == 'F',
        b == 'm' || b == 'H',
        c == 'd' || c == 'M',
        first != '%' && sign != '%',
    ensures
        is_shown(seq!['%', a, first, '%', b, sign, '%', c]),
        formatted(of, seq!['%', a, first, '%', b, sign, '%', c]) == Some(
            element_text(of, a)->0 + (seq![first] + (element_text(of, b)->0 + (seq![sign]
                + element_text(of, c)->0))),
        ),
{
    let rest = seq!['%', b, sign, '%', c];
    lemma_pair(of, b, sign, c);
    lemma_between(of, first, rest);
    lemma_begins(of, a, seq![first] + rest);
    assert(seq!['%', a] + (seq![first] + rest) =~= seq!['%', a, first, '%', b, sign, '%', c]);
}

/// What the page's own formats write.
#[verifier::spinoff_prover]
proof fn lemma_granular(of: Civil)
    ensures
        is_shown("%F %T"@) && formatted(of, "%F %T"@) == stamp(of, "SECOND"@),
        is_shown("%F %H:%M"@) && formatted(of, "%F %H:%M"@) == stamp(of, "MINUTE"@),
        is_shown("%F %H"@) && formatted(of, "%F %H"@) == stamp(of, "HOUR"@),
        is_shown("%F"@) && formatted(of, "%F"@) == stamp(of, "DATE"@),
        is_shown("%Y-%m"@) && formatted(of, "%Y-%m"@) == stamp(of, "MONTH"@),
        is_shown("%Y"@) && formatted(of, "%Y"@) == stamp(of, "YEAR"@),
        is_shown("%Y-%m-%d"@) && formatted(of, "%Y-%m-%d"@) == Some(
            date_text(of.year, of.month, of.day),
        ),
{
    hide(formatted);
    hide(is_shown);
    hide(date_text);
    hide(clock_text);
    hide(hour_text);
    hide(minute_text);
    hide(last_digits);
    letters!["SECOND" "MINUTE" "HOUR" "DATE" "WEEK" "MONTH" "YEAR"];
    letters!["%F %T" "%F %H:%M" "%F %H" "%F" "%Y-%m" "%Y" "%Y-%m-%d"];
    let day = date_text(of.year, of.month, of.day);
    let year = last_digits(of.year, 4);
    assert("%F"@ =~= seq!['%', 'F']);
    assert("%Y"@ =~= seq!['%', 'Y']);
    assert("%F %T"@ =~= seq!['%', 'F', ' ', '%', 'T']);
    assert("%F %H"@ =~= seq!['%', 'F', ' ', '%', 'H']);
    assert("%Y-%m"@ =~= seq!['%', 'Y', '-', '%', 'm']);
    assert("%F %H:%M"@ =~= seq!['%', 'F', ' ', '%', 'H', ':', '%', 'M']);
    assert("%Y-%m-%d"@ =~= seq!['%', 'Y', '-', '%', 'm', '-', '%', 'd']);
    lemma_only(of, 'F');
    lemma_only(of, 'Y');
    lemma_pair(of, 'F', ' ', 'T');
    lemma_pair(of, 'F', ' ', 'H');
    lemma_pair(of, 'Y', '-', 'm');
    lemma_triple(of, 'F', ' ', 'H', ':', 'M');
    lemma_triple(of, 'Y', '-', 'm', '-', 'd');
    assert(day + (seq![' '] + clock_text(of)) =~= day + seq![' '] + clock_text(of));
    assert(day + (seq![' '] + hour_text(of)) =~= day + seq![' '] + hour_text(of));
    assert(day + (seq![' '] + (hour_text(of) + (seq![':'] + minute_text(of)))) =~= day + seq![' ']
        + hour_text(of) + seq![':'] + minute_text(of));
    assert(year + (seq!['-'] + last_digits(of.month, 2)) =~= year + seq!['-'] + last_digits(
        of.month,
        2,
    ));
    assert(day =~= year + (seq!['-'] + (last_digits(of.month, 2) + (seq!['-'] + last_digits(
        of.day,
        2,
    ))))) by {
        reveal(date_text);
    }
}

/// `WEEK` is a format of no other text.
pub(super) proof fn lemma_week_said(said: Text)
    ensures
        format_text(said) == "WEEK"@ <==> said == "WEEK"@,
{
    letters!["SECOND" "MINUTE" "HOUR" "DATE" "WEEK" "MONTH" "YEAR"];
    letters!["%F %T" "%F %H:%M" "%F %H" "%F" "%Y-%m" "%Y"];
    assert("WEEK"@[0] == 'W');
    assert("%F %T"@[0] == '%' && "%F %H:%M"@[0] == '%' && "%F %H"@[0] == '%' && "%F"@[0] == '%'
        && "%Y-%m"@[0] == '%' && "%Y"@[0] == '%');
    assert("SECOND"@[0] == 'S' && "MINUTE"@[0] == 'M' && "HOUR"@[0] == 'H' && "DATE"@[0] == 'D'
        && "MONTH"@[0] == 'M' && "YEAR"@[0] == 'Y');
}

/// What the page says of a text to write is what its format writes.
proof fn lemma_stamped(said: Text, of: Civil)
    requires
        is_written(said),
        said != "WEEK"@,
    ensures
        stamp(of, said) == formatted(of, format_text(said)),
{
    lemma_granular(of);
}

/// The day of the week and the week of the year, as the core and as the meaning count them.
proof fn lemma_days_of_week(day: int, first: int)
    ensures
        ({
            let (sunday, monday, yearday) = ((day + 4) % 7, (day + 3) % 7 + 1, day - first + 1);
            &&& monday % 7 == sunday
            &&& monday == if sunday == 0 {
                7
            } else {
                sunday
            }
            &&& (yearday + 6 - monday % 7) / 7 == (day - first + 7 - sunday) / 7
            &&& (yearday + 6 - (monday - 1)) / 7 == (day - first + 8 - monday) / 7
        }),
{
}

/// A second of the epoch on the clocks of a zone.
proof fn lemma_shown(zone: Text, by: Text, at: int)
    requires
        reads_zone(zone, by),
    ensures
        civil(by, at * second()) == local(zone, at),
{
    assert(at * second() / second() == at && at * second() % second() == 0);
    assert(ahead(by, at) == zone_ahead(zone, at));
}

/// A format of the page, written of a second of the epoch.
proof fn lemma_time_written(zone: Text, by: Text, format: Text, at: int)
    requires
        reads_zone(zone, by),
        is_shown(format),
    ensures
        formatted(local(zone, at), format) == Some(format_time(format, by, at * second())),
{
    reveal(format_time);
    lemma_shown(zone, by, at);
    lemma_formatted(format, local(zone, at), ahead(by, at * second() / second()));
}

/// What a function of a time takes where the query leaves it out: GMT, and the page's own
/// format, which are of those it takes.
pub(super) proof fn lemma_default_setting()
    ensures
        reads_zone("GMT"@, "GMT"@),
        is_written("%F %T"@),
{
    reveal_strlit("GMT");
    letters!["%F %T" "WEEK" "SECOND" "MINUTE" "HOUR" "DATE" "MONTH" "YEAR"];
    let of = civil("GMT"@, 0);
    lemma_granular(of);
    assert("%F %T"@[0] == '%');
}

/// What a function of one value that is no list is given.
pub(super) proof fn lemma_alone(v: Value)
    requires
        !(v is List),
    ensures
        ({
            let given = seq![v].map_values(|v: Value| one(v));
            &&& given =~= seq![v]
            &&& some_missing(given) == (v is Missing)
            &&& !some_list(given, 0)
        }),
{
    let given = seq![v].map_values(|v: Value| one(v));
    assert(given[0] == v);
}

/// The zone that is written is the text.
pub(super) proof fn lemma_zone_set(zone: Text)
    requires
        zone.len() > 0,
    ensures
        form::name_option(formal::Json::Str(zone)) matches Some(c) ==> c == means::Choice::Set(
            zone,
        ),
{
    reveal_strlit("open");
    assert(!opentide_semantics::canonical::has_key(formal::Json::Str(zone), "open"@));
}

/// `date_part` of a time.
#[verifier::spinoff_prover]
proof fn lemma_part_worth(
    first: Term,
    dressed: Term,
    r: Term,
    arg: Term,
    part: DatePart,
    zone: Text,
    w: World,
    s: Scope,
    at: int,
)
    requires
        first.formal() == call_json("date_part"@, each(seq![arg])),
        put_in(first.formal(), "part"@, part.formal(), dressed.formal()),
        put_in(dressed.formal(), "zone"@, formal::Json::Str(zone), r.formal()),
        zone.len() > 0,
        worth(w, arg, s, Value::Time(at)),
    ensures
        worth(w, r, s, Value::Int(date_part(at, part, zone))),
{
    names!();
    letters!["part" "zone"];
    let args = each(seq![arg]);
    let j = formal::Json::Str(zone);
    lemma_calls("date_part"@, args);
    lemma_option(first.formal(), "date_part"@, args, "part"@, part.formal(), dressed.formal());
    lemma_option(dressed.formal(), "date_part"@, args, "zone"@, j, r.formal());
    part.lemma_reads();
    lemma_zone_set(zone);
    let f = means::Function::DatePart { part, zone: means::Choice::Set(zone) };
    let out = Value::Int(date_part(at, part, zone));
    assert(made_call(r, f, seq![arg])) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == f && terms_say(args, xs)) by {
            let deep = lemma_called(r.formal(), "date_part"@, args, x);
            reveal(form::function_form);
            reveal(form::date_part_form);
            assert(get(r.formal(), "zone"@) == Some(j));
            assert(get(r.formal(), "part"@) == Some(part.formal()));
            assert(form::word_of::<DatePart>(part.formal()) == Some(part));
        }
    }
    let values = seq![Value::Time(at)];
    assert(comes_out(w.env, f, values, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_alone(Value::Time(at));
            reveal(call);
            reveal(function);
        }
    }
    lemma_call_worth(w, r, f, seq![arg], s, values, out);
}

/// `format_time` of a time.
#[verifier::spinoff_prover]
proof fn lemma_format_worth(
    first: Term,
    dressed: Term,
    r: Term,
    arg: Term,
    format: Text,
    zone: Text,
    w: World,
    s: Scope,
    at: int,
)
    requires
        first.formal() == call_json("format_time"@, each(seq![arg])),
        put_in(first.formal(), "format"@, formal::Json::Str(format), dressed.formal()),
        put_in(dressed.formal(), "zone"@, formal::Json::Str(zone), r.formal()),
        zone.len() > 0,
        worth(w, arg, s, Value::Time(at)),
    ensures
        worth(w, r, s, Value::Str(format_time(format, zone, at))),
{
    names!();
    letters!["format" "zone"];
    let args = each(seq![arg]);
    let (i, j) = (formal::Json::Str(format), formal::Json::Str(zone));
    lemma_calls("format_time"@, args);
    lemma_option(first.formal(), "format_time"@, args, "format"@, i, dressed.formal());
    lemma_option(dressed.formal(), "format_time"@, args, "zone"@, j, r.formal());
    lemma_zone_set(zone);
    let f = means::Function::FormatTime { format, zone: means::Choice::Set(zone) };
    let out = Value::Str(format_time(format, zone, at));
    assert(made_call(r, f, seq![arg])) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == f && terms_say(args, xs)) by {
            let deep = lemma_called(r.formal(), "format_time"@, args, x);
            reveal(form::function_form);
            reveal(form::format_time_form);
            assert(get(r.formal(), "zone"@) == Some(j));
            assert(get(r.formal(), "format"@) == Some(i));
        }
    }
    let values = seq![Value::Time(at)];
    assert(comes_out(w.env, f, values, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_alone(Value::Time(at));
            reveal(call);
            reveal(function);
        }
    }
    lemma_call_worth(w, r, f, seq![arg], s, values, out);
}

/// `int` names the type of a whole number and of no other value.
proof fn lemma_int_named(v: Value)
    ensures
        (type_name(v) == "int"@) == (v is Int),
{
    letters!["missing" "bool" "int" "real" "string" "time" "duration" "ip" "list" "map"];
    assert("map"@[0] != "int"@[0]);
}

/// A value meets the name `int` where it is a whole number.
#[verifier::spinoff_prover]
proof fn lemma_int_met(e: Env, own: Map<Text, Text>, v: Value)
    ensures
        one_meets(e, own, means::Op::Eq, Case::Exact, type_said(v), seq![Value::Str("int"@)]) == (
        v is Int),
{
    lemma_int_named(v);
    reveal_with_fuel(one, 2);
    let (said, values) = (type_said(v), seq![Value::Str("int"@)]);
    let p = plain(means::Op::Eq, Case::Exact);
    assert(listed(one(said)) =~= seq![said]);
    assert((compare(e, own, p, said, values[0]) is True) == (v is Int)) by {
        reveal(compare);
    }
    assert(listed(one(said))[0] == said);
    if v is Int {
        assert(compare(e, own, p, listed(one(said))[0], values[0]) is True);
    }
}

/// The division of two whole numbers, cut to a whole one.
#[verifier::spinoff_prover]
proof fn lemma_cut(x: int, y: int)
    requires
        x >= 0,
        y > 0,
        fits(x / y),
    ensures
        opentide_semantics::number::divide(Value::Int(x), Value::Int(y), Quotient::Truncate)
            == Value::Int(x / y),
{
    assert(x * 1 == x && 1 * y == y);
}

/// The core's own division gives it.
#[verifier::spinoff_prover]
proof fn lemma_quotient_comes(e: Env, x: int, y: int)
    requires
        x >= 0,
        y > 0,
        fits(x / y),
    ensures
        comes_out(
            e,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            seq![Value::Int(x), Value::Int(y)],
            Value::Int(x / y),
        ),
{
    hide(opentide_semantics::number::divide);
    let f = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    let values = seq![Value::Int(x), Value::Int(y)];
    let out = Value::Int(x / y);
    lemma_cut(x, y);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(out) by {
        assert(values.map_values(|v: Value| one(v)) =~= values);
        assert(function(e, f, values, inner) == Ok::<Value, Stop>(out)) by {
            reveal(function);
        }
        reveal(call);
    }
}

/// A whole quotient of two whole numbers.
#[verifier::spinoff_prover]
proof fn lemma_quotient_worth(
    first: Term,
    r: Term,
    args: Seq<Term>,
    w: World,
    s: Scope,
    x: int,
    y: int,
)
    requires
        first.formal() == call_json("divide"@, each(args)),
        put_in(first.formal(), "result"@, formal::Json::Str("truncate"@), r.formal()),
        args.len() == 2,
        x >= 0,
        y > 0,
        fits(x / y),
        worth(w, args[0], s, Value::Int(x)),
        worth(w, args[1], s, Value::Int(y)),
    ensures
        worth(w, r, s, Value::Int(x / y)),
{
    names!();
    letters!["result"];
    let j = formal::Json::Str("truncate"@);
    lemma_calls("divide"@, each(args));
    lemma_option(first.formal(), "divide"@, each(args), "result"@, j, r.formal());
    opentide_semantics::alike::lemma_word(Quotient::Truncate, j);
    let f = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    assert(made_call(r, f, args)) by {
        assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies (
        t matches means::Term::Call(g, xs, false) && g == f && terms_say(each(args), xs)) by {
            let deep = lemma_called(r.formal(), "divide"@, each(args), t);
            reveal(form::function_form);
            reveal(form::divide_form);
            assert(get(r.formal(), "result"@) == Some(j));
        }
    }
    let values = seq![Value::Int(x), Value::Int(y)];
    let out = Value::Int(x / y);
    lemma_quotient_comes(w.env, x, y);
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        s,
        values[i],
    ) by {}
    lemma_call_worth(w, r, f, args, s, values, out);
}

/// The days of a time of the module, and the day of the year that they are.
proof fn lemma_day(by: Text, at: int)
    requires
        fits(at * second()),
        is_near(by),
    ensures
        ({
            let c = civil(by, at * second());
            let day = (at + ahead(by, at)) / 86400;
            &&& (c.year, c.month, c.day) == date(day)
            &&& day_number(c.year, c.month, c.day) == day
            &&& 1 <= day - day_number(c.year, 1, 1) + 1 <= 400
        }),
{
    assert(at * second() / second() == at);
    let day = (at + ahead(by, at)) / 86400;
    assert(-86400 <= ahead(by, at) <= 86400);
    assert(-719468 <= day <= 2_000_000);
    crate::clock::lemma_date(day);
    let (year, month, first) = date(day);
    lemma_year_day(year, month, first);
}

/// The day of the year is not far from its first.
proof fn lemma_year_day(year: int, month: int, day: int)
    requires
        0 <= year < 10000,
        1 <= month <= 12,
        1 <= day <= opentide_semantics::text::month_days(year, month),
    ensures
        1 <= day_number(year, month, day) - day_number(year, 1, 1) + 1 <= 400,
{
}

/// The numbers that a week of the year is reckoned with.
#[verifier::spinoff_prover]
proof fn lemma_week_numbers(yearday: int, monday: int)
    requires
        1 <= yearday <= 400,
        1 <= monday <= 7,
    ensures
        super::meaning::applied(Operator::Modulo, Value::Int(monday), Value::Int(7)) == Value::Int(
            monday % 7,
        ),
        super::meaning::applied(Operator::Add, Value::Int(yearday), Value::Int(6)) == Value::Int(
            yearday + 6,
        ),
        super::meaning::applied(Operator::Subtract, Value::Int(yearday + 6), Value::Int(monday % 7))
            == Value::Int(yearday + 6 - monday % 7),
        yearday + 6 - monday % 7 >= 0,
        fits((yearday + 6 - monday % 7) / 7),
{
}

/// A time some days earlier.
#[verifier::spinoff_prover]
proof fn lemma_days_before(at: int, days: int)
    requires
        0 <= days <= 6,
        fits(at * second()),
        fits(at * second() - 6 * 86400 * second()),
    ensures
        super::meaning::applied(
            Operator::Multiply,
            Value::Int(days),
            Value::Duration(86400 * second()),
        ) == Value::Duration(days * (86400 * second())),
        super::meaning::applied(
            Operator::Subtract,
            Value::Time(at * second()),
            Value::Duration(days * (86400 * second())),
        ) == Value::Time((at - days * 86400) * second()),
{
    let one = second();
    assert(one == 1_000_000_000);
    let gone = days * (86400 * one);
    let then = (at - days * 86400) * one;
    assert(gone == 86_400_000_000_000 * days) by (nonlinear_arith)
        requires
            one == 1_000_000_000,
            gone == days * (86400 * one),
    ;
    assert(at * one == 1_000_000_000 * at) by (nonlinear_arith)
        requires
            one == 1_000_000_000,
    ;
    assert(then == 1_000_000_000 * at - 86_400_000_000_000 * days) by (nonlinear_arith)
        requires
            one == 1_000_000_000,
            then == (at - days * 86400) * one,
    ;
    assert(6 * 86400 * one == 518_400_000_000_000);
    assert(fits(then) && fits(gone));
    assert(opentide_semantics::number::rounded(gone, 1, opentide_semantics::words::Half::Even)
        == gone);
    let (now, back) = (Value::Time(at * one), Value::Duration(gone));
    assert(opentide_semantics::number::operand(now) == Some(now));
    assert(opentide_semantics::number::operand(back) == Some(back));
    assert(at * one + -1 * gone == then);
    assert(super::meaning::applied(Operator::Subtract, now, back) == Value::Time(then));
}

/// The Sunday that a week begins on, in a zone whose clocks never change.
#[verifier::spinoff_prover]
proof fn lemma_sunday(zone: Text, by: Text, at: int)
    requires
        reads_zone(zone, by),
        is_near(by),
        is_steady(by),
        fits(at * second()),
        fits(at * second() - 6 * 86400 * second()),
    ensures
        ({
            let days = date_part(at * second(), DatePart::Weekday, by) % 7;
            &&& 0 <= days <= 6
            &&& stamp(local(zone, at), "WEEK"@) == Some(
                format_time("%F"@, by, (at - days * 86400) * second()),
            )
        }),
{
    let of = local(zone, at);
    lemma_shown(zone, by, at);
    lemma_day(by, at);
    let day = (at + ahead(by, at)) / 86400;
    lemma_days_of_week(day, day);
    let days = (day + 4) % 7;
    let then = at - days * 86400;
    assert(ahead(by, then) == ahead(by, 0) && ahead(by, at) == ahead(by, 0));
    assert((then + ahead(by, then)) / 86400 == day - days);
    assert(then * second() / second() == then);
    let c = civil(by, then * second());
    assert((c.year, c.month, c.day) == date(day - days));
    lemma_granular(c);
    lemma_formatted("%F"@, c, ahead(by, then * second() / second()));
    reveal(format_time);
    letters!["SECOND" "MINUTE" "HOUR" "DATE" "WEEK"];
    assert("WEEK"@.len() == 4 && "WEEK"@[0] == 'W');
}

/// The day of the week from Sunday, of one from Monday.
proof fn lemma_from_sunday(day: int)
    ensures
        ((day + 3) % 7 + 1) % 7 + 1 == (day + 4) % 7 + 1,
{
}

} // verus!

/// Whether a value is a whole number.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, v is Int),
)]
fn is_whole(of: &Term) -> Predicate {
    let args = vec![of.again()];
    proof_decl! { let ghost given = args@; }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost said = kind; }
    let name = Term::text("int");
    let own = vec![name];
    proof_decl! { let ghost words = own@; }
    let r = test(kind, Op::Eq(None), own);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, v is Int) by {
            assert(given[0].formal() == of.formal());
            assert forall|x: means::Term| #[trigger] says_term(said.formal(), x) implies gives(w, x, at, type_said(v)) by {
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_known("type_of"@, each(given), f);
                assert(each(given)->List_0[0] == given[0].formal());
                assert(says_term(of.formal(), xs[0]));
                lemma_type_gives(w, xs, at, v);
            }
            assert(words[0] == name);
            lemma_text_worth(w, name, at, "int"@);
            let values = seq![Value::Str("int"@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, v is Int) by {
                lemma_tests_tell(w, p, said, Op::Eq(None), words, at, type_said(v), values);
                lemma_int_met(w.env, w.module.tokenizers, v);
            }
        }
    }
    r
}

/// A part of a time on the clocks of a zone.
#[verus_spec(r =>
    requires
        zone@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            ==> worth(w, r, s, Value::Int(date_part(at, part, zone@))),
)]
fn part_of(of: &Term, part: DatePart, zone: &str) -> Term {
    let args = vec![of.again()];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("date_part", args);
    proof_decl! { let ghost bare = first; }
    let dressed = first.with("part", part);
    proof_decl! { let ghost second = dressed; }
    let r = dressed.with("zone", zone);
    proof! {
        letters!["row" "part" "zone" "call" "args"];
        assert(given =~= seq![given[0]]);
        assert forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            implies worth(w, r, s, Value::Int(date_part(at, part, zone@))) by {
            assert(given[0].formal() == of.formal());
            lemma_part_worth(bare, second, r, given[0], part, zone@, w, s, at);
        }
    }
    r
}

/// A time in a format, on the clocks of a zone.
#[verus_spec(r =>
    requires
        zone@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            ==> worth(w, r, s, Value::Str(format_time(format@, zone@, at))),
)]
fn text_of(of: &Term, format: &str, zone: &str) -> Term {
    let args = vec![of.again()];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("format_time", args);
    proof_decl! { let ghost bare = first; }
    let dressed = first.with("format", format);
    proof_decl! { let ghost second = dressed; }
    let r = dressed.with("zone", zone);
    proof! {
        letters!["row" "format" "zone" "call" "args"];
        assert(given =~= seq![given[0]]);
        assert forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            implies worth(w, r, s, Value::Str(format_time(format@, zone@, at))) by {
            assert(given[0].formal() == of.formal());
            lemma_format_worth(bare, second, r, given[0], format@, zone@, w, s, at);
        }
    }
    r
}

/// The day of the week from 0 for Sunday, on the clocks of a zone.
#[verus_spec(r =>
    requires
        zone@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            ==> worth(w, r, s, Value::Int(date_part(at, DatePart::Weekday, zone@) % 7)),
)]
fn since_sunday(of: &Term, zone: &str) -> Term {
    // The core's Monday is 1, and its Sunday 7.
    let day = part_of(of, DatePart::Weekday, zone);
    proof_decl! { let ghost first = day; }
    let seven = Term::constant(Constant::Int(7));
    proof_decl! { let ghost week = seven; }
    let r = operate(Operator::Modulo, day, seven);
    proof! {
        assert forall|w: World, s: Scope, at: int| #[trigger] worth(w, *of, s, Value::Time(at))
            implies worth(w, r, s, Value::Int(date_part(at, DatePart::Weekday, zone@) % 7)) by {
            let a = date_part(at, DatePart::Weekday, zone@);
            lemma_constant_worth(w, Constant::Int(7), week, s);
            assert(worth(w, first, s, Value::Int(a)));
            assert(1 <= a <= 7);
            lemma_left(a);
        }
    }
    r
}

/// The week of the year, which begins on Sunday: 0 before the first one.
#[verus_spec(r =>
    requires
        zone@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, own: Text, at: int|
            #![trigger worth(w, *of, s, Value::Time(at * second())), local(own, at)]
            worth(w, *of, s, Value::Time(at * second())) && fits(at * second()) && reads_zone(own, zone@)
                && is_near(zone@) ==> worth(w, r, s, Value::Int(week(local(own, at)))),
)]
fn week_of(of: &Term, zone: &str) -> Term {
    let yearday = part_of(of, DatePart::Yearday, zone);
    proof_decl! { let ghost first = yearday; }
    let six = Term::constant(Constant::Int(6));
    proof_decl! { let ghost more = six; }
    let on = operate(Operator::Add, yearday, six);
    proof_decl! { let ghost later = on; }
    let days = since_sunday(of, zone);
    proof_decl! { let ghost since = days; }
    let left = operate(Operator::Subtract, on, days);
    let seven = Term::constant(Constant::Int(7));
    let args = vec![left, seven];
    proof_decl! { let ghost given = args@; }
    let made = Term::call("divide", args);
    proof_decl! { let ghost bare = made; }
    let r = made.with("result", "truncate");
    proof! {
        letters!["row" "result" "call" "args"];
        assert forall|w: World, s: Scope, own: Text, at: int|
            #![trigger worth(w, *of, s, Value::Time(at * second())), local(own, at)]
            worth(w, *of, s, Value::Time(at * second())) && fits(at * second()) && reads_zone(own, zone@)
                && is_near(zone@) implies worth(w, r, s, Value::Int(week(local(own, at)))) by {
            let yd = date_part(at * second(), DatePart::Yearday, zone@);
            let monday = date_part(at * second(), DatePart::Weekday, zone@);
            lemma_shown(own, zone@, at);
            lemma_day(zone@, at);
            let c = local(own, at);
            lemma_days_of_week(day_number(c.year, c.month, c.day), day_number(c.year, 1, 1));
            lemma_week_numbers(yd, monday);
            lemma_constant_worth(w, Constant::Int(6), more, s);
            lemma_constant_worth(w, Constant::Int(7), given[1], s);
            assert(worth(w, first, s, Value::Int(yd)));
            assert(worth(w, later, s, Value::Int(yd + 6)));
            assert(worth(w, since, s, Value::Int(monday % 7)));
            assert(worth(w, given[0], s, Value::Int(yd + 6 - monday % 7)));
            lemma_quotient_worth(bare, r, given, w, s, yd + 6 - monday % 7, 7);
        }
    }
    r
}

/// The Sunday that a week begins on, in a zone whose clocks never change: where they do,
/// so many days before is not the same hour.
#[verus_spec(r =>
    requires
        zone@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, own: Text, at: int|
            #![trigger worth(w, *of, s, Value::Time(at * second())), local(own, at)]
            worth(w, *of, s, Value::Time(at * second())) && fits(at * second())
                && fits(at * second() - 6 * 86400 * second()) && reads_zone(own, zone@) && is_near(zone@)
                && is_steady(zone@) ==> worth(w, r, s, Value::Str(stamp(local(own, at), "WEEK"@)->0)),
)]
fn week_start(of: &Term, zone: &str) -> Term {
    let days = since_sunday(of, zone);
    proof_decl! { let ghost since = days; }
    let far = Duration::seconds(86_400);
    let day = Term::constant(Constant::Duration(far));
    proof_decl! { let ghost one_day = day; }
    let back = operate(Operator::Multiply, days, day);
    proof_decl! { let ghost gone = back; }
    let own_time = of.again();
    proof_decl! { let ghost now = own_time; }
    let then = operate(Operator::Subtract, own_time, back);
    let r = text_of(&then, "%F", zone);
    proof! {
        assert forall|w: World, s: Scope, own: Text, at: int|
            #![trigger worth(w, *of, s, Value::Time(at * second())), local(own, at)]
            worth(w, *of, s, Value::Time(at * second())) && fits(at * second())
                && fits(at * second() - 6 * 86400 * second()) && reads_zone(own, zone@) && is_near(zone@)
                && is_steady(zone@) implies worth(w, r, s, Value::Str(stamp(local(own, at), "WEEK"@)->0)) by {
            let n = date_part(at * second(), DatePart::Weekday, zone@) % 7;
            lemma_sunday(own, zone@, at);
            lemma_days_before(at, n);
            lemma_constant_worth(w, Constant::Duration(far), one_day, s);
            assert(worth(w, since, s, Value::Int(n)));
            assert(worth(w, one_day, s, Value::Duration(86400 * second())));
            assert(worth(w, gone, s, Value::Duration(n * (86400 * second()))));
            assert(now.formal() == of.formal());
            assert(worth(w, now, s, Value::Time(at * second())));
            assert(worth(w, then, s, Value::Time((at - n * 86400) * second())));
        }
    }
    r
}

/// Whether the clocks of a zone never change.
#[verus_spec(r =>
    ensures
        r == names_steady(by@),
)]
pub(super) fn holds_still(by: &str) -> bool {
    by == "UTC" || by == "GMT" || opentide_mir::fixed_zone(by).is_some()
}

/// What a clock shows at a time, for a function of [`is_dated`].
#[verus_spec(r =>
    requires
        zone@.len() > 0,
        is_dated(name@),
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
            #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
            worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(
                name@,
                values,
                zone@,
                format@,
            ) ==> worth(w, r, s, time_part(name@, values, unknown)),
)]
fn shown(of: &Term, name: &str, zone: &str, format: &str) -> Term {
    proof! { time_letters!(); }
    if name == "timestamp.get_date" {
        let r = text_of(of, "%Y-%m-%d", zone);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                let own = text_or(values, 1, "GMT"@);
                lemma_granular(local(own, at));
                lemma_time_written(own, zone@, "%Y-%m-%d"@, at);
            }
        }
        r
    } else if name == "timestamp.get_hour" || name == "timestamp.get_minute" {
        let part = if name == "timestamp.get_hour" {
            DatePart::Hour
        } else {
            DatePart::Minute
        };
        let r = part_of(of, part, zone);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                lemma_shown(text_or(values, 1, "GMT"@), zone@, at);
            }
        }
        r
    } else if name == "timestamp.get_day_of_week" {
        // Sunday is 1.
        let days = since_sunday(of, zone);
        proof_decl! { let ghost left = days; }
        let more = Term::constant(Constant::Int(1));
        proof_decl! { let ghost next = more; }
        let r = operate(Operator::Add, days, more);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                let own = text_or(values, 1, "GMT"@);
                lemma_shown(own, zone@, at);
                lemma_constant_worth(w, Constant::Int(1), next, s);
                let n = super::meaning::functions::day_of(local(own, at));
                let a = (n + 3) % 7 + 1;
                lemma_left(a);
                assert(worth(w, left, s, Value::Int(a % 7)));
                assert(worth(w, r, s, Value::Int(a % 7 + 1)));
                lemma_from_sunday(n);
            }
        }
        r
    } else if name == "timestamp.get_week" {
        let r = week_of(of, zone);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                let c = local(text_or(values, 1, "GMT"@), at);
                assert(worth(w, r, s, Value::Int(week(c))));
            }
        }
        r
    } else if format == "WEEK" {
        let r = week_start(of, zone);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                let own = text_or(values, 2, "GMT"@);
                lemma_week_said(text_or(values, 1, "%F %T"@));
                lemma_sunday(own, zone@, at);
                let c = local(own, at);
                assert(worth(w, r, s, Value::Str(stamp(c, "WEEK"@)->0)));
            }
        }
        r
    } else {
        let r = text_of(of, format, zone);
        proof! {
            assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value, at: int|
                #![trigger worth(w, *of, s, Value::Time(at * second())), time_part(name@, values, unknown)]
                worth(w, *of, s, Value::Time(at * second())) && argument(values, 0) == Value::Int(at) && dated(name@, values, zone@, format@)
                    implies worth(w, r, s, time_part(name@, values, unknown)) by {
                let own = text_or(values, 2, "GMT"@);
                let said = text_or(values, 1, "%F %T"@);
                lemma_week_said(said);
                lemma_stamped(said, local(own, at));
                lemma_time_written(own, zone@, format@, at);
            }
        }
        r
    }
}

/// The format that a text to write stands for: that of a granularity, or itself.
#[verus_spec(r =>
    ensures
        match r {
            Some(format) => is_written(said@) && format@ == format_text(said@),
            None => !is_written(said@),
        },
)]
pub(super) fn format_of(said: &str) -> Option<String> {
    proof! { lemma_granular(civil("GMT"@, 0)); }
    proof! { letters!["SECOND" "MINUTE" "HOUR" "DATE" "WEEK" "MONTH" "YEAR"]; }
    let format = if said == "SECOND" {
        "%F %T"
    } else if said == "MINUTE" {
        "%F %H:%M"
    } else if said == "HOUR" {
        "%F %H"
    } else if said == "DATE" {
        "%F"
    } else if said == "MONTH" {
        "%Y-%m"
    } else if said == "YEAR" {
        "%Y"
    } else if said.is_empty() || (said != "WEEK" && !is_plain(said)) {
        return None;
    } else {
        said
    };
    Some(format.to_owned())
}

/// Whether each element of a format is one that is known here.
#[verus_spec(r =>
    ensures
        r == is_shown(format@),
)]
fn is_plain(format: &str) -> bool {
    let chars: Vec<char> = format.chars().collect();
    let mut i = 0;
    proof! { assert(format@.skip(0) =~= format@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            chars@ == format@,
            i <= chars@.len(),
            is_shown(format@) == is_shown(format@.skip(i as int)),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        proof_decl! { let ghost rest = format@.skip(i as int); }
        if chars[i] == '%' {
            if i + 1 >= chars.len() || !is_element(chars[i + 1]) {
                return false;
            }
            proof! { assert(rest.skip(2) =~= format@.skip(i + 2)); }
            i += 2;
        } else {
            proof! { assert(rest.skip(1) =~= format@.skip(i + 1)); }
            i += 1;
        }
    }
    true
}

/// Whether a letter after a `%` is an element that is known here.
#[verus_spec(r =>
    ensures
        r == is_known(c),
)]
fn is_element(c: char) -> bool {
    matches!(
        c,
        'a' | 'A'
            | 'b'
            | 'B'
            | 'd'
            | 'e'
            | 'F'
            | 'H'
            | 'I'
            | 'j'
            | 'm'
            | 'M'
            | 'p'
            | 'R'
            | 'S'
            | 'T'
            | 'u'
            | 'U'
            | 'w'
            | 'W'
            | 'y'
            | 'Y'
            | '%'
    )
}

/// A function of a time, given as a number of seconds. `other` is what a value that is no
/// whole number gives; there is none where the query writes the number.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        zone@.len() > 0,
        is_dated(name@),
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), s, values), time_part(name@, values, unknown)]
            all_worth(w, terms_of(given@), s, values) && dated(name@, values, zone@, format@) && (match other {
                Some(own) => worth(w, own, s, unknown),
                None => argument(values, 0) is Int,
            }) ==> worth(w, r, s, time_part(name@, values, unknown)),
)]
pub(super) fn timed(
    given: &[Given],
    name: &str,
    zone: &str,
    format: &str,
    other: Option<Term>,
) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost first = of; }
    let time = as_a(of, Kind::Time, Some(Duration::seconds(1)));
    let made = shown(&time, name, zone, format);
    proof_decl! { let ghost bare = made; }
    let r = match other {
        None => made,
        Some(own) => {
            let whole = is_whole(&given[0].term);
            proof_decl! { let ghost (when, left) = (whole, own); }
            let r = Term::choose(vec![(whole, made)], Some(own));
            proof! {
                assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value|
                    #![trigger all_worth(w, terms_of(given@), s, values), time_part(name@, values, unknown)]
                    all_worth(w, terms_of(given@), s, values) && dated(name@, values, zone@, format@) && worth(w, left, s, unknown)
                        implies worth(w, r, s, time_part(name@, values, unknown)) by {
                    let v = values[0];
                    assert(terms_of(given@)[0] == given@[0].term);
                    assert(argument(values, 0) == v);
                    let so = v is Int;
                    if so {
                        lemma_seconds(w, s, first, time, given@[0].term, v);
                    }
                    let out = time_part(name@, values, unknown);
                    assert(so ==> worth(w, bare, s, out));
                    assert(!so ==> out == unknown);
                    lemma_whole_or(w, r, when, bare, left, s, so, out);
                }
            }
            return r;
        }
    };
    proof! {
        assert forall|w: World, s: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), s, values), time_part(name@, values, unknown)]
            all_worth(w, terms_of(given@), s, values) && dated(name@, values, zone@, format@) && argument(values, 0) is Int
                implies worth(w, r, s, time_part(name@, values, unknown)) by {
            let v = values[0];
            assert(terms_of(given@)[0] == given@[0].term);
            assert(argument(values, 0) == v);
            lemma_seconds(w, s, first, time, given@[0].term, v);
        }
    }
    r
}

verus! {

/// The rest of a day of the week.
proof fn lemma_left(a: int)
    requires
        1 <= a <= 7,
    ensures
        super::meaning::applied(Operator::Modulo, Value::Int(a), Value::Int(7)) == Value::Int(
            a % 7,
        ),
        super::meaning::applied(Operator::Add, Value::Int(a % 7), Value::Int(1)) == Value::Int(
            a % 7 + 1,
        ),
{
}

/// A number of seconds as a time.
proof fn lemma_seconds(w: World, s: Scope, of: Term, time: Term, own: Term, v: Value)
    requires
        v matches Value::Int(at) && fits(at * second()),
        worth(w, own, s, v),
        of.formal() == own.formal(),
        worth(w, of, s, v) ==> worth(
            w,
            time,
            s,
            crate::cast::as_kind(v, Kind::Time, Some(1_000_000_000)),
        ),
    ensures
        worth(w, time, s, Value::Time(v->Int_0 * second())),
{
    assert(worth(w, of, s, v));
}

/// One value where a test holds, and another where it does not.
proof fn lemma_whole_or(
    w: World,
    r: Term,
    when: Predicate,
    then: Term,
    other: Term,
    s: Scope,
    so: bool,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, last)
                && crate::made::cases_say(seq![(when, then)], ps) && (last matches Some(y)
                && says_term(other.formal(), *y))),
        true_when(w, when, s, so),
        so ==> worth(w, then, s, v),
        !so ==> worth(w, other, s, v),
    ensures
        worth(w, r, s, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
        let (ps, last) = (x->Choose_0, x->Choose_1);
        assert(seq![(when, then)][0] == (when, then));
        assert(says(when.formal(), ps[0].0) && says_term(then.formal(), ps[0].1));
        let k = if so {
            0int
        } else {
            1int
        };
        lemma_choose_gives(w, ps, last, s, k, seq![so], v);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{format_of, holds_still};

    #[test]
    fn a_format_is_one_that_the_module_reads() {
        for (said, format) in [
            ("SECOND", "%F %T"),
            ("WEEK", "WEEK"),
            ("%Y/%j %%", "%Y/%j %%"),
            ("at", "at"),
        ] {
            assert_eq!(format_of(said).as_deref(), Some(format), "{said}");
        }
        for said in ["", "%", "%F %", "%G", "%z"] {
            assert_eq!(format_of(said), None, "{said}");
        }
    }

    #[test]
    fn a_zone_with_a_name_may_change_its_clocks() {
        for zone in ["UTC", "GMT", "+02:00", "-11:30"] {
            assert!(holds_still(zone), "{zone}");
        }
        assert!(!holds_still("America/New_York"));
    }
}
