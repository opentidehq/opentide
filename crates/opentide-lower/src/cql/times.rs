//! The functions of time: `time:*`, `parseTimestamp()` and `formatTime()`, and
//! `now()`, `start()` and `end()`.
//!
//! Where a function's page says nothing of an input, or a module cannot
//! compute what it says, that input gets a box and the others their value.
//!
//! What is proved (see [`super::meaning::times`]): `now()`, `start()`, `end()` and the
//! functions of one part of a time (`time:year()` and its like), each worth what
//! `meaning` says of its arguments, and what the box of the call is worth where it
//! says nothing. The others are `// unproved(pending #5245)`.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::cast::{as_a, count, whole_number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term, Why};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};
use crate::words::{DatePart, Fraction, Kind, Truth};

use super::expr::Ty;
use super::given::{Named, field_in};
#[cfg(verus_keep_ghost)]
use super::given::{as_field, lemma_argument};
#[cfg(verus_keep_ghost)]
use super::meaning::times::{
    TimePart, nanos_of, part_of, part_value, query_zone, time_given, time_millis,
    zone_of as zone_named, zone_written,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{field_value, window_value};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, args_of, field, millis, open_name, other};
#[cfg(verus_keep_ghost)]
use super::seen::{lemma_field_seen, lemma_seen};
use super::texts::chosen_if;
use super::values::Claim;
use super::{Columns, Lowerer};
use opentide_cql::reading::Call;

mod made;
#[cfg(verus_keep_ghost)]
use made::{
    lemma_edge_worth, lemma_nanos, lemma_now_worth, lemma_open_zone, lemma_part_worth,
    lemma_set_zone, lemma_window, reads_as,
};

/// The column an event's time is in, as the vendor names it.
pub(super) const TIMESTAMP: &str = "@timestamp";

/// The default format of `parseTimestamp()`.
const ISO: &str = "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX";

/// The texts it reads: up to nine digits of a second, and a zone.
const ISO_TEXT: &str = r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,9})?(Z|[+-]\d{2}:\d{2})$";

/// The abbreviations LogScale has, and what it takes each for.
const ABBREVIATIONS: [(&str, &str); 28] = [
    ("ACT", "Australia/Darwin"),
    ("AET", "Australia/Sydney"),
    ("AGT", "America/Argentina/Buenos_Aires"),
    ("ART", "Africa/Cairo"),
    ("AST", "America/Anchorage"),
    ("BET", "America/Sao_Paulo"),
    ("BST", "Asia/Dhaka"),
    ("CAT", "Africa/Harare"),
    ("CNT", "America/St_Johns"),
    ("CST", "America/Chicago"),
    ("CTT", "Asia/Shanghai"),
    ("EAT", "Africa/Addis_Ababa"),
    ("ECT", "Europe/Paris"),
    ("EST", "-05:00"),
    ("HST", "-10:00"),
    ("IET", "America/Indiana/Indianapolis"),
    ("IST", "Asia/Kolkata"),
    ("JST", "Asia/Tokyo"),
    ("MIT", "Pacific/Apia"),
    ("MST", "-07:00"),
    ("NET", "Asia/Yerevan"),
    ("NST", "Pacific/Auckland"),
    ("PLT", "Asia/Karachi"),
    ("PNT", "America/Phoenix"),
    ("PRT", "America/Puerto_Rico"),
    ("PST", "America/Los_Angeles"),
    ("SST", "Pacific/Guadalcanal"),
    ("VST", "Asia/Ho_Chi_Minh"),
];

/// A time zone of LogScale as the MIR writes it: an offset from UTC, alone or
/// after `UTC` or `GMT`, one of its abbreviations, or a name of the IANA
/// database. `None` for what it does not have, as `CDT`
/// (<https://library.humio.com/crowdstrike-query-language/syntax-time-timezones.html>).
// unproved(vendor): which texts the page maps to a zone is its table; the meaning names
// the answer `zone_text` and the test `a_zone_is_written_as_the_mir_has_it` holds it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(zone) ==> zone_named(written@) == Some(zone@),
        r is None ==> zone_named(written@) is None,
)]
pub(super) fn zone_of(written: &str) -> Option<String> {
    if matches!(written, "Z" | "UTC" | "GMT") {
        return Some("UTC".to_owned());
    }
    if let Some((_, zone)) = ABBREVIATIONS.iter().find(|(name, _)| *name == written) {
        return Some((*zone).to_owned());
    }
    let offset = ["UTC", "GMT"]
        .iter()
        .find_map(|name| written.strip_prefix(name))
        .unwrap_or(written);
    // Java, whose zones these are, reads `+2`, `+02` and `+02:00`, up to 18 hours.
    if matches!(offset.len(), 2 | 3 | 6)
        && let Some(zone) = crate::zone::offset(offset)
    {
        return crate::zone::ahead(&zone)
            .is_some_and(|ahead| ahead.abs() <= 18 * 3600)
            .then_some(zone);
    }
    crate::zone::is_name(written).then(|| written.to_owned())
}

/// A pattern of dates and times in the letters of `strftime`, for the few
/// letters that say the same in both. The vendor guesses a year that is not
/// written from the time it reads the event, so a pattern without one is not
/// among them.
fn strftime(java: &str) -> Option<String> {
    let mut out = String::new();
    let mut year = false;
    let mut rest = java;
    while let Some(c) = rest.chars().next() {
        if c == '\'' {
            let (quoted, after) = rest.get(1..)?.split_once('\'')?;
            out.push_str(&quoted.replace('%', "%%"));
            rest = after;
            continue;
        }
        let run = rest.len() - rest.trim_start_matches(c).len();
        let letter = match (c, run) {
            ('y', 4) => "%Y",
            ('M', 2) => "%m",
            ('d', 2) => "%d",
            ('H', 2) => "%H",
            ('m', 2) => "%M",
            ('s', 2) => "%S",
            _ if c.is_ascii_alphabetic() || matches!(c, '[' | ']' | '%') => return None,
            _ => {
                out.push(c);
                rest = rest.get(c.len_utf8()..)?;
                continue;
            }
        };
        year |= letter == "%Y";
        out.push_str(letter);
        rest = rest.get(run..)?;
    }
    year.then_some(out)
}

const WEEKDAYS: [&str; 7] = [
    "Monday",
    "Tuesday",
    "Wednesday",
    "Thursday",
    "Friday",
    "Saturday",
    "Sunday",
];

const MONTHS: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];

/// The greatest number that `formatTime()` takes for seconds.
const LAST_SECONDS: i64 = 100_000_000_000;

/// A Java pattern with `MMM` as an expression its texts match, the same in the
/// letters of `strftime`, and whether a text may have two spaces for one. `None`
/// also without a year, which the vendor guesses.
fn month_pattern(java: &str) -> Option<(String, String, bool)> {
    let (mut shape, mut format) = ("^".to_owned(), String::new());
    let (mut doubled, mut month, mut year) = (false, false, false);
    let mut rest = java;
    while let Some(c) = rest.chars().next() {
        // An optional space after a space.
        if let Some(after) = rest.strip_prefix("[ ]") {
            if !shape.ends_with(' ') || doubled {
                return None;
            }
            shape.push_str("{1,2}");
            doubled = true;
            rest = after;
            continue;
        }
        let after = rest.trim_start_matches(c);
        let run = rest.len() - after.len();
        // Java gives a single `d` right before other digits as many of them as
        // the rest leaves, so where it ends is not in the letters.
        if (c, run) == ('d', 1) && after.starts_with(['y', 'H', 'm', 's']) {
            return None;
        }
        let (piece, letter) = match (c, run) {
            ('y', 4) => (r"\d{4}", "%Y"),
            ('M', 3) => (SHORT_MONTHS, "%b"),
            ('d', 1) => (r"\d{1,2}", "%-d"),
            ('d', 2) => (r"\d{2}", "%d"),
            ('H', 2) => (r"\d{2}", "%H"),
            ('m', 2) => (r"\d{2}", "%M"),
            ('s', 2) => (r"\d{2}", "%S"),
            (' ' | ':' | '-' | '/' | 'T', 1) => {
                // A `T` is a letter of Java's, and has to be quoted.
                if c == 'T' {
                    return None;
                }
                shape.push(c);
                format.push(c);
                rest = rest.get(1..)?;
                continue;
            }
            _ => return None,
        };
        month |= letter == "%b";
        year |= letter == "%Y";
        shape.push_str(piece);
        format.push_str(letter);
        rest = rest.get(run..)?;
    }
    shape.push('$');
    (month && year).then_some((shape, format, doubled))
}

/// Whether a query may have a function whose zone is what the field `@timezone` holds where it
/// names none (`timezoneField`): each `time:` function but `time:dayOfMonth()`. It looks at the
/// text alone, so another `time:` counts as one too.
fn reads_zone_field(query: &str) -> bool {
    let query = query.to_ascii_lowercase();
    query
        .match_indices("time:")
        .any(|(at, _)| !query[at..].starts_with("time:dayofmonth"))
}

/// The short English names of the months, as `MMM` writes them.
const SHORT_MONTHS: &str = "(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)";

verus! {

/// The part of a time that a part of a date is.
pub open spec fn time_part(part: DatePart) -> TimePart {
    match part {
        DatePart::Year => TimePart::Year,
        DatePart::Month => TimePart::Month,
        DatePart::Day => TimePart::Day,
        DatePart::Hour => TimePart::Hour,
        DatePart::Minute => TimePart::Minute,
        DatePart::Second => TimePart::Second,
        DatePart::Weekday => TimePart::Weekday,
        DatePart::Yearday => TimePart::Yearday,
    }
}

/// A part of a date of the whole milliseconds of a time is that of the time they make.
proof fn lemma_part_of(part: DatePart, millis: int, zone: Text)
    ensures
        part_of(time_part(part), millis, zone) == part_value(
            Value::Time(millis * 1_000_000),
            part,
            zone,
        ),
{
    match part {
        DatePart::Year => {},
        DatePart::Month => {},
        DatePart::Day => {},
        DatePart::Hour => {},
        DatePart::Minute => {},
        DatePart::Second => {},
        DatePart::Weekday => {},
        DatePart::Yearday => {},
    }
}

} // verus!

/// The time, in nanoseconds, that the whole milliseconds of a value are; no value for
/// what is none.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, v: Value| #[trigger] worth(w, read, s, v) && !(v is List) && !(v is Map) ==> worth(w, r, s, nanos_of(v)),
)]
fn nanos_term(read: Term) -> Term {
    let whole = whole_number(read);
    let r = as_a(whole, Kind::Time, Some(Duration(1_000_000)));
    proof! {
        assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, read, s, v) && !(v is List) && !(v is Map) implies worth(w, r, s, nanos_of(v)) by {
            lemma_nanos(v);
        }
    }
    r
}

/// The part of a time that a term holds, in the zone that an option names.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, v: Value, target: Text|
            #![trigger worth(w, of, s, v), reads_as(w, zone.formal(), target)]
            reads_as(w, zone.formal(), target) && worth(w, of, s, v) && !(v is List) ==> worth(w, r, s, part_value(v, part, target)),
)]
fn part_term(of: Term, part: DatePart, zone: Choice<String>) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let first = Term::call("date_part", args);
    proof_decl! { let ghost bare = first; }
    let dressed = first.with("part", part);
    proof_decl! { let ghost second = dressed; }
    proof_decl! { let ghost zone_json = zone.formal(); }
    let r = dressed.with("zone", zone);
    proof! {
        assert(given =~= seq![of]);
        assert forall|w: World, s: Scope, v: Value, target: Text|
            #![trigger worth(w, of, s, v), reads_as(w, zone_json, target)]
            reads_as(w, zone_json, target) && worth(w, of, s, v) && !(v is List) implies worth(w, r, s, part_value(v, part, target)) by {
            lemma_part_worth(bare, second, r, of, part, zone_json, target, w, s, v);
        }
    }
    r
}

/// The field that a parameter names, or the one it has when left out.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] field_value(q, args_of(*call), name@, left_out@) == match as_field(q, r) {
            Some(at) => Some(field(q, at)),
            None => None,
        },
)]
fn field_or(call: &Call, name: &str, left_out: &str) -> Named {
    proof! { lemma_argument(call.args@, name@); }
    match call.get(name) {
        Some(arg) => field_in(arg),
        None => Named::Field(left_out.to_owned()),
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `now()`: when the query was issued, in milliseconds.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, millis(Value::Time(q.now))),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    fn now_value(&self, cols: &Columns, at: ByteSpan) -> Term {
        let now = Term::now();
        proof_decl! { let ghost run = now; }
        let r = term(
            &self.s,
            count(now, Duration(1_000_000), Fraction::Floor),
            at,
        );
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, millis(Value::Time(q.now))) by {
                assert(q.now == w.run.now);
                lemma_now_worth(w, run, s);
            }
        }
        r
    }

    /// `start()` and `end()`: the window of the run in milliseconds, no value where it has no such
    /// side.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, window_value(if start { q.start } else { q.end })),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    fn edge_value(&self, start: bool, cols: &Columns, at: ByteSpan) -> Term {
        let edge = Term::edge(start);
        proof_decl! { let ghost run = edge; }
        let r = term(
            &self.s,
            count(edge, Duration(1_000_000), Fraction::Floor),
            at,
        );
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, window_value(if start { q.start } else { q.end })) by {
                assert(q.start == w.run.start && q.end == w.run.end);
                lemma_edge_worth(w, run, start, s);
                lemma_window(if start { q.start } else { q.end });
            }
        }
        r
    }

    /// The zone that a call writes, and whether it is the query's, which the module leaves open.
    #[expect(
        clippy::question_mark,
        clippy::manual_map,
        reason = "Verus has no `?` and no closure of this kind"
    )]
    #[verus_spec(r =>
        ensures
            r is None <==> zone_written(args_of(*call)) is None,
            r matches Some((zone, open)) ==> match zone_written(args_of(*call)) {
                Some(Some(written)) => !open && written.len() > 0 && zone.formal() == formal::Json::Str(written),
                Some(None) => open && exists|why: crate::form::Unknown| why.name() == open_name("time_zone"@)
                    && zone.formal() == crate::made::open_json(why, formal::Json::Str("any"@)),
                None => false,
            },
    )]
    fn zone_option(&self, call: &Call) -> Option<(Choice<String>, bool)> {
        proof! {
            lemma_argument(call.args@, "timezone"@);
            lemma_argument(call.args@, "timezoneField"@);
        }
        match call.get("timezone") {
            Some(arg) => {
                let Some(written) = arg.literal() else {
                    return None;
                };
                match zone_of(&written) {
                    Some(zone) => Some((Choice::of(zone), false)),
                    None => None,
                }
            }
            None => {
                if call.get("timezoneField").is_some() {
                    return None;
                }
                let why = self.unknown("time_zone");
                Some((Choice::any(&why), true))
            }
        }
    }

    /// The value, or the vendor's where the event has a field `@timezone`: that names the zone,
    /// and only the vendor reads it.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, core, s, v), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, core, s, v) && worth(w, *boxed, s, v0) ==> worth(w, r, s,
                    if there(field(q, "@timezone"@)) { v0 } else { v }),
    )]
    fn unless_zoned(&self, core: Term, boxed: &Term, cols: &Columns, at: ByteSpan) -> Term {
        let tz = self.read("@timezone", cols, at).0;
        proof_decl! { let ghost tz_read = tz; }
        let there_is = present(&self.s, tz, at);
        proof_decl! { let ghost when = there_is; }
        let ours = boxed.again();
        proof_decl! { let ghost (so, no) = (ours, core); }
        let r = term(&self.s, chosen_if(there_is, ours, core), at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, core, s, v), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, core, s, v) && worth(w, *boxed, s, v0) implies worth(w, r, s,
                    if there(field(q, "@timezone"@)) { v0 } else { v }) by {
                assert(worth(w, tz_read, s, field(q, "@timezone"@)));
                assert(true_when(w, when, s, there(field(q, "@timezone"@))));
                assert(worth(w, so, s, v0));
                assert(worth(w, no, s, v));
            }
        }
        r
    }

    /// `time:year()` and the functions like it: a part of the time that a field holds.
    #[expect(
        clippy::match_like_matches_macro,
        reason = "Verus has no `matches!` in code that it runs"
    )]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match time_given(q, time_part(part), args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(super) fn dated(&self, call: &Call, cols: &Columns, boxed: Term, part: DatePart) -> Term {
        let (name, hedged) = match field_or(call, "field", "@timestamp") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let Some((zone, open)) = self.zone_option(call) else {
            return boxed;
        };
        let by_day = match part {
            DatePart::Day => true,
            _ => false,
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        proof_decl! { let ghost zone_json = zone.formal(); }
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let time = term(&self.s, nanos_term(read), call.at);
        proof_decl! { let ghost nanos = time; }
        let again = time.again();
        let test = present(&self.s, again, call.at);
        proof_decl! { let ghost (when, copy) = (test, again); }
        let counted = term(&self.s, part_term(time, part, zone), call.at);
        let missed = boxed.again();
        proof_decl! { let ghost (so, no, partly) = (counted, missed, counted); }
        let core = term(&self.s, chosen_if(test, counted, missed), call.at);
        proof_decl! { let ghost cored = core; }
        let built = if open && !by_day {
            self.unless_zoned(core, &boxed, cols, call.at)
        } else {
            core
        };
        proof_decl! { let ghost (built_term, other_box) = (built, boxed); }
        let r = self.hedged(built, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match time_given(q, time_part(part), args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = field(q, name@);
                    assert(worth(w, tested, s, f));
                    assert(worth(w, nanos, s, nanos_of(f)));
                    assert(worth(w, copy, s, nanos_of(f)));
                    assert(true_when(w, when, s, there(nanos_of(f))));
                    assert(worth(w, no, s, v0));
                    // The zone.
                    let target = match zone_written(args_of(*call)) {
                        Some(Some(z)) => z,
                        _ => query_zone(q),
                    };
                    match zone_written(args_of(*call)) {
                        Some(Some(z)) => {
                            lemma_set_zone(w, z);
                        },
                        Some(None) => {
                            let why = choose|why: crate::form::Unknown| why.name() == open_name("time_zone"@)
                                && zone_json == crate::made::open_json(why, formal::Json::Str("any"@));
                            lemma_open_zone(w, why);
                            assert(taken(w.env, opentide_semantics::module::Choice::Open(opentide_semantics::module::Open::<Text> { id: why.name(), candidates: None })) == target);
                        },
                        None => {},
                    }
                    assert(reads_as(w, zone_json, target));
                    assert(worth(w, partly, s, part_value(nanos_of(f), part, target)));
                    assert(worth(w, cored, s, if there(nanos_of(f)) { part_value(nanos_of(f), part, target) } else { v0 }));
                    if let Some(millis) = time_millis(f) {
                        lemma_part_of(part, millis, target);
                    }
                    assert(worth(w, built_term, s, match time_given(q, time_part(part), args_of(*call)) { Some(v) => v, None => v0 }));
                }
            }
        }
        r
    }
}

impl Lowerer<'_> {
    /// The value of a call of the functions of this module. [`Claim::Other`] is a call that
    /// is not of them, `Mine(None)` one that is and is not lowered as written.
    pub(super) fn timed(&mut self, call: &Call, cols: &Columns) -> Claim {
        let name = call.name.as_str();
        if matches!(name, "now" | "start" | "end") {
            if !call.only(&["as"]) {
                return Claim::Mine(None);
            }
            let made = match name {
                "now" => self.now_value(cols, call.at),
                "start" => self.edge_value(true, cols, call.at),
                _ => self.edge_value(false, cols, call.at),
            };
            return Claim::Mine(Some((self.at(made, call.at), Ty::Num)));
        }
        let part = match name {
            "time:dayOfMonth" => Some(DatePart::Day),
            "time:dayOfWeek" => Some(DatePart::Weekday),
            "time:dayOfYear" => Some(DatePart::Yearday),
            "time:hour" => Some(DatePart::Hour),
            "time:minute" => Some(DatePart::Minute),
            "time:second" => Some(DatePart::Second),
            "time:month" => Some(DatePart::Month),
            "time:year" => Some(DatePart::Year),
            _ => None,
        };
        if let Some(part) = part {
            if !call.only(&["field", "timezone", "timezoneField", "as"]) {
                return Claim::Mine(None);
            }
            let boxed = self.box_of_time(call, cols);
            let made = self.dated(call, cols, boxed, part);
            return Claim::Mine(Some((self.at(made, call.at), Ty::Num)));
        }
        let made = match name {
            "time:dayOfWeekName" => self.named_part(call, cols, "weekday", &WEEKDAYS),
            "time:monthName" => self.named_part(call, cols, "month", &MONTHS),
            "time:millisecond" => self.millisecond(call, cols),
            "time:weekOfYear" => self.week_of_year(call, cols),
            "formatTime" => self.format_time(call, cols),
            "parseTimestamp" => self.parse_timestamp(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
    }

    /// The box of a call, for where its value is not said.
    fn box_of_time(&mut self, call: &Call, cols: &Columns) -> Term {
        let of = self.signature_box(call, Why::Unsupported, cols);
        self.at(Term::boxed(of), call.at)
    }

    /// Texts put one after another.
    fn join_times(&self, mut parts: Vec<Term>, at: ByteSpan) -> Term {
        if parts.len() == 1 {
            return parts.remove(0);
        }
        self.at(Term::call("concat", parts), at)
    }

    /// The time zone a function computes in.
    pub(super) fn zone(&self, call: &Call) -> Option<Choice<String>> {
        match call.get("timezone") {
            None => Some(Choice::any(&self.profile.unknown("time_zone"))),
            Some(zone) => Some(zone_of(&zone.literal()?)?.into()),
        }
    }

    /// The time in a field: the event's, or the milliseconds another holds.
    pub(super) fn time_of(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        let name = match call.get("field") {
            Some(field) => field.literal()?,
            None => TIMESTAMP.to_owned(),
        };
        if name == TIMESTAMP && !cols.made.contains(&name) && !cols.no_time {
            return Some(self.at(Term::field("$time", None), call.at));
        }
        let (read, numeric) = self.read(&name, cols, call.at);
        let number = self.numeric(read, if numeric { Ty::Num } else { Ty::Any }, call.at);
        let time = Term::call("cast", vec![number])
            .with("to", "time")
            .with("unit", "1ms");
        Some(self.at(time, call.at))
    }

    /// `parseTimestamp()`, which gives milliseconds since the epoch.
    fn parse_timestamp(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // It also writes `@timezone`, and `@error` where it fails, which this
        // leaves out: a query that names one of them, or has a function of a part of a
        // time, whose zone is that field's, gets the box.
        if !call.only(&["field", "format", "timezone", "as", "caseSensitive"])
            || ["@timezone", "@error"].iter().any(|n| self.mentions(n))
            || reads_zone_field(self.whole)
            || self.saved.any(reads_zone_field)
            || !call.flag("caseSensitive", true)?
        {
            return None;
        }
        let format = match call.get("format") {
            Some(format) => format.literal()?,
            None => ISO.to_owned(),
        };
        let value = self.input(call, cols, "field")?;
        let word = format.to_ascii_lowercase();
        let time = match word.as_str() {
            "seconds" | "unixtime" | "unixtimeseconds" | "millis" | "milliseconds"
            | "unixtimemillis" | "nanos" => {
                let unit = match word.as_str() {
                    "seconds" | "unixtime" | "unixtimeseconds" => "1s",
                    "nanos" => "1ns",
                    _ => "1ms",
                };
                let number = self.numeric(value, Ty::Any, call.at);
                Term::call("cast", vec![number])
                    .with("to", "time")
                    .with("unit", unit)
            }
            // The text has its own zone, which a `timezone` would replace.
            _ if format == ISO => {
                if call.get("timezone").is_some() {
                    return None;
                }
                let tested = value.again();
                let test = self.matches(tested, ISO_TEXT, call.at);
                let time = self.at(Term::call("cast", vec![value]).with("to", "time"), call.at);
                Term::choose(vec![(test, time)], None)
            }
            _ => {
                // Without a zone in the text or the call there is no time.
                let zone = zone_of(&call.literal("timezone")?)?;
                let zone = zone.as_str();
                match strftime(&format) {
                    Some(format) => Term::call("parse_time", vec![value])
                        .with("format", format.as_str())
                        .with("zone", zone),
                    None => self.month_time(&format, value, zone, call.at)?,
                }
            }
        };
        let time = self.at(time, call.at);
        let millis = Term::call("cast", vec![time])
            .with("to", "int")
            .with("unit", "1ms");
        Some((millis, Ty::Num))
    }

    fn texts(&self, of: &[&str], at: ByteSpan) -> Term {
        let all = of.iter().map(|one| self.at(Term::text(one), at)).collect();
        self.at(Term::call("list", all), at)
    }

    /// The name of the day or the month, in English.
    fn named_part(
        &mut self,
        call: &Call,
        cols: &Columns,
        part: &str,
        names: &[&str],
    ) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        let at = call.at;
        let zone = self.zone(call)?;
        let time = self.time_of(call, cols)?;
        let number = Term::call("date_part", vec![time])
            .with("part", part)
            .with("zone", zone);
        let number = self.at(number, at);
        let one = self.whole(1, at);
        let index = self.two("subtract", number, one, at);
        let names = self.texts(names, at);
        Some((Term::call("get", vec![names, index]), Ty::Str))
    }

    /// The milliseconds of a second, which no time zone changes.
    fn millisecond(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        if call.get("timezone").is_some() {
            self.zone(call)?;
        }
        let at = call.at;
        let time = self.time_of(call, cols)?;
        let millis = Term::call("cast", vec![time])
            .with("to", "int")
            .with("unit", "1ms")
            .with("fraction", "floor");
        let millis = self.at(millis, at);
        let of = Term::call("modulo", vec![millis, self.whole(1000, at)]).with("result", "floor");
        Some((of, Ty::Num))
    }

    /// The week of ISO 8601: that of the Thursday of the same week, counted in
    /// the year the Thursday is in.
    fn week_of_year(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        let at = call.at;
        // Without one it is the query's.
        let written = match call.get("timezone") {
            Some(zone) => Some(zone_of(&zone.literal()?)?),
            None => None,
        };
        let time = self.time_of(call, cols)?;
        let part = |of: &Self, part: &str| {
            let zone: Choice<&str> = match written.as_deref() {
                Some(zone) => zone.into(),
                None => Choice::any(&of.profile.unknown("time_zone")),
            };
            let term = Term::call("date_part", vec![time.again()])
                .with("part", part)
                .with("zone", zone);
            of.at(term, at)
        };
        // The day of the year that the week's Thursday has.
        let thursday = |of: &Self| {
            let day = part(of, "yearday");
            let weekday = part(of, "weekday");
            let less = of.two("subtract", day, weekday, at);
            of.two("add", less, of.whole(4, at), at)
        };
        // The days of the year so many before this one.
        let days = |of: &Self, before: i64| {
            let year = |of: &Self| {
                let year = part(of, "year");
                of.two("subtract", year, of.whole(before, at), at)
            };
            let divides = |of: &Self, by: i64| {
                let rest = of.remainder(year(of), by, at);
                of.holds(rest, Op::Eq(None), of.whole(0, at), at)
            };
            let other = of.at(Predicate::not(divides(of, 100)), at);
            let either = of.at(Predicate::some_of(vec![other, divides(of, 400)]), at);
            let leap = of.at(Predicate::all(vec![divides(of, 4), either]), at);
            let long = Term::choose(vec![(leap, of.whole(366, at))], Some(of.whole(365, at)));
            of.at(long, at)
        };
        let week = |of: &Self, day: Term| {
            let one = of.whole(1, at);
            let from = of.two("subtract", day, one, at);
            let weeks = of.quotient(from, of.whole(7, at), at);
            of.two("add", weeks, of.whole(1, at), at)
        };
        let early = self.holds(thursday(self), Op::Lt, self.whole(1, at), at);
        let late = self.holds(thursday(self), Op::Gt, days(self, 0), at);
        let last_year = self.two("add", thursday(self), days(self, 1), at);
        let cases = vec![(early, week(self, last_year)), (late, self.whole(1, at))];
        let own = week(self, thursday(self));
        Some((Term::choose(cases, Some(own)), Ty::Num))
    }

    /// The time in the field `formatTime()` reads: seconds or milliseconds, by
    /// `unit` or by how great the number is.
    fn moment(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        let name = match call.get("field") {
            Some(field) => field.literal()?,
            None => TIMESTAMP.to_owned(),
        };
        let event = name == TIMESTAMP && !cols.made.contains(&name) && !cols.no_time;
        let unit = match call.get("unit") {
            Some(unit) => unit.literal()?.to_ascii_lowercase(),
            None => "auto".to_owned(),
        };
        if event && unit != "seconds" {
            return Some(self.at(Term::field("$time", None), call.at));
        }
        let (read, numeric) = self.read(&name, cols, call.at);
        let ty = if numeric { Ty::Num } else { Ty::Any };
        let number = self.numeric(read, ty, call.at);
        let time = |of: Term, unit: &str| {
            let time = Term::call("cast", vec![of])
                .with("to", "time")
                .with("unit", unit);
            self.at(time, call.at)
        };
        match unit.as_str() {
            "seconds" => Some(time(number, "1s")),
            "milliseconds" => Some(time(number, "1ms")),
            "auto" => {
                let last = self.at(Term::constant(Constant::Int(LAST_SECONDS)), call.at);
                let small = Predicate::test(number.again(), Op::Le, vec![last], Truth::False);
                let small = self.at(small, call.at);
                let seconds = time(number.again(), "1s");
                let millis = time(number, "1ms");
                let time = Term::choose(vec![(small, seconds)], Some(millis));
                Some(self.at(time, call.at))
            }
            _ => None,
        }
    }

    pub(super) fn format_time(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let english = |l: &str| l == "US" || l == "en" || l.starts_with("en_");
        if !call.only(&["format", "field", "timezone", "locale", "as", "unit"])
            || call
                .get("locale")
                .is_some_and(|l| !l.literal().is_some_and(|l| english(&l)))
        {
            return None;
        }
        let format = call.literal("format")?;
        // The function's time zone is UTC unless it names one.
        let written = call.literal("timezone");
        if written.is_none() && call.get("timezone").is_some() {
            return None;
        }
        let zone = zone_of(written.as_deref().unwrap_or("UTC"))?;
        let zone = zone.as_str();
        let time = self.moment(call, cols)?;
        let mut parts = Vec::new();
        let mut layout = String::new();
        let mut chars = format.chars();
        let laid = |of: &Self, layout: &mut String, parts: &mut Vec<Term>| {
            if !layout.is_empty() {
                let term = Term::call("format_time", vec![time.again()])
                    .with("format", layout.as_str())
                    .with("zone", zone);
                parts.push(of.at(term, call.at));
                layout.clear();
            }
        };
        while let Some(c) = chars.next() {
            if c != '%' {
                layout.push(c);
                continue;
            }
            let letter = chars.next()?;
            match letter {
                'F' => layout.push_str("%Y-%m-%d"),
                'T' => layout.push_str("%H:%M:%S"),
                'R' => layout.push_str("%H:%M"),
                'D' => layout.push_str("%m/%d/%y"),
                'r' => layout.push_str("%I:%M:%S %p"),
                'L' => layout.push_str("%3f"),
                'N' => layout.push_str("%9f"),
                'h' => layout.push_str("%b"),
                'Y' | 'm' | 'd' | 'H' | 'I' | 'M' | 'S' | 'y' | 'j' | 'B' | 'b' | 'A' | 'a'
                | 'z' | '%' => {
                    layout.push('%');
                    layout.push(letter);
                }
                // The name of UTC; that of another zone depends on the locale.
                'Z' if written.as_deref().is_none_or(|z| z == "UTC") => layout.push_str("UTC"),
                'p' | 's' | 'Q' | 'e' | 'k' => {
                    laid(self, &mut layout, &mut parts);
                    let term = match letter {
                        // `strftime` writes it in capitals.
                        'p' => {
                            let half = Term::call("format_time", vec![time.again()])
                                .with("format", "%p")
                                .with("zone", zone);
                            Term::call("lower", vec![self.at(half, call.at)]).with("case", "ascii")
                        }
                        's' | 'Q' => {
                            let since = Term::call("cast", vec![time.again()])
                                .with("to", "int")
                                .with("unit", if letter == 's' { "1s" } else { "1ms" })
                                .with("fraction", "floor");
                            Term::call("cast", vec![self.at(since, call.at)]).with("to", "string")
                        }
                        _ => {
                            let part = Term::call("date_part", vec![time.again()])
                                .with("part", if letter == 'e' { "day" } else { "hour" })
                                .with("zone", zone);
                            Term::call("cast", vec![self.at(part, call.at)]).with("to", "string")
                        }
                    };
                    parts.push(self.at(term, call.at));
                }
                _ => return None,
            }
        }
        laid(self, &mut layout, &mut parts);
        if parts.is_empty() {
            return None;
        }
        Some((self.join_times(parts, call.at), Ty::Str))
    }

    /// `parseTimestamp()` with a pattern that has the name of a month, which
    /// `strftime` reads more loosely than Java: the text is held to the
    /// pattern first.
    pub(super) fn month_time(
        &mut self,
        java: &str,
        value: Term,
        zone: &str,
        at: ByteSpan,
    ) -> Option<Term> {
        let (shape, format, doubled) = month_pattern(java)?;
        let text = self.at(Term::call("cast", vec![value]).with("to", "string"), at);
        let fits = self.found(text.again(), &shape, at);
        let mut read = text;
        if doubled {
            let two = self.at(Term::text("  "), at);
            let one = self.at(Term::text(" "), at);
            let single = Term::call("replace", vec![read, two, one]).with("case", "exact");
            read = self.at(single, at);
        }
        let time = Term::call("parse_time", vec![read])
            .with("format", format.as_str())
            .with("zone", zone);
        Some(Term::choose(vec![(fits, self.at(time, at))], None))
    }
}

#[cfg(test)]
mod tests {
    use super::zone_of;

    #[test]
    fn a_zone_is_written_as_the_mir_has_it() {
        for (of, made) in [
            ("Z", "UTC"),
            ("GMT", "UTC"),
            ("EST", "-05:00"),
            ("PST", "America/Los_Angeles"),
            ("UTC+02:00", "+02:00"),
            ("GMT-8", "-08:00"),
            ("-8", "-08:00"),
            ("+18:00", "+18:00"),
            ("Europe/Copenhagen", "Europe/Copenhagen"),
        ] {
            assert_eq!(zone_of(of).as_deref(), Some(made), "{of}");
        }
        for of in [
            "CDT", "UTC+19", "+18:01", "UTC+2:30", "UTC+", "utc", "", "+x",
        ] {
            assert_eq!(zone_of(of), None, "{of}");
        }
    }
}
