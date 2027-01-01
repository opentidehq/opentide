//! The functions of time: `time:*`, `parseTimestamp()` and `formatTime()`, and
//! `now()`, `start()` and `end()`.
//!
//! Where a function's page says nothing of an input, or a module cannot
//! compute what it says, that input gets a box and the others their value.
//!
//! What is proved (see [`super::meaning::times`]): `now()`, `start()`, `end()`,
//! `formatTime()` and the functions of one part of a time (`time:year()` and its
//! like), each worth what `meaning` says of its arguments, and what the box of the
//! call is worth where it says nothing. So is `parseTimestamp()` of the numbers since
//! the epoch (`epochs`) and in its default format without a `timezone` (`dates`). The
//! others are `// unproved(pending #5245)`.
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
use crate::form::{Choice, Duration, Predicate, Term, Why};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};
use crate::words::{DatePart, Depends, Fraction, Kind, Repeats};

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
use super::{Columns, Lowerer, saved};
use opentide_cql::reading::Call;

mod dates;
mod epochs;
mod made;
pub(super) mod shown;
mod stamps;
mod weeks;
pub(super) mod written;
#[cfg(verus_keep_ghost)]
use made::{
    lemma_edge_worth, lemma_nanos, lemma_now_worth, lemma_part_worth, lemma_window, reads_as,
};
pub(super) use shown::Shown;
#[cfg(verus_keep_ghost)]
use shown::{shown_part, timed_at};
#[cfg(verus_keep_ghost)]
use weeks::{seen, target_of, written_view};

/// The default format of `parseTimestamp()`.
const ISO: &str = "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX";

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
        written@ == "UTC"@ ==> (r matches Some(zone) && zone@ == "UTC"@),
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

/// Where the four digits of `%Y` stand in a text of a format of `strftime`: so many
/// characters after its start, or so many before its end. `None` where neither is
/// fixed, and where the year stands twice.
fn year_at(format: &str) -> Option<YearAt> {
    let (mut before, mut after) = (Some(0_i64), Some(0_i64));
    let mut years = 0;
    let mut letters = format.chars();
    while let Some(c) = letters.next() {
        let width = if c == '%' {
            match letters.next()? {
                'Y' => {
                    years += 1;
                    continue;
                }
                '%' => Some(1),
                'b' => Some(3),
                'm' | 'd' | 'H' | 'M' | 'S' => Some(2),
                // One digit or two: `-d` and the like.
                '-' => {
                    letters.next()?;
                    None
                }
                _ => None,
            }
        } else {
            Some(1)
        };
        let side = if years == 0 { &mut before } else { &mut after };
        *side = side.zip(width).map(|(sum, more)| sum + more);
    }
    if years != 1 {
        return None;
    }
    before.map(YearAt::Start).or(after.map(YearAt::End))
}

/// See [`year_at`].
#[derive(Clone, Copy)]
enum YearAt {
    /// So many characters after the start.
    Start(i64),
    /// So many characters before the end.
    End(i64),
}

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
    query
        .to_ascii_lowercase()
        .split("time:")
        .skip(1)
        .any(|after| !after.starts_with("dayofmonth"))
}

/// Whether a query, or a saved search it calls, may read what `parseTimestamp()` writes
/// beside its value: it names `@timezone` or `@error`, or has a function of a part of a
/// time, whose zone is the former's.
pub(super) fn reads_stamp_fields(query: &str, saved: &saved::Saved) -> bool {
    ["@timezone", "@error"]
        .iter()
        .any(|n| query.contains(n) || saved.mentions(n))
        || reads_zone_field(query)
        || saved.any(reads_zone_field)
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
pub(super) fn field_or(call: &Call, name: &str, left_out: &str) -> Named {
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
    pub(super) fn now_value(&self, cols: &Columns, at: ByteSpan) -> Term {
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
    pub(super) fn edge_value(&self, start: bool, cols: &Columns, at: ByteSpan) -> Term {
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
            r matches Some((zone, open)) ==> zone_written(args_of(*call)) == Some(written_view(zone))
                && open == (zone is None),
            r matches Some((Some(zone), _)) ==> zone@.len() > 0,
    )]
    fn zone_option(&self, call: &Call) -> Option<(Option<String>, bool)> {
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
                    Some(zone) => Some((Some(zone), false)),
                    None => None,
                }
            }
            None => {
                if call.get("timezoneField").is_some() {
                    return None;
                }
                Some((None, true))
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

    /// `time:year()` and the functions like it: a part of the time that a field holds, the
    /// name of its day or month, or its millisecond.
    #[expect(
        clippy::match_like_matches_macro,
        reason = "Verus has no `matches!` in code that it runs"
    )]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match time_given(q, shown_part(part), args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(super) fn dated(&self, call: &Call, cols: &Columns, boxed: Term, part: Shown) -> Term {
        let (name, hedged) = match field_or(call, "field", "@timestamp") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let Some((written_zone, open)) = self.zone_option(call) else {
            return boxed;
        };
        // Those whose value the zone of the field `@timezone` does not change, or whose page
        // does not name it.
        let zoneless = match part {
            Shown::Date(DatePart::Day) | Shown::Millisecond => true,
            _ => false,
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let time = term(&self.s, nanos_term(read), call.at);
        proof_decl! { let ghost nanos = time; }
        let again = time.again();
        let test = present(&self.s, again, call.at);
        proof_decl! { let ghost (when, copy) = (test, again); }
        let counted = term(
            &self.s,
            self.shown_term(time, part, written_zone.as_ref(), call.at),
            call.at,
        );
        let missed = boxed.again();
        proof_decl! { let ghost (so, no, partly) = (counted, missed, counted); }
        let core = term(&self.s, chosen_if(test, counted, missed), call.at);
        proof_decl! { let ghost cored = core; }
        let built = if open && !zoneless {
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
                    match time_given(q, shown_part(part), args_of(*call)) { Some(v) => v, None => v0 }) by {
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
                    let target = target_of(w, written_view(written_zone));
                    assert(seen(match written_zone { Some(z) => Some(&z), None => None }) == written_view(written_zone));
                    assert(target == match zone_written(args_of(*call)) {
                        Some(Some(z)) => z,
                        _ => query_zone(q),
                    });
                    let shown = match time_millis(f) {
                        Some(millis) => part_of(shown_part(part), millis, target),
                        None => v0,
                    };
                    if let Some(millis) = time_millis(f) {
                        assert(nanos_of(f) == timed_at(millis));
                        assert(worth(w, partly, s, part_of(shown_part(part), millis, target)));
                        assert(worth(w, cored, s, shown));
                    } else {
                        assert(worth(w, cored, s, shown));
                    }
                    assert(worth(w, built_term, s, match time_given(q, shown_part(part), args_of(*call)) { Some(v) => v, None => v0 }));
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
        let made = match name {
            "parseTimestamp" => self.parse_timestamp(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
    }

    /// `parseTimestamp()`, which gives milliseconds since the epoch.
    fn parse_timestamp(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // It also writes `@timezone`, and `@error` where it fails, which this
        // leaves out: a query that may read one of them gets the box.
        if !call.only(&["field", "format", "timezone", "as", "caseSensitive"])
            || self.stamp_read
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
            // Without a zone it is `date_stamp`'s; a `timezone` would replace the text's own.
            _ if format == ISO => return None,
            _ => {
                // Without a zone in the text or the call there is no time.
                let zone = zone_of(&call.literal("timezone")?)?;
                let zone = zone.as_str();
                let (text, format, fits) = match strftime(&format) {
                    Some(format) => (value, format, None),
                    None => {
                        let (text, format, fits) = self.month_text(&format, value, call.at)?;
                        (text, format, Some(fits))
                    }
                };
                return self.dated_millis(call, cols, text, &format, zone, fits);
            }
        };
        let time = self.at(time, call.at);
        let millis = Term::call("cast", vec![time])
            .with("to", "int")
            .with("unit", "1ms");
        Some((millis, Ty::Num))
    }

    /// The text that a pattern with the name of a month reads, its format of
    /// `strftime`, and the test that the text is one of the pattern: `strftime` reads
    /// more loosely than Java.
    pub(super) fn month_text(
        &mut self,
        java: &str,
        value: Term,
        at: ByteSpan,
    ) -> Option<(Term, String, Predicate)> {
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
        Some((read, format, fits))
    }

    /// The milliseconds of the time that a text is in a format of `strftime`, where the
    /// text passes `fits`.
    ///
    /// `parse_time` gives no value for a date outside 64 bits of nanoseconds, as for a
    /// text that is none of the format, and the first is the vendor's (the meaning's
    /// `custom_time`). So the text is read again with its year moved by whole spans of
    /// 400 years, which have the same days, into 1800 to 2199: where only that reads,
    /// the call is its box. `None` where the year stands at no fixed place.
    fn dated_millis(
        &mut self,
        call: &Call,
        cols: &Columns,
        text: Term,
        format: &str,
        zone: &str,
        fits: Option<Predicate>,
    ) -> Option<(Term, Ty)> {
        let at = call.at;
        let year = year_at(format)?;
        // The text that does not pass is none in either reading of it.
        let text = match fits {
            Some(fits) => self.at(Term::choose(vec![(fits, text)], None), at),
            None => text,
        };
        let part = |of: &Self, term: Term, start: Term, count: Option<Term>| {
            let mut args = vec![term, start];
            args.extend(count);
            of.at(Term::call("substring", args).with("unit", "char"), at)
        };
        // Where the year starts and where what follows it does.
        let (start, rest) = match year {
            YearAt::Start(before) => (self.whole(before, at), self.whole(before + 4, at)),
            YearAt::End(after) => {
                let length = Term::call("length", vec![text.again()]).with("unit", "char");
                let length = self.at(length, at);
                let start = self.two("subtract", length, self.whole(after + 4, at), at);
                let four = self.whole(4, at);
                let rest = self.two("add", start.again(), four, at);
                (start, rest)
            }
        };
        let four_letters = self.whole(4, at);
        let digits = part(self, text.again(), start.again(), Some(four_letters));
        let four = self.found(digits.again(), "^[0-9]{4}$", at);
        let number = self.at(Term::call("cast", vec![digits]).with("to", "int"), at);
        // 1800 is 200 more than a whole number of spans.
        let number = self.two("add", number, self.whole(200, at), at);
        let spans = Term::call("modulo", vec![number, self.whole(400, at)]);
        let number = self.at(spans.with("result", "floor"), at);
        let number = self.two("add", self.whole(1800, at), number, at);
        let moved = self.at(Term::call("cast", vec![number]).with("to", "string"), at);
        let zero = self.whole(0, at);
        let head = part(self, text.again(), zero, Some(start));
        let tail = part(self, text.again(), rest, None);
        let moved = self.at(crate::called::concat(vec![head, moved, tail]), at);
        let parsed = |of: &Self, text: Term| {
            let time = Term::call("parse_time", vec![text])
                .with("format", format)
                .with("zone", zone);
            of.at(time, at)
        };
        let moved = Term::choose(vec![(four, parsed(self, moved))], None);
        let moved = self.at(moved, at);
        let time = parsed(self, text);
        let read = self.at(Predicate::present(time.again()), at);
        let unread = self.at(Predicate::not(read), at);
        let other = self.at(Predicate::present(moved), at);
        let beyond = self.at(Predicate::all(vec![unread, other]), at);
        let mut of = self.signature_box(call, Why::Unsupported, cols);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        let boxed = self.at(Term::boxed(of), at);
        let millis = Term::call("cast", vec![time])
            .with("to", "int")
            .with("unit", "1ms");
        let millis = self.at(millis, at);
        Some((Term::choose(vec![(beyond, boxed)], Some(millis)), Ty::Num))
    }
}

#[cfg(test)]
mod tests {
    use super::zone_of;

    #[test]
    fn a_zone_is_written_as_the_mir_has_it() {
        for (of, made) in [
            ("Z", "UTC"),
            ("UTC", "UTC"),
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
