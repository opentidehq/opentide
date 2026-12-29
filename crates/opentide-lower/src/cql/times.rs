//! The functions of time: `time:*`, `parseTimestamp()` and `formatTime()`.
//!
//! Where a function's page says nothing of an input, or a module cannot
//! compute what it says, that input gets a box and the others their value.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Choice, Constant, Op, Predicate, Term};
use crate::words::Truth;

use super::expr::Ty;
use super::values::Claim;
use super::{Columns, Lowerer};
use opentide_cql::reading::Call;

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

/// The short English names of the months, as `MMM` writes them.
const SHORT_MONTHS: &str = "(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)";

impl Lowerer<'_> {
    /// The value of a call of the functions of this module. [`Claim::Other`] is a call that
    /// is not of them, `Mine(None)` one that is and is not lowered as written.
    pub(super) fn timed(&mut self, call: &Call, cols: &Columns) -> Claim {
        let made = match call.name.as_str() {
            "time:dayOfWeekName" => self.named_part(call, cols, "weekday", &WEEKDAYS),
            "time:monthName" => self.named_part(call, cols, "month", &MONTHS),
            "time:millisecond" => self.millisecond(call, cols),
            "time:weekOfYear" => self.week_of_year(call, cols),
            "time:dayOfMonth" => self.date_part(call, cols, "day"),
            "time:dayOfWeek" => self.date_part(call, cols, "weekday"),
            "time:dayOfYear" => self.date_part(call, cols, "yearday"),
            "time:hour" => self.date_part(call, cols, "hour"),
            "time:minute" => self.date_part(call, cols, "minute"),
            "time:second" => self.date_part(call, cols, "second"),
            "time:month" => self.date_part(call, cols, "month"),
            "time:year" => self.date_part(call, cols, "year"),
            "formatTime" => self.format_time(call, cols),
            "parseTimestamp" => self.parse_timestamp(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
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

    fn date_part(&mut self, call: &Call, cols: &Columns, part: &str) -> Option<(Term, Ty)> {
        if !call.only(&["field", "timezone", "as"]) {
            return None;
        }
        let zone = self.zone(call)?;
        let time = self.time_of(call, cols)?;
        let term = Term::call("date_part", vec![time])
            .with("part", part)
            .with("zone", zone);
        Some((term, Ty::Num))
    }

    /// `parseTimestamp()`, which gives milliseconds since the epoch.
    fn parse_timestamp(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // It also writes `@timezone`, and `@error` where it fails, which this
        // leaves out: a query that names one of them gets the box.
        if !call.only(&["field", "format", "timezone", "as", "caseSensitive"])
            || ["@timezone", "@error"].iter().any(|n| self.mentions(n))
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
