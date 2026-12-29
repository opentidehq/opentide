//! The functions that compute one value of each row.
//!
//! `None` from any of these is a call this crate does not lower as written: the
//! caller makes its box. A function is lowered only where the core expression
//! gives the vendor's answer for every input the documentation speaks of.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Choice, Constant, Json, Op, Predicate, Term, Why};
use crate::profile::{Given, Lowers};
use crate::words::{Case, Dialect, Span, Truth};

use super::call::names_in_backticks;
use super::expr::Ty;
use super::filter::{regexp, text_test};
use super::texts::{chosen_if, coalesced};
use super::{Columns, Lowerer};
use opentide_cql::reading::{Arg, Call, Kind};

/// The column an event's time is in, as the vendor names it.
pub(super) const TIMESTAMP: &str = "@timestamp";

/// The default format of `parseTimestamp()`.
const ISO: &str = "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX";

/// The texts it reads: up to nine digits of a second, and a zone.
const ISO_TEXT: &str = r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,9})?(Z|[+-]\d{2}:\d{2})$";

/// Whether only `field` and `as` are written. A parameter given twice is the vendor's
/// before this is asked ([`gives_a_parameter_twice`]).
fn of_fields(call: &Call) -> bool {
    call.args
        .iter()
        .all(|(name, _)| name == "field" || name == "as")
}

/// Whether a parameter is given twice. No page lets one repeat, so
/// `crypto:md5(field=a, field=b)` is the vendor's, and a list is written
/// `field=[a, b]` (review (a) of #5727, R5).
fn gives_a_parameter_twice(call: &Call) -> bool {
    call.args
        .iter()
        .enumerate()
        .any(|(i, (name, _))| call.args.iter().skip(i + 1).any(|(other, _)| other == name))
}

/// What is known of a call's value before there is a row: a number where the function's
/// name says so, else nothing (`call_kind` of the meaning). A call that is the vendor's is
/// of that type too.
fn kind_of(name: &str) -> Ty {
    let number = (name.len() > 5 && name.starts_with("math:"))
        || matches!(
            name,
            "time:year"
                | "time:month"
                | "time:dayOfMonth"
                | "time:hour"
                | "time:minute"
                | "time:second"
                | "time:millisecond"
                | "time:dayOfWeek"
                | "time:dayOfYear"
                | "time:weekOfYear"
                | "length"
                | "text:length"
                | "text:positionOf"
                | "text:editDistance"
                | "hash"
                | "parseInt"
                | "round"
                | "parseTimestamp"
                | "duration"
                | "array:length"
                | "shannonEntropy"
                | "geography:distance"
                | "now"
                | "start"
                | "end"
        );
    if number { Ty::Num } else { Ty::Any }
}

impl Lowerer<'_> {
    /// The value a call gives.
    pub(super) fn function_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // `as` names the column. What is no name may be a query of its own, and
        // a value would leave it out.
        if call.stray
            || call
                .get("as")
                .is_some_and(|name| name.literal().is_none_or(|n| n.is_empty()))
        {
            return None;
        }
        let row = self.profile.row("function", &call.name)?;
        // The pages have no function that takes a parameter twice or a field in backticks:
        // the call is the vendor's (review (a) of #5727, R5 and R6).
        if names_in_backticks(call) || gives_a_parameter_twice(call) {
            return Some((self.boxed_value(call, cols), kind_of(&call.name)));
        }
        if matches!(row.lowers, Lowers::Term(_)) {
            return self.row_value(call, cols);
        }
        let (term, ty) = match call.name.as_str() {
            "if" => self.if_value(call, cols)?,
            "coalesce" => self.coalesce(call, cols)?,
            "concat" => self.concat(call, cols)?,
            "format" => self.format(call, cols)?,
            "replace" => self.replace(call, cols)?,
            "round" => self.round(call, cols)?,
            // Both are rounded down first.
            "math:mod" => (
                self.two_numbers(call, cols, "modulo", "field", "divisor", true)?
                    .with("result", "floor"),
                Ty::Num,
            ),
            "math:pow" => (
                self.two_numbers(call, cols, "pow", "field", "exponent", false)?,
                Ty::Num,
            ),
            "math:arctan2" => (
                self.two_numbers(call, cols, "atan2", "y", "x", false)?,
                Ty::Num,
            ),
            "base64Decode" => self.decode(call, cols, "base64_decode")?,
            "parseHexString" => self.decode(call, cols, "hex_decode")?,
            "parseInt" => self.parse_int(call, cols)?,
            "shannonEntropy" => (self.shannon_entropy(call, cols)?, Ty::Num),
            "text:substring" => self.substring(call, cols)?,
            "text:trim" => self.trim(call, cols)?,
            "duration" => {
                if !call.only(&["duration", "as"]) {
                    return None;
                }
                let of = call.literal("duration")?;
                (self.constant_millis(&of, call.at)?, Ty::Num)
            }
            "array:length" => self.array_length(call, cols)?,
            "concatArray" => self.concat_array(call, cols)?,
            "formatTime" => self.format_time(call, cols)?,
            "parseTimestamp" => self.parse_timestamp(call, cols)?,
            "splitString" => self.split_part(call, cols)?,
            // What a call gives is of no known type but where the function's name says a
            // number (`call_kind`): a text that a function makes is a value like a field's.
            "getField" => {
                if !call.only(&["source", "as"]) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.get_field(call, cols, boxed), Ty::Any)
            }
            "lower" | "upper" => {
                if !call.only(&["field", "as"]) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.lower(call, call.name == "upper", cols, boxed), Ty::Any)
            }
            "crypto:md5" | "crypto:sha1" | "crypto:sha256" => {
                if !of_fields(call) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.digest(call, cols, boxed), Ty::Any)
            }
            "time:dayOfMonth" => self.date_part(call, cols, "day")?,
            "time:dayOfWeek" => self.date_part(call, cols, "weekday")?,
            "time:dayOfYear" => self.date_part(call, cols, "yearday")?,
            "time:hour" => self.date_part(call, cols, "hour")?,
            "time:minute" => self.date_part(call, cols, "minute")?,
            "time:second" => self.date_part(call, cols, "second")?,
            "time:month" => self.date_part(call, cols, "month")?,
            "time:year" => self.date_part(call, cols, "year")?,
            _ => self.computed(call, cols)?,
        };
        Some((self.at(term, call.at), ty))
    }

    /// A function that the profile writes as one expression.
    fn row_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let row = self.profile.row("function", &call.name)?;
        let primary = call
            .function()
            .and_then(opentide_cql::catalog::Function::unnamed_parameter)
            .map(|p| p.name.clone())
            .filter(|name| name != "as");
        let names: Vec<&str> = primary.iter().map(String::as_str).chain(["as"]).collect();
        if !call.only(&names) {
            return None;
        }
        let mut given = Vec::new();
        if let Some(primary) = &primary {
            // A list of one field is that field. More than one is for a row
            // that reads them all, or it does not fill.
            for value in call.get(primary)?.elements() {
                let term = self.field_or_value(&value, cols, primary);
                given.push(Given { term, test: None });
            }
        }
        let filled: Json = row.fill(&given)?;
        let ty = match call.name.as_str() {
            "urlDecode" => Ty::Str,
            _ => Ty::Num,
        };
        Some((self.at(Term::from_json(filled), call.at), ty))
    }

    /// An argument that names a field, or is an expression.
    fn field_or_value(&mut self, value: &Arg, cols: &Columns, parameter: &str) -> Term {
        let named = matches!(parameter, "field" | "string");
        match (named, value.literal()) {
            (true, Some(name)) => self.read(&name, cols, value.at).0,
            _ => self.arg_value(value, cols).0,
        }
    }

    /// The value of a parameter that names a field, or is an expression.
    pub(super) fn input(&mut self, call: &Call, cols: &Columns, parameter: &str) -> Option<Term> {
        let value = call.get(parameter)?.clone();
        Some(self.field_or_value(&value, cols, parameter))
    }

    fn if_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["condition", "then", "else", "as"]) {
            return None;
        }
        let condition = call.get("condition")?.expr()?.clone();
        let then = call.get("then")?.clone();
        let otherwise = call.get("else")?.clone();
        let test = self.predicate(&condition, cols);
        let then = self.arg_value(&then, cols).0;
        let otherwise = self.arg_value(&otherwise, cols).0;
        Some((chosen_if(test, then, otherwise), Ty::Any))
    }

    fn coalesce(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if call
            .args
            .iter()
            .any(|(name, _)| !matches!(name.as_str(), "expressions" | "as" | "ignoreEmpty"))
        {
            return None;
        }
        let ignore = call.flag("ignoreEmpty", true)?;
        let parts = call.all("expressions");
        if parts.is_empty() {
            return None;
        }
        let terms = parts.iter().map(|p| self.arg_value(p, cols).0).collect();
        Some((coalesced(terms, ignore), Ty::Any))
    }

    fn concat(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !of_fields(call) {
            return None;
        }
        let boxed = self.boxed_value(call, cols);
        Some((self.concatenated(call, cols, boxed), Ty::Any))
    }

    /// The box of a call, for where its value is not said.
    fn boxed_value(&mut self, call: &Call, cols: &Columns) -> Term {
        let of = self.signature_box(call, Why::Unsupported, cols);
        self.at(Term::boxed(of), call.at)
    }

    fn replace(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "regex", "replacement", "with", "flags", "as"]) {
            return None;
        }
        let pattern = call.literal("regex")?;
        let flags = match call.get("flags") {
            Some(flags) => flags.literal()?,
            None => "m".to_owned(),
        };
        let re = regexp(&pattern, &flags)?;
        let mut new = match call.get("replacement").or_else(|| call.get("with")) {
            Some(with) => with.literal()?,
            None => String::new(),
        };
        for (name, number) in &re.groups {
            new = new.replace(&format!("${{{name}}}"), &format!("${number}"));
        }
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let what = self.at(Term::text(&re.pattern), call.at);
        let new = self.at(Term::text(&new), call.at);
        let term = Term::call("replace", vec![read, what, new])
            .with("dialect", "java")
            .with("case", self.case(re.insensitive, "regex_case"));
        let term = if re.flags.is_empty() {
            term
        } else {
            term.with("flags", re.flags)
        };
        Some((term, Ty::Str))
    }

    fn round(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let unnamed = call.literal("field").is_some_and(|field| field.is_empty());
        if !call.only(&["field", "how", "as"]) || unnamed {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let value = self.numeric(value, Ty::Any, call.at);
        let how = match call.get("how") {
            Some(how) => how.literal()?.to_ascii_lowercase(),
            None => "round".to_owned(),
        };
        let term = match how.as_str() {
            "round" => Term::call("round", vec![value]).with(
                "half",
                Choice::open(&self.profile.unknown("round_half"), "up", "away"),
            ),
            "floor" => Term::call("floor", vec![value]),
            "ceil" => Term::call("ceil", vec![value]),
            _ => return None,
        };
        Some((term, Ty::Num))
    }

    fn two_numbers(
        &mut self,
        call: &Call,
        cols: &Columns,
        function: &str,
        first: &str,
        second: &str,
        down: bool,
    ) -> Option<Term> {
        if !call.only(&[first, second, "as"]) {
            return None;
        }
        let mut terms = Vec::new();
        for parameter in [first, second] {
            let value = self.input(call, cols, parameter)?;
            let value = self.numeric(value, Ty::Any, call.at);
            terms.push(if down {
                self.at(Term::call("floor", vec![value]), call.at)
            } else {
                value
            });
        }
        Some(Term::call(function, terms))
    }

    fn decode(&mut self, call: &Call, cols: &Columns, function: &str) -> Option<(Term, Ty)> {
        if !call.only(&["field", "charset", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let charset = match call.get("charset") {
            Some(charset) => charset.literal()?,
            None => "UTF-8".to_owned(),
        };
        // Those a module has: another is left to a box.
        if !matches!(
            charset.as_str(),
            "UTF-8" | "UTF-16LE" | "UTF-16BE" | "ISO-8859-1"
        ) {
            return None;
        }
        let term = Term::call(function, vec![value]).with("charset", charset.as_str());
        Some((term, Ty::Str))
    }

    /// `parseInt()` in base 10. A module has no function that reads the digits
    /// of another base, and 16 is the default.
    fn parse_int(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let radix = match call.get("radix") {
            None => 16,
            Some(radix) => radix.literal()?.parse::<u8>().ok()?,
        };
        let little = match call.get("endian") {
            None => false,
            Some(endian) => match endian.literal()?.as_str() {
                "little" => true,
                "big" => false,
                _ => return None,
            },
        };
        if !call.only(&["field", "radix", "as", "endian"]) || (little && radix != 16) {
            return None;
        }
        if radix != 10 {
            return self.digits(call, cols, radix, little).map(|t| (t, Ty::Num));
        }
        let mut cases = Vec::new();
        for (pattern, signed) in [("^[0-9]+$", false), ("^-[0-9]+$", true)] {
            let tested = self.input(call, cols, "field")?;
            let value = self.input(call, cols, "field")?;
            let test = self.matches(tested, pattern, call.at);
            let cast = self.at(Term::call("cast", vec![value]).with("to", "int"), call.at);
            let cast = if signed {
                let none = self.at(Term::constant(Constant::Missing), call.at);
                let either = Term::open(&self.profile.unknown("parse_int_sign"), none, cast);
                self.at(either, call.at)
            } else {
                cast
            };
            cases.push((test, cast));
        }
        Some((Term::choose(cases, None), Ty::Num))
    }

    /// Whether a value has the form of an exact expression.
    /// The number that digits of another base than 10 write: the sum of each
    /// digit's place in the alphabet times the weight of where it stands.
    fn digits(&mut self, call: &Call, cols: &Columns, radix: u8, little: bool) -> Option<Term> {
        let at = call.at;
        let alphabet = "0123456789abcdefghijklmnopqrstuvwxyz";
        let (alphabet, _) = alphabet
            .split_at_checked(usize::from(radix))
            .filter(|_| radix >= 2)?;
        let last = alphabet.chars().next_back()?;
        let class = if last.is_ascii_digit() {
            format!("[0-{last}]")
        } else {
            format!("[0-9a-{last}A-{}]", last.to_ascii_uppercase())
        };
        // The weights that fit a number, from the last digit on.
        let mut weights = vec![1_i64];
        while let Some(more) = weights
            .last()
            .and_then(|w| w.checked_mul(i64::from(radix) * i64::from(radix)))
            .map(|w| w / i64::from(radix))
        {
            weights.push(more);
        }
        let prefix = if radix == 16 { "(?:0x|16#)?" } else { "" };
        let pattern = if little {
            // Pairs of digits, the last first; a digit that is not of a pair
            // has no place the page says.
            weights.truncate(weights.len() / 2 * 2);
            for pair in weights.chunks_mut(2) {
                pair.reverse();
            }
            format!("^{prefix}((?:{class}{{2}}){{1,{}}})$", weights.len() / 2)
        } else {
            format!("^{prefix}0*({class}{{1,{}}})$", weights.len())
        };
        let mut text = || {
            let read = self.input(call, cols, "field")?;
            Some(self.at(Term::call("cast", vec![read]).with("to", "string"), at))
        };
        let (tested, taken, rest) = (text()?, text()?, text()?);
        let captured = Term::call("capture", vec![taken])
            .with("pattern", pattern.as_str())
            .with("dialect", "java")
            .with("group", 1_u32)
            .with("case", "exact");
        let lower = Term::call("lower", vec![self.at(captured, at)]).with("case", "ascii");
        let mut digits = self.at(lower, at);
        if !little {
            digits = self.at(Term::call("reverse", vec![digits]), at);
        }
        let element = "$place";
        let of = |i: i64| {
            let index = self.whole(i, at);
            let element = self.at(Term::element(element), at);
            self.at(Term::call("get", vec![element, index]), at)
        };
        let one = self.whole(1, at);
        let digit = self.at(
            Term::call("substring", vec![digits, of(0), one]).with("unit", "char"),
            at,
        );
        let alphabet = self.at(Term::text(alphabet), at);
        let digit = self.at(Term::call("index_of", vec![alphabet, digit]), at);
        let value = self.at(Term::call("multiply", vec![digit, of(1)]), at);
        let places = (0_i64..)
            .zip(&weights)
            .map(|(i, w)| {
                let pair = vec![self.whole(i, at), self.whole(*w, at)];
                self.at(Term::call("list", pair), at)
            })
            .collect();
        let places = self.at(Term::call("list", places), at);
        let values = Term::call("list_map", vec![places])
            .with("as", element)
            .with("do", value);
        let sum = self.at(Term::call("list_sum", vec![self.at(values, at)]), at);
        // The engine's numbers may not hold more digits exactly.
        let short = self.matches(tested, &pattern, at);
        let other = self.matches(rest, &format!("^-?{prefix}{class}+$"), at);
        let unsaid = self.at(Term::any(&self.profile.unknown("parse_int_range")), at);
        Some(Term::choose(vec![(short, sum), (other, unsaid)], None))
    }

    fn matches(&self, value: Term, pattern: &str, at: ByteSpan) -> Predicate {
        let test = text_test(
            value,
            Op::Regex(Case::Exact.into(), Dialect::Java, "", Span::Part),
            vec![self.at(Term::text(pattern), at)],
            Truth::False,
        );
        self.at(test, at)
    }

    /// `text:substring()` between two written places.
    fn substring(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["string", "begin", "end", "as"]) {
            return None;
        }
        let place = |of: &str, or: i64| match call.get(of) {
            Some(a) => a.literal()?.parse::<i64>().ok().filter(|n| *n >= 0),
            None => Some(or),
        };
        let begin = place("begin", 0)?;
        let end = place("end", i64::from(i32::MAX))?;
        let count = end.checked_sub(begin).filter(|n| *n >= 0)?;
        let value = self.input(call, cols, "string")?;
        let int = |of: &Self, n: i64| of.at(Term::constant(Constant::Int(n)), call.at);
        let (start, count) = (int(self, begin), int(self, count));
        let part = Term::call("substring", vec![value, start, count]).with("unit", "utf16");
        if begin == 0 {
            return Some((part, Ty::Str));
        }
        // A start past the end is invalid, and then no field is added.
        let value = self.input(call, cols, "string")?;
        let length = self.at(
            Term::call("length", vec![value]).with("unit", "utf16"),
            call.at,
        );
        let start = int(self, begin);
        let long = Predicate::test(length, Op::Ge, vec![start], Truth::False);
        let long = self.at(long, call.at);
        let part = self.at(part, call.at);
        Some((Term::choose(vec![(long, part)], None), Ty::Str))
    }

    fn trim(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "mode", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let mode = match call.get("mode") {
            Some(mode) => mode.literal()?.to_ascii_lowercase(),
            None => "both".to_owned(),
        };
        let side = match mode.as_str() {
            "both" => "both",
            "start" => "start",
            "end" => "end",
            _ => return None,
        };
        Some((Term::call("trim", vec![value]).with("side", side), Ty::Str))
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

    /// `splitString()` with an `index`.
    fn split_part(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "by", "index", "as"]) {
            return None;
        }
        let by = plain_pattern(&call.literal("by")?)?;
        let index: i64 = call.literal("index")?.parse().ok()?;
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let by = self.at(Term::text(&by), call.at);
        let parts = self.at(Term::call("split", vec![read, by]), call.at);
        let index = self.at(Term::constant(Constant::Int(index)), call.at);
        Some((Term::call("get", vec![parts, index]), Ty::Str))
    }
}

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

/// Whether an argument is a field or a literal, which may be written twice:
/// a call in a call would double with each level.
pub(super) fn simple(arg: &Arg) -> bool {
    matches!(
        arg.expr().map(|e| &e.is),
        Some(Kind::Text(_) | Kind::Number(_) | Kind::Bool(..) | Kind::Name(_))
    )
}

/// The text a regular expression matches, where it matches only one.
pub(super) fn plain_pattern(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut chars = of.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next()? {
                't' => out.push('\t'),
                'n' => out.push('\n'),
                other if other.is_ascii_punctuation() => out.push(other),
                _ => return None,
            },
            '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '^' | '$' => {
                return None;
            }
            other => out.push(other),
        }
    }
    (!out.is_empty()).then_some(out)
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
