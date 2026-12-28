//! What a function of YARA-L gives, of the values of its arguments. A function
//! whose row (`data/catalogs/yaral/mir/functions.toml`) is an expression or a
//! test is what the row says. One whose row says `code` is said here, from
//! Google's functions page. A vendor's is the box.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, group_text, rewritten, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    as_real, fraction, number, real_value, round, ten_to, towards_zero,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, Civil, Match, contains, date, day_number, digits_at, digits_value, fits, fixed_offset,
    fold, int_text, joined, last_digits, leading, month_days, number_at, regex_matches, second,
    split,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Half};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::filled::{row_truth, row_value};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, Defined, defined};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::{elements, item, named, seen, steps_of, whole};

verus! {

/// The case folding that ignoring case uses: "No page says whether `nocase` and
/// the case functions fold only A to Z or all of Unicode" (profile, open
/// `case_folding`).
pub open spec fn folding(q: Asked) -> Case {
    if crate::told::second(q.env, "yaral:case_folding"@) {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// Whether a search's own setting makes its text comparisons ignore case
/// (profile, open `search_case`).
pub open spec fn search_ignores(q: Asked) -> bool {
    q.search && !q.grouped && crate::told::second(q.env, "yaral:search_case"@)
}

/// The letter case that a comparison of texts goes by. A written `nocase` wins
/// over a search's setting and folds as `case_folding` says. Without it, a
/// search that ignores case does so in all of Unicode, whatever `case_folding`
/// picks (profile, open `search_case`: exact, or ignoring case in all of
/// Unicode); else the case is kept.
pub open spec fn letter_case(q: Asked, nocase: bool) -> Case {
    if nocase {
        folding(q)
    } else if search_ignores(q) {
        Case::Simple
    } else {
        Case::Exact
    }
}

/// A value as the text a function of texts takes; none where it has none.
pub open spec fn text_of(value: Value) -> Text {
    match as_text(value) {
        Some(text) => text,
        None => Seq::empty(),
    }
}

/// The argument at a place, as one value; `missing` past the last.
pub open spec fn argument(args: Seq<Value>, at: int) -> Value {
    one(item(args, at))
}

/// The argument at a place as a text, or a default where none is written.
pub open spec fn text_or(args: Seq<Value>, at: int, default: Text) -> Text {
    if at < args.len() {
        text_of(argument(args, at))
    } else {
        default
    }
}

/// Whether a regular expression is found in a value: "true if the string
/// contains a substring that matches" (functions, re.regex), "the RE2 regular
/// expression engine". What is no text has no match.
///
/// "If the UDM field includes newline characters, the regexp only matches the
/// first line of the UDM field. To enforce full UDM field matching, add a (?s)
/// to the regular expression": that is what RE2's `.` does, which stops at a
/// newline unless `(?s)` is on, so `.*` ends with the line. A pattern without a
/// `.` is found in any line. The letter case is [`letter_case`]'s: a written
/// `nocase` wins over a search's setting.
pub open spec fn found_in(pattern: Text, value: Value, case: Case) -> bool {
    match one(value) {
        Value::Str(text) => {
            let found = regex_matches(
                Dialect::Re2,
                pattern,
                Seq::empty(),
                case,
                Asks::Part,
                text,
            );
            found is Some && found->0.len() > 0
        },
        _ => false,
    }
}

/// The capture group of a match where the pattern has one, else the whole match:
/// "If the regular expression contains 0 capture groups, the function returns
/// the first entire matching substring. If the regular expression contains 1
/// capture group, it returns the first matching substring for the capture
/// group" (functions, re.capture).
pub open spec fn captured_text(found: Match) -> Text {
    if found.groups.len() >= 2 {
        group_text(found.groups[1])
    } else if found.groups.len() == 1 {
        group_text(found.groups[0])
    } else {
        Seq::empty()
    }
}

/// The matches of a pattern in a value; none in what is no text.
pub open spec fn matches_of(pattern: Text, value: Value, asks: Asks) -> Option<Seq<Match>> {
    match one(value) {
        Value::Str(text) => regex_matches(
            Dialect::Re2,
            pattern,
            Seq::empty(),
            Case::Exact,
            asks,
            text,
        ),
        _ => Some(Seq::empty()),
    }
}

/// `re.capture` and `re.capture_all`. "If the regular expression does not match
/// any substring in the text, the function returns an empty string"; "Defining
/// two or more capture groups returns a compiler error", so there is no meaning.
/// `re.capture_all` gives "every non-overlapping match".
pub open spec fn capture(value: Value, pattern: Text, every: bool, unknown: Value) -> Value {
    match matches_of(
        pattern,
        value,
        if every {
            Asks::Groups
        } else {
            Asks::First
        },
    ) {
        Some(found) => if found.len() > 0 && found[0].groups.len() > 2 {
            unknown
        } else if every {
            Value::List(Seq::new(found.len(), |i: int| Value::Str(captured_text(found[i]))))
        } else if found.len() == 0 {
            Value::Str(Seq::empty())
        } else {
            Value::Str(captured_text(found[0]))
        },
        None => unknown,
    }
}

/// The replacement of `re.replace` as a template with `$1`: "You can use
/// backslash-escaped digits (\1 to \9) within replacementText to insert text
/// matching the corresponding parenthesized group ... Use \0 to refer to the
/// entire matching text". A dollar sign is itself.
pub open spec fn template(new: Text) -> Text
    decreases new.len(),
{
    if new.len() == 0 {
        new
    } else if new.len() >= 2 && new[0] == '\\' && '0' <= new[1] && new[1] <= '9' {
        seq!['$', new[1]] + template(new.skip(2))
    } else if new.len() >= 2 && new[0] == '\\' && new[1] == '\\' {
        seq!['\\'] + template(new.skip(2))
    } else if new[0] == '$' {
        seq!['$', '$'] + template(new.skip(1))
    } else {
        seq![new[0]] + template(new.skip(1))
    }
}

/// `re.replace`: "all substrings that match the pattern ... are replaced", "the
/// function replaces non-overlapping matches" from the first one.
pub open spec fn replace(value: Value, pattern: Text, new: Text, unknown: Value) -> Value {
    match one(value) {
        Value::Str(text) => match matches_of(pattern, value, Asks::Groups) {
            Some(found) => Value::Str(rewritten(text, found, template(new), 0, false)),
            None => unknown,
        },
        _ => unknown,
    }
}

/// Whether a value is the number 0.
pub open spec fn is_zero(value: Value) -> bool {
    key(value) == key(Value::Int(0))
}

/// `arrays.min`: "Returns the smallest element in an array or zero if the array
/// is empty. If the second, optional argument is set to true, elements equal to
/// zero are ignored." It returns a FLOAT.
pub open spec fn smallest(args: Seq<Value>) -> Value {
    let items = elements(item(args, 0)).filter(|v: Value| !(v is Missing));
    let kept = if argument(args, 1) == Value::Bool(true) {
        items.filter(|v: Value| !is_zero(v))
    } else {
        items
    };
    match as_real(extreme(kept, false)) {
        Some(bits) => Value::Real(bits),
        None => Value::Real(0),
    }
}

/// `arrays.join_string`: "Converts an array of strings into a single string
/// separated by the optional parameter. If no delimiter is provided, the empty
/// string is used." A null element is left out, as the page's example does.
pub open spec fn join(args: Seq<Value>) -> Value {
    let items = elements(item(args, 0)).filter(|v: Value| !(v is Missing));
    Value::Str(joined(items.map_values(|v: Value| text_of(v)), text_or(args, 1, Seq::empty())))
}

/// Whether `strings.trim` takes a character: those of the second argument, and
/// white space where the vendor takes it too: "The page says that the trim
/// functions remove white space and the characters of the second argument, and
/// no example has white space that the argument does not name" (profile, open
/// `trimmed_space`).
pub open spec fn trims(q: Asked, cutset: Text, c: char) -> bool {
    cutset.contains(c) || (crate::told::second(q.env, "yaral:trimmed_space"@) && unicode_space(c))
}

/// `strings.trim`, `ltrim` and `rtrim`: leading, trailing, or both.
pub open spec fn trim(q: Asked, args: Seq<Value>, leading: bool, trailing: bool) -> Value {
    let text = text_or(args, 0, Seq::empty());
    let cutset = text_or(args, 1, Seq::empty());
    let of = |c: char| trims(q, cutset, c);
    let from = if leading {
        trimmed_start(text, of)
    } else {
        text
    };
    Value::Str(
        if trailing {
            trimmed_end(from, of)
        } else {
            from
        },
    )
}

/// `strings.coalesce`: "returns the value of the first expression that does not
/// evaluate to an empty string ... If all arguments evaluate to an empty string,
/// the function call returns an empty string."
pub open spec fn coalesce(args: Seq<Value>) -> Value
    decreases args.len(),
{
    if args.len() == 0 {
        Value::Str(Seq::empty())
    } else if text_of(one(args[0])).len() > 0 {
        Value::Str(text_of(one(args[0])))
    } else {
        coalesce(args.skip(1))
    }
}

/// `strings.concat`: "the concatenation of an unlimited number of items, each of
/// which can be a string, integer, or float ... floats that are whole numbers
/// are formatted without the decimal point".
pub open spec fn concat(args: Seq<Value>) -> Value {
    Value::Str(joined(args.map_values(|v: Value| text_of(one(v))), Seq::empty()))
}

/// `strings.split`: "The default delimiter is a comma"; an empty one gives each
/// character (the page's example).
pub open spec fn split_text(args: Seq<Value>) -> Value {
    let text = text_or(args, 0, Seq::empty());
    let by = text_or(args, 1, seq![',']);
    if by.len() == 0 {
        Value::List(Seq::new(text.len(), |i: int| Value::Str(seq![text[i]])))
    } else {
        Value::List(split(text, by).map_values(|part: Text| Value::Str(part)))
    }
}

/// `cast.as_string`: "transforms an INT, BYTES, or BOOL value into its string
/// representation. You can provide an optional default_string argument to handle
/// cases where the cast fails. If you omit the default_string argument ... the
/// function returns an empty string." Its example of a failure is a number past
/// 64 bits.
pub open spec fn as_string(args: Seq<Value>) -> Value {
    let default = Value::Str(text_or(args, 1, Seq::empty()));
    match argument(args, 0) {
        Value::Bool(b) => Value::Str(text_of(Value::Bool(b))),
        Value::Int(n) => if fits(n) {
            Value::Str(int_text(n))
        } else {
            default
        },
        Value::Str(text) => Value::Str(text),
        _ => default,
    }
}

/// Which way a half goes: "No page says which way `math.round` takes a half"
/// (profile, open `round_half`).
pub open spec fn half(q: Asked) -> Half {
    if crate::told::second(q.env, "yaral:round_half"@) {
        Half::Even
    } else {
        Half::Away
    }
}

/// `math.round`: "Returns a value rounded to the nearest integer or to the
/// specified number of decimal places"; "math.round(integer) returns the
/// integer". With places, "`math.round(1.2567, 2)` is 1.25 in the page's
/// example, which cuts, and the text beside it says that it rounds" (profile,
/// open `round_digits`).
pub open spec fn math_round(q: Asked, args: Seq<Value>, unknown: Value) -> Value {
    let value = argument(args, 0);
    if args.len() < 2 {
        round(value, half(q), 0)
    } else {
        match argument(args, 1) {
            Value::Int(places) => if value is Int && places >= 0 {
                value
            } else if !crate::told::second(q.env, "yaral:round_digits"@) {
                round(value, half(q), places)
            } else {
                match number(value) {
                    Some(read) => {
                        let (n, d) = fraction(read);
                        if places > 0 {
                            let scale = ten_to(places as nat) as int;
                            real_value(towards_zero(n * scale, d), scale)
                        } else {
                            let scale = ten_to((-places) as nat) as int;
                            Value::Int(towards_zero(n, d * scale) * scale)
                        }
                    },
                    None => Value::Missing,
                }
            },
            _ => unknown,
        }
    }
}

/// The part of a zone's offset behind its sign, in seconds: `H[H][:M[M]]`.
pub open spec fn clock_offset(body: Text) -> Option<int> {
    let parts = split(body, seq![':']);
    if 1 <= parts.len() <= 2 && two_or_one(parts[0]) && (parts.len() == 1 || two_or_one(parts[1])) {
        Some(
            3600 * (digits_value(parts[0]) as int) + if parts.len() == 2 {
                60 * (digits_value(parts[1]) as int)
            } else {
                0int
            },
        )
    } else {
        None
    }
}

/// One or two digits.
pub open spec fn two_or_one(text: Text) -> bool {
    1 <= text.len() <= 2 && leading(text) == text.len()
}

/// The offset from UTC that a zone is written as: "in the format
/// (+|-)H[H][:M[M]], for example: \"-08:00\"" (functions, timestamp).
pub open spec fn written_offset(zone: Text) -> Option<int> {
    if zone.len() < 2 || (zone[0] != '+' && zone[0] != '-') {
        None
    } else {
        match clock_offset(zone.skip(1)) {
            Some(by) => Some(
                if zone[0] == '-' {
                    -by
                } else {
                    by
                },
            ),
            None => None,
        }
    }
}

/// How far ahead of UTC a zone's clocks are at a second: a written offset, or
/// those of "The TZ database name".
pub open spec fn zone_ahead(zone: Text, at: int) -> int {
    match written_offset(zone) {
        Some(by) => by,
        None => ahead(zone, at),
    }
}

/// What a zone's calendar and clock show at a second of the epoch.
pub open spec fn local(zone: Text, at: int) -> Civil {
    let wall = at + zone_ahead(zone, at);
    let (year, month, day) = date(wall / 86400);
    Civil { year, month, day, second: wall % 86400, nano: 0 }
}

/// The days since the epoch of a civil date.
pub open spec fn day_of(of: Civil) -> int {
    day_number(of.year, of.month, of.day)
}

/// The day of the week, 0 for Sunday. 1970-01-01 was a Thursday.
pub open spec fn weekday(of: Civil) -> int {
    (day_of(of) + 4) % 7
}

/// "An integer in the range [0, 53] representing the week of the year. Weeks
/// begin with Sunday. Dates before the first Sunday of the year are in week 0"
/// (functions, timestamp.get_week).
pub open spec fn week(of: Civil) -> int {
    (day_of(of) - day_number(of.year, 1, 1) + 7 - weekday(of)) / 7
}

/// `%F`: the year, the month and the day.
pub open spec fn date_text(year: int, month: int, day: int) -> Text {
    last_digits(year, 4) + seq!['-'] + last_digits(month, 2) + seq!['-'] + last_digits(day, 2)
}

/// `%H`.
pub open spec fn hour_text(of: Civil) -> Text {
    last_digits(of.second / 3600, 2)
}

/// `%M`.
pub open spec fn minute_text(of: Civil) -> Text {
    last_digits(of.second / 60 % 60, 2)
}

/// `%S`.
pub open spec fn second_text(of: Civil) -> Text {
    last_digits(of.second % 60, 2)
}

/// `%T`: the time of day.
pub open spec fn clock_text(of: Civil) -> Text {
    hour_text(of) + seq![':'] + minute_text(of) + seq![':'] + second_text(of)
}

/// One element of a date time format: the ones the page's examples use, and
/// those of them that they are made of. `None` for another.
pub open spec fn element_text(of: Civil, element: char) -> Option<Text> {
    if element == 'Y' {
        Some(last_digits(of.year, 4))
    } else if element == 'm' {
        Some(last_digits(of.month, 2))
    } else if element == 'd' {
        Some(last_digits(of.day, 2))
    } else if element == 'F' {
        Some(date_text(of.year, of.month, of.day))
    } else if element == 'H' {
        Some(hour_text(of))
    } else if element == 'M' {
        Some(minute_text(of))
    } else if element == 'S' {
        Some(second_text(of))
    } else if element == 'T' {
        Some(clock_text(of))
    } else if element == '%' {
        Some(seq!['%'])
    } else {
        None
    }
}

/// A date time format filled in; `None` where it has an element that is not
/// known here.
pub open spec fn formatted(of: Civil, format: Text) -> Option<Text>
    decreases format.len(),
{
    if format.len() == 0 {
        Some(Seq::empty())
    } else if format[0] == '%' && format.len() >= 2 {
        match (element_text(of, format[1]), formatted(of, format.skip(2))) {
            (Some(element), Some(rest)) => Some(element + rest),
            _ => None,
        }
    } else {
        match formatted(of, format.skip(1)) {
            Some(rest) => Some(seq![format[0]] + rest),
            None => None,
        }
    }
}

/// `timestamp.get_timestamp`: a format, "or one of the following time
/// granularity: SECOND, MINUTE, HOUR, DATE, WEEK, MONTH, or YEAR". The page's
/// examples show each; `WEEK` is the date of its Sunday.
pub open spec fn stamp(of: Civil, format: Text) -> Option<Text> {
    let day = date_text(of.year, of.month, of.day);
    if format == "SECOND"@ {
        Some(day + seq![' '] + clock_text(of))
    } else if format == "MINUTE"@ {
        Some(day + seq![' '] + hour_text(of) + seq![':'] + minute_text(of))
    } else if format == "HOUR"@ {
        Some(day + seq![' '] + hour_text(of))
    } else if format == "DATE"@ {
        Some(day)
    } else if format == "WEEK"@ {
        let (year, month, first) = date(day_of(of) - weekday(of));
        Some(date_text(year, month, first))
    } else if format == "MONTH"@ {
        Some(last_digits(of.year, 4) + seq!['-'] + last_digits(of.month, 2))
    } else if format == "YEAR"@ {
        Some(last_digits(of.year, 4))
    } else {
        formatted(of, format)
    }
}

/// The `timestamp.get_*` functions, of "an integer representing the number of
/// seconds past Unix epoch" and a zone that "defaults to \"GMT\"".
pub open spec fn time_part(name: Text, args: Seq<Value>, unknown: Value) -> Value {
    match argument(args, 0) {
        Value::Int(at) => {
            let gmt = "GMT"@;
            if name == "timestamp.get_timestamp"@ {
                let of = local(text_or(args, 2, gmt), at);
                match stamp(of, text_or(args, 1, "%F %T"@)) {
                    Some(text) => Value::Str(text),
                    None => unknown,
                }
            } else {
                let of = local(text_or(args, 1, gmt), at);
                if name == "timestamp.get_date"@ {
                    Value::Str(date_text(of.year, of.month, of.day))
                } else if name == "timestamp.get_hour"@ {
                    Value::Int(of.second / 3600)
                } else if name == "timestamp.get_minute"@ {
                    Value::Int(of.second / 60 % 60)
                } else if name == "timestamp.get_day_of_week"@ {
                    // "[1, 7] representing the day of week starting with Sunday"
                    Value::Int(weekday(of) + 1)
                } else if name == "timestamp.get_week"@ {
                    Value::Int(week(of))
                } else {
                    unknown
                }
            }
        },
        _ => Value::Missing,
    }
}

/// The second that a text of the format `%F %T` shows on a clock, as seconds
/// since 1970-01-01 00:00:00 on that clock.
pub open spec fn shown(text: Text) -> Option<int> {
    if text.len() == 19 && digits_at(text, 0, 4) && text[4] == '-' && digits_at(text, 5, 2)
        && text[7] == '-' && digits_at(text, 8, 2) && text[10] == ' ' && digits_at(text, 11, 2)
        && text[13] == ':' && digits_at(text, 14, 2) && text[16] == ':' && digits_at(text, 17, 2) {
        let year = number_at(text, 0, 4) as int;
        let month = number_at(text, 5, 2) as int;
        let day = number_at(text, 8, 2) as int;
        let hour = number_at(text, 11, 2) as int;
        let minute = number_at(text, 14, 2) as int;
        let second = number_at(text, 17, 2) as int;
        if 1 <= month <= 12 && 1 <= day <= month_days(year, month) && hour < 24 && minute < 60
            && second < 60 {
            Some(day_number(year, month, day) * 86400 + 3600 * hour + 60 * minute + second)
        } else {
            None
        }
    } else {
        None
    }
}

/// `timestamp.as_unix_seconds`: "an integer representing the number of seconds
/// past a Unix epoch for the given timestamp string", of the format `%F %T` in a
/// zone that defaults to GMT. "No page says what `timestamp.as_unix_seconds`
/// gives for a text that is not a time" (profile, open `bad_time`).
pub open spec fn unix_seconds(q: Asked, args: Seq<Value>) -> Value {
    let zone = text_or(args, 1, "GMT"@);
    match shown(text_or(args, 0, Seq::empty())) {
        Some(wall) => match written_offset(zone) {
            Some(by) => Value::Int(wall - by),
            None => Value::Int(shown_at(zone, wall)),
        },
        None => (q.env.opened)("yaral:bad_time"@).value,
    }
}

/// The name under which a copy says which value of one `group` it has: the
/// fields it gathers, in their order. Two calls that gather the same fields are
/// one, and each other one is at its own element.
pub open spec fn group_key(call: Call) -> Seq<Text> {
    seq!["group()"@] + Seq::new(
        call.args@.len(),
        |i: int|
            match call.args@[i].value {
                Some(part) => match part.is {
                    Kind::Field(path) => path.of@ + seq!['.'] + named(steps_of(path)),
                    _ => Seq::empty(),
                },
                None => Seq::empty(),
            },
    )
}

/// Each of several values once, at its first place.
pub open spec fn distinct(values: Seq<Value>) -> Seq<Value>
    decreases values.len(),
{
    if values.len() == 0 {
        values
    } else {
        let before = distinct(values.drop_last());
        if before.contains(values.last()) {
            before
        } else {
            before.push(values.last())
        }
    }
}

/// The values of the fields of `group`, in the order written: "Group fields of a
/// similar type into a placeholder variable" (functions, group). "No page says
/// whether an event that has one value in two of the fields of `group` has it
/// twice" (profile, open `group_twice`).
pub open spec fn group_values(q: Asked, call: Call) -> Seq<Value> {
    let all = Seq::new(
        call.args@.len(),
        |i: int|
            match call.args@[i].value {
                Some(part) => match part.is {
                    Kind::Field(path) => whole(q, path),
                    _ => Seq::empty(),
                },
                None => Seq::empty(),
            },
    ).flatten();
    if crate::told::second(q.env, "yaral:group_twice"@) {
        distinct(all)
    } else {
        all
    }
}

/// `group(...)` in one copy of the event: the copy has one of the values, and
/// the empty text where there is none.
pub open spec fn group(q: Asked, call: Call) -> Value {
    let copy = seen(q, Seq::empty()).copy;
    let at = if copy.dom().contains(group_key(call)) {
        copy[group_key(call)] as int
    } else {
        0
    };
    let values = group_values(q, call);
    if 0 <= at < values.len() {
        values[at]
    } else {
        Value::Str(Seq::empty())
    }
}

/// A function whose row says `code`.
pub open spec fn coded(q: Asked, call: Call, args: Seq<Value>, unknown: Value) -> Value {
    let name = call.name@;
    if name == "re.capture"@ || name == "re.capture_all"@ {
        capture(
            argument(args, 0),
            text_or(args, 1, Seq::empty()),
            name == "re.capture_all"@,
            unknown,
        )
    } else if name == "re.replace"@ {
        replace(
            argument(args, 0),
            text_or(args, 1, Seq::empty()),
            text_or(args, 2, Seq::empty()),
            unknown,
        )
    } else if name == "group"@ {
        group(q, call)
    } else if name == "arrays.length"@ {
        // "Returns the number of repeated field elements."
        Value::Int(elements(item(args, 0)).len() as int)
    } else if name == "arrays.min"@ {
        smallest(args)
    } else if name == "arrays.join_string"@ {
        join(args)
    } else if name == "strings.trim"@ {
        trim(q, args, true, true)
    } else if name == "strings.ltrim"@ {
        trim(q, args, true, false)
    } else if name == "strings.rtrim"@ {
        trim(q, args, false, true)
    } else if name == "strings.coalesce"@ {
        coalesce(args)
    } else if name == "strings.concat"@ {
        concat(args)
    } else if name == "strings.split"@ {
        split_text(args)
    } else if name == "cast.as_string"@ {
        as_string(args)
    } else if name == "math.round"@ {
        math_round(q, args, unknown)
    } else if name == "timestamp.as_unix_seconds"@ {
        unix_seconds(q, args)
    } else if "timestamp.get_"@.is_prefix_of(name) {
        time_part(name, args, unknown)
    } else {
        unknown
    }
}

/// Whether a function is a test of one text in another, whose letter case a
/// search may ignore.
pub open spec fn tests_text(name: Text) -> bool {
    name == "strings.contains"@ || name == "strings.starts_with"@ || name == "strings.ends_with"@
        || name == "arrays.contains"@
}

/// A value with its texts folded as a search that ignores case folds them.
pub open spec fn folded(value: Value) -> Value {
    match value {
        Value::Str(text) => Value::Str(fold(Case::Simple, text)),
        Value::List(items) => Value::List(
            items.map_values(
                |v: Value|
                    match v {
                        Value::Str(text) => Value::Str(fold(Case::Simple, text)),
                        _ => v,
                    },
            ),
        ),
        _ => value,
    }
}

/// What a call gives, of the values of its arguments in the order written: a
/// function of arrays has the list of a repeated field, `missing` stands for
/// `*`, and a word of a metric is its text. `unknown` is the answer where the
/// call has no meaning here. "You can use the nocase modifier after strings"
/// (functions, re.regex); after another function it has no meaning here.
pub open spec fn call_value(q: Asked, call: Call, args: Seq<Value>, unknown: Value) -> Value {
    let name = call.name@;
    if name == "re.regex"@ && args.len() == 2 {
        let pattern = text_or(args, 1, Seq::empty());
        match defined(name) {
            Some(Defined::Test(row)) => if call.nocase || search_ignores(q) {
                Value::Bool(found_in(pattern, argument(args, 0), letter_case(q, call.nocase)))
            } else {
                let subject = match argument(args, 0) {
                    Value::Str(text) => Value::Str(text),
                    other => other,
                };
                Value::Bool(
                    row_truth(q.env, q.own, q.now, row, seq![subject, args[1]]) == Truth::True,
                )
            },
            _ => unknown,
        }
    } else if call.nocase {
        unknown
    } else {
        match defined(name) {
            Some(Defined::Value(row)) => row_value(q.env, q.own, q.now, row, args),
            Some(Defined::Test(row)) => {
                let given = if search_ignores(q) && tests_text(name) {
                    args.map_values(|v: Value| folded(v))
                } else {
                    args
                };
                Value::Bool(row_truth(q.env, q.own, q.now, row, given) == Truth::True)
            },
            Some(Defined::Vendor) => (q.said)(name, args),
            Some(Defined::Here) => coded(q, call, args, unknown),
            _ => unknown,
        }
    }
}

} // verus!
