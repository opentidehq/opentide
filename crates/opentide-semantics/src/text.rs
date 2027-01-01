//! Texts: letter case, patterns of a glob, words, digits and calendar dates.
//!
//! What this file names and does not define (`read_real`) is the trusted reader's of
//! `opentide-real`.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::breaks::uax29;
#[cfg(verus_keep_ghost)]
use crate::lucene::read_lucene;
#[cfg(verus_keep_ghost)]
use crate::number::is_finite;
#[cfg(verus_keep_ghost)]
use crate::pattern::{Found, all_matches, narrowest};
#[cfg(verus_keep_ghost)]
use crate::perl::{Flags, Pattern, read_perl};
#[cfg(verus_keep_ghost)]
use crate::unicode::{full_fold, simple_fold, unicode_digit, unicode_letter, unicode_space};
use crate::value::{Text, Value};
use crate::words::{Case, Dialect, Wildcards, WordPart};

verus! {

/// A letter from A to Z as the one from a to z.
pub open spec fn ascii_lower(c: char) -> char {
    if 'A' <= c && c <= 'Z' {
        (c as u32 + 32) as u8 as char
    } else {
        c
    }
}

/// A letter from a to z as the one from A to Z.
pub open spec fn ascii_upper(c: char) -> char {
    if 'a' <= c && c <= 'z' {
        (c as u32 - 32) as u8 as char
    } else {
        c
    }
}

/// "Letter case: as written; A–Z only; Unicode simple or full case folding."
pub open spec fn fold(case: Case, s: Text) -> Text {
    match case {
        Case::Exact => s,
        Case::Ascii => s.map_values(|c: char| ascii_lower(c)),
        Case::Simple => s.map_values(|c: char| simple_fold(c)),
        Case::Full => s.map_values(|c: char| full_fold(c)).flatten(),
    }
}

/// "The text starts with" the value.
pub open spec fn starts(s: Text, v: Text) -> bool {
    v.len() <= s.len() && s.take(v.len() as int) == v
}

/// "Ends with."
pub open spec fn ends(s: Text, v: Text) -> bool {
    v.len() <= s.len() && s.skip(s.len() - v.len()) == v
}

/// The first place from `from` on where the value occurs.
pub open spec fn find(s: Text, v: Text, from: nat) -> Option<nat>
    decreases s.len() + 1 - from,
{
    if from > s.len() {
        None
    } else if starts(s.skip(from as int), v) {
        Some(from)
    } else {
        find(s, v, from + 1)
    }
}

/// "Or contains the value."
pub open spec fn contains(s: Text, v: Text) -> bool {
    exists|at: int| 0 <= at <= s.len() && starts(#[trigger] s.skip(at), v)
}

/// Texts with a separator between them.
pub open spec fn joined(parts: Seq<Text>, by: Text) -> Text
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else if parts.len() == 1 {
        parts[0]
    } else {
        joined(parts.drop_last(), by) + by + parts.last()
    }
}

/// The parts of a text between a separator; the whole text for an empty one.
pub open spec fn split(s: Text, by: Text) -> Seq<Text>
    decreases s.len(),
{
    match find(s, by, 0) {
        Some(at) if by.len() > 0 && at + by.len() <= s.len() => seq![s.take(at as int)] + split(
            s.skip((at + by.len()) as int),
            by,
        ),
        _ => seq![s],
    }
}

/// The text with a value for each occurrence of another, or for the first.
pub open spec fn replaced(s: Text, what: Text, new: Text, first: bool) -> Text
    decreases s.len(),
{
    match find(s, what, 0) {
        Some(at) if what.len() > 0 && at + what.len() <= s.len() => {
            let rest = s.skip((at + what.len()) as int);
            s.take(at as int) + new + if first {
                rest
            } else {
                replaced(rest, what, new, first)
            }
        },
        _ => s,
    }
}

/// A part of a glob.
pub ghost enum Piece {
    /// "Any run."
    Run,
    /// "One character."
    One,
    /// These characters.
    Is(Text),
}

/// The characters that are wildcards: for any run, and for one character.
pub open spec fn wild(w: Wildcards) -> (char, Option<char>) {
    match w {
        Wildcards::StarMark => ('*', Some('?')),
        Wildcards::Star => ('*', None),
        Wildcards::Sql => ('%', Some('_')),
    }
}

/// The parts of a pattern: "`*` any run, `?` one character, `\` escapes" a
/// wildcard or itself, and is itself before anything else.
pub open spec fn pieces(p: Text, w: Wildcards, case: Case) -> Seq<Piece>
    decreases p.len(),
{
    let (run, single) = wild(w);
    if p.len() == 0 {
        Seq::empty()
    } else if p[0] == '\\' && p.len() > 1 && (p[1] == '\\' || p[1] == run || Some(p[1]) == single) {
        seq![Piece::Is(fold(case, seq![p[1]]))] + pieces(p.skip(2), w, case)
    } else {
        let first = if p[0] == run {
            Piece::Run
        } else if Some(p[0]) == single {
            Piece::One
        } else {
            Piece::Is(fold(case, seq![p[0]]))
        };
        seq![first] + pieces(p.skip(1), w, case)
    }
}

/// "The whole text matches the pattern."
pub open spec fn glob(s: Text, p: Seq<Piece>) -> bool
    decreases p.len(), s.len(),
{
    if p.len() == 0 {
        s.len() == 0
    } else {
        match p[0] {
            Piece::Run => glob(s, p.skip(1)) || (s.len() > 0 && glob(s.skip(1), p)),
            Piece::One => s.len() > 0 && glob(s.skip(1), p.skip(1)),
            Piece::Is(c) => starts(s, c) && glob(s.skip(c.len() as int), p.skip(1)),
        }
    }
}

/// A match of a regular expression.
pub ghost struct Match {
    /// Where it starts.
    pub start: nat,
    /// One past where it ends.
    pub end: nat,
    /// What each group holds, the whole match being the first.
    pub groups: Seq<Option<Text>>,
    /// The names of those that have one, with their numbers.
    pub names: Seq<(Text, nat)>,
}

/// Which matches of a pattern are asked for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Asks {
    /// Whether there is one, "anywhere".
    Part,
    /// Whether there is one of "the whole text".
    Whole,
    /// Every one, and not what a group holds.
    Every,
    /// The first, with its groups.
    First,
    /// Every one, with its groups.
    Groups,
}

/// Whether a dialect has each of a pattern's flags.
pub open spec fn are_flags(dialect: Dialect, flags: Text) -> bool {
    forall|i: int|
        0 <= i < flags.len() ==> {
            let c = #[trigger] flags[i];
            c == 's' || (!(dialect is Lucene) && (c == 'm' || (c == 'x' && !(dialect is Re2
                || dialect is Kusto))))
        }
}

/// A pattern as its dialect reads it, `None` when it "is not read".
#[verifier::opaque_outside_module]
pub open spec fn read_pattern(
    dialect: Dialect,
    pattern: Text,
    flags: Text,
    case: Case,
    asks: Asks,
) -> Option<Pattern> {
    if case is Full || !are_flags(dialect, flags) {
        // "Under `full` no pattern is read."
        None
    } else if dialect is Lucene {
        match read_lucene(pattern, case) {
            Some(tree) => Some(Pattern { tree, groups: 0, names: Seq::empty() }),
            None => None,
        }
    } else if dialect is Oniguruma && (asks is Every || asks is Groups) {
        // "More than the first match in `oniguruma`."
        None
    } else {
        let f = Flags {
            case,
            dot: flags.contains('s'),
            lines: flags.contains('m'),
            spaced: flags.contains('x'),
            swapped: false,
        };
        match read_perl(dialect, pattern, f, asks is First || asks is Groups) {
            // "More than the first match, in `kusto`, of a pattern that can match
            // nothing."
            Some(of) if dialect is Kusto && (asks is Every || asks is Groups) && narrowest(of.tree)
                == 0 => None,
            read => read,
        }
    }
}

/// A match, with the text of each group.
pub open spec fn match_of(s: Text, found: Found, names: Seq<(Text, nat)>) -> Match {
    Match {
        start: found.start,
        end: found.end.at,
        groups: Seq::new(
            found.end.groups.len() + 1,
            |i: int|
                if i == 0 {
                    Some(s.subrange(found.start as int, found.end.at as int))
                } else {
                    match found.end.groups[i - 1] {
                        Some((from, to)) => Some(s.subrange(from as int, to as int)),
                        None => None,
                    }
                },
        ),
        names,
    }
}

/// The matches of a pattern in a text, `None` when it "is not read".
#[verifier::opaque_outside_module]
pub open spec fn regex_matches(
    dialect: Dialect,
    pattern: Text,
    flags: Text,
    case: Case,
    asks: Asks,
    s: Text,
) -> Option<Seq<Match>> {
    match read_pattern(dialect, pattern, flags, case, asks) {
        Some(of) => Some(
            all_matches(dialect, of.tree, s, of.groups, asks is Whole).map_values(
                |found: Found| match_of(s, found, of.names),
            ),
        ),
        None => None,
    }
}

/// What stands for a match where a text has none: every group of the pattern,
/// and none that holds anything.
pub open spec fn no_match_of(
    dialect: Dialect,
    pattern: Text,
    flags: Text,
    case: Case,
    asks: Asks,
) -> Match {
    Match {
        start: 0,
        end: 0,
        groups: Seq::empty(),
        names: match read_pattern(dialect, pattern, flags, case, asks) {
            Some(of) => of.names,
            None => Seq::empty(),
        },
    }
}

/// Whether a character is one of `A-Z a-z 0-9`.
pub open spec fn ascii_word(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9')
}

/// Where the longest runs of such characters stand, from `at` on.
pub open spec fn stretches(s: Text, of: spec_fn(char) -> bool, at: nat) -> Seq<(nat, nat)>
    decreases s.len() - at,
{
    if at >= s.len() {
        Seq::empty()
    } else if of(s[at as int]) {
        let end = stretch_end(s, of, at + 1);
        if at < end && end <= s.len() {
            seq![(at, end)] + stretches(s, of, end)
        } else {
            Seq::empty()
        }
    } else {
        stretches(s, of, at + 1)
    }
}

/// Where the run that holds the character before `at` ends.
pub open spec fn stretch_end(s: Text, of: spec_fn(char) -> bool, at: nat) -> nat
    decreases s.len() - at,
{
    if at >= s.len() || !of(s[at as int]) {
        at
    } else {
        stretch_end(s, of, at + 1)
    }
}

/// "`tokenizer` says what a word is", or one the module defines, "as a `pcre`
/// pattern of one word": where the words of a text stand.
pub open spec fn words(own: Map<Text, Text>, tokenizer: Text, s: Text) -> Seq<(nat, nat)> {
    if own.contains_key(tokenizer) {
        match regex_matches(
            Dialect::Pcre,
            own[tokenizer],
            Seq::empty(),
            Case::Exact,
            Asks::Every,
            s,
        ) {
            // "Its successive matches that are not empty are the words."
            Some(found) => found.map_values(|m: Match| (m.start, m.end)).filter(
                |w: (nat, nat)| w.0 < w.1,
            ),
            None => Seq::empty(),
        }
    } else if tokenizer == "letters_digits"@ {
        stretches(s, |c: char| unicode_letter(c) || unicode_digit(c), 0)
    } else if tokenizer == "ascii"@ {
        stretches(s, |c: char| ascii_word(c), 0)
    } else if tokenizer == "letters_digits_underscore"@ {
        stretches(s, |c: char| unicode_letter(c) || unicode_digit(c) || c == '_', 0)
    } else if tokenizer == "not_space"@ {
        stretches(s, |c: char| !unicode_space(c), 0)
    } else {
        uax29(s)
    }
}

/// The words themselves.
pub open spec fn cut(s: Text, at: Seq<(nat, nat)>) -> Seq<Text> {
    at.map_values(|w: (nat, nat)| s.subrange(w.0 as int, w.1 as int))
}

/// "No word crosses" this place.
pub open spec fn uncrossed(at: Seq<(nat, nat)>, place: nat) -> bool {
    forall|i: int| 0 <= i < at.len() ==> !((#[trigger] at[i]).0 < place && place < at[i].1)
}

/// The words between two places, counted from the first.
pub open spec fn inside(at: Seq<(nat, nat)>, start: nat, end: nat) -> Seq<(int, int)> {
    at.filter(|w: (nat, nat)| start <= w.0 && w.1 <= end).map_values(
        |w: (nat, nat)| (w.0 - start, w.1 - start),
    )
}

/// "`part` of the value occurs in the text, both cut into words by
/// `tokenizer`."
pub open spec fn has_word(
    own: Map<Text, Text>,
    tokenizer: Text,
    part: WordPart,
    s: Text,
    v: Text,
) -> bool {
    let (have, want) = (words(own, tokenizer, s), words(own, tokenizer, v));
    let (said, asked) = (cut(s, have), cut(v, want));
    match part {
        // "The value's words stand in a row, whatever separates them."
        WordPart::Phrase => want.len() > 0 && exists|i: int|
            0 <= i <= said.len() - asked.len() && #[trigger] said.subrange(i, i + asked.len())
                == asked,
        // "They all occur, in any order."
        WordPart::AllWords => want.len() > 0 && forall|i: int|
            0 <= i < asked.len() ==> said.contains(#[trigger] asked[i]),
        // "The value occurs as written […], no word of the text crosses either
        // of its ends, and the text is cut there into the same words as the
        // value alone."
        _ => v.len() > 0 && exists|at: int|
            0 <= at <= s.len() - v.len() && #[trigger] starts(s.skip(at), v) && {
                let end = (at + v.len()) as nat;
                &&& part is Suffix || uncrossed(have, at as nat)
                &&& part is Prefix || uncrossed(have, end)
                &&& part is Whole ==> inside(have, at as nat, end) == want.map_values(
                    |w: (nat, nat)| (w.0 as int, w.1 as int),
                )
            },
    }
}

/// The digit of a number below 10.
pub open spec fn digit(n: int) -> char {
    (48 + n) as u8 as char
}

/// A number's decimal digits.
pub open spec fn decimal(n: nat) -> Text
    decreases n,
{
    if n < 10 {
        seq![digit(n as int)]
    } else {
        decimal(n / 10).push(digit((n % 10) as int))
    }
}

/// An `int` as text: "its decimal digits".
pub open spec fn int_text(n: int) -> Text {
    if n < 0 {
        seq!['-'] + decimal((-n) as nat)
    } else {
        decimal(n as nat)
    }
}

/// The last so many digits of a number.
pub open spec fn last_digits(n: int, many: nat) -> Text
    decreases many,
{
    if many == 0 {
        Seq::empty()
    } else {
        last_digits(n / 10, (many - 1) as nat).push(digit(n % 10))
    }
}

/// How many digits stand at the start of a text.
pub open spec fn leading(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        1 + leading(s.skip(1))
    } else {
        0
    }
}

/// The number some digits write.
pub open spec fn digits_value(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        10 * digits_value(s.drop_last()) + (s.last() as nat - 48) as nat
    }
}

/// Without a sign at its start.
pub open spec fn unsigned(s: Text) -> Text {
    if s.len() > 0 && (s[0] == '+' || s[0] == '-') {
        s.skip(1)
    } else {
        s
    }
}

/// Nothing, or `e`, an optional sign and digits.
pub open spec fn is_exponent(s: Text) -> bool {
    s.len() == 0 || ((s[0] == 'e' || s[0] == 'E') && {
        let digits = unsigned(s.skip(1));
        digits.len() > 0 && leading(digits) == digits.len()
    })
}

/// "A text is a number when it is an optional sign, digits with an optional
/// point, and an optional exponent, and nothing else."
pub open spec fn is_number(s: Text) -> bool {
    let body = unsigned(s);
    let whole = leading(body);
    let rest = body.skip(whole as int);
    if rest.len() > 0 && rest[0] == '.' {
        let after = rest.skip(1);
        whole + leading(after) > 0 && is_exponent(after.skip(leading(after) as int))
    } else {
        whole > 0 && is_exponent(rest)
    }
}

/// The double nearest to the number a text writes; an infinity for one beyond
/// the greatest.
pub uninterp spec fn read_real(s: Text) -> u64;

/// Whether a number fits 64 bits with a sign.
pub open spec fn fits(n: int) -> bool {
    -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff
}

/// The number a text writes: an `int` when it is only a sign and digits, and
/// fits one. "A number beyond the greatest double is no number", so "a text
/// that writes one does not convert".
pub open spec fn read_number(s: Text) -> Option<Value> {
    let body = unsigned(s);
    let nearest = if is_finite(read_real(s)) {
        Some(Value::Real(read_real(s)))
    } else {
        None
    };
    if !is_number(s) {
        None
    } else if leading(body) == body.len() {
        let n = if s[0] == '-' {
            -(digits_value(body) as int)
        } else {
            digits_value(body) as int
        };
        if fits(n) {
            Some(Value::Int(n))
        } else {
            nearest
        }
    } else {
        nearest
    }
}

/// A second, in nanoseconds.
pub open spec fn second() -> int {
    1_000_000_000
}

/// A date and a time of day.
pub ghost struct Civil {
    /// The year.
    pub year: int,
    /// The month, from 1.
    pub month: int,
    /// The day of the month, from 1.
    pub day: int,
    /// The second of the day.
    pub second: int,
    /// The nanosecond of the second.
    pub nano: int,
}

/// The day of the epoch a date of the Gregorian calendar is, counted from
/// 1970-01-01. The year is counted from March, so that a leap day is its last.
pub open spec fn day_number(year: int, month: int, day: int) -> int {
    let y = if month <= 2 {
        year - 1
    } else {
        year
    };
    let since_march = (month + 9) % 12;
    365 * y + y / 4 - y / 100 + y / 400 + (153 * since_march + 2) / 5 + day - 1 - 719468
}

/// The date of a day of the epoch: the one whose [`day_number`] it is.
pub open spec fn date(days: int) -> (int, int, int) {
    let z = days + 719468;
    let era = z / 146097;
    let doe = z % 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 {
        mp + 3
    } else {
        mp - 9
    };
    (
        yoe + era * 400 + if month <= 2 {
            1int
        } else {
            0
        },
        month,
        day,
    )
}

/// The number two digits write.
pub open spec fn two_digits(tens: char, ones: char) -> Option<int> {
    if '0' <= tens <= '9' && '0' <= ones <= '9' {
        Some(10 * (tens as int - '0' as int) + (ones as int - '0' as int))
    } else {
        None
    }
}

/// "A fixed offset from UTC, written `+hh:mm` or `-hh:mm` with at most 23 hours
/// and 59 minutes", in seconds.
pub open spec fn fixed_offset(zone: Text) -> Option<int> {
    if zone.len() != 6 || (zone[0] != '+' && zone[0] != '-') || zone[3] != ':' {
        None
    } else {
        match (two_digits(zone[1], zone[2]), two_digits(zone[4], zone[5])) {
            (Some(hours), Some(minutes)) if hours < 24 && minutes < 60 => {
                let ahead = 3600 * hours + 60 * minutes;
                Some(
                    if zone[0] == '-' {
                        -ahead
                    } else {
                        ahead
                    },
                )
            },
            _ => None,
        }
    }
}

/// What a zone's clocks and calendar show at a time.
pub open spec fn civil(zone: Text, at: int) -> Civil {
    let wall = at / second() + crate::zone::ahead(zone, at / second());
    let (year, month, day) = date(wall / 86400);
    Civil { year, month, day, second: wall % 86400, nano: at % second() }
}

/// Without zeros at its end.
pub open spec fn no_trailing_zeros(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && s.last() == '0' {
        no_trailing_zeros(s.drop_last())
    } else {
        s
    }
}

/// "A time RFC 3339 in UTC without trailing zeros."
pub open spec fn time_text(at: int) -> Text {
    let c = civil("UTC"@, at);
    let fraction = no_trailing_zeros(last_digits(c.nano, 9));
    last_digits(c.year, 4) + "-"@ + last_digits(c.month, 2) + "-"@ + last_digits(c.day, 2) + "T"@
        + last_digits(c.second / 3600, 2) + ":"@ + last_digits(c.second / 60 % 60, 2) + ":"@
        + last_digits(c.second % 60, 2) + (if fraction.len() == 0 {
        Seq::empty()
    } else {
        "."@ + fraction
    }) + "Z"@
}

/// Whether `many` digits stand at a place of a text.
pub open spec fn digits_at(s: Text, at: int, many: nat) -> bool {
    at + many <= s.len() && forall|i: int|
        at <= i < at + many ==> '0' <= #[trigger] s[i] && s[i] <= '9'
}

/// The number they write.
pub open spec fn number_at(s: Text, at: int, many: nat) -> nat {
    digits_value(s.subrange(at, at + many))
}

/// How many days a month has.
pub open spec fn month_days(year: int, month: int) -> int {
    if month == 2 {
        if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// How far ahead of UTC a time's zone is, in minutes: `Z`, or a sign, hours
/// and minutes.
pub open spec fn read_zone(s: Text) -> Option<int> {
    if s.len() == 1 && (s[0] == 'Z' || s[0] == 'z') {
        Some(0)
    } else if s.len() == 6 && (s[0] == '+' || s[0] == '-') && digits_at(s, 1, 2) && s[3] == ':'
        && digits_at(s, 4, 2) && number_at(s, 1, 2) < 24 && number_at(s, 4, 2) < 60 {
        let ahead = 60 * number_at(s, 1, 2) + number_at(s, 4, 2);
        Some(
            if s[0] == '-' {
                -ahead
            } else {
                ahead as int
            },
        )
    } else {
        None
    }
}

/// The nanoseconds that one to nine digits after the point of a second write.
pub open spec fn read_fraction(digits: Text) -> nat
    decreases 9 - digits.len(),
{
    if digits.len() >= 9 {
        digits_value(digits)
    } else {
        read_fraction(digits.push('0'))
    }
}

/// The time an RFC 3339 text writes: a date, `T`, `t` or a space, a time of
/// day, at most nine digits of its second, and a zone. "The 60th second of a
/// leap second is no time."
pub open spec fn read_time(s: Text) -> Option<int> {
    let (year, month, day) = (number_at(s, 0, 4), number_at(s, 5, 2), number_at(s, 8, 2));
    let (hour, minute, sec) = (number_at(s, 11, 2), number_at(s, 14, 2), number_at(s, 17, 2));
    let many: nat = if s.len() > 19 && s[19] == '.' {
        leading(s.skip(20))
    } else {
        0
    };
    let zone: int = if s.len() > 19 && s[19] == '.' {
        20 + many as int
    } else {
        19
    };
    if s.len() < 20 || !digits_at(s, 0, 4) || s[4] != '-' || !digits_at(s, 5, 2) || s[7] != '-'
        || !digits_at(s, 8, 2) || !(s[10] == 'T' || s[10] == 't' || s[10] == ' ') || !digits_at(
        s,
        11,
        2,
    ) || s[13] != ':' || !digits_at(s, 14, 2) || s[16] != ':' || !digits_at(s, 17, 2) {
        None
    } else if !(1 <= month <= 12 && 1 <= day <= month_days(year as int, month as int) && hour < 24
        && minute < 60 && sec < 60) {
        None
    } else if s[19] == '.' && !(1 <= many <= 9) {
        None
    } else {
        match read_zone(s.skip(zone)) {
            None => None,
            Some(ahead) => {
                let nano = if many == 0 {
                    0
                } else {
                    read_fraction(s.subrange(20, 20 + many as int))
                };
                Some(
                    (day_number(year as int, month as int, day as int) * 86400 + hour * 3600 + (
                    minute - ahead) * 60 + sec) * second() + nano,
                )
            },
        }
    }
}

/// The units a duration is written in, the longest first.
pub open spec fn units() -> Seq<(Text, int)> {
    seq![
        ("d"@, 86400 * second()),
        ("h"@, 3600 * second()),
        ("m"@, 60 * second()),
        ("s"@, second()),
        ("ms"@, 1_000_000),
        ("us"@, 1_000),
        ("ns"@, 1),
    ]
}

/// So many nanoseconds in the units from the one at `i` on, none of 0.
pub open spec fn in_units(n: int, i: nat) -> Text
    decreases units().len() - i,
{
    if i >= units().len() {
        Seq::empty()
    } else {
        let (name, size) = units()[i as int];
        (if n / size == 0 {
            Seq::empty()
        } else {
            int_text(n / size) + name
        }) + in_units(n % size, i + 1)
    }
}

/// A duration as text: `1h30m`, `0s`.
pub open spec fn duration_text(n: int) -> Text {
    if n == 0 {
        "0s"@
    } else if n < 0 {
        "-"@ + in_units(-n, 0)
    } else {
        in_units(n, 0)
    }
}

/// The nanoseconds of a unit's name, `w` included.
pub open spec fn unit_size(s: Text) -> Option<int> {
    if s == "w"@ {
        Some(604800 * second())
    } else if exists|i: int| 0 <= i < units().len() && (#[trigger] units()[i]).0 == s {
        let i = choose|i: int| 0 <= i < units().len() && (#[trigger] units()[i]).0 == s;
        Some(units()[i].1)
    } else {
        None
    }
}

/// Where the letters at the start of a text end.
pub open spec fn letters(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && !('0' <= s[0] && s[0] <= '9') {
        1 + letters(s.skip(1))
    } else {
        0
    }
}

/// The sum of numbers with their units, one or more.
pub open spec fn read_units(s: Text) -> Option<int>
    decreases s.len(),
{
    let many = leading(s);
    if many == 0 || many > s.len() {
        None
    } else {
        let rest = s.skip(many as int);
        let name = letters(rest);
        if name == 0 || name > rest.len() {
            None
        } else {
            match unit_size(rest.take(name as int)) {
                None => None,
                Some(size) => {
                    let here = digits_value(s.take(many as int)) * size;
                    let after = rest.skip(name as int);
                    if after.len() == 0 {
                        Some(here)
                    } else {
                        match read_units(after) {
                            None => None,
                            Some(more) => Some(here + more),
                        }
                    }
                },
            }
        }
    }
}

/// "Durations are written `15m`, `1h30m`, `7d`", with a sign before a negative
/// one.
pub open spec fn read_duration(s: Text) -> Option<int> {
    if s.len() > 0 && s[0] == '-' {
        match read_units(s.skip(1)) {
            Some(n) => Some(-n),
            None => None,
        }
    } else {
        read_units(s)
    }
}

} // verus!
