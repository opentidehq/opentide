//! The checks of the Exabeam Query Language as exabeam-1.0 defines them: the
//! profiles, the findings and the tokens, the language codes, and the helpers
//! that read values (numbers, datetimes, IP addresses, RE2 patterns) and the
//! catalogue. The verdict parser that reads the text and reports them is
//! [`crate::verdict`] (#1612 moves the checks onto the tree), held to the
//! reference checker of opentidehq/specifications (`docs/engine/EXABEAM.md`).
//!
//! Offsets are bytes into the query. The reference checker counts characters;
//! the two agree on every ASCII query, and here a range never splits a
//! character.

use crate::catalog::{Catalog, ValueField};
use crate::codes;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

/// Which use the query is checked for (exabeam-1.0, "Profiles").
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Profile {
    /// A correlation-rule sequence query: the filter only.
    Rule,
    /// A hunt search or a `.exabeam` file: the filter and the advanced operators.
    #[default]
    Search,
}

impl Profile {
    pub fn as_str(self) -> &'static str {
        match self {
            Profile::Rule => "rule",
            Profile::Search => "search",
        }
    }

    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "rule" => Some(Profile::Rule),
            "search" => Some(Profile::Search),
            _ => None,
        }
    }
}

/// One diagnostic, in bytes of the query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub code: &'static str,
    pub message: String,
    pub start: usize,
    pub end: usize,
}

/// One highlight token, in bytes of the query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub start: usize,
    pub end: usize,
    pub capture: &'static str,
}

/// What [`check`] found.
#[derive(Debug, Clone, Default)]
pub struct Checked {
    pub findings: Vec<Finding>,
    pub tokens: Vec<Token>,
    /// The query is in the advanced form (exabeam-1.0, "Profiles").
    pub advanced: bool,
    /// The byte span of each context table lookup, in source order.
    pub context_tables: Vec<(usize, usize)>,
}

/// Every code of the language (exabeam-1.0, "Diagnostics").
pub const LANGUAGE_CODES: [&str; 35] = [
    codes::EXABEAM_PARSE_ERROR,
    codes::EXABEAM_IMPLICIT_OPERATOR,
    codes::EXABEAM_NOT_EQUAL,
    codes::EXABEAM_BARE_WILDCARD,
    codes::EXABEAM_LEADING_SLASH,
    codes::EXABEAM_FREE_TEXT_SPECIAL,
    codes::EXABEAM_UNKNOWN_FUNCTION,
    codes::EXABEAM_FUNCTION_ARITY,
    codes::EXABEAM_REGEX,
    codes::EXABEAM_RANGE,
    codes::EXABEAM_IPV6_RANGE,
    codes::EXABEAM_TIME_EXACT,
    codes::EXABEAM_CONTEXT_TABLE_OR,
    codes::EXABEAM_CONTEXT_TABLE_LIMIT,
    codes::EXABEAM_ADVANCED_IN_RULE,
    codes::EXABEAM_KEYWORD_CASE,
    codes::EXABEAM_CLAUSE_ORDER,
    codes::EXABEAM_PIPE_LIMIT,
    codes::EXABEAM_RGX_EXTRACT_LIMIT,
    codes::EXABEAM_RESERVED_ALIAS,
    codes::EXABEAM_GROUP_BY_SELECT_STAR,
    codes::EXABEAM_GROUP_BY_COLUMN,
    codes::EXABEAM_FOREACH_CLAUSE,
    codes::EXABEAM_FOREACH_REFERENCE,
    codes::EXABEAM_FOREACH_POSITION,
    codes::EXABEAM_MIXED_BOOLEAN,
    codes::EXABEAM_IMPLICIT_AND,
    codes::EXABEAM_SINGLE_GROUP,
    codes::EXABEAM_PIPE_MISUSE,
    codes::EXABEAM_WILDCARD_IN_PHRASE,
    codes::EXABEAM_UNQUOTED_VALUE,
    codes::EXABEAM_LEGACY_REGEX,
    codes::EXABEAM_UNKNOWN_FIELD,
    codes::EXABEAM_STRING_FIELD_NUMBER,
    codes::EXABEAM_UNKNOWN_VALUE,
];

/// The names of the filter functions and what each takes.
pub(crate) fn filter_function(upper: &str) -> Option<bool> {
    // `Some(true)`: a regular expression; `Some(false)`: a wildcard pattern.
    match upper {
        "RGX" | "RGXI" => Some(true),
        "WLD" | "WLDI" => Some(false),
        _ => None,
    }
}

pub(crate) const AGGREGATES: [&str; 5] = ["COUNT", "MIN", "MAX", "SUM", "AVG"];
/// Time fields take a range only (exabeam-1.0, "Filter semantics").
pub const TIME_FIELDS: [&str; 4] = ["approxlogtime", "ingest_time", "time", "raw_log_time"];
pub const MAX_PIPES: usize = 5;
pub const MAX_RGX_EXTRACT: usize = 3;
pub const MAX_CONTEXT_TABLES: usize = 2;
/// The Search guide's reserved words (exabeam-1.0, "Reserved words"): none
/// of them may be an `AS` name.
pub const RESERVED: [&str; 97] = [
    "abort",
    "all",
    "and",
    "any",
    "array",
    "as",
    "asc",
    "assert_rows_modified",
    "at",
    "between",
    "by",
    "case",
    "cast",
    "collate",
    "contains",
    "create",
    "cross",
    "cube",
    "current",
    "default",
    "define",
    "desc",
    "distinct",
    "else",
    "end",
    "enum",
    "escape",
    "except",
    "exclude",
    "exists",
    "extract",
    "false",
    "fetch",
    "following",
    "for",
    "from",
    "full",
    "group",
    "grouping",
    "groups",
    "hash",
    "having",
    "if",
    "ignore",
    "in",
    "inner",
    "intersect",
    "interval",
    "into",
    "is",
    "join",
    "lateral",
    "left",
    "like",
    "limit",
    "lookup",
    "merge",
    "natural",
    "new",
    "no",
    "not",
    "null",
    "nulls",
    "of",
    "offset",
    "on",
    "or",
    "order",
    "outer",
    "over",
    "partition",
    "preceding",
    "proto",
    "range",
    "recursive",
    "respect",
    "right",
    "rollup",
    "rows",
    "select",
    "set",
    "some",
    "struct",
    "tablesample",
    "then",
    "to",
    "treat",
    "true",
    "unbounded",
    "union",
    "unnest",
    "using",
    "when",
    "where",
    "window",
    "with",
    "within",
];

pub fn is_reserved(word: &str) -> bool {
    RESERVED.contains(&word.to_lowercase().as_str())
}

/// Epoch milliseconds above this compare as this (the reference checker's cap).
const EPOCH_MS_CAP: i128 = 100_000_000_000_000_000_000_000_000_000_000_000_000;

/// A field name the catalogue is asked about once the whole query is read
/// (an `AS` name later in the query does not count).
pub(crate) struct FieldUse {
    pub(crate) name: String,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// A literal an `activity_type`, `subject` or `outcome` filter compares with,
/// checked once the whole query is read (the field may be an `AS` name).
pub(crate) struct ValueUse {
    pub(crate) field: ValueField,
    /// The name as written, for the `AS` lookup.
    pub(crate) name: String,
    /// The value, unescaped.
    pub(crate) value: String,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// Whether a keyword is written in one case: every letter upper case, or
/// every letter lower case, and at least one letter.
pub(crate) fn one_case(word: &str) -> bool {
    let cased: Vec<char> = word.chars().filter(|c| c.is_alphabetic()).collect();
    !cased.is_empty()
        && (cased.iter().all(|c| c.is_uppercase()) || cased.iter().all(|c| c.is_lowercase()))
}

pub(crate) fn is_time_field(field: &str) -> bool {
    TIME_FIELDS.contains(&field.to_lowercase().as_str())
}

/// Ten or more digits: epoch milliseconds on a time field.
pub(crate) fn is_epoch_ms(text: &str) -> bool {
    text.len() >= 10 && text.bytes().all(|b| b.is_ascii_digit())
}

/// Epoch milliseconds, capped as the reference checker caps them.
pub(crate) fn epoch_ms(text: &str) -> i128 {
    let digits = text.trim_start_matches('0');
    if digits.len() > 38 {
        return EPOCH_MS_CAP;
    }
    digits.parse::<i128>().unwrap_or(0).min(EPOCH_MS_CAP)
}

/// Days since 1970-01-01 of a proleptic Gregorian date (Howard Hinnant's
/// `days_from_civil`), as the reference checker computes it.
pub(crate) fn days_from_civil(y: i128, m: i128, d: i128) -> i128 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2).div_euclid(5) + d - 1;
    let doe = yoe * 365 + yoe.div_euclid(4) - yoe.div_euclid(100) + doy;
    era * 146_097 + doe - 719_468
}

/// A `YYYY-MM-DDThh:mm:ss[.sss][Z|±hh:mm]` datetime as epoch milliseconds
/// (no zone is UTC), or `None` when `text` is not one.
pub(crate) fn datetime_ms(text: &str) -> Option<i128> {
    if !is_datetime(text) {
        return None;
    }
    let num = |r: std::ops::Range<usize>| {
        text.get(r)
            .and_then(|digits| digits.parse::<i128>().ok())
            .unwrap_or(0)
    };
    let (y, mo, d, hh, mi, ss) = (
        num(0..4),
        num(5..7),
        num(8..10),
        num(11..13),
        num(14..16),
        num(17..19),
    );
    let mut i = 19;
    let mut millis = 0;
    if text.as_bytes().get(i) == Some(&b'.') {
        let digits: String = text
            .bytes()
            .skip(i + 1)
            .take_while(u8::is_ascii_digit)
            .map(char::from)
            .collect();
        i += 1 + digits.len();
        millis = format!("{digits:0<3}").parse::<i128>().unwrap_or(0);
    }
    let offset = match text.as_bytes().get(i) {
        Some(sign @ (b'+' | b'-')) => {
            let minutes = num(i + 1..i + 3) * 60 + num(i + 4..i + 6);
            if *sign == b'-' { -minutes } else { minutes }
        }
        _ => 0,
    };
    Some(((((days_from_civil(y, mo, d) * 24 + hh) * 60 + mi - offset) * 60) + ss) * 1000 + millis)
}

/// `YYYY-MM-DDThh:mm:ss[.sss][Z|±hh:mm]` as the whole text.
pub(crate) fn is_datetime(text: &str) -> bool {
    let b = text.as_bytes();
    let digits =
        |r: std::ops::Range<usize>| b.get(r).is_some_and(|s| s.iter().all(u8::is_ascii_digit));
    if b.len() < 19
        || !digits(0..4)
        || b[4] != b'-'
        || !digits(5..7)
        || b[7] != b'-'
        || !digits(8..10)
        || b[10] != b'T'
        || !digits(11..13)
        || b[13] != b':'
        || !digits(14..16)
        || b[16] != b':'
        || !digits(17..19)
    {
        return false;
    }
    let mut i = 19;
    if b.get(i) == Some(&b'.') {
        let start = i + 1;
        let mut j = start;
        while j < b.len() && b[j].is_ascii_digit() {
            j += 1;
        }
        if j == start || j - start > 3 {
            return false;
        }
        i = j;
    }
    match b.get(i) {
        None => true,
        Some(b'Z') => i + 1 == b.len(),
        Some(b'+' | b'-') => {
            b.len() == i + 6 && digits(i + 1..i + 3) && b[i + 3] == b':' && digits(i + 4..i + 6)
        }
        _ => false,
    }
}

/// An IP address: an IPv4 or IPv6 address, an IPv6 one with an optional,
/// non-empty `%scope`.
pub fn parse_ip(text: &str) -> Option<IpAddr> {
    if let Ok(v4) = text.parse::<Ipv4Addr>() {
        return Some(IpAddr::V4(v4));
    }
    let (addr, scope) = match text.split_once('%') {
        Some((a, s)) => (a, Some(s)),
        None => (text, None),
    };
    if scope.is_some_and(|s| s.is_empty() || s.contains('%')) {
        return None;
    }
    addr.parse::<Ipv6Addr>().ok().map(IpAddr::V6)
}

/// A query string's value: `\"`, `\'`, `` \` `` and `\\` lose their
/// backslash; other escapes stay as written.
pub fn unescape(body: &str) -> String {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\'
            && let Some(&next) = chars.peek()
            && "\"'`\\".contains(next)
        {
            out.push(next);
            chars.next();
            continue;
        }
        out.push(c);
    }
    out
}

/// Whether `text` has `target` at a position not right after a backslash.
pub(crate) fn unescaped(text: &str, target: impl Fn(char) -> bool) -> bool {
    let mut previous = None;
    for c in text.chars() {
        if target(c) && previous != Some('\\') {
            return true;
        }
        previous = Some(c);
    }
    false
}

/// Why RE2 refuses `pattern`, or `None` (exabeam-1.0: RGX patterns are RE2).
/// The refusals RE2 adds to a regular-expression syntax come first, with the
/// reference checker's tests; then the `regex` crate's parser, whose syntax
/// is RE2's.
pub fn re2_refusal(pattern: &str) -> Option<String> {
    // Look-around, atomic groups and possessive quantifiers are refused by
    // `re2_rewrite`, outside character classes only: `[a?+]` and `[(?=]`
    // are sets of literals.
    let rewritten = match re2_rewrite(pattern) {
        Ok(p) => p,
        Err(why) => return Some(why.to_string()),
    };
    // `re2_rewrite` holds the depth to RE2's limit; the `regex` crate's own
    // limit (250) would refuse what RE2 takes.
    match regex_syntax::ParserBuilder::new()
        .nest_limit(4 * RE2_MAX_DEPTH)
        .build()
        .parse(&rewritten)
    {
        Ok(_) => None,
        Err(err) => Some(re2_message(&err)),
    }
}

/// RE2's largest repetition count.
const RE2_MAX_REPEAT: u32 = 1000;
/// RE2's deepest nesting of groups.
const RE2_MAX_DEPTH: u32 = 1000;
/// RE2's ASCII classes, `[[:alpha:]]`.
const POSIX_CLASSES: [&str; 14] = [
    "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print", "punct",
    "space", "upper", "word", "xdigit",
];

/// Why RE2 refuses a pattern, before the `regex` crate's parser reads it
/// ([`re2_rewrite`]). The text is the reference checker's.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Re2Refusal {
    /// A backslash ends the pattern.
    TrailingBackslash,
    /// `\Q` inside a character class.
    QuoteInClass,
    /// `\1` and the like: RE2 has no back-references.
    BackReference,
    /// `\p{`, `\x{` without its `}`.
    MissingBrace,
    /// `[[:name:]]` with a name RE2 does not have.
    PosixClass(String),
    /// `a*+`.
    PossessiveQuantifier,
    /// A repetition of a repetition: the operator that repeats it.
    BadRepetition(char),
    /// A count above [`RE2_MAX_REPEAT`].
    RepetitionTooLarge,
    /// `(?=`, `(?!`, `(?<=`, `(?<!`.
    LookAround,
    /// `(?>`.
    AtomicGroup,
    /// A capture group name RE2 does not take.
    GroupName(String),
    /// A capture group name used twice.
    DuplicateGroupName(String),
    /// Groups nested deeper than [`RE2_MAX_DEPTH`].
    TooDeep,
    /// A flag other than `i`, `m`, `s`, `U`.
    Flag(char),
}

impl std::fmt::Display for Re2Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TrailingBackslash => f.write_str("trailing backslash at end of expression"),
            Self::QuoteInClass => f.write_str("\\Q is not an escape inside a class"),
            Self::BackReference => f.write_str("back-references are not RE2"),
            Self::MissingBrace => f.write_str("missing } in an escape"),
            Self::PosixClass(name) => write!(f, "[:{name}:] is not an RE2 character class"),
            Self::PossessiveQuantifier => f.write_str("possessive quantifiers are not RE2"),
            Self::BadRepetition(operator) => write!(f, "bad repetition operator: {operator}"),
            Self::RepetitionTooLarge => write!(
                f,
                "bad repetition operator: counts are at most {RE2_MAX_REPEAT}"
            ),
            Self::LookAround => f.write_str("look-around is not RE2"),
            Self::AtomicGroup => f.write_str("atomic groups are not RE2"),
            Self::GroupName(name) => write!(f, "invalid capture group name `{name}`"),
            Self::DuplicateGroupName(name) => {
                write!(f, "duplicate capture group name `{name}`")
            }
            Self::TooDeep => write!(f, "nesting deeper than {RE2_MAX_DEPTH}"),
            Self::Flag(flag) => write!(f, "invalid named capture or flag: {flag}"),
        }
    }
}

/// `pattern` as the `regex` crate's parser reads the same RE2 syntax, or why
/// RE2 refuses it. The two syntaxes differ where RE2 is looser or stricter:
///
/// - a `{` that does not open `{n}`, `{n,}` or `{n,m}` is a literal in RE2;
/// - a backslash before any ASCII character that is not a letter, digit or
///   `_` escapes it in RE2 (`\ `, `\'`);
/// - `\Q…\E` quotes its text in RE2;
/// - RE2 refuses a repetition of a repetition (`a**`, `a{2}{3}`), a count
///   above 1000, and a flag other than `i`, `m`, `s`, `U`.
fn re2_rewrite(pattern: &str) -> Result<String, Re2Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len() + 8);
    let mut i = 0;
    let mut class_depth = 0usize;
    // The last item was a repetition operator (`*`, `+`, `?`, `{n,m}`).
    let mut repeated = false;
    let mut depth = 0u32;
    let mut names: Vec<String> = Vec::new();
    let escape = |c: char, out: &mut String| out.push_str(&format!("\\x{{{:X}}}", c as u32));
    while i < chars.len() {
        let c = chars[i];
        if c == '\\' {
            let Some(&next) = chars.get(i + 1) else {
                return Err(Re2Refusal::TrailingBackslash);
            };
            if next == 'Q' && class_depth > 0 {
                return Err(Re2Refusal::QuoteInClass);
            }
            if next.is_ascii_digit() {
                // RE2: `\0`, and `\1`-`\7` before another octal digit, are octal
                // (up to three digits); any other digit is a back-reference.
                let octal = |j: usize| chars.get(j).is_some_and(|c| ('0'..='7').contains(c));
                if next == '0' || (next <= '7' && octal(i + 2)) {
                    let mut j = i + 2;
                    while j < i + 4 && octal(j) {
                        j += 1;
                    }
                    let digits: String = chars[i + 1..j].iter().collect();
                    let code = u32::from_str_radix(&digits, 8).unwrap_or(0);
                    out.push_str(&format!("\\x{{{code:X}}}"));
                    i = j;
                    repeated = false;
                    continue;
                }
                return Err(Re2Refusal::BackReference);
            }
            if next == 'Q' {
                // `\Q…\E` (or to the end): every character is literal.
                let mut j = i + 2;
                while j < chars.len() && !(chars[j] == '\\' && chars.get(j + 1) == Some(&'E')) {
                    escape(chars[j], &mut out);
                    j += 1;
                }
                i = (j + 2).min(chars.len());
                repeated = false;
                continue;
            }
            if matches!(next, 'p' | 'P' | 'x') && chars.get(i + 2) == Some(&'{') {
                // `\p{Greek}`, `\x{263a}`: the braces belong to the escape.
                let Some(close) = (i + 3..chars.len()).find(|&j| chars[j] == '}') else {
                    return Err(Re2Refusal::MissingBrace);
                };
                out.extend(&chars[i..=close]);
                i = close + 1;
                repeated = false;
                continue;
            }
            if next.is_ascii() && !next.is_ascii_alphanumeric() && next != '_' {
                escape(next, &mut out);
            } else {
                out.push(c);
                out.push(next);
            }
            i += 2;
            repeated = false;
            continue;
        }
        if class_depth > 0 {
            match c {
                '[' if chars.get(i + 1) == Some(&':') => {
                    // A POSIX class `[:alpha:]` inside a class.
                    if let Some(end) = (i + 2..chars.len().saturating_sub(1))
                        .find(|&j| chars[j] == ':' && chars[j + 1] == ']')
                    {
                        let name: String = chars[i + 2..end].iter().collect();
                        let name = name.strip_prefix('^').unwrap_or(&name);
                        if name.chars().all(|c| c.is_ascii_lowercase())
                            && !POSIX_CLASSES.contains(&name)
                        {
                            return Err(Re2Refusal::PosixClass(name.to_owned()));
                        }
                        out.extend(&chars[i..end + 2]);
                        i = end + 2;
                        continue;
                    }
                    out.push_str("\\[");
                }
                // A literal in RE2; nesting or a set operation (`&&`, `~~`)
                // for the `regex` crate.
                '[' | '&' | '~' => escape(c, &mut out),
                ']' => {
                    class_depth -= 1;
                    out.push(c);
                }
                _ => out.push(c),
            }
            i += 1;
            continue;
        }
        match c {
            '[' => {
                class_depth = 1;
                out.push(c);
                i += 1;
                // `[]` and `[^]` start with a literal `]`.
                if chars.get(i) == Some(&'^') {
                    out.push('^');
                    i += 1;
                }
                if chars.get(i) == Some(&']') {
                    out.push_str("\\]");
                    i += 1;
                }
                repeated = false;
                continue;
            }
            '*' | '+' | '?' => {
                if repeated {
                    if c == '+' {
                        return Err(Re2Refusal::PossessiveQuantifier);
                    }
                    return Err(Re2Refusal::BadRepetition(c));
                }
                out.push(c);
                i += 1;
                if chars.get(i) == Some(&'?') {
                    out.push('?');
                    i += 1;
                }
                repeated = true;
                continue;
            }
            '{' => {
                if let Some((end, low, high)) = repetition_at(&chars, i) {
                    if repeated {
                        return Err(Re2Refusal::BadRepetition('{'));
                    }
                    if low > RE2_MAX_REPEAT || high.is_some_and(|h| h > RE2_MAX_REPEAT) {
                        return Err(Re2Refusal::RepetitionTooLarge);
                    }
                    out.extend(&chars[i..end]);
                    i = end;
                    if chars.get(i) == Some(&'?') {
                        out.push('?');
                        i += 1;
                    }
                    repeated = true;
                    continue;
                }
                out.push_str("\\{");
            }
            // Literals in RE2 outside a class.
            ']' | '}' => escape(c, &mut out),
            '(' if chars.get(i + 1) == Some(&'?') => {
                let after: String = chars[i + 2..chars.len().min(i + 4)].iter().collect();
                if after.starts_with(['=', '!']) || after == "<=" || after == "<!" {
                    return Err(Re2Refusal::LookAround);
                }
                if after.starts_with('>') {
                    return Err(Re2Refusal::AtomicGroup);
                }
                if after.starts_with('<') || after == "P<" {
                    // A named group: RE2 takes `[A-Za-z0-9_]+`, once each; the
                    // `regex` crate wants a letter or `_` first, so it gets `n_`.
                    let start = i + if after.starts_with('<') { 3 } else { 4 };
                    let close = (start..chars.len()).find(|&j| chars[j] == '>');
                    let name: String =
                        close.map_or(String::new(), |c| chars[start..c].iter().collect());
                    if name.is_empty()
                        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    {
                        return Err(Re2Refusal::GroupName(name));
                    }
                    if names.contains(&name) {
                        return Err(Re2Refusal::DuplicateGroupName(name));
                    }
                    out.push_str(&format!("(?P<n_{name}>"));
                    names.push(name);
                    depth += 1;
                    if depth > RE2_MAX_DEPTH {
                        return Err(Re2Refusal::TooDeep);
                    }
                    i = close.map_or(chars.len(), |c| c + 1);
                    repeated = false;
                    continue;
                }
                // Flags: `(?i)`, `(?i-s:`; names and groups pass through.
                let mut j = i + 2;
                while j < chars.len() && (chars[j].is_ascii_alphabetic() || chars[j] == '-') {
                    j += 1;
                }
                if j > i + 2
                    && matches!(chars.get(j), Some(':' | ')'))
                    && chars[i + 2] != 'P'
                    && let Some(bad) = chars[i + 2..j]
                        .iter()
                        .find(|f| !matches!(f, 'i' | 'm' | 's' | 'U' | '-'))
                {
                    return Err(Re2Refusal::Flag(*bad));
                }
                if chars.get(j) == Some(&')') {
                    // `(?i)`: flags from here on, not a group.
                    out.extend(&chars[i..=j]);
                    i = j + 1;
                    repeated = false;
                    continue;
                }
                depth += 1;
                if depth > RE2_MAX_DEPTH {
                    return Err(Re2Refusal::TooDeep);
                }
                out.push(c);
            }
            '(' => {
                depth += 1;
                if depth > RE2_MAX_DEPTH {
                    return Err(Re2Refusal::TooDeep);
                }
                out.push(c);
            }
            ')' => {
                depth = depth.saturating_sub(1);
                out.push(c);
            }
            _ => out.push(c),
        }
        repeated = false;
        i += 1;
    }
    Ok(out)
}

/// `{n}`, `{n,}` or `{n,m}` at `at`: the index after `}` and the counts.
fn repetition_at(chars: &[char], at: usize) -> Option<(usize, u32, Option<u32>)> {
    let mut i = at + 1;
    let digits = |i: &mut usize| -> Option<u32> {
        let start = *i;
        while *i < chars.len() && chars[*i].is_ascii_digit() {
            *i += 1;
        }
        (*i > start).then(|| {
            chars[start..*i]
                .iter()
                .collect::<String>()
                .parse()
                .unwrap_or(u32::MAX)
        })
    };
    let low = digits(&mut i)?;
    let high = match chars.get(i)? {
        '}' => Some(low),
        ',' => {
            i += 1;
            if chars.get(i) == Some(&'}') {
                None
            } else {
                Some(digits(&mut i)?)
            }
        }
        _ => return None,
    };
    if chars.get(i) != Some(&'}') {
        return None;
    }
    Some((i + 1, low, high))
}

/// The parser's error on one line: its kind, without the pattern it repeats.
fn re2_message(err: &regex_syntax::Error) -> String {
    match err {
        regex_syntax::Error::Parse(e) => e.kind().to_string(),
        regex_syntax::Error::Translate(e) => e.kind().to_string(),
        other => other.to_string(),
    }
}

/// The Exabeam form of a function other SIEMs have (exabeam-1.0: "The engine
/// names the Exabeam form in the diagnostic").
pub(crate) fn foreign_hint(upper: &str) -> Option<&'static str> {
    Some(match upper {
        "CONTAINS" => "Exabeam writes contains as WLD(\"*x*\")",
        "STARTSWITH" | "SW" => "Exabeam writes startswith as RGX(\"^x\")",
        "ENDSWITH" | "EW" => "Exabeam writes endswith as RGX(\"x$\")",
        "CIDR" => "Exabeam writes a CIDR block as field:[a.b.c.d/n]",
        "EXISTS" => "Exabeam writes exists as NOT field:null",
        "WC" | "LIKE" | "MATCH" => "Exabeam writes a wildcard match as WLD(\"…\")",
        "REGEX" => "Exabeam writes a regular expression as RGX(\"…\")",
        "IN" => "Exabeam writes a list as field:(\"a\", \"b\")",
        _ => return None,
    })
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Bound {
    Open,
    Number(f64),
    /// An instant, in epoch milliseconds.
    Datetime(i128),
    Ip(IpAddr),
}

/// The IP version of a valid `address/prefix`, host bits allowed, or `None`.
pub(crate) fn cidr_version(net: &str) -> Option<u8> {
    let (addr, prefix) = net.split_once('/')?;
    let prefix: u32 = prefix.parse().ok()?;
    if let Ok(_v4) = addr.parse::<Ipv4Addr>() {
        return (prefix <= 32).then_some(4);
    }
    if let Ok(_v6) = addr.parse::<Ipv6Addr>() {
        return (prefix <= 128).then_some(6);
    }
    None
}

/// The most activity types of one subject a message lists.
const LISTED_ACTIVITY_TYPES: usize = 8;

/// The message of `exabeam_unknown_value`: a near miss when there is one;
/// otherwise the activity types of the value's subject, or the outcomes.
pub(crate) fn unknown_value_message(catalog: &Catalog, field: ValueField, value: &str) -> String {
    let head = format!(
        "`{value}` is not {} of Exabeam's Common Information Model",
        field.noun()
    );
    if let Some(near) = catalog.suggest_value(field, value) {
        return format!("{head}; did you mean `{near}`? A tenant's parsers may still emit it");
    }
    // The likeliest mix-up: a subject written as an activity type, or the reverse.
    if field == ValueField::Subject
        && let Some(activity) = catalog.activity_type(value)
    {
        return format!(
            "{head}; `{}` is an activity type of the subject `{}`: write \
             `activity_type:\"{}\"`, or `subject:\"{}\"`",
            activity.name, activity.subject, activity.name, activity.subject
        );
    }
    let as_subject = (field == ValueField::ActivityType && !value.contains('-'))
        .then(|| catalog.subject(value))
        .flatten();
    let known = match (field, as_subject) {
        (ValueField::ActivityType, Some(subject)) => {
            catalog.activity_types_of_subject(&subject.name)
        }
        (ValueField::ActivityType, None) => catalog.activity_types_of(value),
        (ValueField::Outcome, _) => catalog.values(ValueField::Outcome),
        (ValueField::Subject, _) => Vec::new(),
    };
    if known.is_empty() {
        return format!("{head}; a tenant's parsers may still emit it");
    }
    let mut listed = known
        .iter()
        .take(LISTED_ACTIVITY_TYPES)
        .map(|v| format!("`{v}`"))
        .collect::<Vec<_>>()
        .join(", ");
    if known.len() > LISTED_ACTIVITY_TYPES {
        listed.push_str(&format!(
            " and {} more",
            known.len() - LISTED_ACTIVITY_TYPES
        ));
    }
    if let Some(subject) = as_subject {
        return format!(
            "{head}; `{}` is a subject: write `subject:\"{}\"`, or one of its activity types, \
             {listed}",
            subject.name, subject.name
        );
    }
    let which = match field {
        // Every activity type's prefix is its subject: name it as the catalogue spells it.
        ValueField::ActivityType => {
            let subject = known
                .first()
                .and_then(|name| catalog.activity_type(name))
                .map_or("", |a| a.subject.as_str());
            format!("the `{subject}` activity types")
        }
        _ => "the outcomes".to_string(),
    };
    format!("{head}; {which} are {listed}. A tenant's parsers may still emit it")
}

/// Check `text` under `profile`: every finding and the highlight tokens.
pub fn check(text: &str, profile: Profile) -> Checked {
    crate::verdict::check(text, profile)
}

#[cfg(test)]
mod unit {
    use super::*;
    use crate::lexer::{
        bare_end, cidr_at, first_char, hyphen_word_end, is_number, starts_with_in, statement_alias,
        strip_prefix_ignore_case, trailing_limit,
    };

    #[test]
    fn numbers_and_datetimes() {
        assert!(is_number("12"));
        assert!(is_number("-1.5"));
        assert!(!is_number("1."));
        assert!(!is_number("1e3"));
        assert!(is_datetime("2026-11-01T00:00:00Z"));
        assert!(is_datetime("2026-11-01T00:00:00.123+01:00"));
        assert!(!is_datetime("2026-11-01"));
    }

    #[test]
    fn a_re2_refusal_names_its_variant_and_keeps_its_words() {
        let cases: [(&str, Re2Refusal, &str); 14] = [
            (
                "a\\",
                Re2Refusal::TrailingBackslash,
                "trailing backslash at end of expression",
            ),
            (
                "[\\Q]",
                Re2Refusal::QuoteInClass,
                "\\Q is not an escape inside a class",
            ),
            (
                r"(a)\1",
                Re2Refusal::BackReference,
                "back-references are not RE2",
            ),
            (
                r"\p{Greek",
                Re2Refusal::MissingBrace,
                "missing } in an escape",
            ),
            (
                "[[:nope:]]",
                Re2Refusal::PosixClass("nope".into()),
                "[:nope:] is not an RE2 character class",
            ),
            (
                "a++",
                Re2Refusal::PossessiveQuantifier,
                "possessive quantifiers are not RE2",
            ),
            (
                ".**",
                Re2Refusal::BadRepetition('*'),
                "bad repetition operator: *",
            ),
            (
                "a{2}{3}",
                Re2Refusal::BadRepetition('{'),
                "bad repetition operator: {",
            ),
            (
                "a{1001}",
                Re2Refusal::RepetitionTooLarge,
                "bad repetition operator: counts are at most 1000",
            ),
            (
                "foo(?=bar)",
                Re2Refusal::LookAround,
                "look-around is not RE2",
            ),
            (
                "(?>a)",
                Re2Refusal::AtomicGroup,
                "atomic groups are not RE2",
            ),
            (
                "(?P<a-b>x)",
                Re2Refusal::GroupName("a-b".into()),
                "invalid capture group name `a-b`",
            ),
            (
                "(?P<n>a)(?P<n>b)",
                Re2Refusal::DuplicateGroupName("n".into()),
                "duplicate capture group name `n`",
            ),
            (
                "(?x)a b",
                Re2Refusal::Flag('x'),
                "invalid named capture or flag: x",
            ),
        ];
        for (pattern, variant, words) in cases {
            let refusal = re2_rewrite(pattern).unwrap_err();
            assert_eq!(refusal, variant, "{pattern}");
            assert_eq!(refusal.to_string(), words, "{pattern}");
            assert_eq!(re2_refusal(pattern).as_deref(), Some(words), "{pattern}");
        }
        let deep = "(".repeat(1001);
        assert_eq!(re2_rewrite(&deep).unwrap_err(), Re2Refusal::TooDeep);
        assert_eq!(Re2Refusal::TooDeep.to_string(), "nesting deeper than 1000");
    }

    #[test]
    fn re2_refusals() {
        assert!(re2_refusal("^a+b$").is_none());
        assert!(re2_refusal("(?i)admin").is_none());
        assert!(re2_refusal(r"(a)\1").is_some());
        assert!(re2_refusal(r"\\1").is_none());
        assert!(re2_refusal("foo(?=bar)").is_some());
        assert!(re2_refusal("(?>a)").is_some());
        assert!(re2_refusal("a++").is_some());
        assert!(re2_refusal("[a-").is_some());
        // RE2 reads these as literals or escapes; the `regex` crate would not.
        assert!(re2_refusal("a{2,").is_none());
        assert!(re2_refusal("${?input}?").is_none());
        assert!(re2_refusal(r"({\d}){2,}").is_none());
        assert!(re2_refusal(r".*\ .*").is_none());
        assert!(re2_refusal(r"[a[b]").is_none());
        assert!(re2_refusal(r"[&&]").is_none());
        assert!(re2_refusal(r"\Q.*\E+").is_none());
        assert!(re2_refusal("a]").is_none());
        // ... and refuses what the `regex` crate takes.
        assert!(re2_refusal(".**").is_some());
        assert!(re2_refusal("a{2}{3}").is_some());
        assert!(re2_refusal("a{1001}").is_some());
        assert!(re2_refusal("(?x)a b").is_some());
        assert!(re2_refusal("a*?").is_none());
        assert!(re2_refusal("(?i)a").is_none());
        assert!(re2_refusal("(?P<n>a)").is_none());
        assert!(re2_refusal("[[:alpha:]]").is_none());
        // The spec review's cases (exabeam-1.0, `exabeam_regex`).
        for ok in [
            r"\pL+",
            r"\p{Greek}",
            r"end\z",
            r"\x{263a}",
            "(?<n>a)",
            "[a?+]",
            "[*+]",
            "[(?=]",
            "a(?i)b",
            "(?U)a+",
            "a$?",
            "^*a",
            r"\b+",
            r"\0",
            r"\012",
            r"\12",
            r"[\01]",
            "[[:^alpha:]]",
            "(?P<1a>x)",
            "(?i:(a))",
        ] {
            assert!(re2_refusal(ok).is_none(), "{ok}: {:?}", re2_refusal(ok));
        }
        for bad in [
            r"end\Z",
            "a{2,1001}",
            "a*+",
            "a{2}+",
            "(?P=n)",
            "(?#note)a",
            "a\\\u{a0}b",
            r"\1",
            r"\18",
            r"\8",
            r"[\1]",
            "[[:foo:]]",
            "(?P<a.b>x)",
            "(?<n>a)(?<n>b)",
            r"[\Q]\E]",
        ] {
            assert!(re2_refusal(bad).is_some(), "{bad}");
        }
    }

    #[test]
    fn ip_addresses() {
        assert!(parse_ip("10.0.0.1").is_some());
        assert!(parse_ip("fe80::1%eth0").is_some());
        assert!(parse_ip("010.0.0.1").is_none());
        assert_eq!(cidr_version("10.0.0.0/8"), Some(4));
        assert_eq!(cidr_version("10.0.0.0/33"), None);
        assert_eq!(cidr_version("fd00::/8"), Some(6));
    }
    /// #1946: the checker's text helpers among multi-byte text.
    #[test]
    fn helpers_read_multi_byte_text() {
        assert_eq!(strip_prefix_ignore_case("LiMité", "limit"), Some("é"));
        assert_eq!(strip_prefix_ignore_case("é", "in"), None);
        assert_eq!(strip_prefix_ignore_case("😀", "limit"), None);
        assert_eq!(first_char("😀é"), "😀");
        assert_eq!(first_char(""), "");
        assert!(starts_with_in("IN (é)"));
        assert!(!starts_with_in("iné"));
        assert!(trailing_limit("limit 10 "));
        assert!(!trailing_limit("limit é"));
        assert!(!trailing_limit("limité 1"));
        assert!(statement_alias("AS t"));
        assert!(!statement_alias("as té"));
        assert!(statement_alias("as t LIMIT 5"));
        assert!(!statement_alias("as t limité"));
        assert!(!statement_alias("asé t"));
        assert_eq!(
            hyphen_word_end("é group-by x", "é ".len()),
            Some("é group-by".len())
        );
        assert_eq!(hyphen_word_end("order-byé", 0), None);
        assert_eq!(bare_end("é😀 x", 0), Some("é😀".len()));
        assert_eq!(
            cidr_at("é[ 10.0.0.0/8 ]", "é[".len()),
            Some(("é[ ".len(), "é[ 10.0.0.0/8".len()))
        );
        assert_eq!(datetime_ms("1970-01-01T00:00:01.5Z"), Some(1500));
    }
}
