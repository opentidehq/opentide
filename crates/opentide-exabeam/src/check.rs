//! The checks: every language code of exabeam-1.0, read off the one parse of
//! a query in one walk of its tree, which also hands each token to the
//! highlighting (#1612, ADR 0014 §5a, ADR 0017 §3.3).
//!
//! The tree reads a query as the specification's reference checker does
//! (`parser.rs`), and the checks report what that checker reports, in
//! its order, where it reports it: each node's checks as the walk enters it
//! or leaves it, each token's as the walk meets it, as the checker reported
//! them while reading. They stop at the first error, as it does. Then the
//! codes it reports once the query is read: the parse error, the context
//! lookups' limit, and the catalogue codes the reference checker cannot
//! report (`exabeam_unknown_field`, `exabeam_string_field_number`,
//! `exabeam_unknown_value`).
//!
//! Offsets are bytes into the query. The reference checker counts characters;
//! the two agree on every ASCII query, and here a range never splits a
//! character.

use crate::catalog::{Catalog, FieldKind, ValueField};
use crate::lexer::{cidr_at, is_number, span, tail};
use crate::parser::{CLAUSES, parse_memo};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{AnalyzeResult, Context, ast, codes, highlight, is_warning};
use opentide_core::{ByteSpan, Diagnostic, LineIndex};
use opentide_highlight::{HighlightSpec, tokens_in};
use opentide_parse::ast::AstNode;
use opentide_parse::walk_once;
#[cfg(verus_keep_ghost)]
use opentide_spec::{decimal, is_digit};
use rowan::NodeOrToken;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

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
fn filter_function(upper: &str) -> Option<bool> {
    // `Some(true)`: a regular expression; `Some(false)`: a wildcard pattern.
    match upper {
        "RGX" | "RGXI" => Some(true),
        "WLD" | "WLDI" => Some(false),
        _ => None,
    }
}

/// The aggregations the language has: a `SELECT` column that calls one reads a group of events, not one.
pub const AGGREGATES: [&str; 5] = ["COUNT", "MIN", "MAX", "SUM", "AVG"];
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

/// A field name the catalogue is asked about once the whole query is read
/// (an `AS` name later in the query does not count).
struct FieldUse {
    name: String,
    start: usize,
    end: usize,
}

/// A literal an `activity_type`, `subject` or `outcome` filter compares with,
/// checked once the whole query is read (the field may be an `AS` name).
struct ValueUse {
    field: ValueField,
    /// The name as written, for the `AS` lookup.
    name: String,
    /// The value, unescaped.
    value: String,
    start: usize,
    end: usize,
}

/// Whether a keyword is written in one case: every letter upper case, or
/// every letter lower case, and at least one letter.
fn one_case(word: &str) -> bool {
    let cased: Vec<char> = word.chars().filter(|c| c.is_alphabetic()).collect();
    !cased.is_empty()
        && (cased.iter().all(|c| c.is_uppercase()) || cased.iter().all(|c| c.is_lowercase()))
}

fn is_time_field(field: &str) -> bool {
    TIME_FIELDS.contains(&field.to_lowercase().as_str())
}

verus! {

/// Epoch milliseconds above this compare as this (the reference checker's cap).
pub(crate) const EPOCH_MS_CAP: i128 = 100_000_000_000_000_000_000_000_000_000_000_000_000;

/// `n`, or [`EPOCH_MS_CAP`] above it.
pub(crate) open spec fn capped(n: nat) -> int {
    if n > EPOCH_MS_CAP {
        EPOCH_MS_CAP as int
    } else {
        n as int
    }
}

/// Whether bytes `from..to` of `b` are all ASCII digits, inside `b`.
pub(crate) open spec fn digits_in(b: Seq<u8>, from: int, to: int) -> bool {
    to <= b.len() && forall|j: int| from <= j < to ==> is_digit(#[trigger] b[j])
}

/// Where the run of ASCII digits from byte `i` of `b` ends.
pub(crate) open spec fn run_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && is_digit(b[i]) {
        run_end(b, i + 1)
    } else {
        i
    }
}

/// Where a datetime's zone starts: past the `.` at byte 19 and the digits
/// after it, or 19 when byte 19 is no `.`.
pub(crate) open spec fn zone_at(b: Seq<u8>) -> int {
    if b.len() > 19 && b[19] == 46u8 {
        run_end(b, 20)
    } else {
        19
    }
}

/// `b` is a whole `YYYY-MM-DDThh:mm:ss[.sss][Z|±hh:mm]` datetime: the
/// digits and separators at their places, a `.` followed by 1 to 3 digits
/// or none, then `Z`, `+hh:mm`, `-hh:mm` or the end. The shape only, as the
/// reference checker reads it: no field is range-checked (#2603).
pub(crate) open spec fn datetime_shape(b: Seq<u8>) -> bool {
    let i = zone_at(b);
    &&& b.len() >= 19
    &&& digits_in(b, 0, 4) && b[4] == 45u8 && digits_in(b, 5, 7) && b[7] == 45u8
    &&& digits_in(b, 8, 10) && b[10] == 84u8 && digits_in(b, 11, 13) && b[13] == 58u8
    &&& digits_in(b, 14, 16) && b[16] == 58u8 && digits_in(b, 17, 19)
    &&& (b.len() > 19 && b[19] == 46u8 ==> 21 <= i <= 23)
    &&& (i == b.len() || (b[i] == 90u8 && i + 1 == b.len()) || ((b[i] == 43u8 || b[i] == 45u8)
        && b.len() == i + 6 && digits_in(b, i + 1, i + 3) && b[i + 3] == 58u8 && digits_in(
        b,
        i + 4,
        i + 6,
    )))
}

/// The number the digits at bytes `from..to` of `b` write.
pub(crate) open spec fn number(b: Seq<u8>, from: int, to: int) -> int {
    decimal(b.subrange(from, to)) as int
}

/// A datetime's milliseconds: its 1 to 3 fraction digits read as
/// thousandths (`.5` is 500), 0 with no fraction.
pub(crate) open spec fn millis(b: Seq<u8>) -> int {
    if b.len() > 19 && b[19] == 46u8 {
        let k = zone_at(b) - 20;
        number(b, 20, zone_at(b)) * (if k == 1 {
            100int
        } else if k == 2 {
            10int
        } else {
            1int
        })
    } else {
        0
    }
}

/// A datetime's zone offset in minutes east of UTC: `+hh:mm` and `-hh:mm`;
/// 0 for `Z` and for none.
pub(crate) open spec fn offset_minutes(b: Seq<u8>) -> int {
    let i = zone_at(b);
    if 0 <= i < b.len() && (b[i] == 43u8 || b[i] == 45u8) {
        let m = number(b, i + 1, i + 3) * 60 + number(b, i + 4, i + 6);
        if b[i] == 45u8 {
            -m
        } else {
            m
        }
    } else {
        0
    }
}

/// Howard Hinnant's `days_from_civil` as the reference checker computes it,
/// for any month and day (`2024-13-01` is `2025-01-01`): `/` here is
/// Euclidean division, as `div_euclid`.
pub(crate) open spec fn hinnant(y: int, m: int, d: int) -> int {
    let y = if m <= 2 {
        y - 1
    } else {
        y
    };
    let era = y / 400;
    let yoe = y - era * 400;
    let doy = (153 * (m + if m > 2 {
        -3
    } else {
        9
    }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// A leap year of the proleptic Gregorian calendar.
pub(crate) open spec fn leap(y: int) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

/// The days in year `y`.
pub(crate) open spec fn year_days(y: int) -> int {
    if leap(y) {
        366
    } else {
        365
    }
}

/// The days in month `m` of year `y`.
pub(crate) open spec fn month_days(y: int, m: int) -> int {
    if m == 2 {
        if leap(y) {
            29
        } else {
            28
        }
    } else if m == 4 || m == 6 || m == 9 || m == 11 {
        30
    } else {
        31
    }
}

/// The days from 0000-01-01 to the first day of year `y`: the years'
/// lengths added up.
pub(crate) open spec fn days_to_year(y: int) -> int
    decreases y,
{
    if y <= 0 {
        0
    } else {
        days_to_year(y - 1) + year_days(y - 1)
    }
}

/// The days from the first day of year `y` to the first day of month `m`:
/// the months' lengths added up.
pub(crate) open spec fn days_to_month(y: int, m: int) -> int
    decreases m,
{
    if m <= 1 {
        0
    } else {
        days_to_month(y, m - 1) + month_days(y, m - 1)
    }
}

/// The days since 1970-01-01 of `y-m-d`, counted plainly.
pub(crate) open spec fn civil_days(y: int, m: int, d: int) -> int {
    days_to_year(y) + days_to_month(y, m) + d - 1 - days_to_year(1970)
}

/// The instant in milliseconds since 1970 of a reading `days` after
/// 1970-01-01 at `hh:mm:ss` and `ms` milliseconds, in a zone `offset`
/// minutes east of UTC: the zone's offset taken off once.
pub(crate) open spec fn instant_ms(
    days: int,
    hh: int,
    mi: int,
    ss: int,
    ms: int,
    offset: int,
) -> int {
    (((days * 24 + hh) * 60 + mi) * 60 + ss) * 1000 + ms - offset * 60_000
}

/// The value `datetime_ms` gives a datetime: its instant, its date's days
/// counted as the reference checker counts them.
pub(crate) open spec fn datetime_value(b: Seq<u8>) -> int {
    instant_ms(
        hinnant(number(b, 0, 4), number(b, 5, 7), number(b, 8, 10)),
        number(b, 11, 13),
        number(b, 14, 16),
        number(b, 17, 19),
        millis(b),
        offset_minutes(b),
    )
}

/// A date, a time of day and milliseconds: `(y, m, d, hh, mi, ss, ms)`.
#[cfg(verus_keep_ghost)]
pub(crate) type Reading = (int, int, int, int, int, int, int);

/// A real UTC reading: a month 1 to 12, a day within it, a time within the
/// day.
pub(crate) open spec fn valid(r: Reading) -> bool {
    &&& r.0 >= 0 && 1 <= r.1 <= 12 && 1 <= r.2 <= month_days(r.0, r.1)
    &&& 0 <= r.3 < 24 && 0 <= r.4 < 60 && 0 <= r.5 < 60 && 0 <= r.6 < 1000
}

/// `a` comes before `b` on the calendar and the clock: field by field.
pub(crate) open spec fn earlier(a: Reading, b: Reading) -> bool {
    ||| a.0 < b.0
    ||| a.0 == b.0 && a.1 < b.1
    ||| a.0 == b.0 && a.1 == b.1 && a.2 < b.2
    ||| a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 < b.3
    ||| a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3 && a.4 < b.4
    ||| a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3 && a.4 == b.4 && a.5 < b.5
    ||| a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3 && a.4 == b.4 && a.5 == b.5 && a.6
        < b.6
}

/// The UTC instant of a reading, its days counted plainly.
pub(crate) open spec fn utc_ms(r: Reading) -> int {
    instant_ms(civil_days(r.0, r.1, r.2), r.3, r.4, r.5, r.6, 0)
}

/// The leap years among years `0..y`, for `y >= 0`.
spec fn leaps_before(y: int) -> int {
    (y + 3) / 4 - (y + 99) / 100 + (y + 399) / 400
}

/// Past `y + d - 1`, one more crosses a multiple of `d` exactly when `d`
/// divides `y`.
proof fn lemma_div_step(y: int, d: int)
    requires
        y >= 0,
        d > 0,
    ensures
        (y + d) / d == (y + d - 1) / d + if y % d == 0 {
            1int
        } else {
            0int
        },
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(y, d);
    let (q, r) = (y / d, y % d);
    assert(y + d == (q + 1) * d + r) by (nonlinear_arith)
        requires
            y == d * q + r,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y + d, d, q + 1, r);
    if r == 0 {
        assert(y + d - 1 == q * d + (d - 1)) by (nonlinear_arith)
            requires
                y == d * q,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y + d - 1, d, q, d - 1);
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            y + d - 1,
            d,
            q + 1,
            r - 1,
        );
    }
}

/// A multiple of `a * b` is a multiple of `a`.
proof fn lemma_mod_factor(y: int, a: int, b: int)
    requires
        a > 0,
        b > 0,
        y % (a * b) == 0,
    ensures
        y % a == 0,
{
    assert(a * b > 0) by (nonlinear_arith)
        requires
            a > 0,
            b > 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, a * b);
    let k = y / (a * b);
    assert(y == (k * b) * a + 0) by (nonlinear_arith)
        requires
            y == (a * b) * k + 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y, a, k * b, 0);
}

/// One more year adds one leap year when it is one.
proof fn lemma_leaps_step(y: int)
    requires
        y >= 0,
    ensures
        leaps_before(y + 1) == leaps_before(y) + if leap(y) {
            1int
        } else {
            0int
        },
{
    lemma_div_step(y, 4);
    lemma_div_step(y, 100);
    lemma_div_step(y, 400);
    if y % 400 == 0 {
        lemma_mod_factor(y, 100, 4);
        lemma_mod_factor(y, 4, 100);
    } else if y % 100 == 0 {
        lemma_mod_factor(y, 4, 25);
    }
}

/// The plain count of days before a year, in closed form.
proof fn lemma_days_to_year(y: int)
    requires
        y >= 0,
    ensures
        days_to_year(y) == 365 * y + leaps_before(y),
    decreases y,
{
    if y > 0 {
        lemma_days_to_year(y - 1);
        lemma_leaps_step(y - 1);
    }
}

/// A later year starts no earlier.
proof fn lemma_days_to_year_grows(y: int, z: int)
    requires
        0 <= y <= z,
    ensures
        days_to_year(y) <= days_to_year(z),
    decreases z - y,
{
    if y < z {
        lemma_days_to_year_grows(y, z - 1);
    }
}

/// A later month of a year starts no earlier.
proof fn lemma_days_to_month_grows(y: int, m: int, n: int)
    requires
        1 <= m <= n,
    ensures
        days_to_month(y, m) <= days_to_month(y, n),
    decreases n - m,
{
    if m < n {
        lemma_days_to_month_grows(y, m, n - 1);
    }
}

/// The era and the year of the era, in Hinnant's formula, in closed form.
proof fn lemma_eras(y: int)
    requires
        y >= -1,
    ensures
        ({
            let era = y / 400;
            let yoe = y - era * 400;
            era * 146_097 + yoe * 365 + yoe / 4 - yoe / 100
        }) == 365 * y + y / 4 - y / 100 + y / 400,
{
    let era = y / 400;
    let yoe = y - era * 400;
    assert(0 <= yoe < 400);
    assert(y / 4 == era * 100 + yoe / 4);
    assert(y / 100 == era * 4 + yoe / 100);
}

/// Hinnant's count is the plain count for every month 1 to 12 (and any day
/// of it: the day adds as an offset).
pub(crate) proof fn lemma_hinnant_civil(y: int, m: int, d: int)
    requires
        y >= 0,
        1 <= m <= 12,
    ensures
        hinnant(y, m, d) == civil_days(y, m, d),
{
    lemma_days_to_year(y);
    lemma_days_to_year(1970);
    assert(days_to_year(1970) == 719_528);
    reveal_with_fuel(days_to_month, 13);
    if m <= 2 {
        lemma_eras(y - 1);
        assert((y - 1) / 4 + 1 == (y + 3) / 4);
        assert((y - 1) / 100 + 1 == (y + 99) / 100);
        assert((y - 1) / 400 + 1 == (y + 399) / 400);
    } else {
        lemma_eras(y);
        lemma_leaps_step(y);
        assert(y / 4 + 1 == (y + 4) / 4);
        assert(y / 100 + 1 == (y + 100) / 100);
        assert(y / 400 + 1 == (y + 400) / 400);
        if m == 3 {
        } else if m == 4 {
        } else if m == 5 {
        } else if m == 6 {
        } else if m == 7 {
        } else if m == 8 {
        } else if m == 9 {
        } else if m == 10 {
        } else if m == 11 {
        } else {
        }
    }
}

/// A real date before another counts fewer days.
proof fn lemma_civil_increasing(a: Reading, b: Reading)
    requires
        valid(a),
        valid(b),
        a.0 < b.0 || (a.0 == b.0 && a.1 < b.1) || (a.0 == b.0 && a.1 == b.1 && a.2 < b.2),
    ensures
        civil_days(a.0, a.1, a.2) < civil_days(b.0, b.1, b.2),
{
    let (y, m, d) = (a.0, a.1, a.2);
    if a.0 < b.0 {
        reveal_with_fuel(days_to_month, 13);
        lemma_days_to_month_grows(y, m + 1, 13);
        lemma_days_to_year_grows(y + 1, b.0);
        lemma_days_to_month_grows(b.0, 1, b.1);
    } else if a.1 < b.1 {
        lemma_days_to_month_grows(y, m + 1, b.1);
    }
}

/// The UTC instant is strictly increasing in the reading: a real reading
/// before another, field by field, is an earlier instant.
pub(crate) proof fn lemma_utc_increasing(a: Reading, b: Reading)
    requires
        valid(a),
        valid(b),
        earlier(a, b),
    ensures
        utc_ms(a) < utc_ms(b),
{
    let da = civil_days(a.0, a.1, a.2);
    let db = civil_days(b.0, b.1, b.2);
    if a.0 != b.0 || a.1 != b.1 || a.2 != b.2 {
        lemma_civil_increasing(a, b);
    }
}

/// The reading a datetime writes: its date, its time of day and its
/// milliseconds, as written.
pub(crate) open spec fn reading(b: Seq<u8>) -> Reading {
    (
        number(b, 0, 4),
        number(b, 5, 7),
        number(b, 8, 10),
        number(b, 11, 13),
        number(b, 14, 16),
        number(b, 17, 19),
        millis(b),
    )
}

/// `datetime_ms` is strictly increasing: of two datetimes in one zone, both
/// real readings, the one earlier on the calendar and the clock has the
/// smaller value (`datetime_value`, which `datetime_ms` returns).
pub(crate) proof fn lemma_datetime_increasing(a: Seq<u8>, b: Seq<u8>)
    requires
        valid(reading(a)),
        valid(reading(b)),
        offset_minutes(a) == offset_minutes(b),
        earlier(reading(a), reading(b)),
    ensures
        datetime_value(a) < datetime_value(b),
{
    let (ra, rb) = (reading(a), reading(b));
    lemma_hinnant_civil(ra.0, ra.1, ra.2);
    lemma_hinnant_civil(rb.0, rb.1, rb.2);
    lemma_utc_increasing(ra, rb);
}

/// Decimal digits are fewer than ten to their count.
proof fn lemma_decimal_bound(s: Seq<u8>)
    ensures
        s.len() <= 4 ==> decimal(s) < [1nat, 10, 100, 1000, 10000][s.len() as int],
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_decimal_bound(s.drop_last());
    }
}

/// Whether bytes `from..to` of `b` are all ASCII digits, inside `b`.
fn all_digits(b: &[u8], from: usize, to: usize) -> (r: bool)
    requires
        from <= to,
    ensures
        r == digits_in(b@, from as int, to as int),
{
    if to > b.len() {
        return false;
    }
    let mut j = from;
    while j < to
        invariant
            from <= j <= to <= b@.len(),
            forall|k: int| from <= k < j ==> is_digit(#[trigger] b@[k]),
        decreases to - j,
    {
        if b[j] < b'0' || b[j] > b'9' {
            return false;
        }
        j += 1;
    }
    true
}

/// Where the run of ASCII digits from byte `i` of `b` ends.
fn run_end_at(b: &[u8], i: usize) -> (r: usize)
    requires
        i <= b@.len(),
    ensures
        r == run_end(b@, i as int),
        i <= r <= b@.len(),
        forall|k: int| i <= k < r ==> is_digit(#[trigger] b@[k]),
{
    let mut j = i;
    while j < b.len() && b[j] >= b'0' && b[j] <= b'9'
        invariant
            i <= j <= b@.len(),
            run_end(b@, j as int) == run_end(b@, i as int),
            forall|k: int| i <= k < j ==> is_digit(#[trigger] b@[k]),
        decreases b@.len() - j,
    {
        j += 1;
    }
    j
}

/// The number the 1 to 4 digits at bytes `from..to` of `b` write.
fn number_at(b: &[u8], from: usize, to: usize) -> (r: u32)
    requires
        from <= to,
        to - from <= 4,
        digits_in(b@, from as int, to as int),
    ensures
        r == number(b@, from as int, to as int),
        0 <= r < 10_000,
        to - from <= 2 ==> r < 100,
{
    let mut v: u32 = 0;
    let mut j = from;
    proof {
        assert(b@.subrange(from as int, from as int) =~= Seq::<u8>::empty());
    }
    while j < to
        invariant
            from <= j <= to <= b@.len(),
            to - from <= 4,
            digits_in(b@, from as int, to as int),
            v == decimal(b@.subrange(from as int, j as int)),
        decreases to - j,
    {
        proof {
            let s = b@.subrange(from as int, j as int);
            lemma_decimal_bound(s);
            assert(b@.subrange(from as int, j + 1) =~= s.push(b@[j as int]));
            opentide_spec::lemma_decimal_push(s, b@[j as int]);
        }
        v = v * 10 + u32::from(b[j] - b'0');
        j += 1;
    }
    proof {
        lemma_decimal_bound(b@.subrange(from as int, to as int));
    }
    v
}

/// The shape check of [`is_datetime`], over the bytes.
fn datetime_shape_of(b: &[u8]) -> (r: bool)
    ensures
        r == datetime_shape(b@),
{
    if b.len() < 19 || !all_digits(b, 0, 4) || b[4] != b'-' || !all_digits(b, 5, 7) || b[7]
        != b'-' || !all_digits(b, 8, 10) || b[10] != b'T' || !all_digits(b, 11, 13) || b[13]
        != b':' || !all_digits(b, 14, 16) || b[16] != b':' || !all_digits(b, 17, 19) {
        return false;
    }
    let mut i = 19;
    if i < b.len() && b[i] == b'.' {
        let j = run_end_at(b, 20);
        if j == 20 || j - 20 > 3 {
            return false;
        }
        i = j;
    }
    if i == b.len() {
        true
    } else if b[i] == b'Z' {
        i + 1 == b.len()
    } else if b[i] == b'+' || b[i] == b'-' {
        b.len() == i + 6 && all_digits(b, i + 1, i + 3) && b[i + 3] == b':' && all_digits(
            b,
            i + 4,
            i + 6,
        )
    } else {
        false
    }
}

/// `YYYY-MM-DDThh:mm:ss[.sss][Z|±hh:mm]` as the whole text.
///
/// Proved (#2646): `datetime_shape` of the text's bytes.
fn is_datetime(text: &str) -> (r: bool)
    ensures
        r == datetime_shape(text.spec_bytes()),
{
    datetime_shape_of(text.as_bytes())
}

/// Epoch milliseconds on a time field: ten or more ASCII digits, read as a
/// number capped as the reference checker caps them; `None` for any other
/// text.
///
/// Proved (#2646): the digits' exact value, capped at [`EPOCH_MS_CAP`]; no
/// step overflows.
fn epoch_ms(text: &str) -> (r: Option<i128>)
    ensures
        r is Some <==> text.spec_bytes().len() >= 10 && digits_in(
            text.spec_bytes(),
            0,
            text.spec_bytes().len() as int,
        ),
        r matches Some(v) ==> v == capped(decimal(text.spec_bytes())),
{
    let b = text.as_bytes();
    if b.len() < 10 {
        return None;
    }
    let mut value: i128 = 0;
    let mut i = 0;
    proof {
        assert(b@.take(0) =~= Seq::<u8>::empty());
    }
    while i < b.len()
        invariant
            b@ == text.spec_bytes(),
            i <= b@.len(),
            b@.len() >= 10,
            forall|k: int| 0 <= k < i ==> is_digit(#[trigger] b@[k]),
            value == capped(decimal(b@.take(i as int))),
        decreases b@.len() - i,
    {
        if b[i] < b'0' || b[i] > b'9' {
            proof {
                assert(!is_digit(b@[i as int]));
            }
            return None;
        }
        proof {
            assert(b@.take(i + 1) =~= b@.take(i as int).push(b@[i as int]));
            opentide_spec::lemma_decimal_push(b@.take(i as int), b@[i as int]);
        }
        let digit = i128::from(b[i] - b'0');
        value = if value > EPOCH_MS_CAP / 10 || value * 10 + digit > EPOCH_MS_CAP {
            EPOCH_MS_CAP
        } else {
            value * 10 + digit
        };
        i += 1;
    }
    proof {
        assert(b@.take(b@.len() as int) =~= b@);
    }
    Some(value)
}

/// Days since 1970-01-01 of a proleptic Gregorian date (Howard Hinnant's
/// `days_from_civil`), as the reference checker computes it, for the
/// fields a datetime writes: four digits of year, two of month and day.
///
/// Proved (#2646): `hinnant`, with every division of a non-negative number
/// (the year is shifted by one era, 400 years); for a month 1 to 12 it is
/// `civil_days`, the plain count of days since 1970.
fn days_from_civil(y: u32, m: u32, d: u32) -> (r: i64)
    requires
        y < 10_000,
        m < 100,
        d < 100,
    ensures
        r == hinnant(y as int, m as int, d as int),
        1 <= m <= 12 ==> r == civil_days(y as int, m as int, d as int),
        -800_000 <= r <= 4_000_000,
{
    // One era later, so the year is never negative (`y - 1` of year 0).
    let shifted = if m <= 2 {
        y + 399
    } else {
        y + 400
    };
    let era = shifted / 400;
    let yoe = shifted % 400;
    let month = if m > 2 {
        m - 3
    } else {
        m + 9
    };
    let doy = (153 * month + 2) / 5 + d;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    proof {
        let yy = if m <= 2 {
            y - 1
        } else {
            y as int
        };
        assert(era == yy / 400 + 1);
        assert(yoe == yy - (yy / 400) * 400);
        if 1 <= m <= 12 {
            lemma_hinnant_civil(y as int, m as int, d as int);
        }
    }
    i64::from(era) * 146_097 + i64::from(doe) - 146_097 - 1 - 719_468
}

/// A `YYYY-MM-DDThh:mm:ss[.sss][Z|±hh:mm]` datetime as epoch milliseconds
/// (no zone is UTC), or `None` when `text` is not one.
///
/// Proved (#2646): `Some` exactly for a `datetime_shape` (which guards every
/// index read), and then `datetime_value`: for a month 1 to 12, the UTC
/// instant with the days counted plainly and the zone taken off once:
/// strictly increasing in a real reading within a zone
/// (`lemma_datetime_increasing`). No step overflows.
fn datetime_ms(text: &str) -> (r: Option<i128>)
    ensures
        r is Some <==> datetime_shape(text.spec_bytes()),
        r matches Some(ms) ==> ms == datetime_value(text.spec_bytes()),
        r matches Some(ms) ==> 1 <= number(text.spec_bytes(), 5, 7) <= 12 ==> ms == utc_ms(
            (
                number(text.spec_bytes(), 0, 4),
                number(text.spec_bytes(), 5, 7),
                number(text.spec_bytes(), 8, 10),
                number(text.spec_bytes(), 11, 13),
                number(text.spec_bytes(), 14, 16),
                number(text.spec_bytes(), 17, 19),
                millis(text.spec_bytes()),
            ),
        ) - offset_minutes(text.spec_bytes()) * 60_000,
{
    if !is_datetime(text) {
        return None;
    }
    let bytes = text.as_bytes();
    let (year, month, day) = (
        number_at(bytes, 0, 4),
        number_at(bytes, 5, 7),
        number_at(bytes, 8, 10),
    );
    let hh = i64::from(number_at(bytes, 11, 13));
    let mi = i64::from(number_at(bytes, 14, 16));
    let ss = i64::from(number_at(bytes, 17, 19));
    let mut zone = 19;
    let mut millis: i64 = 0;
    if zone < bytes.len() && bytes[zone] == b'.' {
        let end = run_end_at(bytes, 20);
        let scale = if end - 20 == 1 {
            100
        } else if end - 20 == 2 {
            10
        } else {
            1
        };
        millis = i64::from(number_at(bytes, 20, end)) * scale;
        zone = end;
    }
    let offset: i64 = if zone < bytes.len() && (bytes[zone] == b'+' || bytes[zone] == b'-') {
        let minutes = i64::from(number_at(bytes, zone + 1, zone + 3)) * 60 + i64::from(
            number_at(bytes, zone + 4, zone + 6),
        );
        if bytes[zone] == b'-' {
            -minutes
        } else {
            minutes
        }
    } else {
        0
    };
    let days = days_from_civil(year, month, day);
    Some(i128::from(((((days * 24 + hh) * 60 + mi - offset) * 60) + ss) * 1000 + millis))
}

} // verus!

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
fn unescaped(text: &str, target: impl Fn(char) -> bool) -> bool {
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
///
/// The rewrite is `rewrite`'s, over the pattern's characters, which Verus
/// proves (#2647); this reads the names a refusal quotes.
fn re2_rewrite(pattern: &str) -> Result<String, Re2Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len() + 8);
    match rewrite(&chars, &mut out) {
        Ok(()) => Ok(out),
        Err(refused) => Err(refused.named(&chars)),
    }
}

impl Refused {
    /// The refusal, with the names it quotes read from `chars`.
    fn named(self, chars: &[char]) -> Re2Refusal {
        let name = |from: usize, to: usize| -> String {
            chars.get(from..to).unwrap_or_default().iter().collect()
        };
        match self {
            Self::TrailingBackslash => Re2Refusal::TrailingBackslash,
            Self::QuoteInClass => Re2Refusal::QuoteInClass,
            Self::BackReference => Re2Refusal::BackReference,
            Self::MissingBrace => Re2Refusal::MissingBrace,
            Self::PosixClass(from, to) => Re2Refusal::PosixClass(name(from, to)),
            Self::PossessiveQuantifier => Re2Refusal::PossessiveQuantifier,
            Self::BadRepetition(operator) => Re2Refusal::BadRepetition(operator),
            Self::RepetitionTooLarge => Re2Refusal::RepetitionTooLarge,
            Self::LookAround => Re2Refusal::LookAround,
            Self::AtomicGroup => Re2Refusal::AtomicGroup,
            Self::GroupName(from, to) => Re2Refusal::GroupName(name(from, to)),
            Self::DuplicateGroupName(from, to) => Re2Refusal::DuplicateGroupName(name(from, to)),
            Self::TooDeep => Re2Refusal::TooDeep,
            Self::Flag(flag) => Re2Refusal::Flag(flag),
        }
    }
}

/// Whether `chars[from..to]` names one of RE2's ASCII classes
/// (`POSIX_CLASSES`).
fn posix_class(chars: &[char], from: usize, to: usize) -> bool {
    chars.get(from..to).is_some_and(|name| {
        POSIX_CLASSES
            .iter()
            .any(|class| class.chars().eq(name.iter().copied()))
    })
}

verus! {

/// RE2's largest repetition count.
const RE2_MAX_REPEAT: u32 = 1000;

/// RE2's deepest nesting of groups.
const RE2_MAX_DEPTH: u32 = 1000;

/// Why RE2 refuses a pattern, as `rewrite` finds it: a `Re2Refusal` with
/// the span of the name it quotes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Refused {
    TrailingBackslash,
    QuoteInClass,
    BackReference,
    MissingBrace,
    PosixClass(usize, usize),
    PossessiveQuantifier,
    BadRepetition(char),
    RepetitionTooLarge,
    LookAround,
    AtomicGroup,
    GroupName(usize, usize),
    DuplicateGroupName(usize, usize),
    TooDeep,
    Flag(char),
}

/// Whether `chars[from..to]` names one of RE2's ASCII classes: a lookup in a
/// table, uninterpreted in the proof of `rewrite` (its answer only picks a
/// refusal).
#[verifier::external_body]
fn is_posix_class(chars: &[char], from: usize, to: usize) -> bool {
    posix_class(chars, from, to)
}

/// The upper-case hex digit of `d`, below 16.
pub open spec fn hex_digit(d: nat) -> char {
    if d < 10 {
        ((48 + d) as u8) as char
    } else {
        ((55 + d) as u8) as char
    }
}

/// The upper-case hex digits of `v`, without leading zeros.
pub open spec fn hex_digits(v: nat) -> Seq<char>
    decreases v,
{
    if v < 16 {
        seq![hex_digit(v)]
    } else {
        hex_digits(v / 16).push(hex_digit(v % 16))
    }
}

/// `\x{H}`: the code point `v` as the `regex` crate reads it, `H` its
/// upper-case hex digits.
pub open spec fn hex(v: nat) -> Seq<char> {
    seq!['\\', 'x', '{'] + hex_digits(v) + seq!['}']
}

/// An octal digit.
pub open spec fn is_octal(c: char) -> bool {
    matches!(c, '0'..='7')
}

/// The value of octal digits, the most significant first.
pub open spec fn octal(digits: Seq<char>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        octal(digits.drop_last()) * 8 + (digits.last() as u32 - 48) as nat
    }
}

/// An octal escape: a backslash and one to three octal digits (`\012`).
pub open spec fn is_octal_escape(piece: Seq<char>) -> bool {
    &&& 2 <= piece.len() <= 4
    &&& piece[0] == '\\'
    &&& forall|k: int| 1 <= k < piece.len() ==> is_octal(#[trigger] piece[k])
}

/// What the rewrite writes for a piece of the pattern: the piece as written; a
/// literal escaped with a backslash (`{` as `\{`) or as its code point (`]` as
/// `\x{5D}`); an escaped character as its code point (`\.` as `\x{2E}`); an
/// octal escape as the code point it names (`\012` as `\x{A}`); nothing for
/// the `\Q` and `\E` that quote the characters between them (each written as
/// its code point); and `(?P<n_` for the opening `(?<` or `(?P<` of a named
/// group, whose name the `regex` crate wants to start with a letter.
pub open spec fn renders(piece: Seq<char>, out: Seq<char>) -> bool {
    ||| out == piece
    ||| piece.len() == 1 && out == seq!['\\', piece[0]]
    ||| piece.len() == 1 && out == hex(piece[0] as u32 as nat)
    ||| piece.len() == 2 && piece[0] == '\\' && out == hex(piece[1] as u32 as nat)
    ||| is_octal_escape(piece) && out == hex(octal(piece.drop_first()))
    ||| (piece == seq!['\\', 'Q'] || piece == seq!['\\', 'E']) && out.len() == 0
    ||| (piece == seq!['(', '?', '<'] || piece == seq!['(', '?', 'P', '<']) && out == seq![
        '(',
        '?',
        'P',
        '<',
        'n',
        '_',
    ]
}

/// The pieces `ps`, one after the other.
pub open spec fn concat(ps: Seq<Seq<char>>) -> Seq<char>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        concat(ps.drop_last()) + ps.last()
    }
}

/// `out` is `pattern` rewritten piece by piece: the pieces `ps` make up the
/// pattern, and `os`, what the rewrite writes for each, the output.
pub open spec fn rewritten_by(
    ps: Seq<Seq<char>>,
    os: Seq<Seq<char>>,
    pattern: Seq<char>,
    out: Seq<char>,
) -> bool {
    &&& ps.len() == os.len()
    &&& concat(ps) == pattern
    &&& concat(os) == out
    &&& forall|k: int| 0 <= k < ps.len() ==> renders(#[trigger] ps[k], os[k])
}

/// `out` is `pattern` rewritten, piece by piece (`renders`): every character
/// of the pattern is kept, as itself, escaped, or as its code point, but for
/// the syntax of `\Q`, `\E`, an octal escape and a named group's opening.
pub open spec fn rewrites(pattern: Seq<char>, out: Seq<char>) -> bool {
    exists|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger] rewritten_by(ps, os, pattern, out)
}

/// The empty pattern is the empty output.
proof fn lemma_rewrites_empty()
    ensures
        rewrites(Seq::empty(), Seq::empty()),
{
    let ps = Seq::<Seq<char>>::empty();
    assert(rewritten_by(ps, ps, Seq::empty(), Seq::empty()));
}

/// A rewritten pattern and one more piece, rendered.
proof fn lemma_rewrites_step(pattern: Seq<char>, out: Seq<char>, piece: Seq<char>, o: Seq<char>)
    requires
        rewrites(pattern, out),
        renders(piece, o),
    ensures
        rewrites(pattern + piece, out + o),
{
    let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>|
        #[trigger] rewritten_by(ps, os, pattern, out);
    let (ps2, os2) = (ps.push(piece), os.push(o));
    assert(ps2.drop_last() =~= ps);
    assert(os2.drop_last() =~= os);
    assert forall|k: int| 0 <= k < ps2.len() implies renders(#[trigger] ps2[k], os2[k]) by {
        if k < ps.len() {
            assert(ps2[k] == ps[k] && os2[k] == os[k]);
        }
    }
    assert(rewritten_by(ps2, os2, pattern + piece, out + o));
}

/// The rewrite of `chars[..i]` and the piece `chars[i..j]`, rendered as `o`.
proof fn lemma_piece(chars: Seq<char>, i: int, j: int, out: Seq<char>, o: Seq<char>)
    requires
        0 <= i <= j <= chars.len(),
        rewrites(chars.take(i), out),
        renders(chars.subrange(i, j), o),
    ensures
        rewrites(chars.take(j), out + o),
{
    lemma_rewrites_step(chars.take(i), out, chars.subrange(i, j), o);
    assert(chars.take(i) + chars.subrange(i, j) =~= chars.take(j));
}

/// The upper-case hex digit of `d`.
#[expect(clippy::cast_possible_truncation, reason = "`d < 16`")]
fn hex_digit_of(d: u32) -> (c: char)
    requires
        d < 16,
    ensures
        c == hex_digit(d as nat),
{
    let b: u8 = if d < 10 {
        48 + d as u8
    } else {
        55 + d as u8
    };
    b as char
}

/// Appends the hex digits of `v`.
fn push_hex_digits(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex_digits(v as nat),
    decreases v,
{
    if v >= 16 {
        push_hex_digits(out, v / 16);
    }
    let ghost before = out@;
    out.push(hex_digit_of(v % 16));
    proof {
        if v >= 16 {
            assert(out@ =~= old(out)@ + hex_digits(v as nat));
        } else {
            assert(out@ =~= old(out)@ + hex_digits(v as nat));
        }
    };
}

/// Appends `\x{H}`, `v` in upper-case hex.
fn push_hex(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex(v as nat),
{
    out.push('\\');
    out.push('x');
    out.push('{');
    push_hex_digits(out, v);
    out.push('}');
    assert(out@ =~= old(out)@ + hex(v as nat));
}

/// Appends `chars[from..to]`.
fn push_chars(out: &mut String, chars: &[char], from: usize, to: usize)
    requires
        from <= to <= chars@.len(),
    ensures
        final(out)@ == old(out)@ + chars@.subrange(from as int, to as int),
{
    let mut k = from;
    while k < to
        invariant
            from <= k <= to <= chars@.len(),
            out@ == old(out)@ + chars@.subrange(from as int, k as int),
        decreases to - k,
    {
        out.push(chars[k]);
        k += 1;
        assert(out@ =~= old(out)@ + chars@.subrange(from as int, k as int));
    }
}

/// The first `c` at or after `from`.
fn find_char(chars: &[char], from: usize, c: char) -> (r: Option<usize>)
    ensures
        r matches Some(at) ==> from <= at < chars@.len() && chars@[at as int] == c,
{
    let mut at = from;
    while at < chars.len()
        invariant
            from <= at,
        decreases chars@.len() - at,
    {
        if chars[at] == c {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The first `:]` at or after `from`: where a POSIX class's name ends.
fn find_posix_end(chars: &[char], from: usize) -> (r: Option<usize>)
    ensures
        r matches Some(at) ==> from <= at && at + 2 <= chars@.len(),
{
    let mut at = from;
    while at < chars.len() && chars.len() - at >= 2
        invariant
            from <= at,
        decreases chars@.len() - at,
    {
        if chars[at] == ':' && chars[at + 1] == ']' {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Whether every character of `chars[from..to]` is an ASCII lower-case letter.
fn all_lower(chars: &[char], from: usize, to: usize) -> bool
    requires
        to <= chars@.len(),
{
    let mut k = from;
    while k < to
        invariant
            to <= chars@.len(),
        decreases to - k,
    {
        if !chars[k].is_ascii_lowercase() {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `chars[from..to]` is a name RE2 takes for a group: ASCII letters,
/// digits and `_`, at least one.
fn is_group_name(chars: &[char], from: usize, to: usize) -> bool
    requires
        to <= chars@.len(),
{
    if from >= to {
        return false;
    }
    let mut k = from;
    while k < to
        invariant
            to <= chars@.len(),
        decreases to - k,
    {
        if !(chars[k].is_ascii_alphanumeric() || chars[k] == '_') {
            return false;
        }
        k += 1;
    }
    true
}

/// Every name span in `names` lies inside a pattern of `len` characters.
pub open spec fn names_within(names: Seq<(usize, usize)>, len: int) -> bool {
    forall|n: int| 0 <= n < names.len() ==> #[trigger] names[n].0 <= names[n].1 <= len
}

/// Whether a group already took the name `chars[from..to]`.
fn named_before(chars: &[char], names: &[(usize, usize)], from: usize, to: usize) -> bool
    requires
        from <= to <= chars@.len(),
        names_within(names@, chars@.len() as int),
{
    let mut n = 0;
    while n < names.len()
        invariant
            from <= to <= chars@.len(),
            names_within(names@, chars@.len() as int),
        decreases names@.len() - n,
    {
        let (a, b) = names[n];
        if b - a == to - from {
            let mut k = 0;
            while k < to - from && chars[a + k] == chars[from + k]
                invariant
                    0 <= k <= to - from,
                    b - a == to - from,
                    a <= b <= chars@.len(),
                    from <= to <= chars@.len(),
                decreases to - from - k,
            {
                k += 1;
            }
            if k == to - from {
                return true;
            }
        }
        n += 1;
    }
    false
}

/// The first flag of `chars[from..to]` RE2 does not have (`i`, `m`, `s`, `U`,
/// and `-` before the ones turned off).
fn bad_flag(chars: &[char], from: usize, to: usize) -> Option<char>
    requires
        to <= chars@.len(),
{
    let mut k = from;
    while k < to
        invariant
            to <= chars@.len(),
        decreases to - k,
    {
        let f = chars[k];
        if !(f == 'i' || f == 'm' || f == 's' || f == 'U' || f == '-') {
            return Some(f);
        }
        k += 1;
    }
    None
}

/// The digits at `from`: where they end, and their value, `u32::MAX` past
/// it; `None` for no digit.
fn digits(chars: &[char], from: usize) -> (r: (usize, Option<u32>))
    requires
        from <= chars@.len(),
    ensures
        from <= r.0 <= chars@.len(),
        r.1 is None <==> r.0 == from,
{
    let mut at = from;
    let mut value: u32 = 0;
    let mut over = false;
    while at < chars.len() && chars[at].is_ascii_digit()
        invariant
            from <= at <= chars@.len(),
        decreases chars@.len() - at,
    {
        let d = chars[at] as u32 - '0' as u32;
        if !over {
            if value > 429_496_729 || (value == 429_496_729 && d > 5) {
                over = true;
            } else {
                value = value * 10 + d;
            }
        }
        at += 1;
    }
    if at == from {
        (at, None)
    } else if over {
        (at, Some(u32::MAX))
    } else {
        (at, Some(value))
    }
}

/// `{n}`, `{n,}` or `{n,m}` at `at`: the index after `}` and the counts.
fn repetition_at(chars: &[char], at: usize) -> (r: Option<(usize, u32, Option<u32>)>)
    requires
        at < chars@.len(),
    ensures
        r matches Some(found) ==> at < found.0 <= chars@.len(),
{
    let len = chars.len();
    let (i, low) = digits(chars, at + 1);
    let low = low?;
    if i >= len {
        return None;
    }
    let (i, high) = if chars[i] == '}' {
        (i, Some(low))
    } else if chars[i] == ',' {
        if i + 1 < len && chars[i + 1] == '}' {
            (i + 1, None)
        } else {
            let (j, high) = digits(chars, i + 1);
            (j, Some(high?))
        }
    } else {
        return None;
    };
    if i >= len || chars[i] != '}' {
        return None;
    }
    Some((i + 1, low, high))
}

/// The value of the octal digits `chars[from..to]`, one to three of them.
fn octal_value(chars: &[char], from: usize, to: usize) -> (v: u32)
    requires
        from < to <= chars@.len(),
        to - from <= 3,
        forall|k: int| from <= k < to ==> is_octal(#[trigger] chars@[k]),
    ensures
        v as nat == octal(chars@.subrange(from as int, to as int)),
{
    let mut v: u32 = 0;
    let mut k = from;
    while k < to
        invariant
            from <= k <= to <= chars@.len(),
            to - from <= 3,
            forall|m: int| from <= m < to ==> is_octal(#[trigger] chars@[m]),
            v as nat == octal(chars@.subrange(from as int, k as int)),
            k - from == 0 ==> v == 0,
            k - from == 1 ==> v < 8,
            k - from == 2 ==> v < 64,
            k - from == 3 ==> v < 512,
        decreases to - k,
    {
        let d = chars[k] as u32 - '0' as u32;
        proof {
            assert(is_octal(chars@[k as int]));
            assert(chars@.subrange(from as int, k + 1).drop_last() =~= chars@.subrange(
                from as int,
                k as int,
            ));
        }
        v = v * 8 + d;
        k += 1;
    }
    v
}

/// What a step of `rewrite` needs of the pattern before `i` and the output:
/// the one is the other rewritten.
pub open spec fn done(chars: Seq<char>, i: int, out: Seq<char>) -> bool {
    0 <= i <= chars.len() && rewrites(chars.take(i), out)
}

/// The escape that starts with the `\` at `i`, rewritten: the index after it,
/// or why RE2 refuses it.
fn escape(chars: &[char], i: usize, in_class: bool, out: &mut String) -> (r: Result<usize, Refused>)
    requires
        i < chars@.len(),
        chars@[i as int] == '\\',
        done(chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(chars@, j as int, final(out)@),
{
    let len = chars.len();
    let ghost before = out@;
    if i + 1 >= len {
        return Err(Refused::TrailingBackslash);
    }
    let next = chars[i + 1];
    if next == 'Q' && in_class {
        return Err(Refused::QuoteInClass);
    }
    if next.is_ascii_digit() {
        // RE2: `\0`, and `\1`-`\7` before another octal digit, are octal
        // (up to three digits); any other digit is a back-reference.
        if next == '0' || (next <= '7' && i + 2 < len && is_octal_char(chars[i + 2])) {
            let mut j = i + 2;
            while j - i < 4 && j < len && is_octal_char(chars[j])
                invariant
                    i + 2 <= j <= i + 4,
                    j <= len == chars@.len(),
                    forall|k: int| i + 1 <= k < j ==> is_octal(#[trigger] chars@[k]),
                decreases i + 4 - j,
            {
                j += 1;
            }
            let code = octal_value(chars, i + 1, j);
            push_hex(out, code);
            proof {
                let piece = chars@.subrange(i as int, j as int);
                assert(piece.drop_first() =~= chars@.subrange(i + 1, j as int));
                assert(is_octal_escape(piece));
                lemma_piece(chars@, i as int, j as int, before, hex(code as nat));
            }
            return Ok(j);
        }
        return Err(Refused::BackReference);
    }
    if next == 'Q' {
        // `\Q…\E` (or to the end): every character is literal.
        proof {
            assert(chars@.subrange(i as int, i + 2) =~= seq!['\\', 'Q']);
            lemma_piece(chars@, i as int, i + 2, before, Seq::empty());
            assert(before + Seq::empty() =~= before);
        }
        let mut j = i + 2;
        while j < len && !(chars[j] == '\\' && j + 1 < len && chars[j + 1] == 'E')
            invariant
                len == chars@.len(),
                i + 2 <= j <= len,
                done(chars@, j as int, out@),
            decreases len - j,
        {
            let ghost was = out@;
            push_hex(out, chars[j] as u32);
            proof {
                lemma_piece(chars@, j as int, j + 1, was, hex(chars@[j as int] as u32 as nat));
            }
            j += 1;
        }
        if j < len {
            proof {
                assert(chars@.subrange(j as int, j + 2) =~= seq!['\\', 'E']);
                lemma_piece(chars@, j as int, j + 2, out@, Seq::empty());
                assert(out@ + Seq::empty() =~= out@);
            }
            return Ok(j + 2);
        }
        return Ok(len);
    }
    if (next == 'p' || next == 'P' || next == 'x') && i + 2 < len && chars[i + 2] == '{' {
        // `\p{Greek}`, `\x{263a}`: the braces belong to the escape.
        let Some(close) = find_char(chars, i + 3, '}') else {
            return Err(Refused::MissingBrace);
        };
        push_chars(out, chars, i, close + 1);
        proof {
            lemma_piece(chars@, i as int, close + 1, before, chars@.subrange(i as int, close + 1));
        }
        return Ok(close + 1);
    }
    if next.is_ascii() && !next.is_ascii_alphanumeric() && next != '_' {
        push_hex(out, next as u32);
        proof {
            lemma_piece(chars@, i as int, i + 2, before, hex(next as u32 as nat));
        };
    } else {
        out.push(chars[i]);
        out.push(next);
        proof {
            assert(out@ =~= before + chars@.subrange(i as int, i + 2));
            lemma_piece(chars@, i as int, i + 2, before, chars@.subrange(i as int, i + 2));
        };
    }
    Ok(i + 2)
}

/// The character at `i`, inside a character class, rewritten: the index
/// after what it read, whether it closed the class, or why RE2 refuses it.
fn class_item(chars: &[char], i: usize, out: &mut String) -> (r: Result<(usize, bool), Refused>)
    requires
        i < chars@.len(),
        done(chars@, i as int, old(out)@),
    ensures
        r matches Ok(next) ==> i < next.0 && done(chars@, next.0 as int, final(out)@),
{
    let len = chars.len();
    let c = chars[i];
    let ghost before = out@;
    if c == '[' && i + 1 < len && chars[i + 1] == ':' {
        // A POSIX class `[:alpha:]` inside a class.
        if let Some(end) = find_posix_end(chars, i + 2) {
            let from = if end > i + 2 && chars[i + 2] == '^' {
                i + 3
            } else {
                i + 2
            };
            if all_lower(chars, from, end) && !is_posix_class(chars, from, end) {
                return Err(Refused::PosixClass(from, end));
            }
            push_chars(out, chars, i, end + 2);
            proof {
                lemma_piece(chars@, i as int, end + 2, before, chars@.subrange(i as int, end + 2));
            }
            return Ok((end + 2, false));
        }
        out.push('\\');
        out.push('[');
        proof {
            assert(out@ =~= before + seq!['\\', chars@[i as int]]);
            lemma_piece(chars@, i as int, i + 1, before, seq!['\\', chars@[i as int]]);
        };
    } else if c == '[' || c == '&' || c == '~' {
        // A literal in RE2; nesting or a set operation (`&&`, `~~`) for the
        // `regex` crate.
        push_hex(out, c as u32);
        proof {
            lemma_piece(chars@, i as int, i + 1, before, hex(c as u32 as nat));
        };
    } else {
        out.push(c);
        proof {
            assert(out@ =~= before + chars@.subrange(i as int, i + 1));
            lemma_piece(chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
        };
    }
    Ok((i + 1, c == ']'))
}

/// The group, or the flags, that `(?` opens at `i`, rewritten: the index after
/// what it read, or why RE2 refuses it. A named group adds its name to
/// `names`, and a group one to `depth`.
#[expect(
    clippy::too_many_lines,
    clippy::collapsible_if,
    reason = "one branch per kind of group, as RE2 reads them; Verus takes no let-chains"
)]
fn group(
    chars: &[char],
    i: usize,
    names: &mut Vec<(usize, usize)>,
    depth: &mut u32,
    out: &mut String,
) -> (r: Result<usize, Refused>)
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '(',
        chars@[i + 1] == '?',
        *old(depth) <= RE2_MAX_DEPTH,
        names_within(old(names)@, chars@.len() as int),
        done(chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i < j && done(chars@, j as int, final(out)@),
        *final(depth) <= RE2_MAX_DEPTH,
        names_within(final(names)@, chars@.len() as int),
{
    let len = chars.len();
    let ghost before = out@;
    let has_a0 = i + 2 < len;
    let a0 = if has_a0 {
        chars[i + 2]
    } else {
        '\0'
    };
    let has_a1 = len - i > 3;
    let a1 = if has_a1 {
        chars[i + 3]
    } else {
        '\0'
    };
    if has_a0 && (a0 == '=' || a0 == '!' || (a0 == '<' && has_a1 && (a1 == '=' || a1 == '!'))) {
        return Err(Refused::LookAround);
    }
    if has_a0 && a0 == '>' {
        return Err(Refused::AtomicGroup);
    }
    if has_a0 && (a0 == '<' || (a0 == 'P' && has_a1 && a1 == '<')) {
        // A named group: RE2 takes `[A-Za-z0-9_]+`, once each; the `regex`
        // crate wants a letter or `_` first, so it gets `n_`.
        let start = if a0 == '<' {
            i + 3
        } else {
            i + 4
        };
        let Some(close) = find_char(chars, start, '>') else {
            return Err(Refused::GroupName(start, start));
        };
        if !is_group_name(chars, start, close) {
            return Err(Refused::GroupName(start, close));
        }
        if named_before(chars, names, start, close) {
            return Err(Refused::DuplicateGroupName(start, close));
        }
        out.push('(');
        out.push('?');
        out.push('P');
        out.push('<');
        out.push('n');
        out.push('_');
        proof {
            let piece = chars@.subrange(i as int, start as int);
            if a0 == '<' {
                assert(piece =~= seq!['(', '?', '<']);
            } else {
                assert(piece =~= seq!['(', '?', 'P', '<']);
            }
            assert(out@ =~= before + seq!['(', '?', 'P', '<', 'n', '_']);
            lemma_piece(chars@, i as int, start as int, before, seq!['(', '?', 'P', '<', 'n', '_']);
        }
        let ghost was = out@;
        push_chars(out, chars, start, close + 1);
        proof {
            lemma_piece(chars@, start as int, close + 1, was, chars@.subrange(start as int, close + 1));
        }
        let ghost named = names@;
        names.push((start, close));
        proof {
            assert forall|n: int| 0 <= n < names@.len() implies #[trigger] names@[n].0
                <= names@[n].1 <= chars@.len() by {
                assert(named.len() + 1 == names@.len());
                if n < named.len() {
                    assert(names@[n] == named[n]);
                }
            }
            assert(names_within(names@, chars@.len() as int));
        }
        if *depth >= RE2_MAX_DEPTH {
            return Err(Refused::TooDeep);
        }
        *depth += 1;
        return Ok(close + 1);
    }
    // Flags: `(?i)`, `(?i-s:`; names and groups pass through.
    let mut j = i + 2;
    while j < len && (chars[j].is_ascii_alphabetic() || chars[j] == '-')
        invariant
            i + 2 <= j <= len == chars@.len(),
            names_within(names@, chars@.len() as int),
        decreases len - j,
    {
        j += 1;
    }
    if j > i + 2 && j < len && (chars[j] == ':' || chars[j] == ')') && chars[i + 2] != 'P' {
        if let Some(bad) = bad_flag(chars, i + 2, j) {
            return Err(Refused::Flag(bad));
        }
    }
    if j < len && chars[j] == ')' {
        // `(?i)`: flags from here on, not a group.
        push_chars(out, chars, i, j + 1);
        proof {
            lemma_piece(chars@, i as int, j + 1, before, chars@.subrange(i as int, j + 1));
        }
        return Ok(j + 1);
    }
    if *depth >= RE2_MAX_DEPTH {
        return Err(Refused::TooDeep);
    }
    *depth += 1;
    out.push('(');
    proof {
        assert(out@ =~= before + chars@.subrange(i as int, i + 1));
        lemma_piece(chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
    }
    Ok(i + 1)
}

/// `pattern` (its characters) as the `regex` crate's parser reads the same RE2
/// syntax, written to `out`, or why RE2 refuses it: `re2_rewrite`'s kernel.
///
/// Proved (#2647): no pattern panics it: every index stays inside the
/// pattern, every count fits, and the cursor only moves forward (over
/// characters, so it is always on a char boundary of the text). When it
/// takes the pattern, `out` is the pattern rewritten piece by piece
/// (`rewrites`): every character is kept, as itself, escaped with a
/// backslash, or as `\x{its code point}`, but for the syntax of `\Q` and `\E`,
/// an octal escape (written as the code point it names) and a named group's
/// `(?<` (written `(?P<n_`).
#[expect(clippy::too_many_lines, reason = "one branch per character of RE2's syntax")]
fn rewrite(chars: &[char], out: &mut String) -> (r: Result<(), Refused>)
    requires
        old(out)@.len() == 0,
    ensures
        r is Ok ==> rewrites(chars@, final(out)@),
{
    let len = chars.len();
    let mut i = 0;
    let mut in_class = false;
    // The last item was a repetition operator (`*`, `+`, `?`, `{n,m}`).
    let mut repeated = false;
    let mut depth = 0u32;
    let mut names: Vec<(usize, usize)> = Vec::new();
    proof {
        lemma_rewrites_empty();
        assert(chars@.take(0) =~= Seq::<char>::empty());
        assert(out@ =~= Seq::<char>::empty());
    }
    while i < len
        invariant
            len == chars@.len(),
            done(chars@, i as int, out@),
            depth <= RE2_MAX_DEPTH,
            names_within(names@, len as int),
        decreases len - i,
    {
        let c = chars[i];
        let ghost before = out@;
        if c == '\\' {
            i = escape(chars, i, in_class, out)?;
            repeated = false;
            continue;
        }
        if in_class {
            let (next, closes) = class_item(chars, i, out)?;
            i = next;
            in_class = !closes;
            continue;
        }
        if c == '[' {
            in_class = true;
            out.push(c);
            proof {
                assert(out@ =~= before + chars@.subrange(i as int, i + 1));
                lemma_piece(chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
            }
            i += 1;
            // `[]` and `[^]` start with a literal `]`.
            if i < len && chars[i] == '^' {
                let ghost was = out@;
                out.push('^');
                proof {
                    assert(out@ =~= was + chars@.subrange(i as int, i + 1));
                    lemma_piece(chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
                }
                i += 1;
            }
            if i < len && chars[i] == ']' {
                let ghost was = out@;
                out.push('\\');
                out.push(']');
                proof {
                    assert(out@ =~= was + seq!['\\', chars@[i as int]]);
                    lemma_piece(chars@, i as int, i + 1, was, seq!['\\', chars@[i as int]]);
                }
                i += 1;
            }
            repeated = false;
            continue;
        }
        if c == '*' || c == '+' || c == '?' {
            if repeated {
                if c == '+' {
                    return Err(Refused::PossessiveQuantifier);
                }
                return Err(Refused::BadRepetition(c));
            }
            out.push(c);
            proof {
                assert(out@ =~= before + chars@.subrange(i as int, i + 1));
                lemma_piece(chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
            }
            i += 1;
            if i < len && chars[i] == '?' {
                let ghost was = out@;
                out.push('?');
                proof {
                    assert(out@ =~= was + chars@.subrange(i as int, i + 1));
                    lemma_piece(chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
                }
                i += 1;
            }
            repeated = true;
            continue;
        }
        if c == '(' && i + 1 < len && chars[i + 1] == '?' {
            i = group(chars, i, &mut names, &mut depth, out)?;
            repeated = false;
            continue;
        }
        if c == '{' {
            if let Some((end, low, high)) = repetition_at(chars, i) {
                if repeated {
                    return Err(Refused::BadRepetition('{'));
                }
                let too_high = match high {
                    Some(h) => h > RE2_MAX_REPEAT,
                    None => false,
                };
                if low > RE2_MAX_REPEAT || too_high {
                    return Err(Refused::RepetitionTooLarge);
                }
                push_chars(out, chars, i, end);
                proof {
                    lemma_piece(chars@, i as int, end as int, before, chars@.subrange(i as int, end as int));
                }
                i = end;
                if i < len && chars[i] == '?' {
                    let ghost was = out@;
                    out.push('?');
                    proof {
                        assert(out@ =~= was + chars@.subrange(i as int, i + 1));
                        lemma_piece(chars@, i as int, i + 1, was, chars@.subrange(i as int, i + 1));
                    }
                    i += 1;
                }
                repeated = true;
                continue;
            }
            out.push('\\');
            out.push('{');
            proof {
                assert(out@ =~= before + seq!['\\', chars@[i as int]]);
                lemma_piece(chars@, i as int, i + 1, before, seq!['\\', chars@[i as int]]);
            };
        } else if c == ']' || c == '}' {
            // Literals in RE2 outside a class.
            push_hex(out, c as u32);
            proof {
                lemma_piece(chars@, i as int, i + 1, before, hex(c as u32 as nat));
            };
        } else {
            if c == '(' {
                if depth >= RE2_MAX_DEPTH {
                    return Err(Refused::TooDeep);
                }
                depth += 1;
            } else if c == ')' {
                depth = if depth > 0 {
                    depth - 1
                } else {
                    0
                };
            }
            out.push(c);
            proof {
                assert(out@ =~= before + chars@.subrange(i as int, i + 1));
                lemma_piece(chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
            };
        }
        repeated = false;
        i += 1;
    }
    proof {
        assert(chars@.take(len as int) =~= chars@);
    }
    Ok(())
}

/// An octal digit.
fn is_octal_char(c: char) -> (r: bool)
    ensures
        r == is_octal(c),
{
    matches!(c, '0'..='7')
}

} // verus!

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
fn foreign_hint(upper: &str) -> Option<&'static str> {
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
enum Bound {
    Open,
    Number(f64),
    /// An instant, in epoch milliseconds.
    Datetime(i128),
    Ip(IpAddr),
}

/// The IP version of a valid `address/prefix`, host bits allowed, or `None`.
fn cidr_version(net: &str) -> Option<u8> {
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
fn unknown_value_message(catalog: &Catalog, field: ValueField, value: &str) -> String {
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

// ---------------------------------------------------------------------------
// The one walk: the checks and the highlight of the one parse.

/// Findings in the order the reference checker reports them.
struct Findings<'a> {
    text: &'a str,
    out: Vec<Finding>,
}

impl Findings<'_> {
    /// The end of a range that starts at `start`: at least one character.
    fn at_least_one(&self, start: usize, end: usize) -> usize {
        if end > start {
            return end;
        }
        let next = tail(self.text, start.min(self.text.len()))
            .chars()
            .next()
            .map_or(1, char::len_utf8);
        start + next
    }

    fn diag(&mut self, code: &'static str, message: impl Into<String>, start: usize, end: usize) {
        let end = self.at_least_one(start, end);
        self.out.push(Finding {
            code,
            message: message.into(),
            start,
            end,
        });
    }

    /// `exabeam_legacy_regex` and `exabeam_wildcard_in_phrase` on a quoted
    /// value whose body (between its quotes, escapes kept) is `body`.
    fn phrase(&mut self, body: &str, s: usize, e: usize) {
        let value = unescape(body);
        if value.chars().count() > 2 && value.starts_with('/') && value.ends_with('/') {
            self.diag(
                codes::EXABEAM_LEGACY_REGEX,
                "a value between slashes may be read as a regular expression: write RGX(\"…\") for a pattern, or drop the slashes for a path",
                s,
                e,
            );
            return;
        }
        let inner = value.trim_matches('`');
        if unescaped(inner, |c| c == '*' || c == '?') && unescaped(body.trim(), char::is_whitespace)
        {
            self.diag(
                codes::EXABEAM_WILDCARD_IN_PHRASE,
                "wildcards do not work inside a quoted phrase",
                s,
                e,
            );
        }
    }

    /// A range's bounds, `lo` and `hi` (a quoted bound unescaped), over `s..e`.
    fn range(&mut self, lo: &str, hi: &str, s: usize, e: usize, time_field: bool) {
        let mut kinds: Vec<Bound> = Vec::new();
        for b in [lo, hi] {
            let kind = if b == "*" {
                Bound::Open
            } else if time_field && let Some(ms) = epoch_ms(b) {
                Bound::Datetime(ms)
            } else if is_number(b) {
                Bound::Number(b.parse::<f64>().unwrap_or(f64::NAN))
            } else if let Some(ms) = datetime_ms(b) {
                Bound::Datetime(ms)
            } else if let Some(ip) = parse_ip(b) {
                Bound::Ip(ip)
            } else {
                self.diag(
                    codes::EXABEAM_RANGE,
                    format!("`{b}` is not a number, IPv4 address, datetime, or *"),
                    s,
                    e,
                );
                return;
            };
            kinds.push(kind);
        }
        let closed: Vec<&Bound> = kinds.iter().filter(|k| !matches!(k, Bound::Open)).collect();
        let Some(first) = closed.first() else {
            self.diag(
                codes::EXABEAM_RANGE,
                "a range needs at least one bound",
                s,
                e,
            );
            return;
        };
        let first = std::mem::discriminant(*first);
        if closed.iter().any(|k| std::mem::discriminant(*k) != first) {
            self.diag(
                codes::EXABEAM_RANGE,
                "the bounds are of different kinds: both numbers, IPv4 addresses, or datetimes",
                s,
                e,
            );
            return;
        }
        if closed.iter().any(|k| matches!(k, Bound::Ip(IpAddr::V6(_)))) {
            self.diag(
                codes::EXABEAM_IPV6_RANGE,
                "IP ranges are IPv4 only in Exabeam Search",
                s,
                e,
            );
            return;
        }
        if let [low, high] = closed.as_slice() {
            let greater = match (low, high) {
                (Bound::Number(a), Bound::Number(b)) => a > b,
                (Bound::Datetime(a), Bound::Datetime(b)) => a > b,
                (Bound::Ip(a), Bound::Ip(b)) => a > b,
                _ => false,
            };
            if greater {
                self.diag(
                    codes::EXABEAM_RANGE,
                    "the low bound is greater than the high bound",
                    s,
                    e,
                );
            }
        }
    }
}

/// A plain value of `field` (`raw` as written between its quotes, or a bare
/// word), for `exabeam_unknown_value`. Only `activity_type`, `subject` and
/// `outcome` have catalogue values; a wildcard, a value between slashes (a
/// legacy regular expression), `null` and an empty value are never checked.
fn note_value(values: &mut Vec<ValueUse>, field: &str, raw: &str, start: usize, end: usize) {
    let Some(value_field) = ValueField::of(field) else {
        return;
    };
    if unescaped(raw, |c| c == '*' || c == '?') {
        return;
    }
    let value = unescape(raw);
    if value.is_empty()
        || value.eq_ignore_ascii_case("null")
        || (value.chars().count() > 2 && value.starts_with('/') && value.ends_with('/'))
    {
        return;
    }
    values.push(ValueUse {
        field: value_field,
        name: field.to_string(),
        value,
        start,
        end,
    });
}

/// What the walk keeps of a node until it leaves it. Names and values are
/// slices of the query: the walk allocates for none of them.
enum Data<'a> {
    None,
    /// The context lookups under an `OR`, for `exabeam_context_table_or`.
    Filter(Vec<(usize, usize)>),
    FieldTerm {
        field: &'a str,
        time: bool,
        comparison: bool,
    },
    Call {
        name: &'a str,
        function: Option<bool>,
        named: bool,
        /// Each argument: its body (a string's, between its quotes), its span.
        args: Vec<(&'a str, usize, usize)>,
    },
    Range {
        time: bool,
        cidr: bool,
        /// Each bound: its value (a string's unescaped), its span.
        bounds: Vec<(Cow<'a, str>, usize, usize)>,
        close: Option<char>,
    },
    /// A group: right after `NOT`, and the kind of what it holds
    /// (`exabeam_single_group`).
    Group {
        negated: bool,
        inner: Option<K>,
    },
    /// An `OR` chain: whether a branch is an `AND` chain
    /// (`exabeam_mixed_boolean`), and where the checker's cursor stood when
    /// it began reading it.
    Or {
        mixed: bool,
        start: usize,
    },
    Aggregate {
        name: &'a str,
        rgx: bool,
        args: usize,
        /// The last quoted argument: its body, its span.
        pattern: Option<(&'a str, usize, usize)>,
        skipped: bool,
    },
    Statement(Box<StatementState>),
    /// A statement's clause, until the walk reads its keyword.
    Clause,
    /// The first query, a `FOREACH`, until the walk reads its keyword.
    Position,
    /// An `AND` chain: its items so far, whether the last token was `AND`,
    /// and whether the last item was free text.
    And {
        items: usize,
        after_and: bool,
        last_text: bool,
    },
}

/// What a statement's checks gather: its clauses so far and what it selects
/// and uses, for the clause order, GROUP-BY and the pipes.
#[derive(Default)]
struct StatementState {
    seen: Vec<&'static str>,
    select: Vec<(String, bool, usize, usize)>,
    star: Option<(usize, usize)>,
    group_by: Vec<String>,
    /// The lower-case text of each `property` and `type` token.
    fields: BTreeSet<String>,
    /// The lower-case text of each `variable` token.
    variables: Vec<String>,
}

/// What one advanced statement selects and uses, for the pipe guardrail.
#[derive(Debug, Default)]
struct StatementInfo {
    foreach: bool,
    star: bool,
    has_select: bool,
    select: BTreeSet<String>,
    fields: BTreeSet<String>,
}

/// A node the walk is in.
struct Frame<'a> {
    kind: K,
    depth: usize,
    start: usize,
    end: usize,
    /// An `AND` chain's item with no `AND` before it, not a `NOT`: where it
    /// starts, and whether the item before it is free text.
    implicit: Option<(usize, bool)>,
    /// Free text other than a lone `*`.
    text: bool,
    data: Data<'a>,
}

/// How the walk reads the query: the reference checker reads none of a query
/// that starts with `/`, and none of an advanced one under the `rule` profile.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    Empty,
    Slash,
    Filter,
    Advanced,
}

/// The walk's state: what the checks gather and the highlight spans.
struct Walk<'a> {
    text: &'a str,
    /// Whether the checks run (not for a highlight alone, nor for an
    /// advanced query under the `rule` profile).
    checks: bool,
    findings: Findings<'a>,
    /// Every highlight span, and those of the tokens the checker read.
    spans: Vec<(ByteSpan, &'static str)>,
    read: Vec<Token>,
    frames: Vec<Frame<'a>>,
    error_seen: bool,
    in_foreach: usize,
    rgx_extract: usize,
    pipes: usize,
    pipe: Option<usize>,
    /// The statements of the advanced form entered so far.
    queries: usize,
    previous: Option<StatementInfo>,
    last: Option<StatementInfo>,
    fields: Vec<FieldUse>,
    values: Vec<ValueUse>,
    aliases: Vec<(String, usize)>,
    context_tables: Vec<(usize, usize)>,
}

fn node_span(node: &SyntaxNode) -> (usize, usize) {
    let range = node.text_range();
    (usize::from(range.start()), usize::from(range.end()))
}

impl<'a> Walk<'a> {
    fn new(text: &'a str, checks: bool) -> Self {
        Walk {
            text,
            checks,
            findings: Findings {
                text,
                out: Vec::new(),
            },
            spans: Vec::new(),
            read: Vec::new(),
            frames: Vec::new(),
            error_seen: false,
            in_foreach: 0,
            rgx_extract: 0,
            pipes: 0,
            pipe: None,
            queries: 0,
            previous: None,
            last: None,
            fields: Vec::new(),
            values: Vec::new(),
            aliases: Vec::new(),
            context_tables: Vec::new(),
        }
    }

    /// Walks `root` once: each node's checks as the walk enters and leaves
    /// it, each token's capture and checks.
    fn walk(&mut self, root: &SyntaxNode) {
        walk_once(root, |element, depth| {
            count_visit();
            while self.frames.last().is_some_and(|f| f.depth >= depth) {
                if let Some(frame) = self.frames.pop() {
                    self.leave(frame);
                }
            }
            match element {
                NodeOrToken::Node(node) => self.enter(&node, depth),
                NodeOrToken::Token(token) => self.token(&token),
            }
        });
        while let Some(frame) = self.frames.pop() {
            self.leave(frame);
        }
    }

    fn checking(&self) -> bool {
        self.checks && !self.error_seen
    }

    /// The innermost statement's state.
    fn statement(&mut self) -> Option<&mut StatementState> {
        self.frames
            .iter_mut()
            .rev()
            .find_map(|f| match &mut f.data {
                Data::Statement(state) => Some(&mut **state),
                _ => None,
            })
    }

    /// The field of the innermost field term, and whether it is a time field.
    fn field(&self) -> (&'a str, bool) {
        self.frames
            .iter()
            .rev()
            .find_map(|f| match f.data {
                Data::FieldTerm { field, time, .. } => Some((field, time)),
                _ => None,
            })
            .unwrap_or_default()
    }

    /// The text from `end` past the blanks after it: where the reference
    /// checker's cursor stops after a node it read to its end.
    fn past_blanks(&self, end: usize) -> usize {
        let rest = tail(self.text, end);
        end + rest.len() - rest.trim_start_matches(char::is_whitespace).len()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "kept whole while #1612 moves the Exabeam checks onto the tree; split there"
    )]
    fn enter(&mut self, node: &SyntaxNode, depth: usize) {
        let kind = node.kind();
        let (start, end) = node_span(node);
        let parent = self.frames.last().map(|f| f.kind);
        let mut frame = Frame {
            kind,
            depth,
            start,
            end,
            implicit: None,
            text: kind == K::FreeText,
            data: Data::None,
        };
        if kind == K::Error {
            self.error_seen = true;
        }
        // What the highlight needs of a node too: a call's name, and a field
        // term's field and operator.
        match kind {
            K::ForeachStatement => self.in_foreach += 1,
            K::Call => {
                frame.data = Data::Call {
                    name: "",
                    function: None,
                    named: false,
                    args: Vec::new(),
                };
            }
            K::FieldTerm => {
                frame.data = Data::FieldTerm {
                    field: "",
                    time: false,
                    comparison: false,
                };
            }
            _ => {}
        }
        if !self.checking() {
            self.frames.push(frame);
            return;
        }
        // An item of an AND chain with no AND before it.
        if let Some(Frame {
            data: Data::And {
                items, after_and, ..
            },
            ..
        }) = self.frames.last_mut()
        {
            let implicit = *items > 0 && !*after_and;
            *items += 1;
            *after_and = false;
            if implicit {
                if kind == K::NotExpression {
                    self.findings.diag(
                        codes::EXABEAM_IMPLICIT_OPERATOR,
                        "NOT without AND or OR: Exabeam calls it invalid; write AND NOT or OR NOT",
                        start,
                        start + 3,
                    );
                } else if let Some(Frame {
                    data: Data::And { last_text, .. },
                    ..
                }) = self.frames.last()
                {
                    frame.implicit = Some((start, *last_text));
                }
            }
        }
        // What a group holds, and whether an OR chain holds an AND chain.
        match self.frames.last_mut().map(|f| &mut f.data) {
            Some(Data::Group { inner, .. }) if inner.is_none() => *inner = Some(kind),
            Some(Data::Or { mixed, .. }) if kind == K::AndExpression => *mixed = true,
            _ => {}
        }
        if parent == Some(K::SourceFile) && matches!(kind, K::Statement | K::ForeachStatement) {
            if kind == K::ForeachStatement && self.queries == 0 {
                frame.data = Data::Position;
            }
            self.queries += 1;
        }
        match kind {
            K::Statement => frame.data = Data::Statement(Box::default()),
            K::Filter => {
                if parent == Some(K::Statement)
                    && let Some(state) = self.statement()
                {
                    state.seen.push("WHERE");
                }
                frame.data = Data::Filter(Vec::new());
            }
            K::SelectClause
            | K::FromClause
            | K::WhereClause
            | K::AsClause
            | K::GroupByClause
            | K::OrderByClause
            | K::LimitClause
                if parent == Some(K::Statement) =>
            {
                frame.data = Data::Clause;
            }
            K::Aggregate => {
                frame.data = Data::Aggregate {
                    name: "",
                    rgx: false,
                    args: 0,
                    pattern: None,
                    skipped: false,
                };
            }
            K::ContextTerm => {
                let under_or = self
                    .frames
                    .iter()
                    .rev()
                    .take_while(|f| f.kind != K::Filter)
                    .any(|f| f.kind == K::OrExpression);
                if under_or
                    && let Some(Frame {
                        data: Data::Filter(lookups),
                        ..
                    }) = self.frames.iter_mut().rev().find(|f| f.kind == K::Filter)
                {
                    lookups.push((start, end));
                }
            }
            K::Range => {
                frame.data = Data::Range {
                    time: self.field().1,
                    cidr: tail(self.text, start).starts_with('[')
                        && cidr_at(self.text, start + 1).is_some(),
                    bounds: Vec::new(),
                    close: None,
                };
            }
            K::Group => {
                frame.data = Data::Group {
                    negated: parent == Some(K::NotExpression),
                    inner: None,
                };
            }
            K::OrExpression => {
                // After `(` or `WHERE`, the checker's cursor stands right after
                // it, before the blanks; elsewhere at the chain's first token.
                let n = self.frames.len();
                let begin = match (parent, n.checked_sub(2).and_then(|i| self.frames.get(i))) {
                    (Some(K::Group), _) => self.frames.last().map_or(start, |f| f.start + 1),
                    (Some(K::Filter), Some(clause)) if clause.kind == K::WhereClause => {
                        clause.start + "WHERE".len()
                    }
                    _ => start,
                };
                frame.data = Data::Or {
                    mixed: false,
                    start: begin,
                };
            }
            K::AndExpression => {
                frame.data = Data::And {
                    items: 0,
                    after_and: false,
                    last_text: false,
                };
            }
            _ => {}
        }
        self.frames.push(frame);
    }

    /// A field's name, `name` over `s..e`: the catalogue's field, and a field
    /// term's.
    fn field_name(&mut self, name: &'a str, s: usize, e: usize) {
        let n = self.frames.len();
        if let Some(Frame {
            data: Data::FieldTerm { field, time, .. },
            ..
        }) = n.checked_sub(2).and_then(|i| self.frames.get_mut(i))
        {
            *field = name;
            *time = is_time_field(name);
        }
        if !self.checking() {
            return;
        }
        self.fields.push(FieldUse {
            name: name.to_string(),
            start: s,
            end: e,
        });
        match n.checked_sub(2).and_then(|i| self.frames.get_mut(i)) {
            Some(Frame {
                kind: K::GroupByClause,
                ..
            }) => {
                if let Some(state) = self.statement() {
                    state.group_by.push(name.to_string());
                }
            }
            Some(Frame {
                kind: K::Column, ..
            }) => {
                if let Some(state) = self.statement() {
                    state.select.push((name.to_string(), false, s, e));
                }
            }
            Some(Frame {
                data: Data::Aggregate { args, .. },
                ..
            }) => *args += 1,
            _ => {}
        }
    }

    /// A statement's clause keyword, `keyword` over `s..e`: its order among
    /// the statement's clauses.
    fn clause(&mut self, keyword: &str, s: usize, e: usize) {
        let word = CLAUSES
            .iter()
            .copied()
            .find(|c| keyword.eq_ignore_ascii_case(c))
            .unwrap_or(CLAUSES[0]);
        let index = |w: &str| CLAUSES.iter().position(|c| *c == w).unwrap_or(0);
        let Some(state) = self.statement() else {
            return;
        };
        let last = state.seen.last().copied();
        let twice = state.seen.contains(&word);
        state.seen.push(word);
        match word {
            "SELECT" => {
                state.select.clear();
                state.star = None;
            }
            "GROUP-BY" => state.group_by.clear(),
            _ => {}
        }
        if let Some(last) = last
            && index(word) < index(last)
        {
            self.findings.diag(
                codes::EXABEAM_CLAUSE_ORDER,
                format!(
                    "{word} comes before {last}: [SELECT] [FROM] [WHERE] [AS] [GROUP-BY] [ORDER-BY] [LIMIT]"
                ),
                s,
                e,
            );
        }
        if twice {
            self.findings.diag(
                codes::EXABEAM_CLAUSE_ORDER,
                format!("{word} appears twice"),
                s,
                e,
            );
        }
    }

    /// An aggregation's name, `name` over `s..e`: what it is, and its checks.
    fn aggregate(&mut self, name: &'a str, s: usize, e: usize) {
        let upper = name.to_uppercase();
        if let Some(state) = self.statement() {
            state.select.push((name.to_string(), true, s, e));
        }
        let rgx = upper == "RGX_EXTRACT";
        if let Some(Frame {
            data: Data::Aggregate {
                name: n, rgx: r, ..
            },
            ..
        }) = self.frames.last_mut()
        {
            *n = name;
            *r = rgx;
        }
        if rgx {
            self.rgx_extract += 1;
            if self.rgx_extract == MAX_RGX_EXTRACT + 1 {
                self.findings.diag(
                    codes::EXABEAM_RGX_EXTRACT_LIMIT,
                    format!("at most {MAX_RGX_EXTRACT} RGX_EXTRACT per query"),
                    s,
                    e,
                );
            }
            if !one_case(name) {
                self.findings.diag(
                    codes::EXABEAM_KEYWORD_CASE,
                    format!("`{name}`: write RGX_EXTRACT or rgx_extract"),
                    s,
                    e,
                );
            }
            return;
        }
        let aggregate = AGGREGATES.contains(&upper.as_str());
        if aggregate && !one_case(name) {
            self.findings.diag(
                codes::EXABEAM_KEYWORD_CASE,
                format!("`{name}`: write {upper} or {}", upper.to_lowercase()),
                s,
                e,
            );
        }
        if !aggregate {
            let message = match foreign_hint(&upper) {
                Some(hint) => format!(
                    "{name}() is not an Exabeam aggregation (COUNT, MIN, MAX, SUM, AVG, RGX_EXTRACT): {hint}"
                ),
                None => format!(
                    "{name}() is not an Exabeam aggregation (COUNT, MIN, MAX, SUM, AVG, RGX_EXTRACT)"
                ),
            };
            self.findings
                .diag(codes::EXABEAM_UNKNOWN_FUNCTION, message, s, e);
        }
    }

    /// An `AS` or `FROM` name, `name` over `s..e`.
    fn alias(&mut self, name: &str, s: usize) {
        let e = s + name.len();
        if is_reserved(name) {
            self.findings.diag(
                codes::EXABEAM_RESERVED_ALIAS,
                format!("`{name}` is a reserved word"),
                s,
                e,
            );
        }
        self.aliases.push((name.to_string(), s));
    }

    /// A call's name, `name` over `s..e`: an unknown function.
    fn call_name(&mut self, name: &'a str, s: usize, e: usize) {
        let upper = name.to_uppercase();
        let known = filter_function(&upper);
        if let Some(Frame {
            data: Data::Call {
                name: n, function, ..
            },
            ..
        }) = self.frames.last_mut()
        {
            *n = name;
            *function = known;
        }
        if self.checking() && known.is_none() {
            let message = match foreign_hint(&upper) {
                Some(hint) => format!("{name}() is not an Exabeam filter function: {hint}"),
                None => {
                    format!("{name}() is not an Exabeam filter function (RGX, RGXi, WLD, WLDi)")
                }
            };
            self.findings
                .diag(codes::EXABEAM_UNKNOWN_FUNCTION, message, s, e);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "kept whole while #1612 moves the Exabeam checks onto the tree; split there"
    )]
    fn token(&mut self, token: &SyntaxToken) {
        let kind = token.kind();
        let range = token.text_range();
        let (s, e) = (usize::from(range.start()), usize::from(range.end()));
        let text = span(self.text, s, e);
        let parent = self.frames.last().map_or(K::Error, |f| f.kind);
        let mut name = false;
        let mut comparison = false;
        let mut time_field = false;
        match self.frames.last_mut() {
            Some(Frame {
                data: Data::Call { named, .. },
                ..
            }) if kind == K::Word => {
                name = !*named;
                *named = true;
            }
            Some(Frame {
                data:
                    Data::FieldTerm {
                        comparison: c,
                        time,
                        ..
                    },
                ..
            }) => {
                if matches!(kind, K::Lt | K::Gt | K::LtEq | K::GtEq) {
                    *c = true;
                }
                comparison = *c;
                time_field = *time && !*c;
            }
            Some(frame) if kind == K::Star && frame.kind == K::FreeText => frame.text = false,
            _ => {}
        }
        if kind == K::Word {
            if parent == K::FieldName {
                self.field_name(text, s, e);
            } else if name {
                self.call_name(text, s, e);
            }
        }
        if let Some(capture) = highlight::capture(kind, text, parent, name, time_field) {
            self.spans.push((ByteSpan::new(s, e), capture));
            if self.checking() {
                self.read.push(Token {
                    start: s,
                    end: e,
                    capture,
                });
                match capture {
                    "property" | "type" => {
                        if let Some(state) = self.statement() {
                            state.fields.insert(text.to_lowercase());
                        }
                    }
                    "variable" => {
                        if let Some(state) = self.statement() {
                            state.variables.push(text.to_lowercase());
                        }
                    }
                    _ => {}
                }
            }
        }
        if !self.checking() {
            return;
        }
        match (kind, parent) {
            (K::Keyword, _) => {
                match self.frames.last_mut() {
                    Some(Frame {
                        data: Data::And { after_and, .. },
                        ..
                    }) => *after_and = true,
                    Some(frame) if matches!(frame.data, Data::Clause) => {
                        frame.data = Data::None;
                        self.clause(text, s, e);
                    }
                    Some(frame) if matches!(frame.data, Data::Position) => {
                        frame.data = Data::None;
                        self.findings.diag(
                            codes::EXABEAM_FOREACH_POSITION,
                            "FOREACH runs on the result of a preceding query: put a query and | before it",
                            s,
                            e,
                        );
                    }
                    _ => {}
                }
                if !["AND", "OR", "NOT", "IN", "TO"]
                    .iter()
                    .any(|k| text.eq_ignore_ascii_case(k))
                    && !one_case(text)
                {
                    self.findings.diag(
                        codes::EXABEAM_KEYWORD_CASE,
                        format!("`{text}`: clause keywords are all upper or all lower case"),
                        s,
                        e,
                    );
                }
            }
            (K::NotEqual, _) => {
                let field = self.field().0;
                self.findings.diag(
                    codes::EXABEAM_NOT_EQUAL,
                    format!("there is no `!=` in a filter: write NOT {field}:value"),
                    s,
                    e,
                );
            }
            (K::Pipe, K::SourceFile) => {
                self.pipes += 1;
                if self.pipes == MAX_PIPES + 1 {
                    self.findings.diag(
                        codes::EXABEAM_PIPE_LIMIT,
                        format!("at most {MAX_PIPES} pipes"),
                        s,
                        s + 1,
                    );
                }
                self.pipe = Some(s);
            }
            (K::Star, K::Column) => {
                if let Some(state) = self.statement() {
                    state.star = Some((s, e));
                }
            }
            (K::Star | K::Skipped, K::Aggregate) => {
                if let Some(Frame {
                    data:
                        Data::Aggregate {
                            name: aggregate,
                            skipped,
                            ..
                        },
                    ..
                }) = self.frames.last_mut()
                {
                    let aggregate = *aggregate;
                    // On the `*`, or the `,` that starts the fields passed over: `diag`
                    // widens the empty range at `s` to that character.
                    if kind == K::Star && !aggregate.eq_ignore_ascii_case("COUNT") {
                        self.findings.diag(
                            codes::EXABEAM_FUNCTION_ARITY,
                            format!("{aggregate}(*): only COUNT takes *"),
                            s,
                            s,
                        );
                    } else if kind == K::Skipped && !*skipped {
                        *skipped = true;
                        self.findings.diag(
                            codes::EXABEAM_FUNCTION_ARITY,
                            format!("{aggregate}() takes one field"),
                            s,
                            s,
                        );
                    }
                }
            }
            (K::Star, K::FreeText) => {
                self.findings.diag(
                    codes::EXABEAM_BARE_WILDCARD,
                    "`*` alone is not a query",
                    s,
                    s + 1,
                );
            }
            (K::String, _) => self.string(text, parent, s, e, comparison),
            (K::Word, _) => self.word(text, parent, s, e, comparison, time_field, name),
            (K::RBracket | K::RBrace, K::Range) => {
                if let Some(Frame {
                    data: Data::Range { close, .. },
                    ..
                }) = self.frames.last_mut()
                {
                    *close = text.chars().next();
                }
            }
            _ => {}
        }
    }

    /// A quoted string's checks.
    fn string(&mut self, text: &'a str, parent: K, s: usize, e: usize, comparison: bool) {
        let body = text
            .get(1..text.len().saturating_sub(1))
            .unwrap_or_default();
        match parent {
            K::FreeText => self.findings.phrase(body, s, e),
            K::FieldTerm if comparison => {
                if !is_number(&unescape(body)) {
                    self.findings.diag(
                        codes::EXABEAM_PARSE_ERROR,
                        "a comparison takes a number",
                        s,
                        e,
                    );
                }
            }
            K::FieldTerm | K::List => {
                let (field, time) = self.field();
                if parent == K::FieldTerm && time {
                    self.findings.diag(
                        codes::EXABEAM_TIME_EXACT,
                        format!(
                            "{field} takes a range, not an exact value: write {field}:[low TO high]"
                        ),
                        s,
                        e,
                    );
                }
                self.findings.phrase(body, s, e);
                note_value(&mut self.values, field, body, s, e);
            }
            K::Call => {
                if let Some(Frame {
                    data: Data::Call { args, .. },
                    ..
                }) = self.frames.last_mut()
                {
                    args.push((body, s, e));
                }
            }
            K::Range => {
                if let Some(Frame {
                    data: Data::Range { bounds, .. },
                    ..
                }) = self.frames.last_mut()
                {
                    bounds.push((Cow::Owned(unescape(body)), s, e));
                }
            }
            K::Aggregate => {
                if let Some(Frame {
                    data: Data::Aggregate { args, pattern, .. },
                    ..
                }) = self.frames.last_mut()
                {
                    *args += 1;
                    *pattern = Some((body, s, e));
                }
            }
            _ => {}
        }
    }

    /// A word's checks.
    #[expect(
        clippy::too_many_arguments,
        reason = "the word, its node and its context, as the checker reads it"
    )]
    fn word(
        &mut self,
        text: &'a str,
        parent: K,
        s: usize,
        e: usize,
        comparison: bool,
        time_field: bool,
        name: bool,
    ) {
        match parent {
            K::FreeText => {
                if !text
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '*' | '?'))
                {
                    self.findings.diag(
                        codes::EXABEAM_FREE_TEXT_SPECIAL,
                        format!(
                            "free text `{text}` has special characters: put it in double quotes"
                        ),
                        s,
                        e,
                    );
                }
            }
            K::FieldTerm if time_field && !text.eq_ignore_ascii_case("null") => {
                let field = self.field().0;
                self.findings.diag(
                    codes::EXABEAM_TIME_EXACT,
                    format!(
                        "{field} takes a range, not an exact value: write {field}:[low TO high]"
                    ),
                    s,
                    e,
                );
            }
            K::FieldTerm | K::List => {
                let field = self.field().0;
                self.bare(text, field, s, e, comparison && parent == K::FieldTerm);
            }
            K::Aggregate => self.aggregate(text, s, e),
            K::TableName | K::Alias => self.alias(text, s),
            K::Call if !name => {
                if let Some(Frame {
                    data:
                        Data::Call {
                            name: function_name,
                            function,
                            args,
                            ..
                        },
                    ..
                }) = self.frames.last_mut()
                {
                    args.push((text, s, e));
                    if function.is_some() {
                        let message = format!("{function_name}() takes one double-quoted pattern");
                        self.findings
                            .diag(codes::EXABEAM_FUNCTION_ARITY, message, s, e);
                    }
                }
            }
            K::Range => {
                if let Some(Frame {
                    data: Data::Range { cidr, bounds, .. },
                    ..
                }) = self.frames.last_mut()
                {
                    if *cidr {
                        match cidr_version(text) {
                            None => self.findings.diag(
                                codes::EXABEAM_RANGE,
                                format!("`{text}` is not a CIDR network"),
                                s,
                                e,
                            ),
                            Some(6) => self.findings.diag(
                                codes::EXABEAM_IPV6_RANGE,
                                "CIDR is IPv4 only in Exabeam Search",
                                s,
                                e,
                            ),
                            Some(_) => {}
                        }
                    } else {
                        bounds.push((Cow::Borrowed(text), s, e));
                    }
                }
            }
            _ => {}
        }
    }

    /// A bare value of `field`.
    fn bare(&mut self, word: &str, field: &str, s: usize, e: usize, comparison: bool) {
        if word.starts_with('@') {
            if self.in_foreach == 0 {
                self.findings.diag(
                    codes::EXABEAM_FOREACH_REFERENCE,
                    format!("{word} refers to a FOREACH value outside FOREACH"),
                    s,
                    e,
                );
            }
            return;
        }
        if is_number(word) {
            if !comparison
                && Catalog::cached()
                    .field(field)
                    .is_some_and(|f| f.kind() == FieldKind::String)
            {
                self.findings.diag(
                    codes::EXABEAM_STRING_FIELD_NUMBER,
                    format!(
                        "{field} is a string field: Exabeam matches it with a quoted value, \"{word}\""
                    ),
                    s,
                    e,
                );
            }
            return;
        }
        let lower = word.to_lowercase();
        if lower == "true" || lower == "false" {
            note_value(&mut self.values, field, word, s, e);
            return;
        }
        if lower == "null" || parse_ip(word).is_some() {
            return;
        }
        self.findings.diag(
            codes::EXABEAM_UNQUOTED_VALUE,
            format!("`{word}` is not quoted: Exabeam documents string values in double quotes"),
            s,
            e,
        );
        note_value(&mut self.values, field, word, s, e);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "kept whole while #1612 moves the Exabeam checks onto the tree; split there"
    )]
    fn leave(&mut self, frame: Frame<'a>) {
        if frame.kind == K::ForeachStatement {
            self.in_foreach = self.in_foreach.saturating_sub(1);
        }
        if !self.checking() {
            return;
        }
        let (start, end) = (frame.start, frame.end);
        match frame.data {
            Data::Filter(lookups) => {
                for (s, e) in lookups {
                    self.findings.diag(
                        codes::EXABEAM_CONTEXT_TABLE_OR,
                        "a context table lookup is combined with AND or AND NOT only",
                        s,
                        e,
                    );
                }
            }
            Data::Call {
                name,
                function,
                args,
                ..
            } => {
                if function.is_some() && args.len() != 1 {
                    self.findings.diag(
                        codes::EXABEAM_FUNCTION_ARITY,
                        format!("{name}() takes exactly one pattern"),
                        start,
                        end,
                    );
                }
                if function == Some(true)
                    && let [(body, s, e)] = args.as_slice()
                    && let Some(why) = re2_refusal(&unescape(body))
                {
                    self.findings.diag(
                        codes::EXABEAM_REGEX,
                        format!("invalid RE2 pattern: {why}"),
                        *s,
                        *e,
                    );
                }
            }
            Data::Range {
                time,
                cidr: false,
                bounds,
                close,
            } => {
                let open = tail(self.text, start).chars().next();
                if (open == Some('[')) != (close == Some(']')) {
                    self.findings.diag(
                        codes::EXABEAM_RANGE,
                        "a range opens and closes with the same kind of bracket",
                        start,
                        end,
                    );
                }
                if let [(lo, lo_s, _), (hi, _, hi_e)] = bounds.as_slice() {
                    self.findings.range(lo, hi, *lo_s, *hi_e, time);
                }
            }
            Data::Aggregate {
                rgx: true,
                args,
                pattern,
                ..
            } => match pattern {
                Some((body, ps, pe)) if args == 1 || args == 2 => {
                    if let Some(why) = re2_refusal(&unescape(body)) {
                        self.findings.diag(
                            codes::EXABEAM_REGEX,
                            format!("invalid RE2 pattern: {why}"),
                            ps,
                            pe,
                        );
                    }
                }
                _ => {
                    self.findings.diag(
                        codes::EXABEAM_FUNCTION_ARITY,
                        "RGX_EXTRACT takes an optional field and a double-quoted pattern: RGX_EXTRACT([field,] \"pattern\")",
                        start,
                        end,
                    );
                }
            },
            Data::Statement(state) => self.statement_end(*state, end),
            Data::Group { negated, inner }
                if !negated && !matches!(inner, Some(K::OrExpression | K::AndExpression)) =>
            {
                self.findings.diag(
                    codes::EXABEAM_SINGLE_GROUP,
                    "parentheses around a single expression: Exabeam's guide calls it an error; drop them",
                    start,
                    end,
                );
            }
            Data::Or {
                mixed: true,
                start: begin,
            } => {
                let stop = self.past_blanks(end);
                self.findings.diag(
                    codes::EXABEAM_MIXED_BOOLEAN,
                    "AND and OR at one level: AND binds tighter, but Exabeam does not document it; add parentheses",
                    begin,
                    stop,
                );
            }
            _ => {}
        }
        match frame.kind {
            K::ContextTerm => self.context_tables.push((start, end)),
            K::ForeachStatement => {
                if let Some(info) = &mut self.last {
                    info.foreach = true;
                }
            }
            _ => {}
        }
        if let Some((here, after_text)) = frame.implicit
            && !(after_text && frame.text)
        {
            self.findings.diag(
                codes::EXABEAM_IMPLICIT_AND,
                "two terms with no operator are read as AND: write AND",
                here,
                end,
            );
        }
        if let Some(Frame {
            data: Data::And { last_text, .. },
            ..
        }) = self.frames.last_mut()
        {
            *last_text = frame.text;
        }
        if self.frames.last().is_some_and(|f| f.kind == K::SourceFile)
            && matches!(frame.kind, K::Statement | K::ForeachStatement)
        {
            self.pipe_misuse();
        }
    }

    /// A statement's checks once it is read: a FOREACH sub-query's clauses,
    /// GROUP-BY against SELECT, and what it selects and uses for the pipes.
    fn statement_end(&mut self, state: StatementState, end: usize) {
        if self.in_foreach > 0
            && state
                .seen
                .iter()
                .any(|w| matches!(*w, "GROUP-BY" | "ORDER-BY"))
        {
            // The character before the cursor, whole (a `]` or a multi-byte one).
            let pos = self.past_blanks(end);
            let at = span(self.text, 0, pos)
                .char_indices()
                .last()
                .map_or(0, |(i, _)| i);
            self.findings.diag(
                codes::EXABEAM_FOREACH_CLAUSE,
                "a FOREACH sub-query has no GROUP-BY or ORDER-BY",
                at,
                pos,
            );
        }
        if !state.group_by.is_empty() {
            if let Some((s, e)) = state.star {
                self.findings.diag(
                    codes::EXABEAM_GROUP_BY_SELECT_STAR,
                    "GROUP-BY does not combine with SELECT *",
                    s,
                    e,
                );
            }
            let grouped: HashSet<String> =
                state.group_by.iter().map(|g| g.to_lowercase()).collect();
            for (column, aggregated, s, e) in &state.select {
                if !aggregated && !grouped.contains(&column.to_lowercase()) {
                    self.findings.diag(
                        codes::EXABEAM_GROUP_BY_COLUMN,
                        format!("{column} is selected but neither grouped nor aggregated"),
                        *s,
                        *e,
                    );
                }
            }
        }
        let mut info = StatementInfo {
            star: state.star.is_some(),
            fields: state.fields,
            ..StatementInfo::default()
        };
        if state.seen.contains(&"SELECT") {
            info.has_select = true;
            info.select = state
                .select
                .iter()
                .map(|(c, ..)| c.to_lowercase())
                .chain(state.variables)
                .collect();
            if state.star.is_some() {
                info.select.insert("*".into());
            }
        }
        self.last = Some(info);
    }

    /// `exabeam_pipe_misuse` on the statement just read, after the one
    /// before it and the pipe between them.
    fn pipe_misuse(&mut self) {
        let Some(current) = self.last.take() else {
            return;
        };
        if let (Some(previous), Some(ps)) = (self.previous.take(), self.pipe)
            && !current.foreach
        {
            if !previous.has_select || previous.select.is_empty() {
                self.findings.diag(
                    codes::EXABEAM_PIPE_MISUSE,
                    "the query before a pipe has no SELECT: write one query with AND or WHERE",
                    ps,
                    ps + 1,
                );
            } else if !previous.star && current.fields.is_disjoint(&previous.select) {
                self.findings.diag(
                    codes::EXABEAM_PIPE_MISUSE,
                    "the query after a pipe uses no column the query before it selects: write one query with AND or WHERE",
                    ps,
                    ps + 1,
                );
            }
        }
        self.previous = Some(current);
    }
}

/// The form of the query in `root`'s tree.
fn form(root: &SyntaxNode, error: bool) -> Form {
    let Some(file) = ast::SourceFile::cast(root.clone()) else {
        return Form::Empty;
    };
    if file.filter().is_some() {
        Form::Filter
    } else if file.queries().next().is_some() {
        Form::Advanced
    } else if !error && root.first_child().is_some() {
        // A query that starts with `/`: an error node, no error.
        Form::Slash
    } else {
        Form::Empty
    }
}

#[cfg(test)]
thread_local! {
    /// The elements the walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element visit, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

/// The checks of `text` under `profile`, and every highlight span of its
/// tree: one parse, one walk.
fn run(text: &str, profile: Profile, checks: bool) -> (Checked, Vec<(ByteSpan, &'static str)>) {
    let parsed = parse_memo(text);
    let form = form(&parsed.root, parsed.error.is_some());
    let rule_advanced = profile == Profile::Rule && form == Form::Advanced;
    let mut walk = Walk::new(text, checks && !rule_advanced && form != Form::Slash);
    walk.walk(&parsed.root);
    let Walk {
        findings: mut f,
        spans,
        read,
        mut fields,
        values,
        aliases,
        context_tables,
        ..
    } = walk;
    let mut out = Checked {
        advanced: form == Form::Advanced,
        ..Checked::default()
    };
    if !checks {
        return (out, spans);
    }
    let first = text.len() - text.trim_start_matches(char::is_whitespace).len();
    if rule_advanced {
        f.diag(
            codes::EXABEAM_ADVANCED_IN_RULE,
            "a correlation rule sequence query is a filter: SELECT, WHERE, pipes, and the other advanced operators are Search only",
            first,
            text.len(),
        );
        out.findings = f.out;
        return (out, spans);
    }
    if form == Form::Slash {
        f.diag(
            codes::EXABEAM_LEADING_SLASH,
            "a query cannot start with `/`",
            first,
            first + 1,
        );
        fields.clear();
    }
    let error = match (&parsed.error, form) {
        (Some(err), _) => Some((err.message.clone(), err.pos)),
        (None, Form::Empty) if profile == Profile::Rule => {
            Some(("a sequence query cannot be empty".to_owned(), 0))
        }
        _ => None,
    };
    if let Some((message, pos)) = error {
        // At the end of the text: the empty span right after its last
        // character, not past the blanks after it (#1431 follow-up). (An
        // empty query has no last character: it keeps its one.)
        if !text.trim().is_empty() && text.get(pos..).is_some_and(|rest| rest.trim().is_empty()) {
            let pos = pos.min(text.trim_end().len());
            f.out.push(Finding {
                code: codes::EXABEAM_PARSE_ERROR,
                message,
                start: pos,
                end: pos,
            });
        } else {
            // One character from the error, never part of one.
            f.diag(codes::EXABEAM_PARSE_ERROR, message, pos, pos);
        }
    }
    if let Some(&(s, e)) = context_tables.get(MAX_CONTEXT_TABLES) {
        f.diag(
            codes::EXABEAM_CONTEXT_TABLE_LIMIT,
            format!("at most {MAX_CONTEXT_TABLES} context table lookups per query"),
            s,
            e,
        );
    }
    let first_alias = first_aliases(&aliases);
    check_fields(&mut f, fields, &first_alias);
    check_values(&mut f, values, &first_alias);
    out.findings = f.out;
    out.tokens = read;
    out.context_tables = context_tables;
    (out, spans)
}

/// Where each `AS` name is first defined, by its lower-case name.
fn first_aliases(aliases: &[(String, usize)]) -> HashMap<String, usize> {
    let mut first_alias: HashMap<String, usize> = HashMap::new();
    for (alias, at) in aliases {
        let at_min = first_alias.entry(alias.to_lowercase()).or_insert(*at);
        *at_min = (*at_min).min(*at);
    }
    first_alias
}

/// `exabeam_unknown_field`: every field the query names, once the whole
/// query is read. `c_` and `m_` fields, and `AS` names defined earlier, are
/// known.
fn check_fields(f: &mut Findings<'_>, uses: Vec<FieldUse>, first_alias: &HashMap<String, usize>) {
    let catalog = Catalog::cached();
    // Each unknown name's suggestion, computed once per name: a long query
    // repeats them.
    let mut verdicts: HashMap<String, Option<Option<String>>> = HashMap::new();
    for u in uses {
        let lower = u.name.to_lowercase();
        if first_alias.get(&lower).is_some_and(|at| *at < u.start) {
            continue;
        }
        let verdict = verdicts.entry(lower).or_insert_with(|| {
            (!catalog.knows(&u.name)).then(|| catalog.suggest(&u.name).map(str::to_string))
        });
        let Some(suggestion) = verdict.clone() else {
            continue;
        };
        let message = match suggestion {
            Some(near) => format!(
                "`{}` is not a field of Exabeam's Common Information Model; did you mean `{near}`? A tenant's parsers may still define it",
                u.name
            ),
            None => format!(
                "`{}` is not a field of Exabeam's Common Information Model; a tenant's parsers or custom fields (`c_`) may still define it",
                u.name
            ),
        };
        f.diag(codes::EXABEAM_UNKNOWN_FIELD, message, u.start, u.end);
    }
}

/// `exabeam_unknown_value`: an `activity_type`, `subject` or `outcome` value
/// the CIM does not list, compared without regard to case. A field that is an
/// `AS` name defined earlier is not the CIM's.
fn check_values(f: &mut Findings<'_>, uses: Vec<ValueUse>, first_alias: &HashMap<String, usize>) {
    let catalog = Catalog::cached();
    let mut messages: HashMap<(ValueField, String), Option<String>> = HashMap::new();
    for v in uses {
        if first_alias
            .get(&v.name.to_lowercase())
            .is_some_and(|at| *at < v.start)
        {
            continue;
        }
        let message = messages
            .entry((v.field, v.value.clone()))
            .or_insert_with(|| {
                (!catalog.knows_value(v.field, &v.value))
                    .then(|| unknown_value_message(catalog, v.field, &v.value))
            })
            .clone();
        if let Some(message) = message {
            f.diag(codes::EXABEAM_UNKNOWN_VALUE, message, v.start, v.end);
        }
    }
}

/// Check `text` under `profile`: every finding, and the highlight tokens of
/// what the reference checker reads of it.
pub fn check(text: &str, profile: Profile) -> Checked {
    run(text, profile, true).0
}

/// The diagnostics and the highlight of `text` where `ctx` says it runs:
/// one parse, one walk of it (#1612, ADR 0014 §5a).
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze(text: &str, ctx: Context) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let (checked, spans) = run(text, ctx.profile, true);
    let lines = LineIndex::new(text);
    let diagnostics = checked
        .findings
        .into_iter()
        .map(|f| {
            let start = f.start.min(text.len());
            let end = f.end.min(text.len()).max(start);
            let range = lines.range(ByteSpan::new(start, end));
            if is_warning(f.code) {
                Diagnostic::warning(f.code, f.message, range)
            } else {
                Diagnostic::error(f.code, f.message, range)
            }
        })
        .collect();
    AnalyzeResult {
        diagnostics,
        tokens: tokens_in(spec, &lines, &spans).unwrap_or_default(),
    }
}

/// The highlight spans of `text`'s tree, with no check run.
pub(crate) fn highlight_spans(text: &str) -> Vec<(ByteSpan, &'static str)> {
    run(text, Profile::Search, false).1
}

#[cfg(test)]
mod unit {
    use super::*;
    use crate::lexer::{
        bare_end, first_char, hyphen_word_end, starts_with_in, statement_alias,
        strip_prefix_ignore_case, trailing_limit,
    };

    /// Hinnant's `days_from_civil` as the code read before its proof
    /// (#2646): the cross-check of the restructured kernel.
    fn reference_days(y: i128, m: i128, d: i128) -> i128 {
        let y = if m <= 2 { y - 1 } else { y };
        let era = y.div_euclid(400);
        let yoe = y - era * 400;
        let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2).div_euclid(5) + d - 1;
        let doe = yoe * 365 + yoe.div_euclid(4) - yoe.div_euclid(100) + doy;
        era * 146_097 + doe - 719_468
    }

    #[test]
    fn days_from_civil_is_the_reference_count() {
        for y in [
            0, 1, 3, 4, 99, 100, 101, 399, 400, 401, 1600, 1900, 1969, 1970, 2000, 2024, 2100, 9999,
        ] {
            for m in 0..100 {
                for d in [0, 1, 15, 28, 29, 30, 31, 99] {
                    assert_eq!(
                        i128::from(days_from_civil(y, m, d)),
                        reference_days(y.into(), m.into(), d.into()),
                        "{y}-{m}-{d}"
                    );
                }
            }
        }
    }

    #[test]
    fn datetimes_and_epochs() {
        assert_eq!(datetime_ms("2000-03-01T00:00:00Z"), Some(951_868_800_000));
        assert_eq!(
            datetime_ms("0000-01-01T00:00:00Z"),
            Some(-62_167_219_200_000)
        );
        // The shape alone, as the reference checker reads it (#2603).
        assert_eq!(
            datetime_ms("2024-13-01T00:00:00Z"),
            datetime_ms("2025-01-01T00:00:00Z")
        );
        assert_eq!(datetime_ms("1970-01-01T01:00:00+01:00"), Some(0));
        assert_eq!(datetime_ms("1970-01-01T00:00:00.12-00:30"), Some(1_800_120));
        assert_eq!(datetime_ms("1970-01-01T00:00:00.1234Z"), None);
        assert_eq!(epoch_ms("0000000000"), Some(0));
        assert_eq!(epoch_ms("1700000000000"), Some(1_700_000_000_000));
        assert_eq!(epoch_ms(&"9".repeat(60)), Some(EPOCH_MS_CAP));
        assert_eq!(epoch_ms(&format!("{}1", "0".repeat(60))), Some(1));
        assert_eq!(epoch_ms("123456789"), None);
        assert_eq!(epoch_ms("12345678901x"), None);
    }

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

    /// `re2_rewrite` before its kernel was proved (#2647), kept to check the
    /// kernel against.
    #[expect(clippy::too_many_lines, reason = "the old code, kept whole")]
    fn re2_rewrite_as_before(pattern: &str) -> Result<String, Re2Refusal> {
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
                    if let Some((end, low, high)) = repetition_at_as_before(&chars, i) {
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

    /// `repetition_at` before its kernel was proved (#2647).
    fn repetition_at_as_before(chars: &[char], at: usize) -> Option<(usize, u32, Option<u32>)> {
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

    #[test]
    fn the_re2_kernel_rewrites_as_before() {
        let alphabet = [
            "\\",
            "[",
            "]",
            "(",
            ")",
            "?",
            "*",
            "+",
            "{",
            "}",
            ",",
            "0",
            "1",
            "7",
            "8",
            "9",
            "12",
            "1001",
            "99999999999",
            ":",
            "^",
            "<",
            ">",
            "P",
            "Q",
            "E",
            "x",
            "p",
            "=",
            "!",
            "a",
            "i",
            "U",
            "z",
            "-",
            "_",
            "&",
            "~",
            "'",
            " ",
            "\u{e9}",
            "\u{1F600}",
            "[:alpha:]",
            "[:foo:]",
            "(?P<",
            "(?<",
            "\\Q",
            "\\E",
            "\\x{",
            "\\p{",
        ];
        let mut seed: u32 = 11;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        let samples = [
            "",
            "a{2}{3}",
            "(?P<x>a)(?<x>b)",
            "[[:^alpha:]]",
            "[]a]",
            "[^]a]",
            r"\Qa.b\E+",
            r"\0\17\777\8",
            "(?i-s:a)",
            "(?x)a",
            "a{1,1001}",
            "\\",
            r"\p{Greek",
            "(?<=a)",
        ];
        for pattern in samples {
            assert_eq!(
                re2_rewrite(pattern),
                re2_rewrite_as_before(pattern),
                "{pattern:?}"
            );
        }
        for _ in 0..20_000 {
            let n = next() % 12;
            let pattern: std::string::String =
                (0..n).map(|_| alphabet[next() % alphabet.len()]).collect();
            assert_eq!(
                re2_rewrite(&pattern),
                re2_rewrite_as_before(&pattern),
                "{pattern:?}"
            );
        }
        let deep = "(".repeat(1001);
        assert_eq!(re2_rewrite(&deep), re2_rewrite_as_before(&deep));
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
