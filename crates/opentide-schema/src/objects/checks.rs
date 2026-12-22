//! The object models' validators (ADR 0001, "Validators"), each written
//! once and run by both hosts: the structural conversion
//! ([`crate::from_node`]), which reports a violation at its path among the
//! other errors in the order the fields declare them, and garde ([`garde::Validate`] with the
//! [`Pins`] context), which checks a value built in memory.
//!
//! | Check | Here |
//! |-------|------|
//! | `metadata.schema` is a registered identifier (after) | [`schema_identifier`] |
//! | `metadata.reviewed` is a date or a datetime with an offset | [`reviewed`] |
//! | `metadata.created` and `metadata.modified` are a string holding a date or a datetime, its offset optional | [`created`], [`modified`] |
//! | a threat's vocabulary lists are lists (before) | [`crate::from_node::require_vocab_list`] |
//! | a vocabulary name is one value, and a list holds at least one | [`check_single_vocab_name`], [`check_at_least_one`], [`vocab_names`] |
//! | `references.public` keys are reference numbers | [`public_references`] |

use std::collections::BTreeMap;
use std::sync::OnceLock;

use regex::Regex;

use crate::error::{ErrorKind, ExpectedType, PathSegment, ValueRule};
use crate::from_node::{Context, FromNode, messages};
use crate::pins::Pins;
use crate::tree::{Node, Value};

/// The schema identifiers `metadata.schema` accepts, sorted: the object
/// registry's revisions ([`crate::revisions::Revision::in_object_registry`],
/// which a test holds to this list).
pub const REGISTERED: &[&str] = &[
    "objective::1.0",
    "objective::1.1",
    "rule::1.0",
    "rule::1.1",
    "threat::1.0",
    "threat::1.1",
    "visibility::1.0",
];

/// What a validator refused: the error `type`, its message and its `ctx`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    /// The rule the value breaks.
    pub kind: ValueRule,
    /// The message the CLI prints.
    pub message: String,
    /// The error `ctx`, each value as text.
    pub context: Vec<(&'static str, String)>,
    /// The codes a coded before-validator found ([`crate::SchemaError::codes`]),
    /// sorted; empty for every other refusal.
    pub codes: Vec<&'static str>,
}

impl Violation {
    /// A validator's refusal in free text: the message is prefixed `Value error, `
    /// and the text stays as `ctx.error`.
    pub(crate) fn value_error(text: impl Into<String>) -> Self {
        let text = text.into();
        Self {
            kind: ValueRule::Invalid,
            message: text.clone(),
            context: vec![("error", text)],
            codes: Vec::new(),
        }
    }

    /// The same refusal, carrying the `codes` of a coded model validator.
    #[must_use]
    pub(crate) fn with_codes(mut self, codes: impl IntoIterator<Item = &'static str>) -> Self {
        self.codes = codes.into_iter().collect();
        self
    }

    /// Reports it in `cx`, about `node`.
    pub fn report(&self, node: Node<'_>, cx: &mut Context) {
        cx.error_coded(
            ErrorKind::InvalidValue(self.kind),
            self.message.clone(),
            node,
            &self.context,
            &self.codes,
        );
    }

    pub(crate) fn into_garde(self) -> garde::Error {
        garde::Error::new(self.message)
    }
}

/// `metadata.schema` names a registered revision.
pub fn check_schema_identifier(value: &str) -> Result<(), Violation> {
    if REGISTERED.contains(&value) {
        Ok(())
    } else {
        Err(Violation::value_error(format!(
            "unknown schema identifier: {value:?}"
        )))
    }
}

/// `ThreatBody.impact` and `.leverage` items: one vocabulary name, not
/// several packed with `;` (`vocab_packed_names`).
pub fn check_single_vocab_name(value: &str) -> Result<(), Violation> {
    if value.contains(';') {
        Err(Violation {
            kind: ValueRule::PackedNames,
            message: format!(
                "{value:?} packs several vocabulary names into one string; list each name as \
                 its own item"
            ),
            context: vec![("value", value.to_owned())],
            codes: Vec::new(),
        })
    } else {
        Ok(())
    }
}

/// A list with `min_length=1` (`too_few_items`).
pub fn check_at_least_one(length: usize) -> Result<(), Violation> {
    if length >= 1 {
        Ok(())
    } else {
        Err(Violation {
            kind: ValueRule::TooFewItems,
            message: messages::at_least_one_item(length),
            context: vec![
                ("field_type", "List".to_owned()),
                ("min_length", "1".to_owned()),
                ("actual_length", length.to_string()),
            ],
            codes: Vec::new(),
        })
    }
}

/// The message when `reviewed` is neither a date nor a datetime
/// ([`check_reviewed`]).
pub const REVIEWED_SHAPE: &str =
    "metadata.reviewed must be an ISO 8601 date (YYYY-MM-DD) or datetime";

#[expect(
    clippy::expect_used,
    reason = "regex literals, tested by every reviewed case"
)]
fn review_patterns() -> &'static (Regex, Regex, Regex) {
    static PATTERNS: OnceLock<(Regex, Regex, Regex)> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        (
            Regex::new(r"^([0-9]{4})-([0-9]{2})-([0-9]{2})$").expect("a valid pattern"),
            Regex::new(
                r"^([0-9]{4})-([0-9]{2})-([0-9]{2})[T ]([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]+))?(?:(Z)|([+-])([0-9]{2}):([0-9]{2}))$",
            )
            .expect("a valid pattern"),
            // `created` and `modified` take a datetime without its offset
            // too, as 0.28.1 did (`2026-11-19 10:00:00`).
            Regex::new(
                r"^([0-9]{4})-([0-9]{2})-([0-9]{2})[T ]([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]+))?(?:(Z)|([+-])([0-9]{2}):([0-9]{2}))?$",
            )
            .expect("a valid pattern"),
        )
    })
}

/// `metadata.reviewed` (trimmed, not empty): an ISO 8601 date
/// (`2026-09-01`) or a datetime with `Z` or a numeric offset
/// (`2026-09-01T15:04:05Z`, `2026-09-01 15:04:05.5+02:00`), in ASCII digits,
/// and one that exists: jiff checks the
/// calendar, the clock and the offset. The year is 0001 to 9999, and so is
/// the instant in UTC (year 0 is refused, and so is an offset that moves the
/// instant out of that range).
pub fn check_reviewed(text: &str) -> Result<(), Violation> {
    check_instant("metadata.reviewed", text)
}

/// The `YYYY-MM-DD` part of a `metadata.created` or `metadata.modified` that is a datetime
/// (`2026-01-01T10:00:00Z`, `2026-01-01 10:00:00`), which [`check_instant`] accepts and a Sigma
/// document's `date` and `modified` cannot hold; any other text, a date among them, unchanged.
#[must_use]
pub fn calendar_day(text: &str) -> &str {
    let bytes = text.as_bytes();
    let datetime = matches!(bytes.get(10), Some(b'T' | b' '))
        && bytes.iter().take(10).enumerate().all(|(index, byte)| {
            if index == 4 || index == 7 {
                *byte == b'-'
            } else {
                byte.is_ascii_digit()
            }
        });
    match text.get(..10) {
        Some(day) if datetime => day,
        _ => text,
    }
}

/// [`check_reviewed`]'s test for the date or datetime at `field`
/// (`metadata.created`): its messages name the field.
pub fn check_instant(field: &str, text: &str) -> Result<(), Violation> {
    let (date, with_offset, any_offset) = review_patterns();
    let datetime = if field == "metadata.reviewed" {
        with_offset
    } else {
        any_offset
    };
    let number = |capture: Option<regex::Match<'_>>| -> i32 {
        capture
            .and_then(|digits| digits.as_str().parse().ok())
            .unwrap_or_default()
    };
    let invalid = |error: &dyn std::fmt::Display| {
        Violation::value_error(format!("{field} is not a valid date or time: {error}"))
    };
    if let Some(parts) = date.captures(text) {
        return civil_date(
            number(parts.get(1)),
            number(parts.get(2)),
            number(parts.get(3)),
        )
        .map(drop)
        .map_err(|error| invalid(&error));
    }
    let Some(parts) = datetime.captures(text) else {
        return Err(Violation::value_error(if field == "metadata.reviewed" {
            REVIEWED_SHAPE.to_owned()
        } else {
            format!("{field} must be an ISO 8601 date (YYYY-MM-DD) or datetime")
        }));
    };
    let day = civil_date(
        number(parts.get(1)),
        number(parts.get(2)),
        number(parts.get(3)),
    )
    .map_err(|error| invalid(&error))?;
    let fraction = parts.get(7).map_or(0, |digits| {
        // Nanoseconds: the first nine digits, the rest dropped.
        let mut nanos: String = digits.as_str().chars().take(9).collect();
        while nanos.len() < 9 {
            nanos.push('0');
        }
        nanos.parse::<i32>().unwrap_or_default()
    });
    let time = jiff::civil::Time::new(
        to_i8(number(parts.get(4))),
        to_i8(number(parts.get(5))),
        to_i8(number(parts.get(6))),
        fraction,
    )
    .map_err(|error| invalid(&error))?;
    if parts.get(8).is_none() {
        let hours = number(parts.get(10));
        let minutes = number(parts.get(11));
        if hours > 23 || minutes > 59 {
            return Err(invalid(&format_args!(
                "the offset {}{:02}:{:02} is not between -23:59 and +23:59",
                parts.get(9).map_or("", |sign| sign.as_str()),
                hours,
                minutes
            )));
        }
        let sign = if parts.get(9).map(|sign| sign.as_str()) == Some("-") {
            -1
        } else {
            1
        };
        // The instant in UTC, on the civil calendar (years -9999 to 9999):
        // jiff's `Timestamp` stops a day short of 9999-12-31 in UTC, which
        // is still a valid instant here.
        let offset =
            jiff::SignedDuration::from_secs(i64::from(sign * (hours * 3600 + minutes * 60)));
        let utc = day
            .to_datetime(time)
            .checked_sub(offset)
            .ok()
            .filter(|utc| utc.year() >= 1);
        if utc.is_none() {
            return Err(invalid(
                &"the time in UTC is not between the years 0001 and 9999",
            ));
        }
    }
    Ok(())
}

/// A date of the proleptic Gregorian calendar, years 0001 to 9999
/// (jiff's own go back to -9999, and include year 0).
fn civil_date(year: i32, month: i32, day: i32) -> Result<jiff::civil::Date, DateError> {
    if !(1..=9999).contains(&year) {
        return Err(DateError::YearOutOfRange(year));
    }
    jiff::civil::Date::new(
        i16::try_from(year).unwrap_or(i16::MAX),
        to_i8(month),
        to_i8(day),
    )
    .map_err(DateError::Calendar)
}

/// Why a written date is no date.
#[derive(Debug, thiserror::Error)]
enum DateError {
    /// A year outside 0001 to 9999.
    #[error("the year {0:04} is not between 0001 and 9999")]
    YearOutOfRange(i32),
    /// A month or day the calendar does not have (jiff's own words).
    #[error("{0}")]
    Calendar(jiff::Error),
}

/// Two decimal digits always fit; anything else is out of every range.
fn to_i8(value: i32) -> i8 {
    i8::try_from(value).unwrap_or(i8::MAX)
}

// ---------------------------------------------------------------------------
// The structural conversion's side: `#[from_node(with = ...)]`.
// ---------------------------------------------------------------------------

/// `metadata.schema`: a string naming a registered revision.
pub fn schema_identifier(node: Node<'_>, cx: &mut Context) -> Option<String> {
    let value = String::from_node(node, cx)?;
    match check_schema_identifier(&value) {
        Ok(()) => Some(value),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `metadata.created`: a string ([`String::from_node`]) that is a date or a
/// datetime ([`check_instant`]), placed at the value (B1).
pub fn created(node: Node<'_>, cx: &mut Context) -> Option<String> {
    instant("metadata.created", node, cx)
}

/// `metadata.modified`, as [`created`].
pub fn modified(node: Node<'_>, cx: &mut Context) -> Option<String> {
    instant("metadata.modified", node, cx)
}

fn instant(field: &str, node: Node<'_>, cx: &mut Context) -> Option<String> {
    let value = String::from_node(node, cx)?;
    match check_instant(field, &value) {
        Ok(()) => Some(value),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `metadata.reviewed`: `null` is `None`; a string is trimmed, and an empty
/// one is `None`; what is left must be a date or a datetime. Any other value
/// (a number, a list, a mapping) is an `invalid_value` with the shape message,
/// [`REVIEWED_SHAPE`].
pub fn reviewed(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    let text = match node.value() {
        Value::Null => return Some(None),
        Value::Str(text) => text.trim(),
        _ => {
            Violation::value_error(REVIEWED_SHAPE).report(node, cx);
            return None;
        }
    };
    if text.is_empty() {
        return Some(None);
    }
    match check_reviewed(text) {
        Ok(()) => Some(Some(text.to_owned())),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `ThreatBody.impact` and `.leverage` (after
/// [`crate::from_node::require_vocab_list`]): a list of strings, each one
/// vocabulary name, at least one.
pub fn vocab_names(node: Node<'_>, cx: &mut Context) -> Option<Vec<String>> {
    let Value::Seq(items) = node.value() else {
        cx.error(
            ErrorKind::InvalidType(ExpectedType::List),
            messages::LIST_TYPE,
            node,
        );
        return None;
    };
    let mut names = Vec::with_capacity(items.len());
    let mut ok = true;
    for (index, item) in items.iter().enumerate() {
        let name = cx.child(PathSegment::Index(index), item, |item, cx| {
            let name = String::from_node(item, cx)?;
            match check_single_vocab_name(&name) {
                Ok(()) => Some(name),
                Err(violation) => {
                    violation.report(item, cx);
                    None
                }
            }
        })?;
        match name {
            Some(name) => names.push(name),
            None => ok = false,
        }
    }
    if !ok {
        return None;
    }
    match check_at_least_one(names.len()) {
        Ok(()) => Some(names),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `references.public`: reference numbers to URLs. A key is an integer, or
/// a string that is one (`"12"`, `"-1"`, `"+3"`: ASCII digits, an optional
/// sign, within i64). Any other key is `unparsable_integer` (a string: a word,
/// whitespace, `_`, other digits, a number wider than i64) or `expected_integer` (a
/// float, never truncated; a boolean; an integer wider than i64), at the
/// key's `[key]` (`public-reference-keys` in
/// tests/oracle/objects_cases.toml).
pub fn public_references(
    node: Node<'_>,
    cx: &mut Context,
) -> Option<Option<BTreeMap<i64, String>>> {
    let entries = match node.value() {
        Value::Null => return Some(None),
        Value::Map(entries) => entries,
        _ => {
            cx.error(
                ErrorKind::InvalidType(ExpectedType::Mapping),
                messages::DICT_TYPE,
                node,
            );
            return None;
        }
    };
    let mut references = BTreeMap::new();
    let mut ok = true;
    for entry in entries {
        // An entry is one child: its key is read with its value.
        cx.child(
            PathSegment::Key(entry.key.to_string()),
            entry.value,
            |value, cx| {
                let number = cx.at_key("[key]", |cx| match entry.key.value() {
                    Value::Int(number) => Some(number),
                    Value::Str(text) => text.parse::<i64>().ok().or_else(|| {
                        cx.error(
                            ErrorKind::InvalidType(ExpectedType::IntegerText),
                            messages::INT_TEXT,
                            entry.key,
                        );
                        None
                    }),
                    _ => {
                        cx.error(
                            ErrorKind::InvalidType(ExpectedType::Integer),
                            messages::INT_TYPE,
                            entry.key,
                        );
                        None
                    }
                });
                let url = String::from_node(value, cx);
                match (number, url) {
                    (Some(number), Some(url)) => {
                        references.insert(number, url);
                    }
                    _ => ok = false,
                }
            },
        )?;
    }
    ok.then_some(Some(references))
}

// ---------------------------------------------------------------------------
// garde's side: `#[garde(custom(...))]`.
// ---------------------------------------------------------------------------

/// garde: [`check_schema_identifier`].
pub fn garde_schema_identifier(value: &str, _pins: &Pins) -> garde::Result {
    check_schema_identifier(value).map_err(Violation::into_garde)
}

/// garde: [`check_reviewed`] on a present, trimmed, non-empty value.
pub fn garde_reviewed(value: &Option<String>, _pins: &Pins) -> garde::Result {
    match value {
        None => Ok(()),
        Some(text) if text.trim() != text || text.is_empty() => Err(garde::Error::new(
            "metadata.reviewed is held trimmed and not empty (an empty one is None)",
        )),
        Some(text) => check_reviewed(text).map_err(Violation::into_garde),
    }
}

/// garde: `metadata.created` is a date (or a datetime, as `reviewed` takes):
/// the JSON Schema says `format: date`, and a value such as `yesterday` or
/// `2026-02-30` passed and reached the generated docs (B1).
pub fn garde_created(value: &str, _pins: &Pins) -> garde::Result {
    check_instant("metadata.created", value).map_err(Violation::into_garde)
}

/// garde: `metadata.modified`, as [`garde_created`].
pub fn garde_modified(value: &str, _pins: &Pins) -> garde::Result {
    check_instant("metadata.modified", value).map_err(Violation::into_garde)
}

/// garde: [`check_single_vocab_name`] on each item.
pub fn garde_single_vocab_name(value: &str, _pins: &Pins) -> garde::Result {
    check_single_vocab_name(value).map_err(Violation::into_garde)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_datetime_gives_its_calendar_day_and_any_other_text_is_kept() {
        for (text, day) in [
            ("2026-01-01T10:00:00Z", "2026-01-01"),
            ("2026-01-01 10:00:00", "2026-01-01"),
            ("2026-01-01T10:00:00.5+02:00", "2026-01-01"),
            ("2026-01-01", "2026-01-01"),
            ("2026-01-01X10", "2026-01-01X10"),
            ("2026/01/01T10", "2026/01/01T10"),
            ("2026-01-0aT10", "2026-01-0aT10"),
            ("20260-1-01T10", "20260-1-01T10"),
            ("2026-01-01T", "2026-01-01"),
            ("é026-01-01T10", "é026-01-01T10"),
            ("", ""),
        ] {
            assert_eq!(calendar_day(text), day, "{text}");
        }
    }

    #[test]
    fn reviewed_accepts_a_date_and_a_datetime_with_an_offset() {
        for text in [
            "2026-09-01",
            "2026-09-01T15:04:05Z",
            "2026-09-01T15:04:05+02:00",
            "2026-09-01 15:04:05-05:30",
            "2026-09-01T15:04:05.123456789123Z",
            "2024-02-29",
            "2026-01-01T23:59:59+23:59",
            // The ends of the calendar (0001 and 9999), in UTC too.
            "0001-01-01",
            "9999-12-31",
            "0001-01-01T00:00:00Z",
            "0001-01-01T00:00:00-01:00",
            "0001-01-01T23:58:00+23:58",
            "9999-12-31T23:59:59Z",
            "9999-12-31T23:59:59+00:00",
            "9999-12-31T23:59:59.999999999+00:00",
            "9999-12-31T00:00:00-00:00",
            "9999-12-30T00:01:00-23:59",
        ] {
            assert_eq!(check_reviewed(text), Ok(()), "{text}");
        }
    }

    #[test]
    fn reviewed_refuses_other_shapes_with_the_shape_message() {
        for text in [
            "yesterday",
            "20260101",
            "2026-09-01T15:04:05",
            "2026-09-01T15:04Z",
            "2026-9-01",
            "2026-09-01t15:04:05Z",
            "2026-09-01T15:04:05+0200",
        ] {
            let violation = check_reviewed(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid);
            assert_eq!(violation.message, REVIEWED_SHAPE, "{text}");
        }
    }

    /// Two inputs that are refused with the shape message
    /// (`reviewed-validity-message` in tests/oracle/objects_cases.toml): a
    /// date in other digits than ASCII's, and a date after a control
    /// character that `trim()` (Unicode's `White_Space`) keeps, U+001C to
    /// U+001F.
    #[test]
    fn reviewed_refuses_other_digits_and_control_padding_with_the_shape_message() {
        for text in [
            "\u{662}\u{660}\u{662}\u{666}-\u{660}\u{669}-\u{660}\u{661}",
            "\u{1c}2026-09-01",
            "2026-09-01\u{1f}",
        ] {
            let violation = check_reviewed(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid);
            assert_eq!(violation.message, REVIEWED_SHAPE, "{text:?}");
        }
    }

    #[test]
    fn reviewed_refuses_a_year_or_an_instant_outside_0001_to_9999() {
        for (text, why) in [
            ("0000-01-01", "the year 0000 is not between 0001 and 9999"),
            (
                "0000-01-01T00:00:00Z",
                "the year 0000 is not between 0001 and 9999",
            ),
            (
                "0001-01-01T00:00:00+23:59",
                "the time in UTC is not between the years 0001 and 9999",
            ),
            (
                "0001-01-01T00:00:00+00:01",
                "the time in UTC is not between the years 0001 and 9999",
            ),
            (
                "9999-12-31T23:59:59-23:59",
                "the time in UTC is not between the years 0001 and 9999",
            ),
            (
                "9999-12-31T23:59:59-00:01",
                "the time in UTC is not between the years 0001 and 9999",
            ),
        ] {
            let violation = check_reviewed(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text}");
            assert_eq!(
                violation.message,
                format!("metadata.reviewed is not a valid date or time: {why}"),
                "{text}"
            );
        }
    }

    #[test]
    fn an_offset_is_hours_times_3600_plus_minutes_times_60_seconds() {
        // #1614: an offset an hour or a minute short of the time of day on
        // 0001-01-01 is refused, and one that fits is not: the offset's hours
        // and minutes are each scaled to seconds.
        for (text, valid) in [
            ("0001-01-01T05:00:00+05:00", true),
            ("0001-01-01T04:00:00+05:00", false),
            ("0001-01-01T04:59:59+05:00", false),
            ("0001-01-01T00:30:00+00:30", true),
            ("0001-01-01T00:20:00+00:30", false),
            ("0001-01-01T02:29:59+02:30", false),
            ("0001-01-01T02:30:00+02:30", true),
        ] {
            assert_eq!(check_reviewed(text).is_ok(), valid, "{text}");
        }
    }

    #[test]
    fn reviewed_refuses_a_date_or_time_that_cannot_exist() {
        for text in [
            "2026-02-30",
            "2026-13-01",
            "2026-00-10",
            "2025-02-29",
            "2026-01-01T25:00:00Z",
            "2026-01-01T10:60:00Z",
            "2026-01-01T10:00:60Z",
            "2026-02-30T10:00:00Z",
            "2026-01-01T10:00:00+24:00",
            "2026-01-01T10:00:00+02:60",
            "0000-01-01",
            "0000-01-01T00:00:00Z",
            "0001-01-01T00:00:00+23:59",
            "9999-12-31T23:59:59-23:59",
        ] {
            let violation = check_reviewed(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text}");
            assert!(
                violation
                    .message
                    .starts_with("metadata.reviewed is not a valid date or time: "),
                "{text}: {}",
                violation.message
            );
        }
    }

    #[test]
    fn packed_names_and_empty_lists() {
        assert_eq!(check_single_vocab_name("Data Breach"), Ok(()));
        let packed = check_single_vocab_name("a; b").unwrap_err();
        assert_eq!(packed.kind, ValueRule::PackedNames);
        assert_eq!(
            packed.message,
            "\"a; b\" packs several vocabulary names into one string; list each name as its own item"
        );
        assert_eq!(check_at_least_one(1), Ok(()));
        let short = check_at_least_one(0).unwrap_err();
        assert_eq!(short.kind, ValueRule::TooFewItems);
        assert_eq!(short.message, "needs at least 1 item, found 0");
    }

    #[test]
    fn schema_identifiers() {
        assert_eq!(check_schema_identifier("rule::1.1"), Ok(()));
        let unknown = check_schema_identifier("rule:1.0").unwrap_err();
        assert_eq!(unknown.message, "unknown schema identifier: \"rule:1.0\"");
        assert_eq!(
            unknown.context,
            [(
                "error",
                "unknown schema identifier: \"rule:1.0\"".to_owned()
            )]
        );
    }
}
