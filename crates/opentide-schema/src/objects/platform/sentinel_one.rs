//! SentinelOne STAR rule, `platform::sentinel_one::1.0` (`SentinelOneConfig`
//! and its nested models).
//!
//! Proved with Verus (#2649): the count of a window or a renotify duration
//! ([`positive_minutes`]) is read as `i64` reads it, and a window is never
//! of zero or fewer minutes, nor an overflow.

use std::borrow::Cow;

use garde::Validate;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::FromNode;
use crate::configuration::repr;
use crate::error::{ErrorKind, ValueRule};
use crate::from_node::Context;
use crate::objects::checks::Violation;
#[cfg(verus_keep_ghost)]
use crate::objects::platform::window::{decimal, is_digit};
use crate::objects::platform::{literal_enum, platform_block};
use crate::pins::Pins;
use crate::tree::{Node, Value};
use vstd::prelude::*;

/// A window or renotify duration in minutes: `30m`, or `2h` (`timespan`,
/// whose model takes any text). The count around its blanks is read as
/// `i64` reads it (an optional `+`, ASCII digits, leading zeros allowed);
/// `None` unless it is positive and the minutes fit in an `i64` (#2594).
pub fn window_minutes(timespan: &str) -> Option<i64> {
    let (count, hours) = match timespan.strip_suffix('m') {
        Some(count) => (count, false),
        None => (timespan.strip_suffix('h')?, true),
    };
    positive_minutes(count.trim().as_bytes(), hours)
}

/// [`window_minutes`] of a trimmed count: never a window of zero or fewer
/// minutes, and never an overflow.
#[verus_spec(r => ensures r == minutes_of(count@, hours), r is Some ==> r->Some_0 > 0)]
pub fn positive_minutes(count: &[u8], hours: bool) -> Option<i64> {
    let digits = if !count.is_empty() && count[0] == b'+' {
        &count[1..]
    } else {
        count
    };
    proof! { assert(digits@ == positive_i64_digits(count@)); }
    if digits.is_empty() {
        return None;
    }
    let mut value: i64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= digits.len(),
            digits@ == positive_i64_digits(count@),
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] digits@[j]),
            value == decimal(digits@.take(i as int)),
        decreases digits.len() - i,
    ))]
    while i < digits.len() {
        let b = digits[i];
        let d = match b {
            b'0'..=b'9' => i64::from(b - b'0'),
            _ => {
                proof! { assert(!is_digit(digits@[i as int])); }
                return None;
            }
        };
        proof! { assert(digits@.take(i + 1).drop_last() == digits@.take(i as int)); }
        // Past `i64::MAX` the count is no `i64`, and no more digits bring it back.
        if value > (i64::MAX - d) / 10 {
            proof! {
                if forall|j: int| 0 <= j < digits@.len() ==> is_digit(#[trigger] digits@[j]) {
                    lemma_decimal_prefix(digits@, i + 1);
                }
            }
            return None;
        }
        value = value * 10 + d;
        i += 1;
    }
    proof! { assert(digits@.take(digits.len() as int) == digits@); }
    if value == 0 {
        return None;
    }
    let factor: i64 = if hours { 60 } else { 1 };
    let minutes = value.checked_mul(factor);
    proof! {
        if hours {
            assert(decimal(digits@) * 60nat == value * 60);
        }
    }
    minutes
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `count` as `i64` reads it, when positive: an optional `+`, then one ASCII
/// digit or more (a `-` makes no positive count).
pub open spec fn positive_i64_digits(count: Seq<u8>) -> Seq<u8> {
    if count.len() > 0 && count[0] == b'+' {
        count.drop_first()
    } else {
        count
    }
}

/// The minutes of a positive `count` of minutes, or of hours: `None` unless
/// the count is digits (after an optional `+`) of a positive value and the
/// minutes fit in an `i64`.
pub open spec fn minutes_of(count: Seq<u8>, hours: bool) -> Option<i64> {
    let digits = positive_i64_digits(count);
    let minutes = decimal(digits) * if hours {
        60nat
    } else {
        1nat
    };
    if digits.len() > 0 && (forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i]))
        && decimal(digits) > 0 && minutes <= i64::MAX {
        Some(minutes as i64)
    } else {
        None
    }
}

/// A count of ASCII digits is at least the count of any prefix.
proof fn lemma_decimal_prefix(digits: Seq<u8>, n: int)
    requires
        0 <= n <= digits.len(),
        forall|j: int| 0 <= j < digits.len() ==> is_digit(#[trigger] digits[j]),
    ensures
        decimal(digits.take(n)) <= decimal(digits),
    decreases digits.len() - n,
{
    if n < digits.len() {
        lemma_decimal_prefix(digits, n + 1);
        assert(digits.take(n + 1).drop_last() == digits.take(n));
    } else {
        assert(digits.take(n) == digits);
    }
}

} // verus!

/// A `time_window` or `cool_off` whose count is not positive (`0m`, `-5m`,
/// `0h`), which deploy refuses ([`window_minutes`], #2594): refused by
/// `validate` too. Any other shape (`30s`, `xm`, a count past `i64`) stays
/// deploy's to judge, as before. The count is the text before the unit, around
/// its blanks, read as deploy reads it: a sign, then ASCII digits.
pub fn check_timespan(field: &str, value: &str) -> Result<(), Violation> {
    let Some(count) = value.strip_suffix('m').or_else(|| value.strip_suffix('h')) else {
        return Ok(());
    };
    let count = count.trim();
    let not_positive = match count.parse::<i64>() {
        Ok(count) => count <= 0,
        // A negative count past `i64`.
        Err(_) => count.strip_prefix('-').is_some_and(|digits| {
            !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
        }),
    };
    if not_positive {
        Err(Violation::value_error(format!(
            "{field} {} must be a positive number of minutes (30m) or hours (2h)",
            repr::quote(value)
        )))
    } else {
        Ok(())
    }
}

/// `time_window` in the conversion: a string [`check_timespan`] accepts.
fn time_window(node: Node<'_>, cx: &mut Context) -> Option<String> {
    let value = String::from_node(node, cx)?;
    match check_timespan("time_window", &value) {
        Ok(()) => Some(value),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// `cool_off` in the conversion: `null`, or a string [`check_timespan`]
/// accepts.
#[expect(
    clippy::option_option,
    reason = "a FromNode `with` function's signature: the outer Option is the conversion's \
              success, the inner the optional field's own value (as `splunk::lookback`)"
)]
fn cool_off(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let value = String::from_node(node, cx)?;
    match check_timespan("cool_off", &value) {
        Ok(()) => Some(Some(value)),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// garde: [`check_timespan`] on `time_window`.
fn garde_time_window(value: &str, _pins: &Pins) -> garde::Result {
    check_timespan("time_window", value).map_err(Violation::into_garde)
}

/// garde: [`check_timespan`] on a present `cool_off`.
#[expect(
    clippy::ref_option,
    reason = "garde's custom validator takes the field by reference as `&Option<T>`"
)]
fn garde_cool_off(value: &Option<String>, _pins: &Pins) -> garde::Result {
    value.as_deref().map_or(Ok(()), |value| {
        check_timespan("cool_off", value).map_err(Violation::into_garde)
    })
}

/// Overrides for name, description, severity, and expiration (`SentinelOneDetails`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneDetails", description = "")]
#[from_node(model = "SentinelOneDetails")]
pub struct SentinelOneDetails {
    /// STAR rule name. Deploy uses the Tide rule `name` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// STAR description. Deploy uses the Tide rule `description` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
    /// Sent as the STAR severity string. When omitted, deploy maps `response.alert_severity`:
    /// `Informational` and `Low` become `Low`; `Medium`, `High`, and `Critical` keep those names.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub severity: Option<String>,
    /// When set, the rule is `Temporary` and this value is the expiration. When omitted, the rule is
    /// `Permanent`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expiration: Option<String>,
}

/// A single-event query (`SentinelOneSingleEvent`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneSingleEvent", description = "")]
#[from_node(model = "SentinelOneSingleEvent")]
pub struct SentinelOneSingleEvent {
    /// S1QL. Multiline. Sent as `queryType: events`.
    #[schemars(extend("tide.template.multiline" = true))]
    pub query: String,
}

/// A correlation sub-query (`SentinelOneSubQuery`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneSubQuery", description = "")]
#[from_node(model = "SentinelOneSubQuery")]
pub struct SentinelOneSubQuery {
    /// The sub-query, in S1QL.
    #[schemars(extend("tide.template.multiline" = true))]
    pub query: String,
    /// Number of matches this sub-query needs within the correlation window.
    pub matches_required: i64,
}

/// A correlation query (`SentinelOneCorrelation`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneCorrelation", description = "")]
#[from_node(model = "SentinelOneCorrelation")]
pub struct SentinelOneCorrelation {
    /// Entity the sub-queries correlate on (`host`, `user`, …).
    pub entity: String,
    /// Whether sub-queries must match in list order.
    pub match_in_order: bool,
    /// Correlation window (`1h`, `30m`).
    #[from_node(with = "time_window")]
    #[garde(custom(garde_time_window))]
    pub time_window: String,
    /// Each item has `query` (S1QL) and `matches_required` (int).
    pub sub_queries: Vec<SentinelOneSubQuery>,
}

literal_enum! {
    /// `Single Event` or `Correlation`.
    ConditionType { SingleEvent = "Single Event", Correlation = "Correlation", }
}

/// Single-event or correlation query (`SentinelOneCondition`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneCondition", description = "")]
#[from_node(model = "SentinelOneCondition")]
pub struct SentinelOneCondition {
    /// `Single Event` or `Correlation`.
    pub r#type: ConditionType,
    /// Required at deploy when `type` is `Single Event`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub single_event: Option<SentinelOneSingleEvent>,
    /// Required at deploy when `type` is `Correlation`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub correlation: Option<SentinelOneCorrelation>,
    /// Renotify window (`30m`, `1h`). Intended to become `renotifyMinutes`. The current deployer
    /// does not convert it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[from_node(with = "cool_off")]
    #[garde(custom(garde_cool_off))]
    pub cool_off: Option<String>,
}

/// `treat_as_threat`: `Literal[False, "Malicious", "Suspicious"]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TreatAsThreat {
    /// `false`, sent as `UNDEFINED`.
    No,
    /// `Malicious`.
    Malicious,
    /// `Suspicious`.
    Suspicious,
}

/// The `expected` of the literal's error.
const TREAT_AS_THREAT_EXPECTED: &str = "false, \"Malicious\" or \"Suspicious\"";

impl FromNode for TreatAsThreat {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        match node.value() {
            Value::Bool(false) => return Some(Self::No),
            Value::Str("Malicious") => return Some(Self::Malicious),
            Value::Str("Suspicious") => return Some(Self::Suspicious),
            _ => {}
        }
        cx.error_with(
            ErrorKind::InvalidValue(ValueRule::NotLiteral),
            crate::from_node::messages::expected_value(TREAT_AS_THREAT_EXPECTED),
            node,
            &[("expected", TREAT_AS_THREAT_EXPECTED.to_owned())],
        );
        None
    }
}

impl Serialize for TreatAsThreat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::No => serializer.serialize_bool(false),
            Self::Malicious => serializer.serialize_str("Malicious"),
            Self::Suspicious => serializer.serialize_str("Suspicious"),
        }
    }
}

impl<'de> Deserialize<'de> for TreatAsThreat {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Raw {
            Flag(bool),
            Text(String),
        }
        match Raw::deserialize(deserializer)? {
            Raw::Flag(false) => Ok(Self::No),
            Raw::Text(text) if text == "Malicious" => Ok(Self::Malicious),
            Raw::Text(text) if text == "Suspicious" => Ok(Self::Suspicious),
            _ => Err(serde::de::Error::custom(format!(
                "expected {TREAT_AS_THREAT_EXPECTED}"
            ))),
        }
    }
}

impl JsonSchema for TreatAsThreat {
    fn schema_name() -> Cow<'static, str> {
        "TreatAsThreat".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"enum": [false, "Malicious", "Suspicious"]})
    }
}

/// Threat verdict and network quarantine (`SentinelOneResponse`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelOneResponse", description = "")]
#[from_node(model = "SentinelOneResponse")]
pub struct SentinelOneResponse {
    /// `false` is sent as `UNDEFINED`.
    pub treat_as_threat: TreatAsThreat,
    /// Quarantine the endpoint from the network.
    pub network_quarantine: bool,
}

platform_block! {
    /// SentinelOne STAR rule (`SentinelOneConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[schemars(rename = "SentinelOneConfig", description = "")]
    #[from_node(model = "SentinelOneConfig")]
    pub struct SentinelOneConfig ["platform::sentinel_one::1.0"] {
        /// Single-event or correlation query.
        #[garde(dive)]
        pub condition: SentinelOneCondition,
        /// Threat verdict and network quarantine. Omitted means neither action is sent.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub response: Option<SentinelOneResponse>,
        /// Overrides for name, description, severity, and expiration.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub details: Option<SentinelOneDetails>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #2594: the counts deploy refuses as not positive, and nothing else.
    #[test]
    fn a_count_that_is_not_positive_is_refused() {
        for text in [
            "0m",
            "-5m",
            "0h",
            "-0m",
            "+0m",
            " 0 h",
            "-99999999999999999999h",
        ] {
            assert!(check_timespan("time_window", text).is_err(), "{text:?}");
            assert_eq!(window_minutes(text), None, "{text:?}");
        }
        for text in ["1m", "2h", "+5m", "007m"] {
            assert_eq!(check_timespan("time_window", text), Ok(()), "{text:?}");
            assert!(window_minutes(text).is_some(), "{text:?}");
        }
        // Deploy's to judge: not a count of minutes or hours, or past `i64`.
        for text in ["", "m", "30s", "xm", "--5m", "5", "99999999999999999999m"] {
            assert_eq!(check_timespan("time_window", text), Ok(()), "{text:?}");
        }
    }
}
