//! Splunk saved search, `platform::splunk::1.0` (`SplunkConfig` and its
//! nested models).

use garde::Validate;
use indexmap::IndexMap;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::configuration::repr;
use crate::from_node::Context;
use crate::objects::checks::Violation;
use crate::objects::platform::platform_block;
#[cfg(verus_keep_ghost)]
use crate::objects::platform::window::{decimal, is_digit, lemma_digit, saturated};
use crate::pins::Pins;
use crate::tree::{Node, Value};
use vstd::prelude::*;

/// Declares a Splunk model whose every field is optional: `name: Type`, each
/// with its doc comment.
macro_rules! optional_model {
    (
        $(#[$meta:meta])*
        $name:ident = $model:tt {
            $( $(#[$attr:meta])* $field:ident : $ty:ty, )*
        }
    ) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
        #[serde(deny_unknown_fields)]
        #[garde(context(Pins))]
        #[garde(allow_unvalidated)]
        #[schemars(rename = $model, description = "")]
        #[from_node(model = $model)]
        pub struct $name {
            $(
                $(#[$attr])*
                #[serde(default, skip_serializing_if = "Option::is_none")]
                pub $field: Option<$ty>,
            )*
        }
    };
}

/// `scheduling.schedule.frequency` is one Splunk refuses, or deploy cannot
/// convert.
pub const FREQUENCY: &str = "splunk_frequency";

/// `scheduling.schedule.frequency` converts to a cron whose runs are not that
/// far apart.
pub const FREQUENCY_UNEVEN: &str = "splunk_frequency_uneven";

/// A `Real Time` rule sets an `earliest` or a `latest` that is not a
/// real-time one, so Splunk never runs it.
pub const REAL_TIME_BOUNDS: &str = "splunk_real_time_bounds";

/// Every code the block's conversion reports.
pub const CONSTRAINT_CODES: [&str; 1] = [FREQUENCY];

/// Every code [`advisories`] reports.
pub const ADVISORY_CODES: [&str; 2] = [FREQUENCY_UNEVEN, REAL_TIME_BOUNDS];

/// How often a `frequency` (`Nm`, `Nh`, `Nd`) asks a search to run: its unit
/// and its count, which Splunk takes as a cron step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Frequency {
    count: i64,
    unit: char,
}

/// The longest step Splunk takes for a unit, measured on Splunk Enterprise
/// 10.9 (splunk-1.0, Frequencies): it answers `400` to `*/61` minutes, `*/25`
/// hours and `*/31` days.
const fn longest_step(unit: char) -> Option<i64> {
    match unit {
        'm' => Some(60),
        'h' => Some(24),
        'd' => Some(30),
        _ => None,
    }
}

impl Frequency {
    /// The frequency `value` writes, when deploy converts it to a cron Splunk
    /// takes. It is split and counted as a lookback is ([`lookback_parts`],
    /// [`whole_count`]).
    fn read(value: &str) -> Option<Self> {
        let (count, unit) = lookback_parts(value);
        let unit = unit?;
        let longest = longest_step(unit)?;
        let count = whole_count(count.as_bytes()).filter(|count| (1..=longest).contains(count))?;
        Some(Self { count, unit })
    }

    /// Whether every two runs are `self` apart. A cron step starts again with
    /// each hour or day, so its count must divide the hour or the day. No
    /// count of days but 1 fits every month.
    const fn is_even(self) -> bool {
        match longest_step(self.unit) {
            Some(cycle) if self.unit != 'd' => cycle % self.count == 0,
            _ => self.count == 1,
        }
    }

    /// What to write in place of an uneven frequency.
    fn instead(self) -> String {
        let Self { count, unit } = self;
        if unit == 'd' {
            return "set `cron` to the days it should run, such as `0 6 * * 1` for every Monday"
                .to_owned();
        }
        let even = |count: &i64| {
            Self {
                count: *count,
                unit,
            }
            .is_even()
        };
        let longest = longest_step(unit).unwrap_or(count);
        let shorter = (1..count).rev().find(even).unwrap_or(1);
        let longer = (count..=longest).find(even).unwrap_or(longest);
        format!("use `{shorter}{unit}` or `{longer}{unit}`, or set `cron`")
    }
}

/// What a `schedule` writes for `frequency` when deploy reads it: not when
/// `cron` is set, which wins, nor when it is empty.
fn frequency_read<'a>(cron: Option<&str>, frequency: Option<&'a str>) -> Option<&'a str> {
    frequency.filter(|value| !value.is_empty() && cron.is_none_or(str::is_empty))
}

/// The `advanced` key deploy sends in place of the block's own schedule.
const CRON_SCHEDULE: &str = "cron_schedule";

/// Whether deploy converts `value` to a cron, which Splunk may refuse.
fn converts(value: &str) -> bool {
    let (count, unit) = lookback_parts(value);
    unit.is_some_and(|unit| longest_step(unit).is_some())
        && whole_count(count.as_bytes()).is_some_and(|count| count >= 1)
}

/// The message of `splunk_frequency` ([`FREQUENCY`]), when the schedule earns
/// it. An `advanced` `cron_schedule` (`replaced`) is sent in place of the
/// frequency's cron, which must then only convert.
fn refused_frequency(
    cron: Option<&str>,
    frequency: Option<&str>,
    replaced: bool,
) -> Option<String> {
    let value = frequency_read(cron, frequency)?;
    if Frequency::read(value).is_some() || replaced && converts(value) {
        return None;
    }
    Some(format!(
        "scheduling.schedule.frequency {} is not a whole number of minutes (1m to 60m), hours \
         (1h to 24h) or days (1d to 30d): Splunk refuses any other, set `cron` for a longer \
         schedule",
        repr::quote(value)
    ))
}

/// [`refused_frequency`] of a block.
fn refused_schedule(block: &SplunkConfig) -> Option<String> {
    let schedule = block.scheduling.as_ref()?.schedule.as_ref()?;
    let replaced = (block.advanced.as_ref()).is_some_and(|table| table.contains_key(CRON_SCHEDULE));
    refused_frequency(
        schedule.cron.as_deref(),
        schedule.frequency.as_deref(),
        replaced,
    )
}

/// [`refused_schedule`] as a `mode="after"` validator, at the key.
fn frequency_bounds(block: &SplunkConfig, node: Node<'_>, cx: &mut Context) -> bool {
    let Some(message) = refused_schedule(block) else {
        return true;
    };
    let path = ["scheduling", "schedule", "frequency"];
    let input = path
        .iter()
        .try_fold(node, |node, key| node.get(key))
        .unwrap_or(node);
    let [scheduling, schedule, frequency] = path;
    cx.at_key(scheduling, |cx| {
        cx.at_key(schedule, |cx| {
            cx.at_key(frequency, |cx| {
                cx.error(
                    crate::error::ErrorKind::Constraint(FREQUENCY),
                    message,
                    input,
                );
            });
        });
    });
    false
}

/// garde: [`refused_schedule`] on a value built in memory.
fn garde_schedule(block: &SplunkConfig, _pins: &Pins) -> garde::Result {
    match refused_schedule(block) {
        None => Ok(()),
        Some(message) => Err(garde::Error::new(format!("{FREQUENCY}: {message}"))),
    }
}

/// Whether a `scheduling.type` asks for a real-time search, in any case.
#[must_use]
pub fn is_real_time(kind: &str) -> bool {
    kind.to_lowercase() == "real time"
}

/// Whether a time the block writes is a real-time one (`rt`, `rt-5m`).
#[must_use]
pub fn is_real_time_bound(time: &str) -> bool {
    time.starts_with("rt")
}

/// Every advisory a rule's `splunk` block, as authored, earns
/// ([`ADVISORY_CODES`]).
pub fn advisories(rule: Node<'_>) -> Vec<super::Advisory> {
    let block = rule
        .get("configurations")
        .and_then(|node| node.get("splunk"));
    let Some((block, scheduling)) = block.and_then(|block| Some((block, block.get("scheduling")?)))
    else {
        return Vec::new();
    };
    let real_time = text(scheduling, "type").is_some_and(is_real_time);
    let found = if real_time {
        ordinary_bounds(block, scheduling)
    } else {
        uneven_frequency(block, scheduling)
    };
    found.into_iter().collect()
}

/// The text `node` writes under `key`.
fn text<'a>(node: Node<'a>, key: &str) -> Option<&'a str> {
    match node.get(key)?.value() {
        Value::Str(text) => Some(text),
        _ => None,
    }
}

/// Whether the block's `advanced` table sets `key`.
fn overrides(block: Node<'_>, key: &str) -> bool {
    block
        .get("advanced")
        .is_some_and(|table| table.get(key).is_some())
}

/// The advisory of `code` at `key` of the block's `scheduling`.
fn advisory(code: &'static str, key: [&str; 2], message: String) -> super::Advisory {
    super::Advisory {
        code,
        field_path: ["configurations", "splunk", "scheduling"]
            .into_iter()
            .chain(key)
            .map(ToOwned::to_owned)
            .collect(),
        message,
    }
}

/// `splunk_real_time_bounds` ([`REAL_TIME_BOUNDS`]): a `Real Time` rule whose
/// `earliest` or `latest` is not real-time, unless `advanced` sets the times
/// or the schedule itself.
fn ordinary_bounds(block: Node<'_>, scheduling: Node<'_>) -> Option<super::Advisory> {
    let set = [
        "is_scheduled",
        "dispatch.earliest_time",
        "dispatch.latest_time",
    ];
    if set.into_iter().any(|key| overrides(block, key)) {
        return None;
    }
    let timerange = scheduling.get("timerange")?;
    let (key, value) = ["earliest", "latest"].into_iter().find_map(|key| {
        let value = text(timerange, key).filter(|value| !value.is_empty())?;
        (!is_real_time_bound(value)).then_some((key, value))
    })?;
    Some(advisory(
        REAL_TIME_BOUNDS,
        ["timerange", key],
        format!(
            "{} is not a real-time {key} time, so this `Real Time` rule never runs. Leave \
             `earliest` and `latest` out, set `lookback` for the window to watch, or remove \
             `type` and set a `schedule`",
            repr::quote(value)
        ),
    ))
}

/// `splunk_frequency_uneven` ([`FREQUENCY_UNEVEN`]), unless `advanced` sends
/// another schedule.
fn uneven_frequency(block: Node<'_>, scheduling: Node<'_>) -> Option<super::Advisory> {
    let schedule = scheduling.get("schedule")?;
    let value = frequency_read(text(schedule, "cron"), text(schedule, "frequency"))
        .filter(|_| !overrides(block, CRON_SCHEDULE))?;
    let frequency = Frequency::read(value).filter(|frequency| !frequency.is_even())?;
    let restarts = match frequency.unit {
        'm' => "with each hour",
        'h' => "at midnight",
        _ => "with each month",
    };
    Some(advisory(
        FREQUENCY_UNEVEN,
        ["schedule", "frequency"],
        format!(
            "{} does not run every {}{}: Splunk starts the count again {restarts}. For even runs, \
             {}",
            repr::quote(value),
            frequency.count,
            frequency.unit,
            frequency.instead()
        ),
    ))
}

optional_model! {
    /// When the search runs (`SplunkSchedule`).
    SplunkSchedule = "SplunkSchedule" {
        /// `Nm`, `Nh`, or `Nd` (`5m`, `1h`, `1d`), at most `60m`, `24h` or `30d`. A cron step starts
        /// again with each hour, day or month, so `45m` or `7d` does not run evenly: use `cron`.
        frequency: String,
        /// Cron expression. Wins over `frequency` when both are set.
        cron: String,
        /// Anchor for `frequency` when the tenant mode is `custom`. Format `HHhmm` (`09h15`). Required
        /// at deploy for that mode.
        custom_time: String,
    }
}

/// A Splunk `lookback` (`Nm`, `Nh`, `Nd`): deploy writes it as an earliest
/// time in whole minutes (`splunk_timerange`), an `i64`. Validation accepts
/// exactly the lookbacks deploy writes for a tenant without `allow_skew` or
/// `schedule_offset`, and the empty one deploy leaves out: both read a
/// lookback with [`lookback_parts`] and [`lookback_minutes`] (proved,
/// #2654), so this refuses a count whose minutes do not fit
/// ([`MAX_LOOKBACK_MINUTES`]: `9999999999999999d`, #1928), a signed count
/// (`-5m`, `+5m`), which deploy once wrote as `--5m@m` (#2595), and any
/// other shape (`1w`, `hourly`), which deploy refuses.
pub fn check_lookback(value: &str) -> Result<(), Violation> {
    let (count, unit) = lookback_parts(value);
    // Accepted exactly when empty or `lookback_spec` has minutes; every
    // path below refuses.
    if value.is_empty() || lookback_accepted(count.as_bytes(), unit) {
        return Ok(());
    }
    let error = lookback_minutes(count.as_bytes(), unit).err();
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    if unit_minutes(unit).is_none() {
        return Err(not_a_lookback(value));
    }
    if count.strip_prefix(['-', '+']).is_some_and(digits) {
        return Err(Violation::value_error(format!(
            "Lookback {} must be a whole number of minutes, hours or days without a sign",
            repr::quote(value)
        )));
    }
    // A run of digits too long for an `i64` is too long too.
    if error == Some(LookbackError::TooLong) || digits(count) {
        return Err(Violation::value_error(format!(
            "Lookback {} is too long to express in minutes (at most {MAX_LOOKBACK_MINUTES} \
             minutes)",
            repr::quote(value)
        )));
    }
    Err(not_a_lookback(value))
}

/// A lookback's count, its surrounding blanks trimmed, and its unit: the
/// last character. Validation ([`check_lookback`]) and deploy
/// (`splunk_timerange`) split a lookback here.
pub fn lookback_parts(value: &str) -> (&str, Option<char>) {
    let mut chars = value.chars();
    let unit = chars.next_back();
    (chars.as_str().trim(), unit)
}

/// Why a lookback has no minutes, in the order deploy reports it.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LookbackError {
    /// The count is not a whole count within `i64`.
    NotACount,
    /// The unit is not `m`, `h` or `d`.
    NotAUnit,
    /// The minutes are past `i64::MAX`.
    TooLong,
}

/// The count ASCII `digits` write (`0` and leading zeros allowed), as
/// `str::parse::<i64>` reads digits: `None` for any other bytes, or a count
/// past `i64::MAX`.
#[expect(
    clippy::cast_possible_wrap,
    reason = "the value is checked at most i64::MAX before the cast"
)]
#[verus_spec(r => ensures r == whole_count_spec(digits@))]
pub fn whole_count(digits: &[u8]) -> Option<i64> {
    if digits.is_empty() {
        return None;
    }
    let mut value: u64 = 0;
    let mut fits = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < digits.len(),
            0 <= i <= digits.len(),
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] digits@[j]),
            value == saturated(decimal(digits@.take(i as int)) as int),
            fits == (decimal(digits@.take(i as int)) <= u64::MAX),
        decreases digits.len() - i,
    ))]
    while i < digits.len() {
        let b = digits[i];
        let d = match b {
            b'0'..=b'9' => u64::from(b - b'0'),
            _ => {
                proof! { assert(!is_digit(digits@[i as int])); }
                return None;
            }
        };
        proof! {
            assert(digits@.take(i + 1).drop_last() == digits@.take(i as int));
            lemma_digit(decimal(digits@.take(i as int)), d, value, fits);
        }
        fits = fits && value <= (u64::MAX - d) / 10;
        value = value.saturating_mul(10).saturating_add(d);
        i += 1;
    }
    proof! { assert(digits@.take(digits.len() as int) == digits@); }
    if fits && value <= 0x7fff_ffff_ffff_ffff {
        Some(value as i64)
    } else {
        None
    }
}

/// The minutes in a lookback's unit (`unit_minutes_spec`).
#[verus_spec(r => ensures r == unit_minutes_spec(unit))]
pub fn unit_minutes(unit: Option<char>) -> Option<i64> {
    match unit {
        Some('m') => Some(1),
        Some('h') => Some(60),
        Some('d') => Some(1440),
        _ => None,
    }
}

/// The minutes of a lookback of `count` (its digits, trimmed) and `unit`,
/// or why it has none: exactly `lookback_spec`, never a panic or an
/// overflow. Validation and deploy both read a lookback here.
#[verus_spec(r => ensures r == lookback_spec(count@, unit))]
pub fn lookback_minutes(count: &[u8], unit: Option<char>) -> Result<i64, LookbackError> {
    let Some(count) = whole_count(count) else {
        return Err(LookbackError::NotACount);
    };
    let Some(per) = unit_minutes(unit) else {
        return Err(LookbackError::NotAUnit);
    };
    match count.checked_mul(per) {
        Some(minutes) => Ok(minutes),
        None => Err(LookbackError::TooLong),
    }
}

/// Whether a lookback of `count` (its digits, trimmed) and `unit` has
/// minutes: what validation accepts ([`check_lookback`]), proved to be
/// `lookback_spec`'s `Ok` (#2654).
#[verus_spec(r => ensures r == lookback_spec(count@, unit) is Ok)]
pub fn lookback_accepted(count: &[u8], unit: Option<char>) -> bool {
    lookback_minutes(count, unit).is_ok()
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `digits` write a whole count: one ASCII digit or more, `0` and
/// leading zeros allowed.
pub open spec fn whole_digits(digits: Seq<u8>) -> bool {
    &&& digits.len() > 0
    &&& forall|i: int| 0 <= i < digits.len() ==> is_digit(#[trigger] digits[i])
}

/// The count `digits` write, as `str::parse::<i64>` reads ASCII digits:
/// `None` unless they are a whole count within `i64`.
pub open spec fn whole_count_spec(digits: Seq<u8>) -> Option<i64> {
    if whole_digits(digits) && decimal(digits) <= i64::MAX {
        Some(decimal(digits) as i64)
    } else {
        None
    }
}

/// The minutes in a lookback's unit: `m` 1, `h` 60, `d` 1440; `None` for
/// any other.
pub open spec fn unit_minutes_spec(unit: Option<char>) -> Option<i64> {
    match unit {
        Some('m') => Some(1),
        Some('h') => Some(60),
        Some('d') => Some(1440),
        _ => None,
    }
}

/// The minutes of a lookback of `count` and `unit`: the count times its
/// unit's minutes, when the count is one and the product fits an `i64`.
pub open spec fn lookback_spec(count: Seq<u8>, unit: Option<char>) -> Result<i64, LookbackError> {
    match whole_count_spec(count) {
        None => Err(LookbackError::NotACount),
        Some(c) => match unit_minutes_spec(unit) {
            None => Err(LookbackError::NotAUnit),
            Some(per) => if c * per <= i64::MAX {
                Ok((c * per) as i64)
            } else {
                Err(LookbackError::TooLong)
            },
        },
    }
}

} // verus!

/// A lookback that is not a whole number and a unit, which deploy refuses.
fn not_a_lookback(value: &str) -> Violation {
    Violation::value_error(format!(
        "Lookback {} must be a whole number followed by m, h or d (90m, 1h, 30d)",
        repr::quote(value)
    ))
}

/// The longest lookback deploy writes, in minutes: `i64::MAX`.
pub const MAX_LOOKBACK_MINUTES: i64 = i64::MAX;

/// `lookback` in the conversion: `null`, or a string [`check_lookback`]
/// accepts.
#[expect(
    clippy::option_option,
    reason = "a FromNode `with` function's signature: the outer Option is the conversion's \
              success, the inner the optional field's own value (as `sentinel::duration`)"
)]
fn lookback(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let value = String::from_node(node, cx)?;
    match check_lookback(&value) {
        Ok(()) => Some(Some(value)),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// garde: [`check_lookback`] on a present value.
#[expect(
    clippy::ref_option,
    reason = "garde's custom validator takes the field by reference as `&Option<T>`"
)]
fn garde_lookback(value: &Option<String>, _pins: &Pins) -> garde::Result {
    value.as_deref().map_or(Ok(()), |value| {
        check_lookback(value).map_err(Violation::into_garde)
    })
}

optional_model! {
    /// The window the search covers (`SplunkTimerange`).
    SplunkTimerange = "SplunkTimerange" {
        /// `Nm`, `Nh`, or `Nd`. Deploy converts it to a Splunk earliest time (`-90m@m`), including the
        /// tenant skew and offset.
        #[from_node(with = "lookback")]
        #[garde(custom(garde_lookback))]
        lookback: String,
        /// Raw Splunk earliest time. Wins over `lookback`.
        earliest: String,
        /// Raw Splunk latest time.
        latest: String,
    }
}

optional_model! {
    /// Cron or frequency, and the search time range (`SplunkScheduling`).
    SplunkScheduling = "SplunkScheduling" {
        /// `Real Time` deploys a real-time search, which Splunk starts by `schedule` (every minute
        /// when there is none) and keeps running over `timerange.lookback`. Any other non-empty value, or a `schedule` with no `type`, deploys `is_scheduled = 1`.
        r#type: String,
        /// Splunk `alert.expires` (`2h`, `1d`).
        expires: String,
        /// When the search runs.
        schedule: SplunkSchedule,
        /// Window the search covers.
        timerange: SplunkTimerange,
    }
}

optional_model! {
    /// Suppression window (`SplunkThrottling`).
    SplunkThrottling = "SplunkThrottling" {
        /// `alert.suppress.fields`, joined with commas.
        fields: Vec<String>,
        /// `alert.suppress.period`. When set, deploy also sets `alert.suppress` true.
        duration: String,
        /// `alert.suppress.group_name`.
        group_name: String,
    }
}

optional_model! {
    /// Alert threshold, severity, and throttling (`SplunkTrigger`).
    SplunkTrigger = "SplunkTrigger" {
        /// Splunk `counttype` (`number of events`, `number of hosts`, …).
        condition: String,
        /// Splunk `relation` (`greater than`, `less than`, …).
        comparator: String,
        /// Splunk `quantity`.
        threshold: i64,
        /// Splunk `alert.severity` (1–6). When omitted, deploy maps `response.alert_severity`.
        severity: i64,
        /// Splunk `alert_condition` search.
        custom_condition: String,
        /// `once` (any case) sets `alert.digest_mode` true. Any other value sets it false.
        r#type: String,
        /// Suppression window.
        throttling: SplunkThrottling,
    }
}

optional_model! {
    /// Notable event title and description (`SplunkNotableEvent`).
    SplunkNotableEvent = "SplunkNotableEvent" {
        /// `action.notable.param.rule_title`.
        title: String,
        /// `action.notable.param.rule_description`.
        description: String,
    }
}

optional_model! {
    /// Drilldown search name and query (`SplunkNotableDrilldown`).
    SplunkNotableDrilldown = "SplunkNotableDrilldown" {
        /// `action.notable.param.drilldown_name`.
        name: String,
        /// `action.notable.param.drilldown_search`.
        search: String,
    }
}

optional_model! {
    /// Enterprise Security notable event (`SplunkNotable`).
    SplunkNotable = "SplunkNotable" {
        /// Notable event title and description.
        event: SplunkNotableEvent,
        /// Drilldown search name and query.
        drilldown: SplunkNotableDrilldown,
        /// `action.notable.param.security_domain`, lowercased.
        security_domain: String,
    }
}

/// A risk object (`SplunkRiskObject`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SplunkRiskObject", description = "")]
#[from_node(model = "SplunkRiskObject")]
pub struct SplunkRiskObject {
    /// Result field holding the risk object.
    pub field: String,
    /// Risk object type (`system`, `user`, `other`).
    pub r#type: String,
    /// Risk score added to the object.
    pub score: i64,
}

/// A threat object (`SplunkThreatObject`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SplunkThreatObject", description = "")]
#[from_node(model = "SplunkThreatObject")]
pub struct SplunkThreatObject {
    /// Result field holding the threat object.
    pub field: String,
    /// Threat object type (`ip_address`, `domain`, …).
    pub r#type: String,
}

optional_model! {
    /// Enterprise Security risk action (`SplunkRisk`).
    SplunkRisk = "SplunkRisk" {
        /// `action.risk.param._risk_message`.
        message: String,
        /// Each item requires `field` (string), `type` (string), and `score` (int).
        risk_objects: Vec<SplunkRiskObject>,
        /// Each item requires `field` (string) and `type` (string).
        threat_objects: Vec<SplunkThreatObject>,
    }
}

optional_model! {
    /// What an email includes (`SplunkEmailInclude`).
    SplunkEmailInclude = "SplunkEmailInclude" {
        /// `action.email.include.results_link`.
        results_link: bool,
        /// `action.email.include.search`.
        search_string: bool,
        /// `action.email.include.trigger`.
        trigger_condition: bool,
        /// `action.email.include.trigger_time`.
        trigger_time: bool,
    }
}

optional_model! {
    /// Email action (`SplunkEmail`).
    SplunkEmail = "SplunkEmail" {
        /// Recipients.
        to: String,
        /// Carbon-copy recipients.
        cc: String,
        /// Blind carbon-copy recipients.
        bcc: String,
        /// Mail priority.
        priority: String,
        /// Subject line. Deploy key `action.email.subject`.
        subject: String,
        /// Body. Deploy key `action.email.message.alert`.
        message: String,
        /// `action.email.content_type`.
        content_type: String,
        /// `action.email.sendcsv` as 1 or 0.
        send_csv: bool,
        /// `action.email.sendpdf` as 1 or 0.
        send_pdf: bool,
        /// `action.email.inline` as 1 or 0.
        inline_results: bool,
        /// What the email includes: results link, search string, trigger condition and trigger time.
        include: SplunkEmailInclude,
    }
}

optional_model! {
    /// Notable, risk, and email actions (`SplunkActions`).
    SplunkActions = "SplunkActions" {
        /// Enterprise Security notable event. Sent only when the tenant has Enterprise Security
        /// enabled.
        notable: SplunkNotable,
        /// Enterprise Security risk action. Sent only when the tenant has Enterprise Security
        /// enabled.
        risk: SplunkRisk,
        /// Email action.
        email: SplunkEmail,
        /// The actions of the tenant's `actions_enabled` (its `default_actions` included) this
        /// rule may trigger. Unset: every one. `[]`: none. A name the tenant does not enable is
        /// ignored. A modifier sets it to narrow a rule's actions by status, flag or tenant.
        allowed: Vec<String>,
    }
}

platform_block! {
    /// Splunk saved search (`SplunkConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[garde(custom(garde_schedule))]
    #[schemars(rename = "SplunkConfig", description = "")]
    #[from_node(model = "SplunkConfig", after = "frequency_bounds")]
    pub struct SplunkConfig ["platform::splunk::1.0"] {
        /// The search the rule runs, in SPL.
        #[schemars(extend("tide.template.multiline" = true, "tide.template.spacer" = true))]
        #[from_node(with = "crate::objects::platform::query_text")]
        #[garde(custom(crate::objects::platform::garde_query_text))]
        pub query: String,
        /// Cron or frequency, and the search time range.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub scheduling: Option<SplunkScheduling>,
        /// Alert threshold, severity, and throttling.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub trigger: Option<SplunkTrigger>,
        /// Notable, risk, and email actions.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub actions: Option<SplunkActions>,
        /// Force the Enterprise Security correlation-search action on or off. `null` follows the
        /// tenant.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub correlation_search: Option<bool>,
        /// `savedsearches.conf` keys no other field sets, sent as written at deploy: a custom alert
        /// action's `action.<name>.param.*`, for instance. A value is a string, number, boolean
        /// (`1` or `0`) or `null` (empty). A key the block also sets takes this value.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(extend("tide.template.hide" = true))]
        #[from_node(with = "saved_search_table")]
        #[garde(custom(garde_saved_search_table))]
        pub advanced: Option<IndexMap<String, Option<SavedSearchValue>>>,
    }
}

/// A `savedsearches.conf` value in a Splunk block's `advanced` table:
/// `str | int | float | bool`, or `null`. Splunk stores every value as text,
/// so a list or a table has no meaning there.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum SavedSearchValue {
    /// A string.
    #[schemars(description = "")]
    Text(String),
    /// An integer.
    #[schemars(description = "")]
    Int(i64),
    /// A number.
    #[schemars(
        description = "",
        schema_with = "crate::objects::platform::number_schema"
    )]
    Float(f64),
    /// A boolean, sent as `1` or `0`.
    #[schemars(description = "")]
    Bool(bool),
}

/// The text of a blank `advanced` key's error.
const BLANK_KEY: &str = "a savedsearches.conf key must not be empty";

/// A key of the `advanced` table must not be blank.
fn check_saved_search_key(key: &str) -> Result<(), Violation> {
    if key.trim().is_empty() {
        Err(Violation::value_error(BLANK_KEY))
    } else {
        Ok(())
    }
}

/// `advanced` in the conversion: `null`, or a table of scalars whose keys
/// are not blank.
#[expect(
    clippy::option_option,
    reason = "a FromNode `with` function's signature: the outer Option is the conversion's \
              success, the inner the optional field's own value (as `optional_query_text`)"
)]
fn saved_search_table(
    node: Node<'_>,
    cx: &mut Context,
) -> Option<Option<IndexMap<String, Option<SavedSearchValue>>>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let table = IndexMap::<String, Option<SavedSearchValue>>::from_node(node, cx);
    let mut ok = true;
    if let Value::Map(entries) = node.value() {
        for entry in entries {
            if let Value::Str(key) = entry.key.value()
                && let Err(violation) = check_saved_search_key(key)
            {
                ok = false;
                cx.at_key(key, |cx| {
                    cx.at_key("[key]", |cx| violation.report(entry.key, cx));
                });
            }
        }
    }
    let table = table?;
    ok.then_some(Some(table))
}

/// garde: [`check_saved_search_key`] on every key of a present table.
#[expect(
    clippy::ref_option,
    reason = "garde's custom validator takes the field by reference as `&Option<T>` \
              (as `garde_optional_query_text`)"
)]
fn garde_saved_search_table(
    value: &Option<IndexMap<String, Option<SavedSearchValue>>>,
    _pins: &Pins,
) -> garde::Result {
    value
        .iter()
        .flat_map(IndexMap::keys)
        .try_for_each(|key| check_saved_search_key(key).map_err(Violation::into_garde))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::ValueRule;

    /// The runs of a cron step of `count` in a cycle of `length`, from
    /// `first`, as the distances from each run to the next, over the end of
    /// the cycle too.
    fn gaps(count: i64, first: i64, length: i64) -> std::collections::BTreeSet<i64> {
        let step = usize::try_from(count).unwrap();
        let runs: Vec<i64> = (first..first + length).step_by(step).collect();
        let next = runs.iter().skip(1).copied().chain([first + length]);
        runs.iter()
            .zip(next)
            .map(|(run, next)| next - run)
            .collect()
    }

    /// #4689, for every count of every unit: a frequency is refused exactly
    /// past Splunk's longest step, is even exactly when every two runs of its
    /// cron are that far apart, and what the message offers instead is even
    /// and on either side of it.
    #[test]
    fn every_splunk_frequency_is_even_warned_or_refused() {
        for (unit, cycles) in [('m', &[60][..]), ('h', &[24]), ('d', &[28, 29, 30, 31])] {
            for count in 0..=100 {
                let value = format!("{count}{unit}");
                let refused = refused_frequency(None, Some(&value), false);
                assert_eq!(
                    refused.is_none(),
                    (1..=longest_step(unit).unwrap()).contains(&count),
                    "{value}"
                );
                let Some(frequency) = Frequency::read(&value) else {
                    continue;
                };
                let first = i64::from(unit == 'd');
                let even = cycles
                    .iter()
                    .all(|length| gaps(count, first, *length) == [count].into());
                assert_eq!(frequency.is_even(), even, "{value}");
                if even || unit == 'd' {
                    continue;
                }
                let instead = frequency.instead();
                let offered: Vec<Frequency> =
                    instead.split('`').filter_map(Frequency::read).collect();
                let [shorter, longer] = offered[..] else {
                    panic!("{value}: {instead}");
                };
                assert!(shorter.is_even() && longer.is_even(), "{value}: {instead}");
                assert!(shorter.count < count && count < longer.count, "{instead}");
                let between = (shorter.count + 1..longer.count)
                    .any(|count| Frequency { count, unit }.is_even());
                assert!(!between, "{value}: {instead}");
            }
        }
    }

    #[test]
    fn a_splunk_frequency_is_judged_only_when_deploy_reads_it() {
        for value in [
            "0m", "1w", "hourly", "-5m", "+5m", "5", "m", " ", "1.5h", "5M", "90m",
        ] {
            let message = refused_frequency(None, Some(value), false).unwrap();
            assert!(message.contains(&repr::quote(value)), "{message}");
            assert!(
                refused_frequency(Some(""), Some(value), false).is_some(),
                "{value}"
            );
            assert_eq!(
                refused_frequency(Some("0 * * * *"), Some(value), false),
                None
            );
            // `advanced` sends another cron: deploy still converts this one.
            assert_eq!(
                refused_frequency(None, Some(value), true).is_none(),
                value == "90m",
                "{value}"
            );
        }
        assert_eq!(refused_frequency(None, None, false), None);
        assert_eq!(refused_frequency(None, Some(""), false), None);
        for value in ["5m", " 5 m", "05m", "60m", "24h", "30d"] {
            assert_eq!(
                refused_frequency(None, Some(value), false),
                None,
                "{value:?}"
            );
        }
    }

    /// The conversion reports the code at its key; garde on a value built in
    /// memory.
    #[test]
    fn a_refused_splunk_frequency_in_the_conversion_and_garde() {
        let block = |rest: &str| {
            let text = format!(
                "schema: platform::splunk::1.0\nstatus: RELEASE\nquery: index=main\n{rest}"
            );
            let document = crate::node::load(&text).unwrap();
            let mut cx = Context::new();
            let block = SplunkConfig::from_node(document.root_node().unwrap(), &mut cx);
            (block, cx.into_errors())
        };
        let refused = "scheduling: {schedule: {frequency: 90m}}\n";
        let (none, errors) = block(refused);
        assert!(none.is_none());
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(
            errors[0].kind,
            crate::error::ErrorKind::Constraint(FREQUENCY)
        );
        let path = ["scheduling", "schedule", "frequency"]
            .map(|key| crate::error::PathSegment::Key(key.into()));
        assert_eq!(errors[0].path, path);
        // Deploy sends the `advanced` cron, which Splunk takes.
        let sent = "advanced: {cron_schedule: '0 */2 * * *'}\n";
        let (built, errors) = block(&format!("{refused}{sent}"));
        assert_eq!(errors.len(), 0, "{errors:?}");
        let mut built = built.unwrap();
        built.validate_with(&Pins::default()).unwrap();
        built.advanced = None;
        let error = built.validate_with(&Pins::default()).unwrap_err();
        assert!(error.to_string().contains(FREQUENCY), "{error}");
    }

    /// A `Real Time` rule with an ordinary time is told it never runs, at the
    /// first such time, unless `advanced` writes the search itself; its
    /// schedule, which only starts it, is not judged.
    #[test]
    fn a_real_time_rule_with_an_ordinary_time_is_an_advisory() {
        let found = |scheduling: &str, advanced: &str| {
            let text = format!(
                "configurations:\n  splunk:\n    scheduling: {scheduling}\n    advanced: {advanced}\n"
            );
            let document = crate::node::load(&text).unwrap();
            advisories(document.root_node().unwrap())
                .into_iter()
                .map(|advisory| (advisory.code, advisory.field_path.join(".")))
                .collect::<Vec<_>>()
        };
        for (timerange, key) in [
            ("{earliest: -15m, latest: now}", Some("earliest")),
            ("{lookback: 60m, latest: now}", Some("latest")),
            ("{earliest: rt-5m, latest: now}", Some("latest")),
            ("{earliest: rt-5m, latest: rt}", None),
            ("{earliest: '', lookback: 5m}", None),
            ("{lookback: 60m}", None),
        ] {
            for kind in ["Real Time", "real time"] {
                let scheduling = format!(
                    "{{type: {kind}, schedule: {{frequency: 45m}}, timerange: {timerange}}}"
                );
                let path = |key| format!("configurations.splunk.scheduling.timerange.{key}");
                let expected = Vec::from_iter(key.map(|key| (REAL_TIME_BOUNDS, path(key))));
                assert_eq!(found(&scheduling, "{}"), expected, "{timerange}");
                for key in [
                    "is_scheduled",
                    "dispatch.earliest_time",
                    "dispatch.latest_time",
                ] {
                    let advanced = format!("{{{key}: '1'}}");
                    assert_eq!(found(&scheduling, &advanced), [], "{timerange} {key}");
                }
            }
        }
        let scheduled = "{type: Scheduled, timerange: {earliest: -15m, latest: now}}";
        assert_eq!(found(scheduled, "{}"), []);
        assert_eq!(found("{schedule: {frequency: 45m}}", "{}").len(), 1);
        assert_eq!(
            found(
                "{schedule: {frequency: 45m}}",
                "{cron_schedule: '0 * * * *'}"
            ),
            []
        );
    }

    #[test]
    fn an_uneven_splunk_frequency_is_an_advisory() {
        let found = |schedule: &str| {
            let text = format!(
                "configurations:\n  splunk:\n    scheduling:\n      schedule: {schedule}\n"
            );
            let document = crate::node::load(&text).unwrap();
            advisories(document.root_node().unwrap())
                .into_iter()
                .map(|advisory| {
                    (
                        advisory.code,
                        advisory.field_path.join("."),
                        advisory.message,
                    )
                })
                .collect::<Vec<_>>()
        };
        let path = "configurations.splunk.scheduling.schedule.frequency".to_owned();
        assert_eq!(
            found("{frequency: 45m}"),
            [(
                FREQUENCY_UNEVEN,
                path.clone(),
                "\"45m\" does not run every 45m: Splunk starts the count again with each hour. \
                 For even runs, use `30m` or `60m`, or set `cron`"
                    .to_owned()
            )]
        );
        assert_eq!(
            found("{frequency: 7d}"),
            [(
                FREQUENCY_UNEVEN,
                path,
                "\"7d\" does not run every 7d: Splunk starts the count again with each month. \
                 For even runs, set `cron` to the days it should run, such as `0 6 * * 1` for \
                 every Monday"
                    .to_owned()
            )]
        );
        assert!(found("{frequency: 5h}")[0].2.contains("at midnight"));
        for schedule in [
            "{frequency: 15m}",
            "{frequency: 90m}",
            "{frequency: 45m, cron: '*/45 * * * *'}",
            "{cron: '0 * * * *'}",
            "{}",
            "none",
        ] {
            assert_eq!(found(schedule), [], "{schedule}");
        }
    }

    /// A lookback whose minutes fit an `i64` passes; one more, or a count
    /// too long for any integer, is refused, as deploy refuses it (#1928).
    #[test]
    fn splunk_lookbacks_are_bounded_by_what_deploy_converts() {
        for text in [
            "90m",
            "1h",
            "30d",
            "9223372036854775807m",
            "153722867280912930h",
            "6405119470038038d",
            "",
            " 5m",
            "5 m",
            "007h",
        ] {
            assert_eq!(check_lookback(text), Ok(()), "{text:?}");
        }
        for text in [
            "9999999999999999d",
            "6405119470038039d",
            "153722867280912931h",
            "9223372036854775808m",
            "99999999999999999999999999999999999999999d",
        ] {
            let violation = check_lookback(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text:?}");
            assert!(violation.message.contains("too long"), "{text:?}");
        }
        assert_eq!(
            check_lookback("9999999999999999d").unwrap_err().message,
            "Lookback \"9999999999999999d\" is too long to express in minutes (at most \
             9223372036854775807 minutes)"
        );
    }

    /// #2595: a signed count is refused, as deploy refuses it, where it once
    /// passed and deployed as the earliest time `--5m@m`.
    #[test]
    fn signed_splunk_lookbacks_are_refused() {
        for text in ["-5m", "+5m", " -1h", "-0d", "-9999999999999999d"] {
            let violation = check_lookback(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text:?}");
        }
        assert_eq!(
            check_lookback("-5m").unwrap_err().message,
            "Lookback \"-5m\" must be a whole number of minutes, hours or days without a sign"
        );
        assert_eq!(check_lookback("0m"), Ok(()));
    }

    /// #2654: a lookback deploy refuses for its shape is refused at
    /// validation too, where it once passed and failed only at deploy.
    #[test]
    fn a_lookback_deploy_cannot_write_is_refused() {
        for text in [
            "1w", "hourly", "1é", "😀", "m", " m", "5m ", "1.5h", "x5d", "٣m",
        ] {
            let violation = check_lookback(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text:?}");
            assert!(
                violation.message.contains("whole number followed by"),
                "{text:?}"
            );
        }
        assert_eq!(
            check_lookback("1w").unwrap_err().message,
            "Lookback \"1w\" must be a whole number followed by m, h or d (90m, 1h, 30d)"
        );
    }
}
