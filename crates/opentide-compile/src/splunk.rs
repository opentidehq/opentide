//! Splunk: the saved search a deploy writes on one tenant.
//!
//! A write's `url` is the one the Splunk client sends to: the tenant's
//! saved searches under its app's namespace ([`saved_searches`]), and the
//! saved search's percent-encoded name for an update. The saved search is created
//! (it is not there yet), then updated with its settings, then with the
//! settings Splunk takes only once the others are set (`alert.suppress`,
//! `is_scheduled`, `actions`, `search`).

use opentide_schema::objects::platform::splunk::{
    LookbackError, SavedSearchValue, SplunkActions, SplunkConfig, SplunkScheduling, SplunkTrigger,
    is_real_time, is_real_time_bound, lookback_minutes, lookback_parts, whole_count,
};
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::splunk::{lookback_spec, whole_count_spec};
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Write};
use crate::json::{Json, Object};
use crate::path::NotASegment;
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's key under `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Splunk";

/// The minute and hour a frequency schedule runs at: drawn at random
/// (`frequency_scheduling = "random"`, the client's `randrange`) or the
/// clock's (`"current"`), as the caller reads them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Clock {
    /// The random minute (0 to 59) and hour (0 to 23).
    pub random: (u32, u32),
    /// The current UTC minute and hour.
    pub now: (u32, u32),
}

impl Clock {
    /// The clock of a deploy of the rule `uuid` at `now`: the minute and
    /// hour a `random` schedule runs at come from the rule's UUID
    /// ([`rule_minute_and_hour`]), so a rule deployed again as it is keeps
    /// its schedule, and `current` reads `now` in UTC.
    pub fn for_rule(uuid: &str, now: jiff::Timestamp) -> Self {
        let civil = jiff::tz::Offset::UTC.to_datetime(now);
        Self {
            random: rule_minute_and_hour(uuid),
            now: (
                u32::try_from(civil.minute()).unwrap_or(0),
                u32::try_from(civil.hour()).unwrap_or(0),
            ),
        }
    }
}

/// The minute (0 to 59) and hour (0 to 23) a `random` schedule of the rule
/// `uuid` runs at (#1711): one of the day's 1440 minutes, from an FNV-1a
/// hash of all 16 bytes of the UUID, so rules spread over the day whatever
/// their UUIDs share (`00000000-…` ones too), and a rule keeps its minute
/// on every deploy. A UUID is read in any case, with or without hyphens or
/// braces; text that is not one is hashed as it is.
pub fn rule_minute_and_hour(uuid: &str) -> (u32, u32) {
    match opentide_core::ids::parse(uuid) {
        Some(parsed) => minute_and_hour(parsed.as_bytes()),
        None => minute_and_hour(uuid.as_bytes()),
    }
}

/// The minute and hour of the day's minute FNV-1a gives `bytes`
/// ([`rule_minute_and_hour`]): `fnv1a % 1440` as minute and hour, so a
/// minute under 60 and an hour under 24 for every input, without a panic.
#[verus_spec(r =>
    ensures
        r.0 < 60,
        r.1 < 24,
        r.0 == (fnv1a(bytes@) % 1440) % 60,
        r.1 == (fnv1a(bytes@) % 1440) / 60,
)]
pub fn minute_and_hour(bytes: &[u8]) -> (u32, u32) {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes.len(),
            hash == fnv1a(bytes@.take(i as int)),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        proof! {
            assert(bytes@.take(i + 1).drop_last() == bytes@.take(i as int));
        }
        hash = (hash ^ u64::from(bytes[i])).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    proof! { assert(bytes@.take(bytes.len() as int) == bytes@); }
    let minute_of_day = (hash % 1440) as u32;
    (minute_of_day % 60, minute_of_day / 60)
}

/// Why a frequency's count is no cron step.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NotAStep {
    /// Not a whole count within `i64`: a sign is refused, since `-5m` once
    /// wrote the cron `*/-5 * * * *` (#2595).
    NotACount,
    /// `0`: a step of 0 (`*/0`) is no schedule.
    Zero,
}

/// The cron step of a frequency's count (its digits, trimmed): a whole
/// count, so the step is positive for every input.
#[verus_spec(r =>
    ensures
        match r {
            Ok(step) => step >= 1 && whole_count_spec(count@) == Some(step),
            Err(NotAStep::NotACount) => whole_count_spec(count@) is None,
            Err(NotAStep::Zero) => whole_count_spec(count@) == Some(0i64),
        },
)]
pub fn cron_step(count: &[u8]) -> Result<i64, NotAStep> {
    match whole_count(count) {
        None => Err(NotAStep::NotACount),
        Some(0) => Err(NotAStep::Zero),
        Some(step) => Ok(step),
    }
}

/// Why a lookback's stretched minutes are no earliest time.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NotEarliest {
    /// The offset takes the minutes past `i64`.
    TooLong,
    /// The offset (or a negative skew) takes the minutes below 0, which
    /// would write `--40m@m` (#2595).
    Negative,
}

/// The minutes of an earliest time: `stretched` moved by `offset`, never
/// below 0 and never an overflow, so [`splunk_timerange`] writes only
/// `-<N>m@m` with `N >= 0`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(total) => total >= 0 && total == offset + stretched,
            Err(NotEarliest::TooLong) => offset + stretched < i64::MIN || offset + stretched
                > i64::MAX,
            Err(NotEarliest::Negative) => offset + stretched < 0,
        },
)]
pub fn earliest_minutes(stretched: i64, offset: i64) -> Result<i64, NotEarliest> {
    match offset.checked_add(stretched) {
        None => Err(NotEarliest::TooLong),
        Some(total) => {
            if total < 0 {
                Err(NotEarliest::Negative)
            } else {
                Ok(total)
            }
        }
    }
}

/// Why a lookback has no earliest time ([`timerange_minutes`]).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimerangeError {
    /// The count is not a whole count within `i64`.
    NotACount,
    /// The unit is not `m`, `h` or `d`.
    NotAUnit,
    /// The minutes, stretched or moved, are past `i64`.
    TooLong,
    /// The offset (or a negative skew) takes the minutes below 0: the
    /// minutes once stretched, before the offset.
    Negative(i64),
}

/// `minutes` stretched by `skew` (0.1 for 10 %), rounded half to even;
/// `None` past `i64`. A skew of `0` gives the minutes as they are.
/// Trusted (floating point is out of the proofs' reach): only that it
/// returns, and the same for the same minutes and skew (`stretched_by`);
/// docs/internal/proofs.md.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == stretched_by(minutes, skew))]
fn stretch_by(minutes: i64, skew: f64) -> Option<i64> {
    stretch(minutes, skew)
}

/// The minutes of a lookback's earliest time (`splunk_timerange`): the
/// lookback of `count` (its digits, trimmed) and `unit` as validation reads
/// it (`lookback_minutes`), stretched by `skew` when there is one, and
/// moved by `offset`.
///
/// Proved (#2654): the minutes are exactly the lookback's (`lookback_spec`),
/// stretched, plus the offset, and never below 0; there are none only when
/// validation refuses the lookback or that sum is below 0 or past `i64`. So
/// without a skew or an offset deploy writes a lookback exactly when
/// validation accepts it, and as validation reads it.
#[verus_spec(r =>
    ensures
        r matches Ok(total) ==> total >= 0,
        match (r, window_minutes(count@, unit, skew)) {
            (Ok(total), Some(window)) => total == window + offset,
            (Ok(_), None) => false,
            (Err(TimerangeError::Negative(stretched)), Some(window)) => stretched == window
                && window + offset < 0,
            (Err(TimerangeError::Negative(_)), None) => false,
            (Err(_), Some(window)) => window + offset < i64::MIN || window + offset > i64::MAX,
            (Err(_), None) => true,
        },
        skew is None && offset == 0 ==> match r {
            Ok(total) => lookback_spec(count@, unit) == Ok::<i64, LookbackError>(total),
            Err(_) => lookback_spec(count@, unit) is Err,
        },
)]
pub fn timerange_minutes(
    count: &[u8],
    unit: Option<char>,
    skew: Option<f64>,
    offset: i64,
) -> Result<i64, TimerangeError> {
    let minutes = match lookback_minutes(count, unit) {
        Ok(minutes) => minutes,
        Err(LookbackError::NotACount) => return Err(TimerangeError::NotACount),
        Err(LookbackError::NotAUnit) => return Err(TimerangeError::NotAUnit),
        Err(LookbackError::TooLong) => return Err(TimerangeError::TooLong),
    };
    proof! {
        assert(minutes >= 0) by {
            assert(whole_count_spec(count@) matches Some(c) && c >= 0);
        }
    }
    let stretched = match skew {
        None => minutes,
        Some(skew) => match stretch_by(minutes, skew) {
            Some(stretched) => stretched,
            None => return Err(TimerangeError::TooLong),
        },
    };
    match earliest_minutes(stretched, offset) {
        Ok(total) => Ok(total),
        Err(NotEarliest::TooLong) => Err(TimerangeError::TooLong),
        Err(NotEarliest::Negative) => Err(TimerangeError::Negative(stretched)),
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `minutes` stretched by `skew`, or `None` past `i64`: floating point, so
/// only that `stretch_by` gives it (docs/internal/proofs.md).
pub uninterp spec fn stretched_by(minutes: i64, skew: f64) -> Option<i64>;

/// The minutes a search looks back over before the offset: the lookback as
/// validation reads it, stretched by the skew when there is one. `None` for
/// a lookback validation refuses, or one stretched past `i64`.
pub open spec fn window_minutes(count: Seq<u8>, unit: Option<char>, skew: Option<f64>) -> Option<
    i64,
> {
    match (lookback_spec(count, unit), skew) {
        (Ok(minutes), None) => Some(minutes),
        (Ok(minutes), Some(skew)) => stretched_by(minutes, skew),
        (Err(_), _) => None,
    }
}

/// FNV-1a's 64-bit hash of `bytes`: a left fold from the offset basis, each
/// byte XORed in, then a wrapping multiply by the prime.
pub open spec fn fnv1a(bytes: Seq<u8>) -> u64
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        0xcbf2_9ce4_8422_2325
    } else {
        (fnv1a(bytes.drop_last()) ^ (bytes.last() as u64)).wrapping_mul(0x0100_0000_01b3)
    }
}

} // verus!

/// The frequency mode: unset is `random`, an
/// unknown value `current`.
fn timerange_mode(value: Option<&Json>) -> &str {
    match value.filter(|value| value.is_filled()) {
        None => "random",
        Some(Json::Str(mode)) if matches!(mode.as_str(), "random" | "current" | "custom") => mode,
        Some(_) => "current",
    }
}

/// A whole number that may be negative (`schedule_offset`), surrounding
/// spaces allowed.
fn signed(text: &str) -> Option<i64> {
    text.trim().parse().ok()
}

fn invalid(message: &str) -> CompileError {
    CompileError::failed(DISPLAY, message)
}

/// The cron of a frequency (`cron_to_timeframe`): `15m`, `2h` or `1d`.
/// Without a `clock` (a dry run), the minute and hour a `random` or
/// `current` schedule runs at are the placeholders `<send-time:minute>` and
/// `<send-time:hour>`. [`compile`] knows the rule, so its dry run shows a
/// `random` schedule's minute and hour, which come from the rule's UUID
/// ([`rule_minute_and_hour`]).
pub fn cron_to_timeframe(
    frequency: &str,
    mode: &str,
    custom_time: Option<&str>,
    clock: Option<Clock>,
) -> Result<String, CompileError> {
    timeframe(
        frequency,
        mode,
        custom_time,
        clock.map(|clock| clock.random),
        clock.map(|clock| clock.now),
    )
}

/// [`cron_to_timeframe`] with the `random` minute and hour and the `now`
/// ones each known or not: one not known is a `<send-time:…>` placeholder.
fn timeframe(
    frequency: &str,
    mode: &str,
    custom_time: Option<&str>,
    random: Option<(u32, u32)>,
    now: Option<(u32, u32)>,
) -> Result<String, CompileError> {
    let mut chars = frequency.chars();
    let unit = chars.next_back();
    let count = match cron_step(chars.as_str().trim().as_bytes()) {
        Ok(step) => step,
        Err(NotAStep::NotACount) => {
            return Err(invalid(&format!(
                "frequency {frequency:?} must be a whole number followed by m, h or d"
            )));
        }
        Err(NotAStep::Zero) => {
            return Err(invalid(&format!(
                "frequency {frequency:?} must be at least 1 followed by m, h or d"
            )));
        }
    };
    let (minute, hour) = match (mode, random, now) {
        ("random", None, _) | ("current", _, None) => {
            (deploy::send_time("minute"), deploy::send_time("hour"))
        }
        ("random", Some((minute, hour)), _) => (minute.to_string(), hour.to_string()),
        ("current", _, Some((minute, hour))) => (format!("{minute:02}"), format!("{hour:02}")),
        _ => {
            let Some(custom) = custom_time.filter(|custom| !custom.is_empty()) else {
                return Err(invalid(
                    "When selecting a custom time, you need to input a time in the correct \
                     format: HHhmm.",
                ));
            };
            let parts: Vec<&str> = custom.split('h').collect();
            let [hour, minute] = parts.as_slice() else {
                return Err(invalid(&format!("custom_time {custom:?} is not HHhmm")));
            };
            ((*minute).to_owned(), (*hour).to_owned())
        }
    };
    Ok(match unit {
        Some('m') => format!("*/{count} * * * *"),
        Some('h') => format!("{minute} */{count} * * *"),
        Some('d') => format!("{minute} {hour} */{count} * *"),
        _ => {
            return Err(invalid(
                "Time unit not supported by the crontab converter (expects m, h or d)",
            ));
        }
    })
}

/// The times of a real-time search that watches the last `lookback`, as Splunk
/// Web writes them (`rt-5m`, `rt-0m`): Splunk refuses a search where one of the
/// two is real-time and the other is not (#4701). The tenant's skew and offset
/// make room for late runs, which a search that never stops does not have.
fn real_time_window(lookback: &str) -> Result<(String, String), CompileError> {
    // Refuses the lookbacks a scheduled search refuses, with its messages.
    splunk_timerange(lookback, None, 0)?;
    let (count, unit) = lookback_parts(lookback);
    let count = whole_count(count.as_bytes()).unwrap_or_default();
    let unit = unit.map(String::from).unwrap_or_default();
    Ok((format!("rt-{count}{unit}"), format!("rt-0{unit}")))
}

/// The earliest time of a lookback (`splunk_timerange`): `-<minutes>m@m`,
/// the minutes stretched by `skew` (0.1 for 10 %; `None` for no skew) and
/// moved by `offset`, rounded half to even. The minutes are
/// [`timerange_minutes`]' (proved, #2654): never below 0, and without a
/// skew or an offset exactly the lookback validation accepts.
pub fn splunk_timerange(
    time: &str,
    skew: Option<f64>,
    offset: i64,
) -> Result<String, CompileError> {
    let too_long = || {
        invalid(&format!(
            "lookback {time:?} is too long to express in minutes"
        ))
    };
    let (count, unit) = lookback_parts(time);
    match timerange_minutes(count.as_bytes(), unit, skew, offset) {
        Ok(total) => Ok(format!("-{total}m@m")),
        Err(TimerangeError::NotACount) => Err(invalid(&format!(
            "lookback {time:?} must be a whole number followed by m, h or d"
        ))),
        Err(TimerangeError::NotAUnit) => Err(invalid(
            "Time unit not supported by the Splunk earliest-time converter (expects m, h or d)",
        )),
        Err(TimerangeError::TooLong) => Err(too_long()),
        Err(TimerangeError::Negative(stretched)) => Err(invalid(&format!(
            "lookback {time:?} is {} minutes once allow_skew and schedule_offset apply: the \
             earliest time cannot be after the search runs",
            i128::from(offset) + i128::from(stretched)
        ))),
    }
}

/// `minutes` stretched by `skew` (0.1 for 10 %), rounded half to even;
/// `None` past `i64`. Without a skew (`0`), the minutes as they are: a
/// lookback validation accepts is written exactly, `i64::MAX` minutes
/// included, where the float step rounds a count past 2^53.
fn stretch(minutes: i64, skew: f64) -> Option<i64> {
    if skew == 0.0 {
        return Some(minutes);
    }
    #[expect(
        clippy::cast_precision_loss,
        reason = "a lookback past 2^53 minutes (17 billion years) may round; it cannot wrap"
    )]
    let stretched = (minutes as f64 * (skew + 1.0)).round_ties_even();
    // `i64::MAX as f64` rounds up to 2^63, itself out of range: the bound is exclusive.
    #[expect(
        clippy::cast_precision_loss,
        reason = "the bounds of i64 as f64 are exactly -2^63 and 2^63"
    )]
    let in_range =
        stretched.is_finite() && stretched >= i64::MIN as f64 && stretched < i64::MAX as f64;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "checked: a whole number inside i64's range"
    )]
    in_range.then_some(stretched as i64)
}

/// The tenant's settings.
struct Settings {
    actions: Vec<String>,
    default_actions: Vec<String>,
    timing: Timing,
    enterprise_security: bool,
}

/// What a tenant's `setup` changes of when a rule runs and what it reads.
struct Timing {
    /// `frequency_scheduling` ([`timerange_mode`]).
    mode: String,
    /// `allow_skew`; `None` when unset or `0`.
    skew: Option<f64>,
    /// `schedule_offset`, in minutes.
    offset: i64,
}

impl Timing {
    /// The timing a tenant's `setup` table sets ([`Json::Null`] for none).
    fn read(setup: &Json) -> Result<Self, CompileError> {
        let (skew, offset) = skew_and_offset(setup)?;
        let mode = setup
            .get("frequency_scheduling")
            .filter(|value| !value.is_null());
        Ok(Self {
            mode: timerange_mode(mode).to_owned(),
            skew,
            offset,
        })
    }
}

/// The tenant's `allow_skew` (0.1 for 10 %; `None` when unset or 0) and
/// `schedule_offset` (minutes), read from its `setup`: what deploy writes into
/// `dispatch.earliest_time`.
fn skew_and_offset(setup: &Json) -> Result<(Option<f64>, i64), CompileError> {
    let value = |key: &str| setup.get(key).filter(|value| !value.is_null());
    let skew = match value("allow_skew").filter(|value| value.is_filled()) {
        Some(value) => Json::to_text(value)
            .replace('%', "e-2")
            .trim()
            .parse::<f64>()
            .map_err(|_| {
                invalid(&format!(
                    "allow_skew must be a number or a percentage, got {:?}",
                    Json::to_text(value)
                ))
            })?,
        None => 0.0,
    };
    // No skew and a skew of 0 are the same: the minutes as they are.
    let skew = (skew != 0.0).then_some(skew);
    let offset = match value("schedule_offset") {
        None => 0,
        Some(Json::Int(offset)) => *offset,
        Some(value) => signed(&Json::to_text(value)).ok_or_else(|| {
            invalid(&format!(
                "schedule_offset must be an integer, got {:?}",
                Json::to_text(value)
            ))
        })?,
    };
    Ok((skew, offset))
}

fn settings(tenant: &Tenant) -> Result<Settings, CompileError> {
    Ok(Settings {
        actions: deploy::texts(deploy::setup(tenant, "actions_enabled")),
        default_actions: deploy::texts(deploy::setup(tenant, "default_actions")),
        timing: Timing::read(&tenant.setup)?,
        enterprise_security: enterprise_security(tenant)?,
    })
}

/// Whether the tenant runs Splunk Enterprise Security: `enterprise_security`
/// is `true`, or unset and off. Any other value, a `$NAME` placeholder
/// included, is an error that names the key.
pub fn enterprise_security(tenant: &Tenant) -> Result<bool, CompileError> {
    deploy::setup_switch(tenant, "enterprise_security", false)
        .map_err(|error| invalid(&error.to_string()))
}

/// Whether a rule's saved search is a correlation search on `tenant`: what its
/// block's `correlation_search` says, else what the tenant runs
/// ([`enterprise_security`], whose error it gives).
pub fn correlation_search(block: Option<&Json>, tenant: &Tenant) -> Result<bool, CompileError> {
    match block.and_then(|block| block.get("correlation_search")) {
        Some(Json::Bool(set)) => Ok(*set),
        _ => enterprise_security(tenant),
    }
}

/// The name a rule's saved search has, which every request about it names: the
/// rule's `name`, trimmed, with ` - Rule` added for a correlation search.
pub fn saved_search_name(name: &str, correlation: bool) -> String {
    let mut name = name.trim().to_owned();
    if correlation {
        name.push_str(" - Rule");
    }
    name
}

/// A switch as Splunk's `1` or `0`.
fn flag(on: bool) -> Json {
    Json::Int(i64::from(on))
}

/// The search a rule deploys: its block's `query`, trimmed, exactly as
/// the author wrote it. Nothing is appended (0.28.1 appended an `eval` of
/// `MDR_UUID` and `MDR_status` and a site's mapping macro).
pub fn create_query(block: &Json) -> String {
    block
        .get("query")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .trim()
        .to_owned()
}

/// What starts the last line of a saved search's `description`, before the
/// rule's UUID: how a deploy finds the saved searches an earlier name of the
/// rule left (#1657), with no state and nothing added to the search.
pub const RULE_MARKER: &str = "opentide rule ";

/// *description* with the line that names the rule *uuid* after it.
pub fn described(description: &str, uuid: &str) -> String {
    let description = description.trim_end();
    if description.is_empty() {
        format!("{RULE_MARKER}{uuid}")
    } else {
        format!("{description}\n\n{RULE_MARKER}{uuid}")
    }
}

/// The description a retirement sends to name *rule* (the rule's own,
/// [`described`]), which [`compile`] leaves out for a DELETION status: the
/// Splunk `Deployer` deletes, after the saved search, the ones an earlier
/// name of the rule left.
pub fn retired_description(rule: &Rule) -> String {
    described(rule.description(), &crate::rule::canonical_uuid(&rule.uuid))
}

/// The rule a saved search's *description* names ([`described`]): the
/// UUID on its last line that is not blank, when that line is the marker's.
/// Text after the marker that is not a UUID names no rule: a person wrote it.
pub fn marked_rule(description: &str) -> Option<&str> {
    description
        .lines()
        .rev()
        .map(str::trim)
        .find(|line| !line.is_empty())?
        .strip_prefix(RULE_MARKER)
        .map(str::trim)
        .filter(|uuid| opentide_core::ids::canonical(uuid).is_some())
}

/// The saved search's settings from the block, as the model reads it and as
/// the rule wrote it (`written`: a `schedule` of nothing but `null`s still
/// schedules the search, which the model cannot tell from an absent one).
/// `status` is the rule's, as [`deploy::status`] reads it.
#[expect(
    clippy::too_many_arguments,
    reason = "the status the routing read travels beside the model's block (#3149)"
)]
fn saved_search_settings(
    cx: &Context<'_>,
    rule: &Rule,
    block: &SplunkConfig,
    status: &str,
    written: &Json,
    settings: &Settings,
    clock: Option<Clock>,
    correlation: bool,
) -> Result<Object, CompileError> {
    let mut config = Object::new();
    let name = rule.name.trim();
    run_settings(
        &mut config,
        &rule.uuid,
        block,
        written,
        &settings.timing,
        clock,
    )?;
    if !config.contains_key("alert.severity") && rule.response().is_some() {
        let severity = match rule.alert_severity() {
            "Informational" => 2,
            "Medium" => 4,
            "High" => 5,
            "Critical" => 6,
            _ => 3,
        };
        config.insert("alert.severity".into(), Json::Int(severity));
    }
    if deploy::strategy(cx, DISPLAY, status)? == StatusStrategy::Disablement {
        config.insert("disabled".into(), "true".into());
    }
    if correlation {
        correlation_settings(&mut config, cx, rule, name)?;
    }
    if let Some(actions) = &block.actions {
        action_settings(&mut config, actions, settings);
    }
    // Empty, Splunk's own default: opentide sets nothing here, and an update
    // sends only the settings it writes, so a saved search 0.28.1 deployed
    // (which put the rule's responders here) would otherwise keep them.
    // `advanced` can still set it.
    config.insert("alert.managedBy".into(), "".into());
    advanced_settings(&mut config, block);
    config.insert("description".into(), rule.description().into());
    Ok(config)
}

/// The settings that say when the search runs, what it reads and when it
/// alerts, from the block's `scheduling` and `trigger`; a key `advanced` sets
/// too takes that value ([`advanced_settings`]).
fn run_settings(
    config: &mut Object,
    uuid: &str,
    block: &SplunkConfig,
    written: &Json,
    timing: &Timing,
    clock: Option<Clock>,
) -> Result<(), CompileError> {
    if let Some(scheduling) = &block.scheduling {
        scheduling_settings(config, uuid, scheduling, written, timing, clock)?;
    }
    if let Some(trigger) = &block.trigger {
        trigger_settings(config, trigger);
    }
    Ok(())
}

/// The block's `advanced` table, which wins over the keys already in `config`.
fn advanced_settings(config: &mut Object, block: &SplunkConfig) {
    for (key, value) in block.advanced.iter().flatten() {
        config.insert(key.clone(), saved_search_value(value.as_ref()).into());
    }
}

/// The settings of the saved search a deploy writes for the rule `uuid` that
/// say when it runs, what it reads and when it alerts: those of [`compile`]'s
/// writes, built by the same functions, `advanced` last. What a backtest reads
/// its schedule and its alert model from (#4687), so that it replays what is
/// deployed and not a second reading of the block. `written` is the block as
/// the tenant receives it, and `setup` the tenant's. There is no clock: under
/// `frequency_scheduling = "current"` the schedule holds the placeholders of
/// a dry run ([`cron_to_timeframe`]).
///
/// # Errors
///
/// What [`compile`] refuses of the block's shape, its schedule, its time range
/// and the tenant's timing.
pub(crate) fn deployed_run_settings(
    uuid: &str,
    written: &Json,
    setup: &Json,
) -> Result<Object, CompileError> {
    let block: SplunkConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let timing = Timing::read(setup)?;
    let mut config = Object::new();
    run_settings(&mut config, uuid, &block, written, &timing, None)?;
    advanced_settings(&mut config, &block);
    Ok(config)
}

/// The settings of the block's `scheduling`.
fn scheduling_settings(
    config: &mut Object,
    uuid: &str,
    scheduling: &SplunkScheduling,
    written: &Json,
    timing: &Timing,
    clock: Option<Clock>,
) -> Result<(), CompileError> {
    let kind = set(scheduling.r#type.as_ref());
    let scheduled = written
        .get("scheduling")
        .and_then(|scheduling| scheduling.get("schedule"))
        .is_some_and(Json::is_filled);
    let real_time = kind.is_some_and(is_real_time);
    // An ordinary time the block writes makes it an ordinary search, whose
    // times are sent as they always were: scheduled every minute, it would
    // alert again and again for one event (`splunk_real_time_bounds`).
    let streams = real_time
        && scheduling.timerange.as_ref().is_none_or(|timerange| {
            [&timerange.earliest, &timerange.latest]
                .into_iter()
                .filter_map(|time| set(time.as_ref()))
                .all(is_real_time_bound)
        });
    if real_time {
        config.insert("dispatch.earliest_time".into(), "rt".into());
        config.insert("dispatch.latest_time".into(), "rt".into());
        if streams {
            // Splunk starts a real-time search as it does any other, by its
            // schedule: without one it never runs (#4701). It then keeps
            // running, so the schedule only says how soon it starts.
            config.insert("is_scheduled".into(), Json::Int(1));
            config.insert("cron_schedule".into(), "* * * * *".into());
        }
    } else if kind.is_some() || scheduled {
        config.insert("is_scheduled".into(), Json::Int(1));
    }
    if let Some(expires) = set(scheduling.expires.as_ref()) {
        config.insert("alert.expires".into(), expires.into());
    }
    if let Some(schedule) = &scheduling.schedule {
        if let Some(cron) = set(schedule.cron.as_ref()) {
            config.insert("cron_schedule".into(), cron.into());
        } else if let Some(frequency) = set(schedule.frequency.as_ref()) {
            // A drawn schedule is the rule's own, known without a
            // clock; the current one is the send's (#1711).
            let random = clock.map_or_else(|| rule_minute_and_hour(uuid), |clock| clock.random);
            let now = clock.map(|clock| clock.now);
            let cron = match set(schedule.custom_time.as_ref()) {
                Some(custom) => timeframe(frequency, "custom", Some(custom), Some(random), now)?,
                None => timeframe(frequency, &timing.mode, None, Some(random), now)?,
            };
            config.insert("cron_schedule".into(), cron.into());
        }
    }
    if let Some(timerange) = &scheduling.timerange {
        if let Some(lookback) = set(timerange.lookback.as_ref()).filter(|_| streams) {
            let (earliest, latest) = real_time_window(lookback)?;
            config.insert("dispatch.earliest_time".into(), earliest.into());
            config.insert("dispatch.latest_time".into(), latest.into());
        } else if let Some(lookback) = set(timerange.lookback.as_ref()) {
            config.insert(
                "dispatch.earliest_time".into(),
                splunk_timerange(lookback, timing.skew, timing.offset)?.into(),
            );
        }
        if let Some(earliest) = set(timerange.earliest.as_ref()) {
            config.insert("dispatch.earliest_time".into(), earliest.into());
        }
        if let Some(latest) = set(timerange.latest.as_ref()) {
            config.insert("dispatch.latest_time".into(), latest.into());
        }
    }
    Ok(())
}

/// The settings of the block's `trigger`.
fn trigger_settings(config: &mut Object, trigger: &SplunkTrigger) {
    for (value, setting) in [
        (&trigger.condition, "alert_type"),
        (&trigger.comparator, "alert_comparator"),
    ] {
        if let Some(value) = set(value.as_ref()) {
            config.insert(setting.into(), value.into());
        }
    }
    for (value, setting) in [
        (trigger.threshold, "alert_threshold"),
        (trigger.severity, "alert.severity"),
    ] {
        if let Some(value) = value {
            config.insert(setting.into(), Json::Int(value));
        }
    }
    if let Some(value) = set(trigger.custom_condition.as_ref()) {
        config.insert("alert_condition".into(), value.into());
    }
    if let Some(kind) = set(trigger.r#type.as_ref()) {
        let once = kind.to_lowercase() == "once";
        config.insert(
            "alert.digest_mode".into(),
            if once { "true" } else { "false" }.into(),
        );
    }
    if let Some(throttling) = &trigger.throttling {
        if let Some(duration) = set(throttling.duration.as_ref()) {
            config.insert("alert.suppress.period".into(), duration.into());
            config.insert("alert.suppress".into(), "true".into());
        }
        if let Some(fields) = throttling
            .fields
            .as_ref()
            .filter(|fields| !fields.is_empty())
        {
            config.insert("alert.suppress.fields".into(), fields.join(", ").into());
        }
        if let Some(group) = set(throttling.group_name.as_ref()) {
            config.insert("alert.suppress.group_name".into(), group.into());
        }
    }
}

/// The settings of a correlation search: its label and ATT&CK annotations.
fn correlation_settings(
    config: &mut Object,
    cx: &Context<'_>,
    rule: &Rule,
    name: &str,
) -> Result<(), CompileError> {
    config.insert("action.correlationsearch.enabled".into(), "true".into());
    config.insert(
        "action.correlationsearch.label".into(),
        format!("{name} - Rule").into(),
    );
    let mut raw: Vec<String> = deploy::texts(rule.data.get("techniques"));
    if cx.index.get("rule", &rule.uuid).is_some() {
        raw.extend(deploy::inherited_techniques(cx, DISPLAY, rule)?);
    }
    let mut techniques: Vec<String> = Vec::new();
    for technique in raw {
        if !techniques.contains(&technique) {
            techniques.push(technique);
        }
    }
    if !techniques.is_empty() {
        config.insert(
            "action.correlationsearch.annotations.mitre_attack".into(),
            techniques.join(", ").into(),
        );
    }
    Ok(())
}

/// The settings of the block's `actions`: notable, risk and email.
fn action_settings(config: &mut Object, actions: &SplunkActions, settings: &Settings) {
    if let Some(notable) = &actions.notable
        && settings.enterprise_security
    {
        if let Some(event) = &notable.event {
            for (value, setting) in [
                (&event.title, "action.notable.param.rule_title"),
                (&event.description, "action.notable.param.rule_description"),
            ] {
                if let Some(value) = set(value.as_ref()) {
                    config.insert(setting.into(), value.into());
                }
            }
        }
        if let Some(drilldown) = &notable.drilldown {
            for (value, setting) in [
                (&drilldown.name, "action.notable.param.drilldown_name"),
                (&drilldown.search, "action.notable.param.drilldown_search"),
            ] {
                if let Some(value) = set(value.as_ref()) {
                    config.insert(setting.into(), value.into());
                }
            }
        }
        if let Some(domain) = set(notable.security_domain.as_ref()) {
            config.insert(
                "action.notable.param.security_domain".into(),
                domain.to_lowercase().into(),
            );
        }
    }
    if let Some(risk) = &actions.risk
        && settings.enterprise_security
    {
        let mut entries: Vec<Json> = Vec::new();
        for object in risk.risk_objects.iter().flatten() {
            let mut entry = Object::new();
            entry.insert("risk_object_field".into(), object.field.as_str().into());
            entry.insert("risk_object_type".into(), object.r#type.as_str().into());
            entry.insert("risk_score".into(), Json::Int(object.score));
            entries.push(Json::Object(entry));
        }
        for object in risk.threat_objects.iter().flatten() {
            let mut entry = Object::new();
            entry.insert("threat_object_field".into(), object.field.as_str().into());
            entry.insert("threat_object_type".into(), object.r#type.as_str().into());
            entries.push(Json::Object(entry));
        }
        if !entries.is_empty() {
            // JSON for Splunk to read: written compact, not with
            // json.dumps's spaces.
            config.insert(
                "action.risk.param._risk".into(),
                Json::Array(entries).to_compact().into(),
            );
        }
        if let Some(message) = set(risk.message.as_ref()) {
            config.insert("action.risk.param._risk_message".into(), message.into());
        }
    }
    if let Some(email) = &actions.email {
        for (value, setting) in [
            (&email.to, "action.email.to"),
            (&email.cc, "action.email.cc"),
            (&email.bcc, "action.email.bcc"),
            (&email.priority, "action.email.priority"),
            (&email.subject, "action.email.subject"),
            (&email.message, "action.email.message.alert"),
            (&email.content_type, "action.email.content_type"),
        ] {
            if let Some(value) = set(value.as_ref()) {
                config.insert(setting.into(), value.into());
            }
        }
        for (value, setting) in [
            (email.send_csv, "action.email.sendcsv"),
            (email.send_pdf, "action.email.sendpdf"),
            (email.inline_results, "action.email.inline"),
        ] {
            if let Some(value) = value {
                config.insert(setting.into(), flag(value));
            }
        }
        if let Some(include) = &email.include {
            for (value, setting) in [
                (include.results_link, "action.email.include.results_link"),
                (include.search_string, "action.email.include.search"),
                (include.trigger_condition, "action.email.include.trigger"),
                (include.trigger_time, "action.email.include.trigger_time"),
            ] {
                if let Some(value) = value {
                    config.insert(setting.into(), flag(value));
                }
            }
        }
    }
}

/// A value of the block's `advanced` table as `savedsearches.conf` text
/// (`saved_search_value`, 0.24.0): `null` is the empty value, a boolean `1`
/// or `0` as every other boolean setting, anything else its text.
fn saved_search_value(value: Option<&SavedSearchValue>) -> String {
    match value {
        None => String::new(),
        Some(SavedSearchValue::Text(text)) => text.clone(),
        Some(SavedSearchValue::Int(number)) => Json::Int(*number).to_text(),
        Some(SavedSearchValue::Float(number)) => Json::Float(*number).to_text(),
        Some(SavedSearchValue::Bool(on)) => if *on { "1" } else { "0" }.to_owned(),
    }
}

/// The actions the saved search runs.
fn actions_config(
    config: &mut Object,
    settings: &Settings,
    name: &str,
    rule: &Rule,
    allowed: &[String],
) -> Object {
    let mut actions = Object::new();
    if settings.actions.is_empty() {
        return actions;
    }
    let mut triggered: Vec<String> = Vec::new();
    for action in &settings.actions {
        let prefix = format!("action.{action}");
        if allowed.contains(action) && config.keys().any(|param| param.contains(&prefix)) {
            triggered.push(action.clone());
            actions.insert(prefix, Json::Int(1));
        }
    }
    if triggered.is_empty() {
        triggered = settings
            .default_actions
            .iter()
            .filter(|action| allowed.contains(action))
            .cloned()
            .collect();
    }
    if triggered.is_empty() {
        actions.insert("actions".into(), "".into());
        return actions;
    }
    actions.insert("actions".into(), triggered.join(", ").into());
    if triggered.iter().any(|action| action == "notable") {
        if !config.contains_key("action.notable.param.rule_title") {
            actions.insert("action.notable.param.rule_title".into(), name.into());
            actions.insert(
                "action.notable.param.rule_description".into(),
                rule.description().into(),
            );
            if rule.response().is_some() {
                actions.insert(
                    "action.notable.param.severity".into(),
                    rule.alert_severity().to_lowercase().into(),
                );
            }
        }
        if let Some(domain) = config
            .get("action.notable.param.security_domain")
            .filter(|value| value.is_filled())
            .map(Json::to_text)
        {
            config.insert(
                "action.notable.param.security_domain".into(),
                domain.to_lowercase().into(),
            );
        }
    }
    if triggered.iter().any(|action| action == "risk") {
        actions.insert("action.risk.param._risk_score".into(), Json::Int(0));
    }
    actions
}

/// The writes a deploy sends for `rule` to `tenant` when the saved search
/// does not exist yet: the create (`POST .../saved/searches/`, name,
/// search and description), then the two updates of its settings
/// (`POST .../saved/searches/<name>`), each with the `search` first; for a
/// DELETION status, the `DELETE` of the saved search (`delete_writes`). Without a `clock` (a dry run), a schedule read
/// at send time (`current`) is written with placeholders
/// ([`cron_to_timeframe`]), and a drawn one (`random`) with the rule's own
/// minute and hour ([`rule_minute_and_hour`]), as a deploy writes it.
pub fn compile(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    clock: Option<Clock>,
) -> Result<Vec<Write>, CompileError> {
    let Some(written) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Ok(Vec::new());
    };
    let settings = settings(tenant)?;
    // The status as the routing and the change list read it (#3149), and a
    // DELETION decided on it before the model reads the block: a delete
    // sends nothing, whatever else the block holds. A status that names no
    // strategy (or none at all) is the model's to refuse first, at its field.
    let status = deploy::status(written).unwrap_or_default();
    if matches!(
        deploy::strategy(cx, DISPLAY, &status),
        Ok(StatusStrategy::Deletion)
    ) {
        return delete_writes(rule, written, tenant);
    }
    let block: SplunkConfig = typed::read_block(written, PLATFORM, DISPLAY)?;
    let correlation = block
        .correlation_search
        .unwrap_or(settings.enterprise_security);
    let mut config = saved_search_settings(
        cx,
        rule,
        &block,
        &status,
        written,
        &settings,
        clock,
        correlation,
    )?;
    let name = saved_search_name(&rule.name, correlation);
    // The one setting the exclusions change (splunk-2.0, "Exclusions").
    let query = crate::exclusions::compile_block(
        cx,
        rule,
        block.query.trim(),
        PlatformId::Splunk,
        &tenant.name,
    )
    .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?;
    // The block's `actions.allowed`, which a `[[modifiers]]` entry may have
    // set for this tenant, narrows the tenant's actions.
    let allowed: Vec<String> = block
        .actions
        .as_ref()
        .and_then(|actions| actions.allowed.clone())
        .unwrap_or_else(|| settings.actions.clone());
    let actions = actions_config(&mut config, &settings, &name, rule, &allowed);
    let mut first = config;
    for (key, value) in actions {
        first.insert(key, value);
    }
    let description = first
        .get("description")
        .map(Json::to_text)
        .unwrap_or_default();
    first.insert(
        "description".into(),
        described(&description, &crate::rule::canonical_uuid(&rule.uuid)).into(),
    );
    // Each update sends the saved search's `search` first, as Splunk's REST
    // API takes it: on a new saved search, the one
    // just created.
    let searched = |settings: Object| {
        let mut body = Object::new();
        body.insert("search".into(), query.clone().into());
        body.extend(settings.into_iter().filter(|(key, _)| key != "search"));
        Json::Object(body)
    };
    let mut second = Object::new();
    for key in ["alert.suppress", "is_scheduled", "actions"] {
        if let Some(value) = first.shift_remove(key) {
            second.insert(key.into(), value);
        }
    }
    let mut create = Object::new();
    create.insert("name".into(), name.clone().into());
    create.insert("search".into(), query.clone().into());
    // The marker goes with the create, so that a saved search whose updates
    // then fail is known as the rule's (#4653).
    if let Some(description) = first.get("description") {
        create.insert("description".into(), description.clone());
    }
    let unsendable = |error: NotASegment| CompileError::failed(DISPLAY, &error.to_string());
    let collection = saved_searches(tenant).map_err(unsendable)?;
    let path = format!("{collection}{}", segment(&name).map_err(unsendable)?);
    Ok(vec![
        Write::new("POST", collection, Json::Object(create)),
        Write::new("POST", path.clone(), searched(first)),
        Write::new("POST", path, searched(second)),
    ])
}

/// The write a deploy sends for a rule to delete: `DELETE` of the saved
/// search the rule is named (` - Rule` added for a correlation search), with
/// no body. A deploy sends it only when it finds the saved search: it reads
/// first, and a saved search the tenant no longer holds is skipped as already
/// gone; the dry run reads nothing, so the write is what the deploy tries.
fn delete_writes(rule: &Rule, written: &Json, tenant: &Tenant) -> Result<Vec<Write>, CompileError> {
    let name = saved_search_name(&rule.name, correlation_search(Some(written), tenant)?);
    let unsendable = |error: NotASegment| CompileError::failed(DISPLAY, &error.to_string());
    let collection = saved_searches(tenant).map_err(unsendable)?;
    // The segment as the deploy writes a read or a delete: Splunk decodes it
    // as a form value, a space being `+` (the updates' `%20` is the same name).
    let checked = segment(&name).map_err(unsendable)?;
    let last = if deploy::is_tenant_value(&name) {
        checked
    } else {
        form_urlencoded::byte_serialize(name.as_bytes()).collect()
    };
    Ok(vec![Write::new(
        "DELETE",
        format!("{collection}{last}"),
        Json::Null,
    )])
}

/// A rule compiled for one tenant ([`crate::compiler::Splunk`]): the
/// writes a deploy that creates its saved search sends ([`compile`]).
pub type Compiled = Vec<Write>;

/// The settings a deploy sends for the saved search the `writes` create
/// ([`compile`]): every update's body after the create, merged in order, so
/// the late settings follow the others and the `search` comes first. An
/// empty object when there is nothing to send.
pub fn settings_body(writes: &[Write]) -> Json {
    let mut settings = Object::new();
    for write in writes.iter().skip(1) {
        if let Json::Object(members) = &write.body {
            for (key, value) in members {
                settings.insert(key.clone(), value.clone());
            }
        }
    }
    Json::Object(settings)
}

/// The port a tenant that names none is reached on.
pub const DEFAULT_PORT: &str = "8089";

/// `value` as one segment of a request's path: percent-encoded, unless it is
/// a dry run's `<tenant:KEY>` placeholder.
fn segment(value: &str) -> Result<String, NotASegment> {
    if deploy::is_tenant_value(value) {
        return Ok(value.to_owned());
    }
    Ok(crate::path::seg(value)?.to_string())
}

/// The URL of `tenant`'s saved searches, as a deploy sends to it:
/// `https://<url>:<port>/servicesNS/nobody/<app>/saved/searches/`, the port
/// `8089` and the app `search` when the tenant names none.
///
/// # Errors
///
/// The app is empty, `.` or `..`: no path segment can carry it.
pub fn saved_searches(tenant: &Tenant) -> Result<String, NotASegment> {
    let host = deploy::setup_text(tenant, "url");
    let port = deploy::setup(tenant, "port").map_or_else(
        || DEFAULT_PORT.to_owned(),
        |port| {
            let text = Json::to_text(port);
            let text = text.trim();
            text.parse::<u16>()
                .map_or_else(|_| text.to_owned(), |port| port.to_string())
        },
    );
    let app = deploy::setup(tenant, "app").map_or_else(|| "search".to_owned(), Json::to_text);
    Ok(format!(
        "https://{}:{port}/servicesNS/nobody/{}/saved/searches/",
        host.trim(),
        segment(&app)?
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const CLOCK: Clock = Clock {
        random: (7, 7),
        now: (4, 3),
    };

    fn es_tenant(setup: &str) -> Tenant {
        let table: Json = serde_json::from_str(&format!(r#"{{"setup":{{{setup}}}}}"#)).unwrap();
        Tenant::from_json(&table).unwrap()
    }

    /// The end of `i64` is out of range: a stretch that lands on 2^63 (the
    /// float `i64::MAX` rounds to) is `None`, not a saturated `i64::MAX`; the
    /// largest float below it, and the start of the range, are kept.
    #[test]
    fn a_stretch_to_two_to_the_63rd_minutes_is_too_long() {
        assert_eq!(stretch(i64::MAX, 1e-30), None);
        assert_eq!(stretch(1 << 62, 1.0), None);
        assert_eq!(stretch((1 << 62) - (1 << 9), 1.0), Some(i64::MAX - 1023));
        assert_eq!(stretch(i64::MIN / 2, 1.0), Some(i64::MIN));
        assert_eq!(stretch(i64::MIN / 2 - 1024, 1.0), None);
    }

    /// `enterprise_security` is a switch: `true` turns it on, `false` or
    /// no setting leaves it off.
    #[test]
    fn enterprise_security_is_read_as_a_switch() {
        let on = |setup: &str| settings(&es_tenant(setup)).unwrap().enterprise_security;
        assert!(on(r#""enterprise_security": true"#));
        assert!(!on(r#""enterprise_security": false"#));
        assert!(!on(r#""enterprise_security": null"#));
        assert!(!on(""));
    }

    /// Nothing but a boolean is a switch: `0`, `""`, `"no"` and `"true"` are
    /// refused, naming the key, and so is a `$NAME` placeholder, which the
    /// compile step does not resolve.
    #[test]
    fn enterprise_security_refuses_what_is_not_a_boolean() {
        for value in ["0", "1", r#""""#, r#""no""#, r#""true""#, "[]", "1.5"] {
            let error = settings(&es_tenant(&format!(r#""enterprise_security": {value}"#)))
                .err()
                .unwrap_or_else(|| panic!("{value} was accepted"));
            assert!(
                error
                    .reason
                    .contains("enterprise_security must be true or false, got"),
                "{value}: {}",
                error.reason
            );
        }
        let error =
            enterprise_security(&es_tenant(r#""enterprise_security": "$SPLUNK_ES""#)).unwrap_err();
        assert!(
            error.reason.contains(
                "enterprise_security is the placeholder \"$SPLUNK_ES\", \
                 which is not resolved for this setting: write true or false"
            ),
            "{}",
            error.reason
        );
    }

    #[test]
    fn frequencies_become_crons() {
        assert_eq!(
            cron_to_timeframe("15m", "random", None, Some(CLOCK)).unwrap(),
            "*/15 * * * *"
        );
        assert_eq!(
            cron_to_timeframe("2h", "current", None, Some(CLOCK)).unwrap(),
            "04 */2 * * *"
        );
        assert_eq!(
            cron_to_timeframe("2h", "random", None, Some(CLOCK)).unwrap(),
            "7 */2 * * *"
        );
        assert_eq!(
            cron_to_timeframe("1d", "custom", Some("06h30"), Some(CLOCK)).unwrap(),
            "30 06 */1 * *"
        );
        // A dry run's schedule: the minute and hour are the send's.
        assert_eq!(
            cron_to_timeframe("2h", "random", None, None).unwrap(),
            "<send-time:minute> */2 * * *"
        );
        assert_eq!(
            cron_to_timeframe("1d", "current", None, None).unwrap(),
            "<send-time:minute> <send-time:hour> */1 * *"
        );
        assert_eq!(
            cron_to_timeframe("1d", "custom", Some("06h30"), None).unwrap(),
            "30 06 */1 * *"
        );
        assert!(cron_to_timeframe("1d", "custom", None, Some(CLOCK)).is_err());
        assert!(cron_to_timeframe("1w", "random", None, Some(CLOCK)).is_err());
        assert!(cron_to_timeframe("xh", "random", None, Some(CLOCK)).is_err());
    }

    /// #4701: Splunk starts a real-time search by its schedule, and takes a
    /// real-time earliest time only beside a real-time latest one. Whatever
    /// the block sets, a `Real Time` search is sent with both, unless the
    /// block writes a time itself.
    #[test]
    fn a_real_time_search_is_scheduled_with_two_real_time_bounds() {
        let json = |text: &str| serde_json::from_str::<Json>(text).unwrap();
        let sent = |scheduling: &str, setup: &str| {
            let written = json(&format!(
                r#"{{"status":"RELEASE","query":"index=main","scheduling":{scheduling}}}"#
            ));
            let settings = deployed_run_settings(
                "00000000-0000-4000-8005-000000000902",
                &written,
                &json(setup),
            )
            .unwrap();
            [
                "is_scheduled",
                "cron_schedule",
                "dispatch.earliest_time",
                "dispatch.latest_time",
            ]
            .map(|key| match settings.get(key) {
                Some(Json::Str(text)) => text.clone(),
                Some(Json::Int(number)) => number.to_string(),
                other => panic!("{key}: {other:?}"),
            })
            .join(" | ")
        };
        for (scheduling, expected) in [
            (r#"{"type":"Real Time"}"#, "1 | * * * * * | rt | rt"),
            (
                r#"{"type":"real time","schedule":{"frequency":"5m"}}"#,
                "1 | */5 * * * * | rt | rt",
            ),
            (
                r#"{"type":"Real Time","schedule":{"cron":"0 * * * *"}}"#,
                "1 | 0 * * * * | rt | rt",
            ),
            (
                r#"{"type":"Real Time","timerange":{"lookback":"1h"}}"#,
                "1 | * * * * * | rt-1h | rt-0h",
            ),
            (
                r#"{"type":"Real Time","timerange":{"lookback":"30m","latest":"rt-5m"}}"#,
                "1 | * * * * * | rt-30m | rt-5m",
            ),
            (
                r#"{"type":"Real Time","timerange":{"earliest":"rt-10m@m"}}"#,
                "1 | * * * * * | rt-10m@m | rt",
            ),
        ] {
            assert_eq!(sent(scheduling, "{}"), expected, "{scheduling}");
            // Neither the tenant's skew nor its offset moves the window.
            let setup = r#"{"allow_skew":"50%","schedule_offset":5}"#;
            assert_eq!(sent(scheduling, setup), expected, "{scheduling}");
        }
        // An ordinary time: sent as before, and not scheduled.
        for (timerange, earliest, latest) in [
            (r#"{"lookback":"60m","latest":"now"}"#, "-60m@m", "now"),
            (r#"{"earliest":"-15m","latest":"now"}"#, "-15m", "now"),
            (r#"{"earliest":"-15m"}"#, "-15m", "rt"),
        ] {
            let settings = deployed_run_settings(
                "00000000-0000-4000-8005-000000000902",
                &json(&format!(
                    r#"{{"status":"RELEASE","query":"index=main","scheduling":{{"type":"Real Time","timerange":{timerange}}}}}"#
                )),
                &json("{}"),
            )
            .unwrap();
            let text = |key: &str| settings.get(key).and_then(Json::as_str);
            assert_eq!(text("dispatch.earliest_time"), Some(earliest));
            assert_eq!(text("dispatch.latest_time"), Some(latest));
            assert_eq!(settings.get("is_scheduled"), None, "{timerange}");
            assert_eq!(settings.get("cron_schedule"), None, "{timerange}");
        }
        assert!(real_time_window("1w").is_err());
        assert!(real_time_window("-5m").is_err());
    }

    #[test]
    fn lookbacks_stretch_and_round_half_to_even() {
        assert_eq!(splunk_timerange("1h", Some(0.1), 2).unwrap(), "-68m@m");
        assert_eq!(splunk_timerange("1d", None, 0).unwrap(), "-1440m@m");
        // 5 * 1.5 = 7.5 rounds to 8, 3 * 1.5 = 4.5 to 4.
        assert_eq!(splunk_timerange("5m", Some(0.5), 0).unwrap(), "-8m@m");
        assert_eq!(splunk_timerange("3m", Some(0.5), 0).unwrap(), "-4m@m");
        assert!(splunk_timerange("3s", None, 0).is_err());
    }

    /// A lookback whose minutes do not fit is an error naming the field,
    /// never a wrapped number (#1928): release builds do not check
    /// overflow, so `9999999999999999d` once wrote `--4046744073709553152m@m`.
    #[test]
    fn lookbacks_that_overflow_name_the_field() {
        let reason = |error: CompileError| error.reason;
        let too_long = |time: &str| {
            format!(
                "Splunk cannot compile this rule: lookback {time:?} is too long to \
                 express in minutes"
            )
        };
        for time in ["9999999999999999d", "9223372036854775807h"] {
            assert_eq!(
                reason(splunk_timerange(time, None, 0).unwrap_err()),
                too_long(time)
            );
        }
        // The stretch and the offset overflow too.
        let max = i64::MAX.to_string();
        let minutes = format!("{max}m");
        assert_eq!(
            reason(splunk_timerange(&minutes, Some(1.0), 0).unwrap_err()),
            too_long(&minutes)
        );
        let near = format!("{}m", 1_i64 << 53);
        assert_eq!(
            reason(splunk_timerange(&near, None, i64::MAX).unwrap_err()),
            too_long(&near)
        );
        // A long lookback that fits still compiles.
        assert_eq!(
            splunk_timerange("1000000000d", None, 0).unwrap(),
            "-1440000000000m@m"
        );
    }

    /// #2654: without a skew, a lookback is written in exactly its minutes,
    /// where the float step once rounded a count past 2^53 and refused
    /// `i64::MAX` minutes, which validation accepts; and validation accepts
    /// exactly the lookbacks deploy writes for a tenant without a skew or an
    /// offset, and the empty one it leaves out.
    #[test]
    fn validation_and_deploy_accept_the_same_lookbacks() {
        assert_eq!(
            splunk_timerange("9223372036854775807m", None, 0).unwrap(),
            "-9223372036854775807m@m"
        );
        assert_eq!(
            splunk_timerange("9007199254740993m", None, 0).unwrap(),
            "-9007199254740993m@m"
        );
        for text in [
            "",
            "90m",
            " 5m",
            "5 m",
            "007h",
            "0d",
            "9223372036854775807m",
            "9223372036854775808m",
            "153722867280912930h",
            "153722867280912931h",
            "6405119470038038d",
            "6405119470038039d",
            "99999999999999999999999d",
            "-5m",
            "+5m",
            "1w",
            "hourly",
            "1é",
            "😀",
            "m",
            "5m ",
            "1.5h",
            "٣m",
        ] {
            let validated =
                opentide_schema::objects::platform::splunk::check_lookback(text).is_ok();
            let deployed = text.is_empty() || splunk_timerange(text, None, 0).is_ok();
            assert_eq!(validated, deployed, "{text:?}");
        }
    }

    /// #2595: a signed count is refused, not written as `--5m@m` or
    /// `*/-5 * * * *`, and a tenant's offset or skew that takes the
    /// minutes below 0 is refused rather than written.
    #[test]
    fn signed_counts_and_negative_lookbacks_are_refused() {
        let reason = |error: CompileError| error.reason;
        for time in ["-5m", "+5m", " -1h", "-0d"] {
            assert_eq!(
                reason(splunk_timerange(time, None, 0).unwrap_err()),
                format!(
                    "Splunk cannot compile this rule: lookback {time:?} must be a whole number \
                     followed by m, h or d"
                )
            );
        }
        for frequency in ["-5m", "+5m", "-2h"] {
            assert_eq!(
                reason(cron_to_timeframe(frequency, "random", None, Some(CLOCK)).unwrap_err()),
                format!(
                    "Splunk cannot compile this rule: frequency {frequency:?} must be a whole \
                     number followed by m, h or d"
                )
            );
        }
        assert_eq!(
            reason(cron_to_timeframe("0m", "random", None, Some(CLOCK)).unwrap_err()),
            "Splunk cannot compile this rule: frequency \"0m\" must be at least 1 followed by \
             m, h or d"
        );
        assert_eq!(
            reason(splunk_timerange("1h", None, -100).unwrap_err()),
            "Splunk cannot compile this rule: lookback \"1h\" is -40 minutes once allow_skew \
             and schedule_offset apply: the earliest time cannot be after the search runs"
        );
        assert!(splunk_timerange("10m", Some(-2.0), 0).is_err());
        // An offset that leaves the minutes at 0 or more still applies.
        assert_eq!(splunk_timerange("1h", None, -60).unwrap(), "-0m@m");
        assert_eq!(splunk_timerange("1h", None, -20).unwrap(), "-40m@m");
        assert_eq!(splunk_timerange(" 05m", None, 0).unwrap(), "-5m@m");
        // The offset itself may be negative.
        let read = settings(&es_tenant(r#""schedule_offset":" -2 ""#)).unwrap();
        assert_eq!(read.timing.offset, -2);
    }

    /// A count or a setting that does not read as a number names itself
    /// and what it must be.
    #[test]
    fn unreadable_numbers_name_the_setting() {
        let reason = |error: CompileError| error.reason;
        assert_eq!(
            reason(cron_to_timeframe("xh", "random", None, Some(CLOCK)).unwrap_err()),
            "Splunk cannot compile this rule: frequency \"xh\" must be a whole number followed \
             by m, h or d"
        );
        assert_eq!(
            reason(splunk_timerange("1.5h", None, 0).unwrap_err()),
            "Splunk cannot compile this rule: lookback \"1.5h\" must be a whole number \
             followed by m, h or d"
        );
        let tenant = es_tenant;
        assert_eq!(
            reason(
                settings(&tenant(r#""schedule_offset":"soon""#))
                    .err()
                    .unwrap()
            ),
            "Splunk cannot compile this rule: schedule_offset must be an integer, got \"soon\""
        );
        assert_eq!(
            reason(settings(&tenant(r#""allow_skew":"lots""#)).err().unwrap()),
            "Splunk cannot compile this rule: allow_skew must be a number or a percentage, got \
             \"lots\""
        );
        let read = settings(&tenant(r#""allow_skew":"10%","schedule_offset":" 2 ""#)).unwrap();
        assert!(
            read.timing
                .skew
                .is_some_and(|skew| (skew - 0.1).abs() < 1e-9)
        );
        assert_eq!(read.timing.offset, 2);
        // No skew and a skew of 0 are the same: none.
        assert_eq!(
            settings(&tenant(r#""allow_skew":"0%""#))
                .unwrap()
                .timing
                .skew,
            None
        );
        assert_eq!(settings(&tenant("")).unwrap().timing.skew, None);
    }

    #[test]
    fn unset_or_unknown_modes() {
        assert_eq!(timerange_mode(None), "random");
        assert_eq!(timerange_mode(Some(&Json::Str("custom".into()))), "custom");
        assert_eq!(timerange_mode(Some(&Json::Str("hourly".into()))), "current");
    }

    /// A rule's `random` schedule comes from all 16 bytes of its UUID
    /// (#1711): the same on every deploy and in every spelling of the UUID,
    /// and spread over the day even for UUIDs that share their first bytes,
    /// as hand-numbered or imported ones do.
    #[test]
    fn a_rules_random_schedule_comes_from_its_whole_uuid() {
        let uuid = "00000000-0000-4000-8099-000000000001";
        let drawn = rule_minute_and_hour(uuid);
        assert_eq!(drawn, PINNED);
        for spelling in [
            "00000000-0000-4000-8099-000000000001".to_uppercase(),
            "{00000000-0000-4000-8099-000000000001}".to_owned(),
            "urn:uuid:00000000-0000-4000-8099-000000000001".to_owned(),
            "00000000000040008099000000000001".to_owned(),
        ] {
            assert_eq!(rule_minute_and_hour(&spelling), drawn, "{spelling}");
        }
        let now = jiff::Timestamp::from_second(3_600 * 5 + 60 * 42).unwrap();
        assert_eq!(
            Clock::for_rule(uuid, now),
            Clock {
                random: drawn,
                now: (42, 5)
            }
        );
        // The tests' own UUIDs, which share all but their last byte.
        let three: std::collections::BTreeSet<(u32, u32)> = (1..=3)
            .map(|n| rule_minute_and_hour(&format!("00000000-0000-4000-8099-00000000000{n}")))
            .collect();
        assert_eq!(three.len(), 3, "{three:?}");
        // A thousand UUIDs that differ only in their last bytes reach every
        // hour and nearly every minute.
        let (mut minutes, mut hours) = (
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
        );
        for n in 0..1000 {
            let (minute, hour) = rule_minute_and_hour(&format!("00000000-0000-4000-8099-{n:012}"));
            assert!(minute < 60 && hour < 24, "{minute} {hour}");
            minutes.insert(minute);
            hours.insert(hour);
        }
        assert_eq!(hours.len(), 24, "{hours:?}");
        assert!(minutes.len() >= 55, "{minutes:?}");
        // Text that is not a UUID is hashed as it is, still in range.
        let (minute, hour) = rule_minute_and_hour("not a uuid");
        assert!(minute < 60 && hour < 24);
    }

    /// [`rule_minute_and_hour`] of `00000000-0000-4000-8099-000000000001`.
    const PINNED: (u32, u32) = (9, 13);
}
