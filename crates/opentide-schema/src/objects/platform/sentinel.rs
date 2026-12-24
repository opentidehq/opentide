//! Microsoft Sentinel analytics rule, `platform::sentinel::1.0`
//! (`SentinelConfig` and its nested models).

use std::borrow::Cow;
use std::collections::BTreeSet;

use garde::Validate;
use indexmap::IndexMap;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::{Deserialize, Serialize};

use opentide_core::duration::{Iso8601Error, SENTINEL, SENTINEL_MAX_DAYS, SENTINEL_MAX_SECONDS};

use crate::FromNode;
use crate::configuration::repr;
use crate::error::ValueRule;
use crate::from_node::{Context, Shape};
use crate::objects::any::Any;
use crate::objects::checks::Violation;
use crate::objects::platform::platform_block;
use crate::pins::Pins;
use crate::tree::Node;
use crate::vocab::sentinel::{SentinelAttack, VERSION};

/// Analytics-rule template (`SentinelTemplate`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelTemplate", description = "")]
#[from_node(model = "SentinelTemplate")]
pub struct SentinelTemplate {
    /// Sentinel alert-rule template name.
    pub uuid: String,
    /// Version of the alert-rule template the rule follows.
    pub version: String,
}

/// Result threshold (`SentinelTrigger`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelTrigger", description = "")]
#[from_node(model = "SentinelTrigger")]
pub struct SentinelTrigger {
    /// Sentinel trigger operator.
    pub operator: String,
    /// Sentinel trigger threshold.
    pub threshold: i64,
}

/// A Sentinel duration (`frequency`, `lookback`, `grouping_lookback`, a
/// string `suppression`): what deploy converts to ISO 8601.
/// ISO 8601 with weeks, days and a time part, any
/// case (`PT1H`, `P1D`, `p1w`), or the shorthand `<n>d<n>h<n>m<n>s` (`30m`,
/// `1h10m`), around blanks; empty is left to deploy, which asks for the
/// value where it needs one. Validation refuses what deploy cannot convert:
/// a value of neither shape (`frequency: hourly`), and one longer than
/// deploy converts ([`MAX_DURATION_SECONDS`]: `1000000000d`,
/// `P99999999999D`).
/// The grammar is [`SENTINEL`], the one deploy reads too (#1934).
pub fn check_duration(value: &str) -> Result<(), Violation> {
    let text = value.trim();
    if text.is_empty() {
        return Ok(());
    }
    match SENTINEL.seconds(text) {
        Ok(_) => Ok(()),
        Err(Iso8601Error::TooLong) => Err(Violation::value_error(format!(
            "Duration {} is longer than a rule can be deployed with (at most {MAX_DURATION_DAYS} \
             days, 23 hours, 59 minutes and 59 seconds)",
            repr::quote(value)
        ))),
        Err(Iso8601Error::Format) => Err(Violation::value_error(format!(
            "Duration {} is not an ISO 8601 duration (PT1H, PT30M, P1D) or a shorthand duration \
             (30m, 1h, 1d, 1h10m)",
            repr::quote(value)
        ))),
    }
}

/// The most days deploy's duration holds: 999,999,999.
pub const MAX_DURATION_DAYS: u64 = SENTINEL_MAX_DAYS;

/// The longest duration deploy converts, in seconds: [`MAX_DURATION_DAYS`]
/// and a day less one second, in whole seconds.
pub const MAX_DURATION_SECONDS: u64 = SENTINEL_MAX_SECONDS;

/// A duration field in the conversion: `null`, or a string [`check_duration`]
/// accepts.
pub fn duration(node: Node<'_>, cx: &mut Context) -> Option<Option<String>> {
    if matches!(node.value(), crate::tree::Value::Null) {
        return Some(None);
    }
    let value = String::from_node(node, cx)?;
    match check_duration(&value) {
        Ok(()) => Some(Some(value)),
        Err(violation) => {
            violation.report(node, cx);
            None
        }
    }
}

/// garde: [`check_duration`] on a present value.
pub fn garde_duration(value: &Option<String>, _pins: &Pins) -> garde::Result {
    value.as_deref().map_or(Ok(()), |value| {
        check_duration(value).map_err(Violation::into_garde)
    })
}

/// `alert.suppression`: the union, then [`check_duration`] on a string.
fn suppression(node: Node<'_>, cx: &mut Context) -> Option<Suppression> {
    let value = Suppression::from_node(node, cx)?;
    if let Suppression::Duration(text) = &value
        && let Err(violation) = check_duration(text)
    {
        violation.report(node, cx);
        return None;
    }
    Some(value)
}

fn garde_suppression(value: &Suppression, _pins: &Pins) -> garde::Result {
    match value {
        Suppression::Duration(text) => check_duration(text).map_err(Violation::into_garde),
        Suppression::Flag(_) => Ok(()),
    }
}

/// `scheduling.frequency` is 5 minutes to 14 days.
pub const FREQUENCY: &str = opentide_core::codes::SENTINEL_FREQUENCY;
/// `scheduling.lookback` is 5 minutes to 14 days, and at least `frequency`.
pub const LOOKBACK: &str = opentide_core::codes::SENTINEL_LOOKBACK;

/// Every constraint code of the block: the schedule's and the limits'.
pub const CONSTRAINT_CODES: [&str; 4] = [
    FREQUENCY,
    LOOKBACK,
    ENTITY_MAPPING_LIMIT,
    CUSTOM_DETAILS_LIMIT,
];

/// The shortest frequency and lookback Sentinel takes, in seconds: 5 minutes.
pub const SCHEDULE_MIN_SECONDS: u64 = 5 * 60;

/// The longest frequency and lookback Sentinel takes, in seconds: 14 days.
pub const SCHEDULE_MAX_SECONDS: u64 = 14 * 86_400;

/// One broken bound of a scheduled rule: its code, the key under
/// `scheduling` it is about, and what is wrong.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleFinding {
    /// [`FREQUENCY`] or [`LOOKBACK`].
    pub code: &'static str,
    /// `frequency` or `lookback`.
    pub key: &'static str,
    /// The message.
    pub message: String,
}

/// The bounds Microsoft documents for a scheduled rule's "Run query every"
/// and "Lookup data from the last" (learn.microsoft.com/en-us/azure/sentinel/
/// scheduled-rules-overview, read 2026-11-27): "The allowed range for both of
/// these parameters is from 5 minutes to 14 days", and "The query interval
/// must be shorter than or equal to the lookback period". Sentinel refuses a
/// rule outside them at deploy.
///
/// A near-real-time rule (`nrt: true`) is not judged: deploy sends neither
/// field. Neither is a value that is empty or not a duration
/// ([`check_duration`] reports the latter, deploy asks for the former).
pub fn schedule_findings(
    nrt: Option<bool>,
    frequency: Option<&str>,
    lookback: Option<&str>,
) -> Vec<ScheduleFinding> {
    let mut found = Vec::new();
    if nrt == Some(true) {
        return found;
    }
    let seconds = |value: Option<&str>| match value.map(str::trim) {
        Some(text) if !text.is_empty() => SENTINEL.seconds(text).ok(),
        _ => None,
    };
    let every = seconds(frequency);
    let window = seconds(lookback);
    for (code, key, value, length) in [
        (FREQUENCY, "frequency", frequency, every),
        (LOOKBACK, "lookback", lookback, window),
    ] {
        let Some(length) = length else {
            continue;
        };
        let bound = if length < SCHEDULE_MIN_SECONDS {
            "shorter than 5 minutes"
        } else if length > SCHEDULE_MAX_SECONDS {
            "longer than 14 days"
        } else {
            continue;
        };
        found.push(ScheduleFinding {
            code,
            key,
            message: format!(
                "scheduling.{key} {} is {bound}: Sentinel takes a scheduled rule's {key} from 5 \
                 minutes to 14 days",
                repr::quote(value.unwrap_or_default())
            ),
        });
    }
    if let (Some(every), Some(window)) = (every, window)
        && window < every
        && !found.iter().any(|finding| finding.code == LOOKBACK)
    {
        found.push(ScheduleFinding {
            code: LOOKBACK,
            key: "lookback",
            message: format!(
                "scheduling.lookback {} is shorter than frequency {}: Sentinel requires the \
                 lookback to be at least the frequency, or the rule's runs leave gaps",
                repr::quote(lookback.unwrap_or_default()),
                repr::quote(frequency.unwrap_or_default())
            ),
        });
    }
    found
}

/// [`schedule_findings`] as a `mode="after"` validator: each finding an error
/// typed by its code, at its key.
fn schedule_bounds(value: &SentinelScheduling, node: Node<'_>, cx: &mut Context) -> bool {
    let found = schedule_findings(
        value.nrt,
        value.frequency.as_deref(),
        value.lookback.as_deref(),
    );
    for finding in &found {
        let input = match node.value() {
            crate::tree::Value::Map(entries) => entries
                .iter()
                .find(|entry| entry.key.as_str() == Some(finding.key))
                .map_or(node, |entry| entry.value),
            _ => node,
        };
        cx.at_key(finding.key, |cx| {
            cx.error(
                crate::error::ErrorKind::Constraint(finding.code),
                finding.message.clone(),
                input,
            );
        });
    }
    found.is_empty()
}

/// garde: [`schedule_findings`] on a value built in memory.
fn garde_schedule(value: &SentinelScheduling, _pins: &Pins) -> garde::Result {
    match schedule_findings(
        value.nrt,
        value.frequency.as_deref(),
        value.lookback.as_deref(),
    )
    .first()
    {
        None => Ok(()),
        Some(first) => Err(garde::Error::new(format!(
            "{}: {}",
            first.code, first.message
        ))),
    }
}

/// Run cadence, or NRT (`SentinelScheduling`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[garde(custom(garde_schedule))]
#[schemars(rename = "SentinelScheduling", description = "")]
#[from_node(model = "SentinelScheduling", after = "schedule_bounds")]
pub struct SentinelScheduling {
    /// `true` deploys `kind: NRT` and skips frequency, lookback, and trigger.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nrt: Option<bool>,
    /// Duration: ISO 8601, or shorthand converted to ISO 8601. How often a scheduled rule runs
    /// (`PT1H`). Required at deploy unless `nrt` is true.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[from_node(with = "duration")]
    #[garde(custom(garde_duration))]
    pub frequency: Option<String>,
    /// Duration: ISO 8601, or shorthand converted to ISO 8601. Query window (`PT2H`). Required at
    /// deploy unless `nrt` is true.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[from_node(with = "duration")]
    #[garde(custom(garde_duration))]
    pub lookback: Option<String>,
}

/// An extra alert property (`SentinelCustomDetails`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelCustomDetails", description = "")]
#[from_node(model = "SentinelCustomDetails")]
pub struct SentinelCustomDetails {
    /// Alert property name.
    pub key: String,
    /// Column of the query result that supplies its value.
    pub column: String,
}

/// A column-driven alert property (`SentinelDynamicProperties`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelDynamicProperties", description = "")]
#[from_node(model = "SentinelDynamicProperties")]
pub struct SentinelDynamicProperties {
    /// Sentinel alert property. `Tactics` and `Severity` are sent as the tactics and severity column
    /// overrides. Any other value is an alert dynamic property.
    pub property: String,
    /// Column of the query result that supplies its value.
    pub column: String,
}

/// `alert.suppression`: a duration, or a boolean.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum Suppression {
    /// A duration, ISO 8601 or shorthand.
    #[schemars(description = "")]
    Duration(String),
    /// `false` disables suppression.
    #[schemars(description = "")]
    Flag(bool),
}

impl Default for Suppression {
    fn default() -> Self {
        Self::Flag(false)
    }
}

/// One `alert.techniques` entry: an ATT&CK v18 technique or sub-technique id
/// (`SentinelTechnique`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct SentinelTechnique(pub String);

/// The id when Sentinel accepts it; else `sentinel_attack_technique`, with
/// what to write instead when the list knows
/// ([`SentinelAttack::hint`], `opentide_core::suggest` for a typo).
pub fn check_technique(value: &str) -> Result<(), Violation> {
    let list = SentinelAttack::bundled();
    if list.techniques.contains_key(value) {
        return Ok(());
    }
    let quoted = repr::quote(value);
    let hint = list.hint(value);
    Err(Violation {
        kind: ValueRule::SentinelTechnique,
        message: format!(
            "{quoted} is not an ATT&CK v{VERSION} technique or sub-technique id, which is what \
             Sentinel is aligned to{hint}"
        ),
        context: vec![
            ("value", quoted),
            ("version", VERSION.to_owned()),
            ("hint", hint),
        ],
        codes: Vec::new(),
    })
}

impl FromNode for SentinelTechnique {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let value = String::from_node(node, cx)?;
        match check_technique(&value) {
            Ok(()) => Some(Self(value)),
            Err(violation) => {
                violation.report(node, cx);
                None
            }
        }
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for SentinelTechnique {
    fn schema_name() -> Cow<'static, str> {
        "SentinelTechnique".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        let techniques = &SentinelAttack::bundled().techniques;
        let ids: Vec<&String> = techniques.keys().collect();
        let descriptions: Vec<String> = techniques
            .iter()
            .map(|(id, name)| format!("**{id}** {name}"))
            .collect();
        json_schema!({
            "type": "string",
            "enum": ids,
            "markdownEnumDescriptions": descriptions,
        })
    }
}

/// garde: [`check_technique`] on each id.
pub fn garde_techniques(value: &Option<Vec<SentinelTechnique>>, _pins: &Pins) -> garde::Result {
    for technique in value.iter().flatten() {
        check_technique(&technique.0).map_err(Violation::into_garde)?;
    }
    Ok(())
}

/// `entities` has at most [`MAX_ENTITY_MAPPINGS`] mappings, and each at most
/// [`MAX_ENTITY_IDENTIFIERS`] identifiers.
pub const ENTITY_MAPPING_LIMIT: &str = opentide_core::codes::SENTINEL_ENTITY_MAPPING_LIMIT;
/// `alert.custom_details` has at most [`MAX_CUSTOM_DETAILS`] details.
pub const CUSTOM_DETAILS_LIMIT: &str = opentide_core::codes::SENTINEL_CUSTOM_DETAILS_LIMIT;

/// The most entity mappings of one rule: "You can define up to 10 entity
/// mappings in a single analytics rule"
/// (learn.microsoft.com/en-us/azure/sentinel/map-data-fields-to-entities and
/// sentinel-service-limits, read 2026-12-24).
pub const MAX_ENTITY_MAPPINGS: usize = 10;

/// The most identifiers of one mapping: "You can define up to three
/// identifiers for a given entity mapping" (map-data-fields-to-entities).
pub const MAX_ENTITY_IDENTIFIERS: usize = 3;

/// The most custom details of one rule: "You can define up to 20 custom
/// details in a single analytics rule"
/// (learn.microsoft.com/en-us/azure/sentinel/surface-custom-details-in-alerts
/// and sentinel-service-limits, read 2026-12-24).
pub const MAX_CUSTOM_DETAILS: usize = 20;

/// The broken limits of `entities`: each with the index of its mapping, `None`
/// for the list's own.
fn entity_limits(entities: &[SentinelEntityMapping]) -> Vec<(Option<usize>, String)> {
    let mut found = Vec::new();
    if entities.len() > MAX_ENTITY_MAPPINGS {
        found.push((
            None,
            format!(
                "entities has {} mappings: Sentinel takes at most {MAX_ENTITY_MAPPINGS} per rule",
                entities.len()
            ),
        ));
    }
    for (index, entity) in entities.iter().enumerate() {
        if entity.mappings.len() > MAX_ENTITY_IDENTIFIERS {
            found.push((
                Some(index),
                format!(
                    "entities[{index}] ({}) maps {} identifiers: Sentinel takes at most \
                     {MAX_ENTITY_IDENTIFIERS} per entity mapping",
                    entity.entity,
                    entity.mappings.len()
                ),
            ));
        }
    }
    found
}

/// The broken limit of `alert.custom_details`. Deploy sends one detail per
/// key, so a repeated key counts once.
fn custom_details_limit(details: &[SentinelCustomDetails]) -> Option<String> {
    let keys: BTreeSet<&str> = details.iter().map(|detail| detail.key.as_str()).collect();
    (keys.len() > MAX_CUSTOM_DETAILS).then(|| {
        format!(
            "alert.custom_details has {} details: Sentinel takes at most {MAX_CUSTOM_DETAILS} per \
             rule",
            keys.len()
        )
    })
}

/// `entities` in the conversion: the list, then [`entity_limits`].
#[expect(
    clippy::option_option,
    reason = "the outer `None` is a refused value, as every converter's, the inner an unset field"
)]
fn entities(node: Node<'_>, cx: &mut Context) -> Option<Option<Vec<SentinelEntityMapping>>> {
    let value = Option::<Vec<SentinelEntityMapping>>::from_node(node, cx)?;
    let found = entity_limits(value.as_deref().unwrap_or_default());
    for (index, message) in &found {
        let kind = crate::error::ErrorKind::Constraint(ENTITY_MAPPING_LIMIT);
        match index {
            None => cx.error(kind, message.clone(), node),
            Some(index) => cx.at_index(*index, |cx| {
                cx.at_key("mappings", |cx| cx.error(kind, message.clone(), node));
            }),
        }
    }
    found.is_empty().then_some(value)
}

/// `alert.custom_details` in the conversion: the list, then
/// [`custom_details_limit`].
#[expect(
    clippy::option_option,
    reason = "the outer `None` is a refused value, as every converter's, the inner an unset field"
)]
fn custom_details(node: Node<'_>, cx: &mut Context) -> Option<Option<Vec<SentinelCustomDetails>>> {
    let value = Option::<Vec<SentinelCustomDetails>>::from_node(node, cx)?;
    if let Some(message) = custom_details_limit(value.as_deref().unwrap_or_default()) {
        cx.error(
            crate::error::ErrorKind::Constraint(CUSTOM_DETAILS_LIMIT),
            message,
            node,
        );
        return None;
    }
    Some(value)
}

/// garde: [`entity_limits`] on a value built in memory.
#[expect(
    clippy::ref_option,
    reason = "garde calls a custom check with a reference to the field"
)]
fn garde_entities(value: &Option<Vec<SentinelEntityMapping>>, _pins: &Pins) -> garde::Result {
    match entity_limits(value.as_deref().unwrap_or_default()).first() {
        None => Ok(()),
        Some((_, message)) => Err(garde::Error::new(format!(
            "{ENTITY_MAPPING_LIMIT}: {message}"
        ))),
    }
}

/// garde: [`custom_details_limit`] on a value built in memory.
#[expect(
    clippy::ref_option,
    reason = "garde calls a custom check with a reference to the field"
)]
fn garde_custom_details(value: &Option<Vec<SentinelCustomDetails>>, _pins: &Pins) -> garde::Result {
    match custom_details_limit(value.as_deref().unwrap_or_default()) {
        None => Ok(()),
        Some(message) => Err(garde::Error::new(format!(
            "{CUSTOM_DETAILS_LIMIT}: {message}"
        ))),
    }
}

/// Alert and incident presentation (`SentinelAlert`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelAlert", description = "")]
#[from_node(model = "SentinelAlert")]
pub struct SentinelAlert {
    /// Alert display-name format. Empty leaves the Sentinel default. The rule `name` is still the
    /// analytics-rule display name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(length(max = 256))]
    pub title: Option<String>,
    /// Alert description format.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(length(max = 5000))]
    pub description: Option<String>,
    /// Sentinel severity. When omitted, deploy uses `response.alert_severity`. `Critical` is sent as
    /// `High`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub severity: Option<String>,
    /// `false` disables suppression and sends a one-hour duration. A duration, ISO 8601 or
    /// shorthand, enables suppression for that long. Boolean `true` fails deploy.
    #[serde(default)]
    #[from_node(with = "suppression")]
    #[garde(custom(garde_suppression))]
    pub suppression: Suppression,
    /// Whether a firing alert opens an incident.
    #[serde(default = "yes")]
    pub create_incident: bool,
    /// Sentinel tactic names (the ARM `AttackTactic` enum), sent when set; an empty list counts
    /// as unset. Left out, the tactics are those of the techniques that are sent: each `att&ck`
    /// stage maps to the tactic of the same name. Stealth, Defense Impairment, and the ICS Evasion
    /// tactic map to `DefenseEvasion`. A stage with no Sentinel tactic is dropped.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tactics: Option<Vec<String>>,
    /// ATT&CK v18 technique and sub-technique ids, the ATT&CK version Sentinel is aligned to. A
    /// sub-technique is sent in `subTechniques` and its parent in `techniques`. Sent when set; an
    /// empty list counts as unset. Left out, the techniques of the rule's objective are sent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(custom(garde_techniques))]
    pub techniques: Option<Vec<SentinelTechnique>>,
    /// Extra alert properties.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[from_node(with = "custom_details")]
    #[garde(custom(garde_custom_details))]
    pub custom_details: Option<Vec<SentinelCustomDetails>>,
    /// Column-driven alert properties.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dynamic_properties: Option<Vec<SentinelDynamicProperties>>,
}

fn yes() -> bool {
    true
}

/// Incident grouping (`SentinelAlertGrouping`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelAlertGrouping", description = "")]
#[from_node(model = "SentinelAlertGrouping")]
pub struct SentinelAlertGrouping {
    /// Group alerts into one incident.
    pub enabled: bool,
    /// Reopen a matching closed incident. Deploy sends `false` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reopen_closed_incidents: Option<bool>,
    /// Duration: ISO 8601, or shorthand converted to ISO 8601. Required at deploy when `enabled` is
    /// true. When `enabled` is false and this is omitted, deploy sends `PT1H`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[from_node(with = "duration")]
    #[garde(custom(garde_duration))]
    pub grouping_lookback: Option<String>,
    /// Sentinel matching method. Deploy sends `AllEntities` when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub matching: Option<String>,
    /// Entity types used when matching is selective.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub group_by_entities: Option<Vec<String>>,
    /// Alert-detail fields used when matching is selective.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub group_by_alert_details: Option<Vec<String>>,
    /// Custom-detail keys used when matching is selective.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub group_by_custom_details: Option<Vec<String>>,
}

/// Event grouping and incident grouping (`SentinelGrouping`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelGrouping", description = "")]
#[from_node(model = "SentinelGrouping")]
pub struct SentinelGrouping {
    /// Sentinel `aggregationKind`. `SingleAlert` groups events into one alert. `AlertPerResult`
    /// emits one alert per row.
    pub event: String,
    /// Incident grouping. Required at deploy.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alert: Option<SentinelAlertGrouping>,
}

/// A column binding (`SentinelMappingEntry`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelMappingEntry", description = "")]
#[from_node(model = "SentinelMappingEntry")]
pub struct SentinelMappingEntry {
    /// Entity identifier (`Name`, `Address`, …).
    pub identifier: String,
    /// Column of the query result that holds the identifier.
    pub column: String,
}

/// An entity mapping (`SentinelEntityMapping`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelEntityMapping", description = "")]
#[from_node(model = "SentinelEntityMapping")]
pub struct SentinelEntityMapping {
    /// Sentinel entity type (`Account`, `Host`, `IP`, `URL`, …).
    pub entity: String,
    /// Column bindings for that entity.
    pub mappings: Vec<SentinelMappingEntry>,
}

/// A per-tenant KQL fragment (`SentinelExclusion`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SentinelExclusion", description = "")]
#[from_node(model = "SentinelExclusion")]
pub struct SentinelExclusion {
    /// KQL fragment appended after the base query. The key is required. An empty string is accepted
    /// (this field is not the non-blank rule `query`).
    #[schemars(extend("tide.template.multiline" = true))]
    pub query: String,
    /// Why the exclusion exists. Not sent to Sentinel.
    pub reason: String,
    /// Limit the exclusion to one tenant name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tenant: Option<String>,
    /// KQL `let` bindings prepended to the query. Values may be string, number, or boolean. Other
    /// types are skipped. The last definition of a name wins.
    #[serde(rename = "let", default, skip_serializing_if = "Option::is_none")]
    pub r#let: Option<IndexMap<String, Any>>,
}

platform_block! {
    /// Microsoft Sentinel analytics rule (`SentinelConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[schemars(rename = "SentinelConfig", description = "")]
    #[from_node(model = "SentinelConfig")]
    pub struct SentinelConfig ["platform::sentinel::1.0"] {
        /// KQL. Multiline. Compiled with matching `exclusions` before deploy.
        #[schemars(extend("tide.template.multiline" = true, "tide.template.spacer" = true))]
        #[from_node(with = "crate::objects::platform::query_text")]
        #[garde(custom(crate::objects::platform::garde_query_text))]
        pub query: String,
        /// Run cadence, or NRT.
        #[garde(dive)]
        pub scheduling: SentinelScheduling,
        /// Alert and incident presentation.
        #[garde(dive)]
        pub alert: SentinelAlert,
        /// Per-tenant KQL fragments appended to `query`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub exclusions: Option<Vec<SentinelExclusion>>,
        /// Analytics-rule template this rule was built from.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub template: Option<SentinelTemplate>,
        /// Result threshold. Ignored when `scheduling.nrt` is true.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub trigger: Option<SentinelTrigger>,
        /// Event grouping and incident grouping. Required at deploy.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub grouping: Option<SentinelGrouping>,
        /// Entity mappings from result columns.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[from_node(with = "entities")]
        #[garde(custom(garde_entities))]
        pub entities: Option<Vec<SentinelEntityMapping>>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Microsoft's bounds (#1916): 5 minutes to 14 days each, the lookback
    /// at least the frequency, compared in seconds whatever the spelling.
    #[test]
    fn schedule_bounds() {
        let codes = |nrt: Option<bool>, frequency: Option<&str>, lookback: Option<&str>| {
            schedule_findings(nrt, frequency, lookback)
                .into_iter()
                .map(|finding| (finding.code, finding.key))
                .collect::<Vec<_>>()
        };
        // Inside the bounds, at both ends and across spellings.
        assert!(codes(None, Some("5m"), Some("PT5M")).is_empty());
        assert!(codes(None, Some("PT1H"), Some("60m")).is_empty());
        assert!(codes(None, Some("14d"), Some("P2W")).is_empty());
        assert!(codes(Some(false), Some("300s"), Some("1209600s")).is_empty());
        // Below 5 minutes, above 14 days.
        assert_eq!(
            codes(None, Some("4m59s"), Some("1h")),
            [(FREQUENCY, "frequency")]
        );
        assert_eq!(
            codes(None, Some("1h"), Some("14d1s")),
            [(LOOKBACK, "lookback")]
        );
        assert_eq!(
            codes(None, Some("P15D"), Some("P15D")),
            [(FREQUENCY, "frequency"), (LOOKBACK, "lookback")]
        );
        assert_eq!(codes(None, Some("0m"), None), [(FREQUENCY, "frequency")]);
        // The lookback shorter than the frequency, once.
        assert_eq!(
            codes(None, Some("2h"), Some("PT1H")),
            [(LOOKBACK, "lookback")]
        );
        assert_eq!(
            codes(None, Some("1h"), Some("1m")),
            [(LOOKBACK, "lookback")]
        );
        // Not judged: NRT, absent, empty, or not a duration.
        assert!(codes(Some(true), Some("1m"), Some("30d")).is_empty());
        assert!(codes(None, None, None).is_empty());
        assert!(codes(None, Some("  "), Some("hourly")).is_empty());
        // The message names the value and the bounds.
        let [finding] = schedule_findings(None, Some("1m"), None)
            .try_into()
            .unwrap();
        assert_eq!(
            finding.message,
            "scheduling.frequency \"1m\" is shorter than 5 minutes: Sentinel takes a scheduled \
             rule's frequency from 5 minutes to 14 days"
        );
    }

    /// The conversion reports each finding typed by its code, at its key;
    /// garde reports the first on a value built in memory.
    #[test]
    fn schedule_bounds_in_the_conversion_and_garde() {
        let document = crate::node::load("frequency: 2h\nlookback: 1m\n").unwrap();
        let root = document.root_node().unwrap();
        let mut cx = Context::new();
        assert!(SentinelScheduling::from_node(root, &mut cx).is_none());
        let errors = cx.into_errors();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(
            errors[0].kind,
            crate::error::ErrorKind::Constraint(LOOKBACK)
        );
        assert_eq!(
            errors[0].path,
            [crate::error::PathSegment::Key("lookback".into())]
        );
        let built = SentinelScheduling {
            nrt: None,
            frequency: Some("1m".into()),
            lookback: Some("1h".into()),
        };
        let error = built.validate_with(&Pins::default()).unwrap_err();
        assert!(error.to_string().contains("sentinel_frequency"), "{error}");
    }

    /// `count` entity mappings of `identifiers` identifiers each, as YAML and
    /// as a value built in memory.
    fn mappings(count: usize, identifiers: usize) -> (String, Vec<SentinelEntityMapping>) {
        let mut yaml = String::new();
        for _ in 0..count {
            yaml.push_str("- entity: Host\n  mappings:\n");
            for index in 0..identifiers {
                yaml.push_str(&format!("  - {{identifier: I{index}, column: C}}\n"));
            }
        }
        let entity = SentinelEntityMapping {
            entity: "Host".into(),
            mappings: (0..identifiers)
                .map(|index| SentinelMappingEntry {
                    identifier: format!("I{index}"),
                    column: "C".into(),
                })
                .collect(),
        };
        (yaml, vec![entity; count])
    }

    /// The code and dotted path of each error `convert` reports on `yaml`.
    fn reported<T>(
        yaml: &str,
        convert: impl FnOnce(Node<'_>, &mut Context) -> Option<T>,
    ) -> Vec<(crate::error::ErrorKind, String)> {
        let document = crate::node::load(yaml).unwrap();
        let mut cx = Context::new();
        let value = convert(document.root_node().unwrap(), &mut cx);
        let errors = cx.into_errors();
        assert_eq!(value.is_some(), errors.is_empty(), "{errors:?}");
        errors
            .into_iter()
            .map(|error| {
                let path: Vec<String> = error
                    .path
                    .iter()
                    .map(|segment| match segment {
                        crate::error::PathSegment::Key(key) => key.clone(),
                        crate::error::PathSegment::Index(index) => index.to_string(),
                    })
                    .collect();
                (error.kind, path.join("."))
            })
            .collect()
    }

    /// Microsoft's limits (#4693): 10 mappings a rule, 3 identifiers a
    /// mapping, in the conversion and in garde.
    #[test]
    fn entity_mapping_limits() {
        let kind = crate::error::ErrorKind::Constraint(ENTITY_MAPPING_LIMIT);
        for (count, identifiers, expected) in [
            (10, 3, vec![]),
            (11, 1, vec![String::new()]),
            (2, 4, vec!["0.mappings".into(), "1.mappings".into()]),
        ] {
            let (yaml, value) = mappings(count, identifiers);
            let expected: Vec<_> = expected.into_iter().map(|path| (kind, path)).collect();
            assert_eq!(reported(&yaml, entities), expected, "{count} {identifiers}");
            assert_eq!(
                garde_entities(&Some(value), &Pins::default()).is_ok(),
                expected.is_empty(),
                "{count} {identifiers}"
            );
        }
        assert!(reported("null", entities).is_empty());
        assert!(garde_entities(&None, &Pins::default()).is_ok());
        assert_eq!(
            entity_limits(&mappings(11, 1).1),
            [(
                None,
                "entities has 11 mappings: Sentinel takes at most 10 per rule".to_owned()
            )]
        );
        assert_eq!(
            entity_limits(&mappings(1, 4).1),
            [(
                Some(0),
                "entities[0] (Host) maps 4 identifiers: Sentinel takes at most 3 per entity \
                 mapping"
                    .to_owned()
            )]
        );
    }

    /// 20 custom details a rule; a repeated key is one, as deploy sends it.
    #[test]
    fn custom_details_limits() {
        let kind = crate::error::ErrorKind::Constraint(CUSTOM_DETAILS_LIMIT);
        for (keys, repeated, expected) in [
            (20, 0, vec![]),
            (20, 1, vec![]),
            (21, 0, vec![(kind, String::new())]),
        ] {
            let value: Vec<SentinelCustomDetails> = (0..keys)
                .chain(0..repeated)
                .map(|index| SentinelCustomDetails {
                    key: format!("K{index}"),
                    column: "C".into(),
                })
                .collect();
            let yaml = value
                .iter()
                .map(|detail| format!("- {{key: {}, column: C}}", detail.key))
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(
                reported(&yaml, custom_details),
                expected,
                "{keys} {repeated}"
            );
            assert_eq!(
                garde_custom_details(&Some(value), &Pins::default()).is_ok(),
                expected.is_empty()
            );
        }
        assert!(reported("null", custom_details).is_empty());
        let details = |n: usize| -> Vec<SentinelCustomDetails> {
            (0..n)
                .map(|index| SentinelCustomDetails {
                    key: index.to_string(),
                    column: "C".into(),
                })
                .collect()
        };
        assert_eq!(
            custom_details_limit(&details(21)).unwrap(),
            "alert.custom_details has 21 details: Sentinel takes at most 20 per rule"
        );
    }

    #[test]
    fn sentinel_durations() {
        for text in [
            "PT1H", "PT30M", "P1D", "p1w", "P1DT2H", "pt5m", "30m", "1h10m", "1d", "45s", " PT1H ",
            "",
        ] {
            assert_eq!(check_duration(text), Ok(()), "{text:?}");
        }
        for text in [
            "hourly", "1H", "P", "PT", "P1DT", "1x", "5", "-1h", "1h 10m",
        ] {
            let violation = check_duration(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid);
        }
        assert_eq!(
            check_duration("hourly").unwrap_err().message,
            "Duration \"hourly\" is not an ISO 8601 duration (PT1H, PT30M, P1D) or a \
             shorthand duration (30m, 1h, 1d, 1h10m)"
        );
    }

    /// What deploy converts passes; one second more, or a part too long for
    /// any integer, is refused, so validation never passes a duration that
    /// deploy then refuses.
    #[test]
    fn sentinel_durations_are_bounded_by_what_deploy_converts() {
        for text in [
            "P999999999DT23H59M59S",
            "86399999999999s",
            "999999999d23h59m59s",
            "P142857142W",
            "0d",
            "PT0S",
        ] {
            assert_eq!(check_duration(text), Ok(()), "{text:?}");
        }
        for text in [
            "1000000000d",
            "P99999999999D",
            "P142857143W",
            "86400000000000s",
            "P142857142WT1000000M",
            "P999999999DT24H",
            "99999999999999999999999999999999999999999d",
            "PT99999999999999999999999999999999999999999S",
        ] {
            let violation = check_duration(text).unwrap_err();
            assert_eq!(violation.kind, ValueRule::Invalid, "{text:?}");
            assert!(violation.message.contains("longer than"), "{text:?}");
        }
        assert_eq!(
            check_duration("1000000000d").unwrap_err().message,
            "Duration \"1000000000d\" is longer than a rule can be deployed with (at \
             most 999999999 days, 23 hours, 59 minutes and 59 seconds)"
        );
    }
}
