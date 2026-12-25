//! Detection rule models, schemas `rule::1.0` and `rule::1.1`, with the
//! `configurations` container ([`RuleConfigurations`]).
//!
//! The platform blocks are [`crate::objects::platform`]'s (UC-1.4, #810).

use garde::Validate;
use indexmap::IndexMap;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::{ErrorKind, PathSegment};
use crate::objects::any::Any;
use crate::objects::metadata::{ObjectMetadata, ObjectReferences, RuleMetadata};
use crate::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, MicrosoftDefenderConfig,
    PlatformBlock, Rapid7Config, SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use crate::objects::response::RuleResponse;
use crate::pins::Pins;
use crate::revision::revisions;

// Non-exhaustive (ADR 0015 §6, #1911): a new platform is a new field and a
// minor release. Outside this crate, a caller starts from `Default` and sets
// the blocks it needs. A plain comment: the doc comment is the JSON schema's
// description, which editors show.
/// Dynamically composed rule platform configurations.
#[derive(
    Debug, Clone, Default, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode,
)]
#[from_node(model = "RuleConfigurations")]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "RuleConfigurations")]
#[non_exhaustive]
pub struct RuleConfigurations {
    /// Microsoft Sentinel analytics rule (`platform::sentinel::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub sentinel: Option<SentinelConfig>,
    /// Microsoft Defender custom detection (`platform::microsoft_defender::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub microsoft_defender: Option<MicrosoftDefenderConfig>,
    /// Splunk saved search (`platform::splunk::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub splunk: Option<SplunkConfig>,
    /// SentinelOne STAR rule (`platform::sentinel_one::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub sentinel_one: Option<SentinelOneConfig>,
    /// CrowdStrike Falcon correlation rule (`platform::crowdstrike::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub crowdstrike: Option<CrowdstrikeConfig>,
    /// HarfangLab Sigma or YARA rule (`platform::harfanglab::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub harfanglab: Option<HarfangLabConfig>,
    /// Carbon Black Cloud watchlist report (`platform::carbon_black_cloud::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub carbon_black_cloud: Option<CarbonBlackConfig>,
    /// Elastic Security detection rule (`platform::elastic::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub elastic: Option<ElasticConfig>,
    /// Sysdig Secure or Falco rule (`platform::sysdig::1.1`; a block that
    /// declares `platform::sysdig::1.0` is read under 1.1's rules).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub sysdig: Option<SysdigConfig>,
    /// Bitdefender GravityZone custom detection rule (`platform::bitdefender::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub bitdefender: Option<BitdefenderConfig>,
    /// Graylog event definition (`platform::graylog::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub graylog: Option<GraylogConfig>,
    /// Exabeam New-Scale SIEM correlation rule (`platform::exabeam::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub exabeam: Option<ExabeamConfig>,
    /// Google Security Operations YARA-L 2.0 detection rule (`platform::google_secops::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub google_secops: Option<GoogleSecopsConfig>,
    /// Datadog Cloud SIEM detection rule (`platform::datadog::1.0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub datadog: Option<DatadogConfig>,
    /// Rapid7 SIEM custom detection rule (`platform::rapid7::1.0`, beta).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub rapid7: Option<Rapid7Config>,
}

impl RuleConfigurations {
    /// The platforms, in the container's order ([`crate::platforms`]).
    /// A slice, not an array, so a new platform does not change its type.
    pub const PLATFORMS: &'static [&'static str] = &crate::platforms::IDS;

    /// Each block's `status`, keyed by platform, in the container's order,
    /// for the blocks that are set and have one: what deploy and promotion
    /// use (`platform_statuses`).
    pub fn platform_statuses(&self) -> Vec<(&'static str, &str)> {
        let statuses = [
            self.sentinel.as_ref().map(PlatformBlock::status),
            self.microsoft_defender.as_ref().map(PlatformBlock::status),
            self.splunk.as_ref().map(PlatformBlock::status),
            self.sentinel_one.as_ref().map(PlatformBlock::status),
            self.crowdstrike.as_ref().map(PlatformBlock::status),
            self.harfanglab.as_ref().map(PlatformBlock::status),
            self.carbon_black_cloud.as_ref().map(PlatformBlock::status),
            self.elastic.as_ref().map(PlatformBlock::status),
            self.sysdig.as_ref().map(PlatformBlock::status),
            self.bitdefender.as_ref().map(PlatformBlock::status),
            self.graylog.as_ref().map(PlatformBlock::status),
            self.exabeam.as_ref().map(PlatformBlock::status),
            self.google_secops.as_ref().map(PlatformBlock::status),
            self.datadog.as_ref().map(PlatformBlock::status),
            self.rapid7.as_ref().map(PlatformBlock::status),
        ];
        Self::PLATFORMS
            .iter()
            .copied()
            .zip(statuses)
            .filter_map(|(platform, status)| Some((platform, status.filter(|s| !s.is_empty())?)))
            .collect()
    }
}

/// `file`'s schema: a path (`format: path`).
fn file_schema(_: &mut SchemaGenerator) -> Schema {
    json_schema!({
        "anyOf": [{"type": "string", "format": "path"}, {"type": "null"}]
    })
}

revisions! {
    shared [
        {
            /// Rule display name.
            #[garde(skip)]
            pub name: String,
        }
        {
            /// Rule narrative (multiline YAML encouraged).
            #[schemars(extend("tide.template.multiline" = true, "tide.template.spacer" = true))]
            #[garde(skip)]
            pub description: String,
            /// Read by no command: a rule deploys by each platform block's `status`
            /// (`platform_statuses`), the value promotion moves. Left out, it stays unset.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(skip)]
            pub status: Option<String>,
            /// `alert_severity::1.0`. Deploy sends `response.alert_severity`
            /// (`alert_severity`); this is shown only when the rule has no `response`.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(skip)]
            pub severity: Option<String>,
            /// MITRE ATT&CK technique ids (`att&ck::1.2`).
            #[serde(default)]
            #[schemars(extend("tide.field.role" = "techniques"))]
            #[garde(skip)]
            pub techniques: Vec<String>,
            /// Legacy flat platform dict (prefer `configurations`).
            #[serde(default)]
            #[schemars(extend("tide.template.hide" = true, "tide.field.role" = "configurations"))]
            #[garde(skip)]
            pub platforms: IndexMap<String, IndexMap<String, Any>>,
            /// External and internal references.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(dive)]
            pub references: Option<ObjectReferences>,
            /// UUID of the objective, or of a signal defined under an objective, that this rule implements
            /// (`objective::1.0` or `objective::1.1`).
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[garde(skip)]
            pub detection_model: Option<String>,
            /// Alert and response configuration.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[schemars(extend("tide.template.required" = true))]
            #[garde(dive)]
            pub response: Option<RuleResponse>,
            /// Typed per-platform configuration blocks.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[schemars(extend("tide.template.required" = true, "tide.field.role" = "configurations"))]
            #[garde(dive)]
            pub configurations: Option<RuleConfigurations>,
            /// Path of the file the rule was loaded from. Set by the loader, not written by authors.
            #[serde(default, skip_serializing_if = "Option::is_none")]
            #[schemars(schema_with = "file_schema", extend("tide.template.hide" = true))]
            #[garde(skip)]
            pub file: Option<String>,
        }
    ]

    /// Code-first detection rule with registry-backed delegation helpers.
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[from_node(model = "DetectionRule", after = "rule_problems")]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(custom(garde_rule_problems))]
    #[schemars(rename = "DetectionRule")]
    pub struct RuleV1_0 {
        @0,
        /// Object metadata: identifier, schema, version, dates and TLP.
        #[schemars(extend("tide.template.spacer" = true))]
        #[garde(dive)]
        pub metadata: ObjectMetadata,
        @1,
    }

    /// Detection rule schema ``rule::1.1`` with optional ``metadata.reviewed``.
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[from_node(model = "DetectionRule_v1_1", after = "rule_problems")]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(custom(garde_rule_problems))]
    #[schemars(rename = "DetectionRule_v1_1")]
    pub struct RuleV1_1 {
        @0,
        /// Object metadata: identifier, schema, version, dates and TLP. This revision adds optional
        /// `reviewed`.
        #[schemars(extend("tide.template.spacer" = true))]
        #[garde(dive)]
        pub metadata: RuleMetadata,
        @1,
    }
}

/// The rule fields the checks across a rule and a block read.
trait NamedRule {
    fn name(&self) -> &str;
    fn uuid(&self) -> &str;
    fn harfanglab(&self) -> Option<&HarfangLabConfig>;
    fn rapid7(&self) -> Option<&Rapid7Config>;
    fn severity(&self) -> &str;
}

impl NamedRule for RuleV1_0 {
    fn rapid7(&self) -> Option<&Rapid7Config> {
        self.configurations.as_ref()?.rapid7.as_ref()
    }
    fn severity(&self) -> &str {
        self.alert_severity()
    }
    fn name(&self) -> &str {
        &self.name
    }
    fn uuid(&self) -> &str {
        &self.metadata.uuid
    }
    fn harfanglab(&self) -> Option<&HarfangLabConfig> {
        self.configurations.as_ref()?.harfanglab.as_ref()
    }
}

impl NamedRule for RuleV1_1 {
    fn rapid7(&self) -> Option<&Rapid7Config> {
        self.configurations.as_ref()?.rapid7.as_ref()
    }
    fn severity(&self) -> &str {
        self.alert_severity()
    }
    fn name(&self) -> &str {
        &self.name
    }
    fn uuid(&self) -> &str {
        &self.metadata.uuid
    }
    fn harfanglab(&self) -> Option<&HarfangLabConfig> {
        self.configurations.as_ref()?.harfanglab.as_ref()
    }
}

/// The decomposed HarfangLab YARA form's rule name must be one libyara takes, and a Sigma rule's
/// name one the tenant stores ([`crate::objects::platform::harfanglab::rule_problem`]).
fn harfanglab_rule_problem<R: NamedRule>(
    rule: &R,
    node: crate::tree::Node<'_>,
    cx: &mut crate::from_node::Context,
) -> bool {
    match crate::objects::platform::harfanglab::rule_problem(
        rule.name(),
        rule.uuid(),
        rule.harfanglab(),
    ) {
        Some(message) => {
            crate::objects::checks::Violation::value_error(message).report(node, cx);
            false
        }
        None => true,
    }
}

/// garde: the HarfangLab rule-name checks on a rule built in memory.
fn garde_harfanglab_rule_problem<R: NamedRule>(rule: &R, _pins: &Pins) -> garde::Result {
    match crate::objects::platform::harfanglab::rule_problem(
        rule.name(),
        rule.uuid(),
        rule.harfanglab(),
    ) {
        Some(message) => Err(crate::objects::checks::Violation::value_error(message).into_garde()),
        None => Ok(()),
    }
}

/// An investigation whose priority the rule's severity would derive as
/// `INFO` ([`crate::objects::platform::rapid7::derived_problem`]).
fn rapid7_derived<R: NamedRule>(rule: &R) -> Option<&'static str> {
    crate::objects::platform::rapid7::derived_problem(rule.rapid7()?, rule.severity())
}

/// The checks across a rule and its blocks, each reported.
fn rule_problems<R: NamedRule>(
    rule: &R,
    node: crate::tree::Node<'_>,
    cx: &mut crate::from_node::Context,
) -> bool {
    let harfanglab = harfanglab_rule_problem(rule, node, cx);
    let Some(message) = rapid7_derived(rule) else {
        return harfanglab;
    };
    let key = |key: &str| PathSegment::Key(key.to_owned());
    let at = node
        .get("configurations")
        .and_then(|configurations| configurations.get("rapid7"))
        .unwrap_or(node);
    cx.at(key("configurations"), |cx| {
        cx.at(key("rapid7"), |cx| {
            cx.at(key("priority"), |cx| {
                cx.error(ErrorKind::Constraint("rapid7_priority"), message, at);
            });
        });
    });
    false
}

/// garde: [`rule_problems`] on a rule built in memory.
fn garde_rule_problems<R: NamedRule>(rule: &R, pins: &Pins) -> garde::Result {
    garde_harfanglab_rule_problem(rule, pins)?;
    match rapid7_derived(rule) {
        Some(message) => Err(garde::Error::new(format!("rapid7_priority: {message}"))),
        None => Ok(()),
    }
}

/// The newest rule revision.
pub type Rule = RuleV1_1;

impl RuleV1_0 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "rule::1.0";
}

impl RuleV1_1 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "rule::1.1";
}

macro_rules! rule_helpers {
    ($($rule:ty),+) => {$(
        impl $rule {
            /// The severity a page shows: `response.alert_severity` when the
            /// rule has a `response` (what deploy sends), else an authored
            /// `severity`, else `None` (`displayed_severity`).
            pub fn displayed_severity(&self) -> Option<&str> {
                match &self.response {
                    Some(response) => Some(&response.alert_severity),
                    None => self.severity.as_deref(),
                }
            }

            /// `response.alert_severity`, or its default without a response
            /// (`alert_severity`).
            pub fn alert_severity(&self) -> &str {
                self.response.as_ref().map_or(
                    crate::objects::response::DEFAULT_ALERT_SEVERITY,
                    |response| &response.alert_severity,
                )
            }
        }
    )+};
}

rule_helpers!(RuleV1_0, RuleV1_1);
