//! A rule as the compilers read it: its document as ordered JSON, with the
//! few fields every compiler needs, and the error a compiler gives for a rule
//! it cannot compile.

use std::fmt;

use crate::json::Json;

/// A rule a compiler reads.
#[derive(Debug, Clone)]
pub struct Rule {
    /// The document.
    pub data: Json,
    /// The document as read, for a compiler that needs a scalar as written
    /// (Falco reads list items and exception values as text). A rule for a
    /// tenant ([`crate::modifiers::rule_for_tenant`]) holds the platform
    /// block's modified keys here as it does in `data`.
    pub node: opentide_schema::tree::NodeRef,
    /// `metadata.uuid`, in its canonical form ([`canonical_uuid`]).
    pub uuid: String,
    /// `name`; empty when it is unset or not a string.
    pub name: String,
    /// The file it was read from, when it was read from one.
    pub file: Option<String>,
}

impl Rule {
    /// The rule `root` holds.
    pub fn new(root: opentide_schema::tree::Node<'_>, file: Option<String>) -> Self {
        let data = Json::from_node(root);
        let uuid = data
            .get("metadata")
            .and_then(|metadata| metadata.get("uuid"))
            .map(|uuid| match uuid {
                Json::Str(text) => canonical_uuid(text),
                other => other.to_compact(),
            })
            .unwrap_or_default();
        let name = data
            .get("name")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned();
        Self {
            data,
            node: root.to_ref(),
            uuid,
            name,
            file,
        }
    }

    /// The platform block of `platform`, if the rule has one that is set.
    pub fn block(&self, platform: &str) -> Option<&Json> {
        self.data
            .get("configurations")
            .and_then(|configurations| configurations.get(platform))
            .filter(|block| !block.is_null())
    }

    /// `response`, unless absent or empty (an empty `response:` reads as `null`).
    pub fn response(&self) -> Option<&Json> {
        self.data
            .get("response")
            .filter(|response| !response.is_null())
    }

    /// `response.alert_severity`, or its default (`alert_severity`).
    pub fn alert_severity(&self) -> &str {
        self.response()
            .and_then(|response| response.get("alert_severity"))
            .and_then(Json::as_str)
            .unwrap_or(opentide_schema::objects::response::DEFAULT_ALERT_SEVERITY)
    }

    /// `description`; empty when it is unset or not a string.
    pub fn description(&self) -> &str {
        self.data
            .get("description")
            .and_then(Json::as_str)
            .unwrap_or_default()
    }
}

/// A UUID in its canonical form: lowercase, hyphenated, read as
/// [`opentide_core::ids::canonical`] reads it. Text that is not a UUID stays
/// as written.
pub fn canonical_uuid(text: &str) -> String {
    opentide_core::ids::canonical(text).unwrap_or_else(|| text.to_owned())
}

/// The codes of the five failures every platform gives ([`CompileCode`]), each with its `opentide explain` page
/// (`src/opentide/data/diagnostics/compile_*.md`).
pub mod codes {
    /// A setting the platform needs is missing.
    pub const COMPILE_MISSING_FIELD: &str = "compile_missing_field";
    /// A setting has a value the platform cannot take.
    pub const COMPILE_INVALID_VALUE: &str = "compile_invalid_value";
    /// A block the rule needs is empty.
    pub const COMPILE_EMPTY_BLOCK: &str = "compile_empty_block";
    /// The rule's data does not hold together (a duration that cannot be read).
    pub const COMPILE_INVALID_RULE: &str = "compile_invalid_rule";
    /// Any other failure.
    pub const COMPILE_FAILED: &str = "compile_failed";

    /// Every code above.
    pub const ALL: [&str; 5] = [
        COMPILE_MISSING_FIELD,
        COMPILE_INVALID_VALUE,
        COMPILE_EMPTY_BLOCK,
        COMPILE_INVALID_RULE,
        COMPILE_FAILED,
    ];
}

/// The code of a compile failure: one of the five every platform gives
/// ([`codes`]), or a platform's own. [`CompileCode::as_str`] is the code
/// the dry run, `validate` and `opentide explain` show.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum CompileCode {
    /// `compile_missing_field`
    MissingField,
    /// `compile_invalid_value`
    InvalidValue,
    /// `compile_empty_block`
    EmptyBlock,
    /// `compile_invalid_rule`
    InvalidRule,
    /// `compile_failed`
    Failed,
    /// `bitdefender_target_unknown`: a `targets` alias the tenant's tables
    /// do not hold.
    BitdefenderTargetUnknown,
    /// `bitdefender_targets_shape`: `targets` that hold no alias.
    BitdefenderTargetsShape,
    /// `datadog_tag`: a tag Datadog would refuse or rewrite.
    DatadogTag,
    /// `datadog_notification_alias`: a notification alias the tenant does
    /// not define.
    DatadogNotificationAlias,
    /// `datadog_rule_reference`: a rule a `from: signals` query names has no
    /// Datadog id on the tenant.
    DatadogRuleReference,
    /// `graylog_alias_unknown`: a stream or notification alias the tenant
    /// does not define.
    GraylogAliasUnknown,
    /// `sysdig_policy_required`: a Sysdig rule that would join no policy,
    /// neither the block nor the tenant naming one for its source's type.
    SysdigPolicyRequired,
}

impl CompileCode {
    /// Every code, in declaration order.
    pub const ALL: [Self; 12] = [
        Self::MissingField,
        Self::InvalidValue,
        Self::EmptyBlock,
        Self::InvalidRule,
        Self::Failed,
        Self::BitdefenderTargetUnknown,
        Self::BitdefenderTargetsShape,
        Self::DatadogTag,
        Self::DatadogNotificationAlias,
        Self::DatadogRuleReference,
        Self::GraylogAliasUnknown,
        Self::SysdigPolicyRequired,
    ];

    /// The code as reports carry it (`compile_missing_field`, ...).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingField => codes::COMPILE_MISSING_FIELD,
            Self::InvalidValue => codes::COMPILE_INVALID_VALUE,
            Self::EmptyBlock => codes::COMPILE_EMPTY_BLOCK,
            Self::InvalidRule => codes::COMPILE_INVALID_RULE,
            Self::Failed => codes::COMPILE_FAILED,
            Self::BitdefenderTargetUnknown => "bitdefender_target_unknown",
            Self::BitdefenderTargetsShape => opentide_core::codes::BITDEFENDER_TARGETS_SHAPE,
            Self::DatadogTag => opentide_core::codes::DATADOG_TAG,
            Self::DatadogNotificationAlias => {
                opentide_schema::objects::platform::datadog::NOTIFICATION_ALIAS
            }
            Self::DatadogRuleReference => {
                opentide_schema::objects::platform::datadog::RULE_REFERENCE
            }
            Self::GraylogAliasUnknown => "graylog_alias_unknown",
            Self::SysdigPolicyRequired => opentide_core::codes::SYSDIG_POLICY_REQUIRED,
        }
    }
}

impl fmt::Display for CompileCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A rule a platform cannot compile: a stable code, the reason alone, and
/// what to do (`code`, `reason`, `hint`), with the field at fault.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileError {
    /// Which failure it is.
    pub code: CompileCode,
    /// The reason, in the reader's words.
    pub reason: String,
    /// What to do, when known.
    pub hint: Option<String>,
    /// The key at fault, from the rule's root.
    pub field: Vec<String>,
}

impl CompileError {
    /// An error with its code, reason and hint.
    pub fn new(code: CompileCode, reason: impl Into<String>, hint: Option<&str>) -> Self {
        Self {
            code,
            reason: reason.into(),
            hint: hint.map(str::to_owned),
            field: Vec::new(),
        }
    }

    /// The same error, at `field`.
    pub fn at(mut self, field: &[&str]) -> Self {
        self.field = field.iter().map(|part| (*part).to_owned()).collect();
        self
    }

    /// A rule the data model refuses (`TideRuleDataModelErrors` without a code).
    pub fn invalid_rule(text: impl Into<String>) -> Self {
        Self::new(CompileCode::InvalidRule, text, None)
    }

    /// Any other failure, described for `platform` (its display name).
    pub fn failed(platform: &str, text: &str) -> Self {
        let text = text.trim();
        Self::new(
            CompileCode::Failed,
            format!(
                "{platform} cannot compile this rule: {}",
                if text.is_empty() {
                    "no detail given"
                } else {
                    text
                }
            ),
            None,
        )
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.hint {
            Some(hint) => write!(f, "{}; {hint}", self.reason),
            None => f.write_str(&self.reason),
        }
    }
}

impl std::error::Error for CompileError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uuids_are_written_in_canonical_form() {
        assert_eq!(
            canonical_uuid("0000000A-0000-4000-8003-00000000000B"),
            "0000000a-0000-4000-8003-00000000000b"
        );
        assert_eq!(
            canonical_uuid("{0000000a00004000800300000000000b}"),
            "0000000a-0000-4000-8003-00000000000b"
        );
        assert_eq!(canonical_uuid("not-a-uuid"), "not-a-uuid");
    }

    #[test]
    fn errors_read_with_their_hint() {
        let error = CompileError::new(CompileCode::MissingField, "x is missing", Some("set x"));
        assert_eq!(error.to_string(), "x is missing; set x");
        assert_eq!(
            CompileError::failed("Sentinel", " ").reason,
            "Sentinel cannot compile this rule: no detail given"
        );
        assert_eq!(
            CompileError::failed("Sentinel", "x").code,
            CompileCode::Failed
        );
        assert_eq!(
            CompileError::invalid_rule("x").code,
            CompileCode::InvalidRule
        );
    }

    /// Each code reads as the code reports have always carried, the five
    /// every platform gives are [`codes::ALL`], and no two codes read alike.
    #[test]
    fn codes_read_as_reports_carry_them() {
        let texts: Vec<&str> = CompileCode::ALL.iter().map(|code| code.as_str()).collect();
        assert_eq!(
            texts,
            [
                "compile_missing_field",
                "compile_invalid_value",
                "compile_empty_block",
                "compile_invalid_rule",
                "compile_failed",
                "bitdefender_target_unknown",
                "bitdefender_targets_shape",
                "datadog_tag",
                "datadog_notification_alias",
                "datadog_rule_reference",
                "graylog_alias_unknown",
                "sysdig_policy_required",
            ]
        );
        assert_eq!(texts[..5], codes::ALL);
        let unique: std::collections::BTreeSet<&str> = texts.iter().copied().collect();
        assert_eq!(unique.len(), texts.len());
        for code in CompileCode::ALL {
            assert_eq!(code.to_string(), code.as_str());
        }
    }
}
