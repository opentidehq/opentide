//! An organisation's Falco macro or list, schema `falco::1.0` (draft;
//! specifications `specs/objects/falco-1.0.md`, RFC 0029, #3457).
//!
//! One definition per file under `objects/falco-definitions/`: a macro or a
//! list that rules on a Sysdig tenant name, deployed as its own entry. The
//! object's constraints ([`FalcoDefinitionV1_0::codes`]) are the spec's
//! `falco_definition_kind`, `falco_definition_name`, `falco_append_condition`
//! and `falco_definition_platform`; the workspace checks across objects
//! (`falco_definition_duplicate`, `falco_definition_cycle`) and the deploy
//! codes (`sysdig_falco_*`) are not the model's.

use std::collections::BTreeSet;

use garde::Validate;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::{ErrorKind, SchemaError};
use crate::objects::metadata::{ObjectMetadata, ObjectReferences};
use crate::pins::Pins;

/// The spec's object constraint codes, as opentide names them
/// (`opentide_core::codes`).
pub mod codes {
    pub use opentide_core::codes::{
        FALCO_APPEND_CONDITION, FALCO_DEFINITION_KIND, FALCO_DEFINITION_NAME,
        FALCO_DEFINITION_PLATFORM,
    };
}

/// One object constraint a definition breaks: its code, the field it is at
/// and a message for people.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FalcoFinding {
    /// The constraint's code ([`codes`]).
    pub code: &'static str,
    /// The serialised path of the field the finding is at.
    pub field_path: Vec<&'static str>,
    /// What is wrong, and how to fix it.
    pub message: String,
}

impl FalcoFinding {
    fn new(code: &'static str, field_path: &[&'static str], message: String) -> Self {
        Self {
            code,
            field_path: field_path.to_vec(),
            message,
        }
    }
}

/// One item of a list: Falco's loader takes text and numbers alike (a
/// boolean is neither, and is refused).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum FalcoItem {
    /// A whole number, sent as written.
    #[schemars(description = "")]
    Number(i64),
    /// A number with a fraction, sent as written.
    #[schemars(
        description = "",
        schema_with = "crate::objects::platform::number_schema"
    )]
    Float(f64),
    /// Text: a value, or the name of another list.
    #[schemars(description = "")]
    Text(String),
}

impl FalcoItem {
    /// The item as Sysdig receives it.
    pub fn text(&self) -> String {
        match self {
            Self::Number(number) => number.to_string(),
            Self::Float(number) => number.to_string(),
            Self::Text(text) => text.clone(),
        }
    }
}

/// The definition (`falco`): a macro or a list, a base or an append.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "FalcoBody", description = "")]
#[from_node(model = "FalcoBody")]
pub struct FalcoBody {
    // Serialised as `macro`; `macro_name` in Rust and Python, where `macro`
    // is reserved.
    /// The macro's name (Sysdig's `name` on `/api/secure/falco/macros`).
    #[serde(rename = "macro", default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub macro_name: Option<String>,
    // Serialised as `list`; `list_name` in Rust and Python, where `list`
    // would shadow the builtin in the stubs.
    /// The list's name (Sysdig's `name` on `/api/secure/falco/lists`).
    #[serde(rename = "list", default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub list_name: Option<String>,
    /// `true` adds this entry to the definition of that name; `false`
    /// defines it.
    #[serde(default)]
    #[garde(skip)]
    pub append: bool,
    /// A macro's Falco condition; with `append`, starting with `and` or
    /// `or`. Sent as written, lines joined with single spaces.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub condition: Option<String>,
    /// A list's items, in order; with `append`, at least one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("examples" = ["gitlab-runner", 8080]))]
    #[garde(skip)]
    pub items: Option<Vec<FalcoItem>>,
}

/// The kind of a definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FalcoKind {
    /// A macro.
    Macro,
    /// A list.
    List,
}

impl FalcoKind {
    /// `macro` or `list`, as the binding's `kind` writes it.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Macro => "macro",
            Self::List => "list",
        }
    }
}

impl FalcoBody {
    /// The kind and name, when exactly one of `macro` and `list` is set.
    pub fn named(&self) -> Option<(FalcoKind, &str)> {
        match (&self.macro_name, &self.list_name) {
            (Some(name), None) => Some((FalcoKind::Macro, name)),
            (None, Some(name)) => Some((FalcoKind::List, name)),
            _ => None,
        }
    }

    /// The condition as deploy sends it: each line trimmed at both ends,
    /// blank lines dropped, and the rest joined with single spaces (a YAML
    /// block scalar's line breaks and indentation are not Falco's).
    pub fn joined_condition(&self) -> Option<String> {
        self.condition.as_deref().map(|condition| {
            condition
                .lines()
                .map(str::trim)
                .filter(|line| !line.is_empty())
                .collect::<Vec<_>>()
                .join(" ")
        })
    }
}

/// `configurations.sysdig`: where and how the definition deploys.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "FalcoSysdig", description = "")]
#[from_node(model = "FalcoSysdig")]
pub struct FalcoSysdig {
    /// When `true`, the block is active for deploy.
    #[serde(default)]
    #[garde(skip)]
    pub enabled: bool,
    /// Deployment status, from the statuses in `deployment.toml`. A
    /// `DISABLEMENT` or `DELETION` status deletes an append and makes a base
    /// retirable.
    #[garde(skip)]
    pub status: String,
    /// The tenants it deploys to; every Sysdig tenant when absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub tenants: Option<Vec<String>>,
    /// Platform flags.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub flags: Option<Vec<String>>,
}

/// `configurations`: `sysdig` only.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "FalcoConfigurations", description = "")]
#[from_node(model = "FalcoConfigurations")]
pub struct FalcoConfigurations {
    /// The Sysdig deployment of the definition.
    #[garde(dive)]
    pub sysdig: FalcoSysdig,
}

/// A Falco macro or list an organisation owns (`falco::1.0`, draft).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "FalcoDefinition")]
#[from_node(model = "FalcoDefinition")]
pub struct FalcoDefinitionV1_0 {
    /// A title for people; not the Falco name.
    #[garde(skip)]
    pub name: String,
    /// Object metadata: identifier, schema, version, dates and TLP.
    #[schemars(extend("tide.template.spacer" = true))]
    #[garde(dive)]
    pub metadata: ObjectMetadata,
    /// Why the definition exists: the behaviour, the owner, the review
    /// date. Not sent to Sysdig.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub description: String,
    /// The macro or list.
    #[garde(dive)]
    pub falco: FalcoBody,
    /// Where it deploys: `sysdig` only.
    #[garde(dive)]
    pub configurations: FalcoConfigurations,
    /// External and internal references.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub references: Option<ObjectReferences>,
}

/// The newest Falco definition revision.
pub type FalcoDefinition = FalcoDefinitionV1_0;

impl FalcoDefinitionV1_0 {
    /// The revision's schema identifier.
    pub const SCHEMA_IDENTIFIER: &'static str = "falco::1.0";

    /// The object constraints the definition breaks, by the spec's
    /// Constraints table, each at its field. The ones a closed model
    /// refuses before there is a definition (another platform or key under
    /// `configurations`, a missing `status`, a non-boolean `append`, items
    /// that are not scalars) are [`spec_codes`]'s.
    pub fn findings(&self) -> Vec<FalcoFinding> {
        let mut found = Vec::new();
        let body = &self.falco;
        let condition = body.condition.as_deref().map(str::trim);
        match body.named() {
            None => found.push(FalcoFinding::new(
                codes::FALCO_DEFINITION_KIND,
                &["falco"],
                "a Falco definition sets exactly one of `macro` and `list`".to_owned(),
            )),
            Some((kind, name)) => {
                if !opentide_core::falco::definition_name_ok(name) {
                    found.push(FalcoFinding::new(
                        codes::FALCO_DEFINITION_NAME,
                        &["falco", kind.as_str()],
                        format!(
                            "`{name}` is not a Falco name: `[A-Za-z_][A-Za-z0-9_]*`, and no \
                             operator or keyword"
                        ),
                    ));
                }
                let kind_ok = match kind {
                    FalcoKind::Macro => {
                        condition.is_some_and(|text| !text.is_empty()) && body.items.is_none()
                    }
                    FalcoKind::List => {
                        body.condition.is_none()
                            && body
                                .items
                                .as_ref()
                                .is_some_and(|items| !body.append || !items.is_empty())
                    }
                };
                if !kind_ok {
                    let message = match kind {
                        FalcoKind::Macro => "a macro has a non-blank `condition` and no `items`",
                        FalcoKind::List if body.append => {
                            "an appended list has `items`, at least one, and no `condition`"
                        }
                        FalcoKind::List => "a list has `items` and no `condition`",
                    };
                    found.push(FalcoFinding::new(
                        codes::FALCO_DEFINITION_KIND,
                        &["falco"],
                        message.to_owned(),
                    ));
                }
                if kind == FalcoKind::Macro
                    && body.append
                    && let Some(text) = condition.filter(|text| !text.is_empty())
                    && !starts_with_join(text)
                {
                    found.push(FalcoFinding::new(
                        codes::FALCO_APPEND_CONDITION,
                        &["falco", "condition"],
                        "an appended macro's condition starts with `and` or `or`: Sysdig joins \
                         it to the base's with a single space"
                            .to_owned(),
                    ));
                }
            }
        }
        if self.configurations.sysdig.status.trim().is_empty() {
            found.push(FalcoFinding::new(
                codes::FALCO_DEFINITION_PLATFORM,
                &["configurations", "sysdig", "status"],
                "`configurations.sysdig.status` is required".to_owned(),
            ));
        }
        found
    }

    /// The codes of [`Self::findings`].
    pub fn codes(&self) -> BTreeSet<&'static str> {
        self.findings()
            .into_iter()
            .map(|finding| finding.code)
            .collect()
    }
}

/// The conversion's errors with the spec's codes where its Constraints
/// table names one: `falco_definition_platform` for a key other than
/// `sysdig` under `configurations`, a key other than `enabled`, `status`,
/// `tenants` and `flags` under `configurations.sysdig`, or a missing
/// `configurations`, `sysdig` or `status`; `falco_definition_kind` for an
/// `append` that is not a boolean and for `items` that are not a list of
/// strings and numbers. Each error keeps its path and message.
pub fn spec_codes(mut errors: Vec<SchemaError>) -> Vec<SchemaError> {
    for error in &mut errors {
        if let Some(code) = spec_code(error) {
            error.kind = ErrorKind::Constraint(code);
        }
    }
    errors
}

/// The spec's code for one conversion error, if its table names one.
fn spec_code(error: &SchemaError) -> Option<&'static str> {
    let path = error.field_path();
    let path: Vec<&str> = path.iter().map(String::as_str).collect();
    match (error.kind, path.as_slice()) {
        (ErrorKind::UnknownKey, ["configurations", _] | ["configurations", "sysdig", _])
        | (
            ErrorKind::Missing,
            ["configurations"]
            | ["configurations", "sysdig"]
            | ["configurations", "sysdig", "status"],
        ) => Some(codes::FALCO_DEFINITION_PLATFORM),
        (ErrorKind::InvalidType(_), ["falco", "append"] | ["falco", "items", ..]) => {
            Some(codes::FALCO_DEFINITION_KIND)
        }
        _ => None,
    }
}

/// Whether an appended condition starts with the word `and` or `or`.
fn starts_with_join(condition: &str) -> bool {
    let word: String = condition
        .trim_start()
        .chars()
        .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
        .collect();
    word == "and" || word == "or"
}

#[cfg(test)]
mod tests {
    use super::*;

    const COMPLETE: &str = "name: CI runners may open terminal shells in build containers
metadata:
  uuid: 00000000-0000-4000-8003-000000000151
  schema: falco::1.0
  version: 1
  created: '2026-12-11'
  modified: '2026-12-11'
  tlp: clear
  author: Detection Engineering
description: |
  CI runners open an interactive shell in build containers on every job.
falco:
  macro: user_expected_terminal_shell_in_container_conditions
  append: true
  condition: >
    or (proc.pname in (ci_runners)
    and container.image.repository startswith registry.example.com/ci/)
configurations:
  sysdig:
    enabled: true
    status: PRODUCTION
    tenants: [sysdig-eu3]
    flags: [tuning]
";

    const LIST: &str = "name: CI runner processes
metadata:
  uuid: 00000000-0000-4000-8003-000000000152
  schema: falco::1.0
  version: 1
  created: '2026-12-11'
  modified: '2026-12-11'
  tlp: clear
description: The CI runners' process names.
falco:
  list: ci_runners
  items: [gitlab-runner, buildkite-agent, 8080, 1.5]
configurations:
  sysdig:
    status: PRODUCTION
";

    fn parse(text: &str) -> Result<FalcoDefinitionV1_0, Vec<crate::SchemaError>> {
        crate::from_node::from_document(&crate::node::load(text).expect("YAML"))
    }

    fn read(text: &str) -> FalcoDefinitionV1_0 {
        parse(text).expect("a falco definition")
    }

    fn with_falco(falco: &str) -> FalcoDefinitionV1_0 {
        let base = LIST.split("falco:\n").next().unwrap_or_default();
        read(&format!(
            "{base}falco:\n{falco}configurations:\n  sysdig:\n    status: PRODUCTION\n"
        ))
    }

    #[test]
    fn the_complete_definition_reads_and_breaks_nothing() {
        let definition = read(COMPLETE);
        assert_eq!(
            definition.falco.named(),
            Some((
                FalcoKind::Macro,
                "user_expected_terminal_shell_in_container_conditions"
            ))
        );
        assert!(definition.falco.append);
        assert_eq!(
            definition.falco.joined_condition().as_deref(),
            Some(
                "or (proc.pname in (ci_runners) and container.image.repository startswith \
                 registry.example.com/ci/)"
            )
        );
        assert_eq!(
            definition.configurations.sysdig.tenants.as_deref(),
            Some(&["sysdig-eu3".to_owned()][..])
        );
        assert!(definition.codes().is_empty(), "{:?}", definition.codes());
    }

    #[test]
    fn a_list_takes_text_and_numbers() {
        let definition = read(LIST);
        assert_eq!(
            definition.falco.named(),
            Some((FalcoKind::List, "ci_runners"))
        );
        let items: Vec<String> = definition
            .falco
            .items
            .iter()
            .flatten()
            .map(FalcoItem::text)
            .collect();
        assert_eq!(items, ["gitlab-runner", "buildkite-agent", "8080", "1.5"]);
        assert!(!definition.configurations.sysdig.enabled);
        assert!(definition.codes().is_empty());
    }

    #[test]
    fn exactly_one_kind_with_its_own_body() {
        for falco in [
            "  macro: a\n  list: b\n  condition: x\n",
            "  condition: x\n",
            "  macro: a\n",
            "  macro: a\n  condition: '  '\n",
            "  macro: a\n  condition: x\n  items: [b]\n",
            "  list: a\n",
            "  list: a\n  items: [b]\n  condition: x\n",
            "  list: a\n  append: true\n  items: []\n",
        ] {
            assert!(
                with_falco(falco)
                    .codes()
                    .contains(codes::FALCO_DEFINITION_KIND),
                "{falco}"
            );
        }
        assert!(with_falco("  list: a\n  items: []\n").codes().is_empty());
    }

    #[test]
    fn a_name_is_an_identifier_and_no_keyword() {
        for name in ["9lives", "my-list", "and", "in", "contains"] {
            assert!(
                with_falco(&format!("  list: '{name}'\n  items: [x]\n"))
                    .codes()
                    .contains(codes::FALCO_DEFINITION_NAME),
                "{name}"
            );
        }
        assert!(
            with_falco("  list: _ok_2\n  items: [x]\n")
                .codes()
                .is_empty()
        );
    }

    #[test]
    fn an_appended_macro_starts_with_and_or_or() {
        let codes_of = |condition: &str| {
            with_falco(&format!(
                "  macro: m\n  append: true\n  condition: '{condition}'\n"
            ))
            .codes()
        };
        assert!(codes_of("proc.name = sh").contains(codes::FALCO_APPEND_CONDITION));
        assert!(codes_of("android = 1").contains(codes::FALCO_APPEND_CONDITION));
        assert!(codes_of("and proc.name = sh").is_empty());
        assert!(codes_of("  or(proc.name = sh)").is_empty());
        // A base may start with anything.
        assert!(
            with_falco("  macro: m\n  condition: proc.name = sh\n")
                .codes()
                .is_empty()
        );
    }

    /// `(code, field path)` of each conversion error, with the spec's
    /// codes put in.
    fn refused(text: &str) -> Vec<(&'static str, String)> {
        match parse(text) {
            Ok(_) => Vec::new(),
            Err(errors) => spec_codes(errors)
                .iter()
                .map(|error| {
                    (
                        error.code(crate::error::Surface::Object),
                        error.field_path().join("."),
                    )
                })
                .collect(),
        }
    }

    #[test]
    fn what_the_closed_model_refuses_has_the_spec_codes() {
        let platform = codes::FALCO_DEFINITION_PLATFORM;
        let kind = codes::FALCO_DEFINITION_KIND;
        let other = COMPLETE.replace(
            "    flags: [tuning]\n",
            "    flags: [tuning]\n  elastic: {}\n",
        );
        assert_eq!(
            refused(&other),
            [(platform, "configurations.elastic".to_owned())]
        );
        let key = COMPLETE.replace(
            "    flags: [tuning]\n",
            "    flags: [tuning]\n    policies: [1]\n",
        );
        assert_eq!(
            refused(&key),
            [(platform, "configurations.sysdig.policies".to_owned())]
        );
        let missing = LIST.replace("    status: PRODUCTION\n", "    enabled: true\n");
        assert_eq!(
            refused(&missing),
            [(platform, "configurations.sysdig.status".to_owned())]
        );
        let no_sysdig = LIST.replace("  sysdig:\n    status: PRODUCTION\n", "  {}\n");
        assert_eq!(
            refused(&no_sysdig),
            [(platform, "configurations.sysdig".to_owned())]
        );
        let append = LIST.replace(
            "  list: ci_runners\n",
            "  list: ci_runners\n  append: 'yes'\n",
        );
        assert_eq!(refused(&append), [(kind, "falco.append".to_owned())]);
        let nested = LIST.replace("8080, 1.5]", "[a]]");
        assert_eq!(refused(&nested), [(kind, "falco.items.2".to_owned())]);
        let boolean = LIST.replace("8080, 1.5]", "true]");
        assert_eq!(refused(&boolean), [(kind, "falco.items.2".to_owned())]);
        let mapping = LIST.replace("[gitlab-runner, buildkite-agent, 8080, 1.5]", "{a: 1}");
        assert_eq!(refused(&mapping), [(kind, "falco.items".to_owned())]);
        // Outside the spec's rows the conversion's own code stays.
        let enabled = LIST.replace(
            "    status: PRODUCTION\n",
            "    status: PRODUCTION\n    enabled: 'yes'\n",
        );
        assert_eq!(
            refused(&enabled),
            [(
                "schema_validation",
                "configurations.sysdig.enabled".to_owned()
            )]
        );
        let title = LIST.replace("  tlp: clear\n", "  tlp: clear\nextra: 1\n");
        assert_eq!(refused(&title), [("schema_validation", "extra".to_owned())]);
    }

    #[test]
    fn configurations_hold_only_sysdig_with_its_four_keys() {
        let other = COMPLETE.replace("  sysdig:\n", "  elastic:\n");
        assert!(parse(&other).is_err());
        let extra = COMPLETE.replace(
            "    flags: [tuning]\n",
            "    flags: [tuning]\n    policies: [1]\n",
        );
        assert!(parse(&extra).is_err());
        let blank = LIST.replace("status: PRODUCTION", "status: ''");
        assert!(
            read(&blank)
                .codes()
                .contains(codes::FALCO_DEFINITION_PLATFORM)
        );
    }

    #[test]
    fn each_finding_is_at_its_field_with_its_message() {
        let at = |definition: &FalcoDefinitionV1_0| {
            definition
                .findings()
                .into_iter()
                .map(|finding| (finding.code, finding.field_path.join("."), finding.message))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            at(&with_falco("  condition: x\n")),
            [(
                codes::FALCO_DEFINITION_KIND,
                "falco".to_owned(),
                "a Falco definition sets exactly one of `macro` and `list`".to_owned()
            )]
        );
        assert_eq!(
            at(&with_falco("  macro: my-macro\n  items: [a]\n")),
            [
                (
                    codes::FALCO_DEFINITION_NAME,
                    "falco.macro".to_owned(),
                    "`my-macro` is not a Falco name: `[A-Za-z_][A-Za-z0-9_]*`, and no operator \
                     or keyword"
                        .to_owned()
                ),
                (
                    codes::FALCO_DEFINITION_KIND,
                    "falco".to_owned(),
                    "a macro has a non-blank `condition` and no `items`".to_owned()
                ),
            ]
        );
        assert_eq!(
            at(&with_falco("  list: l-1\n  condition: x\n")),
            [
                (
                    codes::FALCO_DEFINITION_NAME,
                    "falco.list".to_owned(),
                    "`l-1` is not a Falco name: `[A-Za-z_][A-Za-z0-9_]*`, and no operator or \
                     keyword"
                        .to_owned()
                ),
                (
                    codes::FALCO_DEFINITION_KIND,
                    "falco".to_owned(),
                    "a list has `items` and no `condition`".to_owned()
                ),
            ]
        );
        assert_eq!(
            at(&with_falco("  list: l\n  append: true\n  items: []\n")),
            [(
                codes::FALCO_DEFINITION_KIND,
                "falco".to_owned(),
                "an appended list has `items`, at least one, and no `condition`".to_owned()
            )]
        );
        assert_eq!(
            at(&with_falco(
                "  macro: m\n  append: true\n  condition: x = 1\n"
            )),
            [(
                codes::FALCO_APPEND_CONDITION,
                "falco.condition".to_owned(),
                "an appended macro's condition starts with `and` or `or`: Sysdig joins it to \
                 the base's with a single space"
                    .to_owned()
            )]
        );
        let blank = read(&LIST.replace("status: PRODUCTION", "status: ' '"));
        assert_eq!(
            at(&blank),
            [(
                codes::FALCO_DEFINITION_PLATFORM,
                "configurations.sysdig.status".to_owned(),
                "`configurations.sysdig.status` is required".to_owned()
            )]
        );
        assert_eq!(FalcoKind::Macro.as_str(), "macro");
        assert_eq!(FalcoKind::List.as_str(), "list");
    }

    #[test]
    fn a_dump_reads_back_the_same() {
        for text in [COMPLETE, LIST] {
            let definition = read(text);
            let dumped = crate::node::to_yaml(&definition).expect("a dump");
            assert_eq!(read(&dumped), definition);
        }
    }
}
