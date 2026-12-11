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
use crate::objects::metadata::{ObjectMetadata, ObjectReferences};
use crate::pins::Pins;

/// The spec's object constraint codes, as opentide names them.
pub mod codes {
    /// `falco` holds exactly one of `macro` and `list`; a macro has a
    /// non-blank `condition` and no `items`; a list has `items` and no
    /// `condition`; an appended list adds at least one item.
    pub const FALCO_DEFINITION_KIND: &str = "falco_definition_kind";
    /// The name is `[A-Za-z_][A-Za-z0-9_]*` and not a Falco operator or
    /// keyword.
    pub const FALCO_DEFINITION_NAME: &str = "falco_definition_name";
    /// An appended macro's condition starts with the word `and` or `or`
    /// (the code opentide's engine reports for a rule tuning).
    pub const FALCO_APPEND_CONDITION: &str = "falco_append_condition";
    /// `configurations` holds only `sysdig`, with a `status`.
    pub const FALCO_DEFINITION_PLATFORM: &str = "falco_definition_platform";
}

/// One item of a list: Falco's loader takes text and numbers alike.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum FalcoItem {
    /// A number, sent as written.
    #[schemars(description = "")]
    Number(i64),
    /// Text: a value, or the name of another list.
    #[schemars(description = "")]
    Text(String),
}

impl FalcoItem {
    /// The item as Sysdig receives it.
    pub fn text(&self) -> String {
        match self {
            Self::Number(number) => number.to_string(),
            Self::Text(text) => text.clone(),
        }
    }
}

/// The definition (`falco`): a macro or a list, a base or an append.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "FalcoBody", description = "")]
#[from_node(model = "FalcoBody")]
pub struct FalcoBody {
    /// The macro's name (Sysdig's `name` on `/api/secure/falco/macros`).
    #[serde(rename = "macro", default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub r#macro: Option<String>,
    /// The list's name (Sysdig's `name` on `/api/secure/falco/lists`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub list: Option<String>,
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
        match (&self.r#macro, &self.list) {
            (Some(name), None) => Some((FalcoKind::Macro, name)),
            (None, Some(name)) => Some((FalcoKind::List, name)),
            _ => None,
        }
    }

    /// The condition as deploy sends it: its lines joined with single
    /// spaces, trailing white space dropped.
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
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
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

    /// The object constraint codes the definition breaks, by the spec's
    /// Constraints table. `falco_definition_platform` beyond a blank
    /// `status` (another platform, another key) is the conversion's: the
    /// model is closed.
    pub fn codes(&self) -> BTreeSet<&'static str> {
        let mut found = BTreeSet::new();
        let body = &self.falco;
        let condition = body.condition.as_deref().map(str::trim);
        match body.named() {
            None => {
                found.insert(codes::FALCO_DEFINITION_KIND);
            }
            Some((kind, name)) => {
                if !opentide_core::falco::definition_name_ok(name) {
                    found.insert(codes::FALCO_DEFINITION_NAME);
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
                    found.insert(codes::FALCO_DEFINITION_KIND);
                }
                if kind == FalcoKind::Macro
                    && body.append
                    && let Some(text) = condition.filter(|text| !text.is_empty())
                    && !starts_with_join(text)
                {
                    found.insert(codes::FALCO_APPEND_CONDITION);
                }
            }
        }
        if self.configurations.sysdig.status.trim().is_empty() {
            found.insert(codes::FALCO_DEFINITION_PLATFORM);
        }
        found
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
  items: [gitlab-runner, buildkite-agent, 8080]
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
        assert_eq!(items, ["gitlab-runner", "buildkite-agent", "8080"]);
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
    fn a_dump_reads_back_the_same() {
        for text in [COMPLETE, LIST] {
            let definition = read(text);
            let dumped = crate::node::to_yaml(&definition).expect("a dump");
            assert_eq!(read(&dumped), definition);
        }
    }
}
