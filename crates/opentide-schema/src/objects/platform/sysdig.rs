//! Sysdig Secure or Falco rule, `platform::sysdig::1.1`, which also reads a
//! block that declares `platform::sysdig::1.0` under 1.1's rules (`SysdigConfig` and
//! its nested models), with the named check `sysdig_rule_shape`
//! ([`block_codes`]): the block's constraint codes, its macros' and lists'
//! included, judged on the raw block before its fields.
//!
//! Which names a macro uses, and where a list name stands in a value, are
//! read on the text as Falco's loader reads it ([`super::falco_text`]).

use std::collections::BTreeSet;

use garde::Validate;
use opentide_core::falco::{
    EXPANSION_LIMIT, LIST_OPERATORS, TUNING_FORBIDDEN, definition_name_ok, flatten_lists, is_blank,
    is_exception_operator, is_list_comparison, is_modified_operator, list_inside, normalize_comp,
    priority_ok, upsert, value_passes,
};
use opentide_core::sysdig::{self, Verdict};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::{ErrorKind, ExpectedType, ValueRule};
use crate::from_node::Context;
use crate::objects::platform::{get, is_map, platform_block, present};
use crate::pins::Pins;
use crate::tree::{Node, Value};

use super::falco_text::join_lines;

/// `str | list[str]`: one Falco field, or a tuple of fields.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum OneOrMany {
    /// One.
    #[schemars(description = "")]
    One(String),
    /// Several.
    #[schemars(description = "")]
    Many(Vec<String>),
}

/// A list item: `str | int | float`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[schemars(description = "")]
#[serde(untagged)]
#[from_node(union)]
pub enum ListItem {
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
}

/// A Falco exception (`SysdigException`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SysdigException", description = "")]
#[from_node(model = "SysdigException")]
pub struct SysdigException {
    /// Exception name. Names SHOULD be unique in the block: Falco warns on a repeated name
    /// (`LOAD_EXCEPTION_NAME_NOT_UNIQUE`) and the engine reports it as a warning.
    pub name: String,
    /// One Falco field (the single-field form) or a list of fields (the tuple form).
    pub fields: OneOrMany,
    /// Comparison operators, leading and trailing blanks ignored. Tuple form: a list aligned with
    /// `fields`, each a Falco operator or a modified operator; default `=` for each field.
    /// Single-field form: `in`, `pmatch`, `intersects`, or a modified operator (`startswith oneof`);
    /// default `in`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comps: Option<OneOrMany>,
    /// Tuple form: a list of rows, each a list aligned with `fields`. An item is a value or a list
    /// of values; a single value under a list comparison (`in`, `pmatch`, `intersects`, or a modified
    /// operator) is one value list, or the name of a list. Single-field form: a flat list of values.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "crate::objects::platform::optional_any_list")]
    #[from_node(with = "exception_values")]
    pub values: Option<Vec<crate::objects::any::Any>>,
}

/// A block macro (`SysdigMacro`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SysdigMacro", description = "")]
#[from_node(model = "SysdigMacro")]
pub struct SysdigMacro {
    /// Macro name, matching `^[A-Za-z_][A-Za-z0-9_]*$`.
    pub name: String,
    /// Falco condition. It may reference other macros and lists of this block.
    #[schemars(extend("tide.template.multiline" = true))]
    pub condition: String,
}

/// A block list (`SysdigList`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "SysdigList", description = "")]
#[from_node(model = "SysdigList")]
pub struct SysdigList {
    /// List name, matching `^[A-Za-z_][A-Za-z0-9_]*$`.
    pub name: String,
    /// List items. An item may name another list of this block.
    pub items: Vec<ListItem>,
}

/// `minimum_engine_version`: `Annotated[int, Field(ge=0, strict=True)] | None`.
pub fn minimum_engine_version(node: Node<'_>, cx: &mut Context) -> Option<Option<i64>> {
    match node.value() {
        Value::Null => Some(None),
        Value::Int(value) if value >= 0 => Some(Some(value)),
        Value::Int(_) => {
            cx.error_with(
                ErrorKind::InvalidValue(ValueRule::BelowMinimum),
                crate::from_node::messages::ZERO_OR_MORE,
                node,
                &[("ge", "0".to_owned())],
            );
            None
        }
        _ => {
            cx.error(
                ErrorKind::InvalidType(ExpectedType::Integer),
                crate::from_node::messages::INT_TYPE,
                node,
            );
            None
        }
    }
}

/// The hint every refused 1.0 shape carries (sysdig-1.1, Upgrade from 1.0).
pub const MIGRATE_HINT: &str = "run `opentide migrate sysdig`";

/// `policies` (sysdig-1.1): `null`, or a non-empty list of distinct Sysdig
/// policy ids, each an integer of at least 1. A name (a string, the 1.0 form)
/// is `sysdig_policy_name`, with the hint to run `opentide migrate sysdig`;
/// any other item, or an id twice, is `sysdig_policy_id`; an empty list is
/// `sysdig_policy_required`. Each item is reported where it is.
pub fn policies(node: Node<'_>, cx: &mut Context) -> Option<Option<Vec<i64>>> {
    let items = match node.value() {
        Value::Null => return Some(None),
        Value::Seq(items) => items,
        _ => {
            cx.error(
                ErrorKind::InvalidType(ExpectedType::List),
                crate::from_node::messages::LIST_TYPE,
                node,
            );
            return None;
        }
    };
    if items.iter().next().is_none() {
        cx.error(
            ErrorKind::Constraint("sysdig_policy_required"),
            "policies is empty: a rule must join at least one Sysdig policy; name its id, or \
             leave policies out to take the tenant's",
            node,
        );
        return None;
    }
    let mut ids = Vec::new();
    let mut valid = true;
    for (index, item) in items.iter().enumerate() {
        let issue = match item.value() {
            Value::Int(id) if id >= 1 && !ids.contains(&id) => {
                ids.push(id);
                continue;
            }
            Value::Int(id) if id >= 1 => {
                ("sysdig_policy_id", format!("policy {id} is named twice"))
            }
            Value::Str(name) => (
                "sysdig_policy_name",
                format!(
                    "policy {} is a name: a Sysdig policy is named by its integer id; \
                     {MIGRATE_HINT} to resolve names to ids",
                    crate::configuration::repr::quote(name)
                ),
            ),
            other => (
                "sysdig_policy_id",
                format!(
                    "a Sysdig policy id is an integer of at least 1, not {}",
                    other.type_name()
                ),
            ),
        };
        valid = false;
        cx.at_index(index, |cx| {
            cx.error(ErrorKind::Constraint(issue.0), issue.1, item);
        });
    }
    valid.then_some(Some(ids))
}

/// garde: [`policies`]' rules on a block built in memory.
pub fn garde_policies(value: &Option<Vec<i64>>, _pins: &Pins) -> garde::Result {
    let Some(ids) = value else {
        return Ok(());
    };
    if ids.is_empty() {
        return Err(garde::Error::new(
            "sysdig_policy_required: policies is empty",
        ));
    }
    for (index, id) in ids.iter().enumerate() {
        if *id < 1 || ids[..index].contains(id) {
            return Err(garde::Error::new(format!(
                "sysdig_policy_id: policy {id} is not a positive id named once"
            )));
        }
    }
    Ok(())
}

/// garde: `minimum_engine_version` is at least 0.
pub fn garde_minimum_engine_version(value: &Option<i64>, _pins: &Pins) -> garde::Result {
    match value {
        Some(value) if *value < 0 => {
            Err(garde::Error::new(crate::from_node::messages::ZERO_OR_MORE))
        }
        _ => Ok(()),
    }
}

fn garde_block(block: &SysdigConfig, _pins: &Pins) -> garde::Result {
    crate::objects::platform::garde_named("SysdigConfig", block)?;
    let source = block.source.as_deref().filter(|_| !block.is_tuning());
    match source.and_then(source_issue_of) {
        Some(issue) => Err(garde::Error::new(format!(
            "{}: source: {}",
            issue.code, issue.message
        ))),
        None => Ok(()),
    }
}

fn raw_block(node: Node<'_>, cx: &mut Context) -> bool {
    let converts = crate::objects::platform::before("SysdigConfig", node, cx);
    if let Some(issue) = source_issue(node)
        && let Some(source) = get(Some(node), "source")
    {
        let context: Vec<(&str, String)> = issue
            .suggestion
            .iter()
            .map(|suggestion| ("suggestion", (*suggestion).to_owned()))
            .collect();
        cx.at_key("source", |cx| {
            cx.error_with(
                ErrorKind::Constraint(issue.code),
                issue.message,
                source,
                &context,
            );
        });
    }
    converts
}

/// A block's `source` that is not one a custom Sysdig rule may name
/// ([`opentide_core::sysdig`], sysdig-1.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceIssue {
    /// `sysdig_source_unknown` or `sysdig_source_managed_only`.
    pub code: &'static str,
    /// What is wrong, and what to write instead.
    pub message: String,
    /// The source to write instead, when one is known: the fix of
    /// `validate --fix` and the editor.
    pub suggestion: Option<&'static str>,
}

/// The [`SourceIssue`] of a raw block, judged as [`block_codes`] judges the
/// block (a mapping with a `status`, within the budget); `None` when the
/// block names no `source` or a source a custom rule may name, or tunes a
/// rule (`append_to_rule`): a tuning must not set `source` at all
/// (`sysdig_tuning_keys`), so suggesting another value would be wrong. A
/// malformed name (`K8s-Audit`) is unknown too, with its closest source
/// suggested.
pub fn source_issue(raw: Node<'_>) -> Option<SourceIssue> {
    if !is_map(Some(raw)) || !present(get(Some(raw), "status")) || !super::within_budget(raw) {
        return None;
    }
    if get(Some(raw), "append_to_rule").is_some_and(|node| present(Some(node))) {
        return None;
    }
    let name = get(Some(raw), "source")
        .filter(|node| present(Some(*node)))?
        .as_str()?;
    source_issue_of(name)
}

/// The codes a Sysdig block reports on its own `source` ([`source_issue`]),
/// besides the named check's.
pub const CONSTRAINT_CODES: [&str; 5] = [
    "sysdig_source_unknown",
    "sysdig_source_managed_only",
    "sysdig_policy_name",
    "sysdig_policy_id",
    "sysdig_policy_required",
];

/// The [`SourceIssue`] of a source name, `None` for one a custom rule may
/// name.
pub fn source_issue_of(name: &str) -> Option<SourceIssue> {
    match sysdig::judge(name) {
        Verdict::Custom(_) => None,
        Verdict::ManagedOnly(source) => Some(SourceIssue {
            code: "sysdig_source_managed_only",
            message: format!(
                "`{name}` rules are Sysdig-managed: Sysdig refuses a custom rule of this \
                 source (they join `{}` policies Sysdig maintains)",
                source.policy_type
            ),
            suggestion: None,
        }),
        Verdict::Unknown { suggestion } => {
            // A near miss's "did you mean" is the finding's help, which the
            // suggestion writes.
            let message = match sysdig::alias(name) {
                Some(target) => format!(
                    "`{name}` is the upstream Falco plugin's name, which Sysdig stores but \
                     never validates nor runs (the rule cannot join a policy): Sysdig names \
                     this source `{target}`"
                ),
                None => format!(
                    "`{name}` is not an event source Sysdig runs (one of {})",
                    custom_sources()
                ),
            };
            Some(SourceIssue {
                code: "sysdig_source_unknown",
                message,
                suggestion,
            })
        }
    }
}

/// The sources a custom rule may name, quoted, for a message.
fn custom_sources() -> String {
    sysdig::SOURCES
        .iter()
        .filter(|source| source.custom_rules)
        .map(|source| format!("`{}`", source.name))
        .collect::<Vec<_>>()
        .join(", ")
}

impl SysdigConfig {
    /// Whether the block tunes an existing rule (`append_to_rule`).
    pub fn is_tuning(&self) -> bool {
        self.append_to_rule
            .as_deref()
            .is_some_and(|name| !name.is_empty())
    }
}

platform_block! {
    /// Sysdig Secure or Falco rule (`SysdigConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[garde(custom(garde_block))]
    #[schemars(rename = "SysdigConfig", description = "")]
    #[from_node(model = "SysdigConfig", before = "raw_block")]
    pub struct SysdigConfig ["platform::sysdig::1.1", "platform::sysdig::1.0"] {
        /// Falco condition. Required for a new rule. With `append_to_rule`, the text appended to the
        /// tuned rule's condition, usually starting with `and not`. Multiline; deploy joins lines with
        /// single spaces.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(extend(
            "tide.template.multiline" = true,
            "tide.template.spacer" = true,
            "tide.template.required" = true
        ))]
        pub condition: Option<String>,
        /// Name of an existing Falco or Sysdig rule this block tunes.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub append_to_rule: Option<String>,
        /// Event source, as Sysdig names it: `syscall` (the default), `awscloudtrail`,
        /// `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`,
        /// `guardduty` or `windows`. Not the upstream plugin's `aws_cloudtrail`, which Sysdig
        /// never runs, nor `observation`, which only Sysdig-managed policies hold.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub source: Option<String>,
        /// Falco output template, with `%field` references. Derived from the event source when
        /// omitted.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub output: Option<String>,
        /// Falco priority: `EMERGENCY`, `ALERT`, `CRITICAL`, `ERROR`, `WARNING`, `NOTICE`,
        /// `INFORMATIONAL`, or `DEBUG`. Derived from `response.alert_severity` when omitted.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub priority: Option<String>,
        /// Extra Falco tags. Deploy adds the derived ATT&CK, maturity, and tenant tags.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub tags: Option<Vec<String>>,
        /// Falco exceptions.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub exceptions: Option<Vec<SysdigException>>,
        /// Macros only this rule uses, expanded into the condition at deploy.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub macros: Option<Vec<SysdigMacro>>,
        /// Lists only this rule uses, expanded into the condition at deploy.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub lists: Option<Vec<SysdigList>>,
        /// Sysdig policy ids the rule joins, on every tenant the block deploys
        /// to: a non-empty list of distinct positive integers, which replaces the
        /// tenant's `policies` for this rule (sysdig-1.1). Editors write each
        /// policy's name as a trailing comment.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(length(min = 1), inner(range(min = 1)), extend("uniqueItems" = true))]
        #[from_node(with = "policies")]
        #[garde(custom(garde_policies))]
        pub policies: Option<Vec<i64>>,
        /// Minimum Falco engine version the rule needs, as Sysdig's integer
        /// `minimumEngineVersion`. Omitted when unset.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(range(min = 0))]
        #[from_node(with = "minimum_engine_version")]
        #[garde(custom(garde_minimum_engine_version))]
        pub minimum_engine_version: Option<i64>,
    }
}

// ---------------------------------------------------------------------------
// The named check `sysdig_rule_shape`.
//
// Falco's terms (operators, modifiers, priorities, keywords, names) are
// `opentide_core::falco`'s, the one copy the language server's Sysdig
// findings (`opentide-analysis`'s `tide::sysdig` module) use too; `opentide-analysis`'s
// `the_editor_and_the_model_agree_on_the_sysdig_cases` runs both on
// `tests/oracle/platform_cases.toml`.
// ---------------------------------------------------------------------------

/// A string with something besides whitespace.
fn non_blank(node: Option<Node<'_>>) -> bool {
    node.and_then(|node| node.as_str())
        .is_some_and(|text| !is_blank(text))
}

/// Neither a list nor a mapping.
fn scalar(node: Node<'_>) -> bool {
    !matches!(node.value(), Value::Seq(_) | Value::Map(_))
}

/// A list or exception item as Falco reads it: a string as it is, any other
/// scalar as written in the file (`1.50`, `True`), which is the text Falco's
/// YAML loader gives a list item or an exception value. A collection, which
/// names no list, by its YAML 1.2 form.
pub fn item_text(node: Node<'_>) -> String {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => text.to_owned(),
        _ => node.text().map_or_else(|| node.to_string(), str::to_owned),
    }
}

/// Items as a file writes them and the text Falco receives for each: the
/// cases the model's check ([`item_text`]) and the deploy body
/// (`opentide-compile`'s Sysdig compiler) are both tested on.
pub const ITEM_TEXT_CASES: &[(&str, &str)] = &[
    ("1.50", "1.50"),
    ("1.0e+16", "1.0e+16"),
    ("1e3", "1e3"),
    ("0x1F", "0x1F"),
    ("007", "007"),
    ("-0", "-0"),
    (".inf", ".inf"),
    ("True", "True"),
    ("false", "false"),
    ("\"5\"", "5"),
    ("'a b'", "a b"),
    ("bash", "bash"),
];

/// An exception's `values`: a null value anywhere in them is refused, since
/// Falco reads every value as text and has none for null.
pub fn exception_values(
    node: Node<'_>,
    cx: &mut Context,
) -> Option<Option<Vec<crate::objects::any::Any>>> {
    let mut nulls = Vec::new();
    null_values(node, &mut nulls);
    if nulls.is_empty() {
        return <Option<Vec<crate::objects::any::Any>> as crate::from_node::FromNode>::from_node(
            node, cx,
        );
    }
    for (path, null) in nulls {
        report_at(cx, &path, null);
    }
    None
}

/// Reports a null value at `path` (indices under `values`).
fn report_at(cx: &mut Context, path: &[usize], null: Node<'_>) {
    match path.split_first() {
        Some((index, rest)) => cx.at_index(*index, |cx| report_at(cx, rest, null)),
        None => cx.error(
            ErrorKind::InvalidValue(ValueRule::Invalid),
            NULL_VALUE,
            null,
        ),
    }
}

/// The finding of a null exception value.
pub const NULL_VALUE: &str = "an exception value cannot be null: Falco reads each \
                              value as text, so write the text it should match (quote it, \
                              \"null\", to match that word)";

/// The null nodes among `values`' rows and their value lists, each with
/// its indices.
fn null_values<'a>(node: Node<'a>, out: &mut Vec<(Vec<usize>, Node<'a>)>) {
    let Value::Seq(rows) = node.value() else {
        return;
    };
    for (r, row) in rows.iter().enumerate() {
        match row.value() {
            Value::Null => out.push((vec![r], row)),
            Value::Seq(items) => {
                for (i, item) in items.iter().enumerate() {
                    match item.value() {
                        Value::Null => out.push((vec![r, i], item)),
                        Value::Seq(members) => {
                            for (m, member) in members.iter().enumerate() {
                                if matches!(member.value(), Value::Null) {
                                    out.push((vec![r, i, m], member));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

/// One exception, by the checks of Falco's
/// `validate_exception_info` and `build_rule_exception_infos`. An exception
/// it refuses is the block's `sysdig_exception_shape`; the engine's Falco
/// checks of the same exception leave it to this check (UC-2.6, #821).
pub fn exception_shape_ok(entry: Node<'_>) -> bool {
    if !is_map(Some(entry)) || !non_blank(get(Some(entry), "name")) {
        return false;
    }
    let fields = get(Some(entry), "fields");
    let comps = get(Some(entry), "comps").filter(|node| present(Some(*node)));
    let values = get(Some(entry), "values").filter(|node| present(Some(*node)));
    let rows: crate::tree::Items<'_> = match values.map(Node::value) {
        None => crate::tree::Items::default(),
        Some(Value::Seq(rows)) => rows,
        Some(_) => return false,
    };
    if let Some(field) = fields.and_then(|node| node.as_str()) {
        if field.trim().is_empty() {
            return false;
        }
        if let Some(comps) = comps {
            // "Fields and comps must both be strings".
            let Some(comp) = comps.as_str() else {
                return false;
            };
            let comp = normalize_comp(comp);
            if !LIST_OPERATORS.contains(&comp) && !is_modified_operator(comp) {
                return false;
            }
        }
        return rows.iter().all(|value| scalar(value));
    }
    let Some(Value::Seq(fields)) = fields.map(Node::value) else {
        return false;
    };
    if fields.is_empty() || !fields.iter().all(|field| non_blank(Some(field))) {
        return false;
    }
    if let Some(comps) = comps {
        // "Fields and comps lists must have equal length".
        let Value::Seq(comps) = comps.value() else {
            return false;
        };
        if comps.len() != fields.len()
            || !comps.iter().all(|comp| {
                comp.as_str()
                    .is_some_and(|comp| is_exception_operator(normalize_comp(comp)))
            })
        {
            return false;
        }
    }
    for row in rows {
        // "Fields and values lists must have equal length".
        let Value::Seq(items) = row.value() else {
            return false;
        };
        if items.len() != fields.len() {
            return false;
        }
        for item in items {
            match item.value() {
                Value::Map(_) => return false,
                Value::Seq(values) if !values.iter().all(|value| scalar(value)) => return false,
                _ => {}
            }
        }
    }
    true
}

/// The block's macros and lists, in block order, each name once (a later
/// definition replaces an earlier one).
struct Definitions {
    macros: Vec<(String, String)>,
    lists: Vec<(String, Vec<String>)>,
}

/// The block's macros and lists by name;
/// `sysdig_definition_name` and `sysdig_definition_duplicate` into `codes`.
fn definitions(raw: Node<'_>, codes: &mut BTreeSet<&'static str>) -> Definitions {
    let mut out = Definitions {
        macros: Vec::new(),
        lists: Vec::new(),
    };
    let mut seen: Vec<String> = Vec::new();
    for key in ["macros", "lists"] {
        let Some(Value::Seq(entries)) = get(Some(raw), key).map(Node::value) else {
            continue;
        };
        for entry in entries {
            if !is_map(Some(entry)) {
                continue; // the field type reports it
            }
            let Some(name) = get(Some(entry), "name").and_then(|node| node.as_str()) else {
                continue;
            };
            if !definition_name_ok(name) {
                codes.insert("sysdig_definition_name");
            }
            if seen.iter().any(|known| known == name) {
                codes.insert("sysdig_definition_duplicate");
            }
            seen.push(name.to_owned());
            if key == "macros" {
                if let Some(condition) =
                    get(Some(entry), "condition").and_then(|node| node.as_str())
                {
                    upsert(&mut out.macros, name, condition.to_owned());
                }
            } else if let Some(Value::Seq(items)) = get(Some(entry), "items").map(Node::value) {
                upsert(
                    &mut out.lists,
                    name,
                    items.iter().map(|item| item_text(item)).collect(),
                );
            }
        }
    }
    out
}

/// The block's expansion (`Expander`): the lists flattened in block order.
struct Expander {
    macro_order: Vec<String>,
    lists: Vec<(String, Vec<String>)>,
}

impl Expander {
    fn new(definitions: &Definitions) -> Self {
        Self {
            macro_order: definitions
                .macros
                .iter()
                .map(|(name, _)| name.clone())
                .collect(),
            // `compile_list_infos`: an item naming an earlier block list is its items.
            lists: flatten_lists(&definitions.lists),
        }
    }

    /// `sysdig_definition_order`: a macro uses a block macro that is itself
    /// or defined after it (Falco refuses it as an undefined macro).
    fn macro_order_ok(&self, definitions: &Definitions) -> bool {
        for (index, (_, condition)) in definitions.macros.iter().enumerate() {
            let visible = &self.macro_order[..index];
            // Falco's `parse_condition`: every block list resolved, in block order.
            let mut text = join_lines(condition);
            for (name, items) in &self.lists {
                if text.len() > EXPANSION_LIMIT * 16 {
                    break;
                }
                text = super::falco_text::resolve_list(&text, name, items);
            }
            if super::falco_text::check_position_names(&text)
                .iter()
                .any(|name| self.macro_order.contains(name) && !visible.contains(name))
            {
                return false;
            }
        }
        true
    }

    /// A block list whose name occurs inside a value (not as all
    /// of it).
    fn list_in(&self, text: &str) -> bool {
        list_inside(&self.lists, text).is_some()
    }

    /// Each member as its text, or `None` for a list or mapping,
    /// through `opentide_core::falco::value_passes`.
    fn passes(&self, values: &[Node<'_>]) -> Vec<Option<String>> {
        value_passes(
            &self.lists,
            values
                .iter()
                .map(|value| scalar(*value).then(|| item_text(*value)))
                .collect(),
        )
    }

    /// False when a member names a block list inside it.
    fn members_ok(&self, values: &[Node<'_>]) -> bool {
        self.passes(values)
            .iter()
            .all(|value| value.as_deref().is_none_or(|text| !self.list_in(text)))
    }

    /// `exception`: false when a block list name appears in a value where
    /// Falco's expansion would not produce a value list
    /// (`sysdig_list_in_value`).
    fn exception_ok(&self, entry: Node<'_>) -> bool {
        let fields = get(Some(entry), "fields");
        let comps = get(Some(entry), "comps").filter(|node| present(Some(*node)));
        let values = get(Some(entry), "values").filter(|node| present(Some(*node)));
        if fields.is_some_and(|node| node.as_str().is_some()) {
            return values.is_none() || self.members_ok(&as_list(values));
        }
        let width = as_list(fields).len();
        let comp_list: Vec<String> = match comps.map(Node::value) {
            Some(Value::Seq(items)) => items
                .iter()
                .map(|comp| normalize_comp(&item_text(comp)).to_owned())
                .collect(),
            _ => vec!["=".to_owned(); width],
        };
        for row in as_list(values) {
            let Value::Seq(items) = row.value() else {
                continue;
            };
            for (comp, item) in comp_list.iter().zip(items) {
                if let Value::Seq(members) = item.value() {
                    let members: Vec<Node<'_>> = members.iter().collect();
                    if !self.members_ok(&members) {
                        return false;
                    }
                    continue;
                }
                let text = item_text(item);
                if self.list_in(&text) {
                    return false;
                }
                if self.lists.iter().any(|(name, _)| *name == text) {
                    if !is_list_comparison(comp) {
                        return false;
                    }
                    // Falco wraps it in parentheses: one value list, then the passes.
                    if !self.members_ok(&[item]) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// The items of a list node, or none.
fn as_list(node: Option<Node<'_>>) -> Vec<Node<'_>> {
    match node.map(Node::value) {
        Some(Value::Seq(items)) => items.iter().collect(),
        _ => Vec::new(),
    }
}

/// Every constraint code of `sysdig_rule_shape` on a raw block, sorted; empty when the block passes, is not a mapping, or has
/// no `status`.
pub fn block_codes(raw: Node<'_>) -> BTreeSet<&'static str> {
    let mut codes = BTreeSet::new();
    if !is_map(Some(raw)) || !present(get(Some(raw), "status")) || !super::within_budget(raw) {
        return codes;
    }
    let field = |key: &str| get(Some(raw), key);
    let tuning = field("append_to_rule").filter(|node| present(Some(*node)));
    let condition = field("condition");
    match tuning {
        None => {
            if !non_blank(condition) {
                codes.insert("sysdig_rule_shape");
            }
        }
        Some(tuning) => {
            let has_condition = non_blank(condition);
            let exceptions = field("exceptions");
            let has_exceptions =
                matches!(exceptions.map(Node::value), Some(Value::Seq(items)) if !items.is_empty());
            if !non_blank(Some(tuning))
                || (present(condition) && !has_condition)
                || !(has_condition || has_exceptions)
            {
                codes.insert("sysdig_rule_shape");
            }
            if TUNING_FORBIDDEN.iter().any(|key| {
                !matches!(field(key).map(Node::value), None | Some(Value::Null))
                    && field(key).and_then(|node| node.as_str()) != Some("")
            }) {
                codes.insert("sysdig_tuning_keys");
            }
        }
    }
    if let Some(priority) = field("priority").filter(|node| present(Some(*node)))
        && !priority.as_str().is_some_and(priority_ok)
    {
        codes.insert("sysdig_priority");
    }
    let exceptions = field("exceptions").filter(|node| present(Some(*node)));
    if let Some(exceptions) = exceptions {
        let ok = match exceptions.value() {
            Value::Seq(entries) => entries.iter().all(|entry| exception_shape_ok(entry)),
            _ => false,
        };
        if !ok {
            codes.insert("sysdig_exception_shape");
        }
    }
    let definitions = definitions(raw, &mut codes);
    if !codes.contains("sysdig_definition_duplicate") && !codes.contains("sysdig_definition_name") {
        let expander = Expander::new(&definitions);
        if !expander.macro_order_ok(&definitions) {
            codes.insert("sysdig_definition_order");
        } else if !codes.contains("sysdig_exception_shape")
            && let Some(Value::Seq(entries)) = exceptions.map(Node::value)
            && !entries.iter().all(|entry| expander.exception_ok(entry))
        {
            codes.insert("sysdig_list_in_value");
        }
    }
    codes
}
