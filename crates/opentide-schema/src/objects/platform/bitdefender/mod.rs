//! Bitdefender GravityZone custom detection rule, `platform::bitdefender::1.0`
//! (`BitdefenderConfig` and its nested models), with the named check
//! `bitdefender_rule_shape` ([`checks::block_findings`]): the constraint codes
//! of bitdefender-1.0 (`bitdefender_*`), judged on the raw block before its
//! fields, each reported at the path the spec fixes for it, so `validate`
//! and the editor name the same finding.
//!
//! - [`criteria`]: the criteria catalogue,
//!   `data/catalogs/bitdefender/criteria.toml`;
//! - [`checks`]: the constraint findings of a block;
//! - [`advisories`]: the warnings;
//! - [`normalise`], [`gravityzone_name`]: the GravityZone name deploy sends;
//! - [`names`]: the rules of a workspace that share one.

pub mod advisories;
pub mod checks;
pub mod criteria;
pub mod names;

use garde::Validate;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;

use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::{ErrorKind, ExpectedType, ValueRule};
use crate::from_node::Context;
use crate::objects::platform::{literal_enum, platform_block};
use crate::pins::Pins;
use crate::tree::{Node, Value};

pub use checks::{Finding, block_codes, block_findings};

/// A mapping's value at `key`, a null included.
fn get<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    node.get(key)
}

/// `is: str | int`: an exact-match value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum CriterionValue {
    /// A string.
    #[schemars(description = "")]
    Text(String),
    /// An integer.
    #[schemars(description = "")]
    Int(i64),
}

impl CriterionValue {
    /// The value as JSON.
    pub fn to_json(&self) -> serde_json::Value {
        match self {
            Self::Text(text) => serde_json::Value::String(text.clone()),
            Self::Int(integer) => serde_json::Value::from(*integer),
        }
    }
}

/// One criterion (`BitdefenderCriterion`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderCriterion", description = "")]
#[from_node(model = "BitdefenderCriterion")]
pub struct BitdefenderCriterion {
    /// API field name (`Process.CommandLine`) from the criteria catalogue for the `target`.
    pub field: String,
    /// Exact match. Sent as `relation: "is"`.
    #[serde(rename = "is", default, skip_serializing_if = "Option::is_none")]
    pub is_: Option<CriterionValue>,
    /// Substring, with `*` and `?` wildcards. Sent as `relation: "contains"`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contains: Option<String>,
    /// Any of the values. Sent as `relation: "any"`.
    #[serde(rename = "any", default, skip_serializing_if = "Option::is_none")]
    pub any_: Option<Vec<CriterionValue>>,
}

impl BitdefenderCriterion {
    /// The relation the criterion uses and its value, as the API takes them
    /// (`{"relation": ..., "value": ...}`): the first of `is`, `contains` and
    /// `any` it sets.
    pub fn relation(&self) -> Option<(&'static str, serde_json::Value)> {
        if let Some(value) = &self.is_ {
            return Some(("is", value.to_json()));
        }
        if let Some(text) = &self.contains {
            return Some(("contains", serde_json::Value::String(text.clone())));
        }
        self.any_.as_ref().map(|values| {
            (
                "any",
                serde_json::Value::Array(values.iter().map(CriterionValue::to_json).collect()),
            )
        })
    }
}

/// `criteria`: at least one (`Field(min_length=1)`).
fn criteria_list(node: Node<'_>, cx: &mut Context) -> Option<Vec<BitdefenderCriterion>> {
    let list = Vec::<BitdefenderCriterion>::from_node(node, cx)?;
    if list.is_empty() {
        cx.error_with(
            ErrorKind::InvalidValue(ValueRule::TooFewItems),
            crate::from_node::messages::at_least_one_item(0),
            node,
            &[
                ("field_type", "List".to_owned()),
                ("min_length", "1".to_owned()),
                ("actual_length", "0".to_owned()),
            ],
        );
        return None;
    }
    Some(list)
}

/// garde: `criteria` has at least one criterion.
fn garde_criteria(value: &[BitdefenderCriterion], _pins: &Pins) -> garde::Result {
    if value.is_empty() {
        Err(garde::Error::new(
            crate::from_node::messages::at_least_one_item(0),
        ))
    } else {
        Ok(())
    }
}

/// A Basic detection rule's criteria (`BitdefenderDetection`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderDetection", description = "")]
#[from_node(model = "BitdefenderDetection")]
pub struct BitdefenderDetection {
    /// A GravityZone detection target, as the API spells it: `process`, `file`, `connection`,
    /// `registry`, `user connection`, `email`, `application`, `key vault`, `role`, `policy`,
    /// `sharing link`, `url`, `ssh key`, `launch template`, `service principal`, `user group`,
    /// `automation account`, `automation account hook`, `certificate authority`, `api`, `bucket`,
    /// `jira project`, or `confluence page`.
    pub target: String,
    /// At least one. All criteria must match (AND).
    #[schemars(length(min = 1))]
    #[from_node(with = "criteria_list")]
    #[garde(custom(garde_criteria))]
    pub criteria: Vec<BitdefenderCriterion>,
    /// A GravityZone alert (detection) name. Sent as
    /// `filters: [{"field": "detection", "value": <alert>}]`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alert: Option<String>,
}

fn on_access() -> bool {
    true
}

/// A YARA detection rule (`BitdefenderYara`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderYara", description = "")]
#[from_node(model = "BitdefenderYara")]
pub struct BitdefenderYara {
    /// The YARA signature: imports, then one or more YARA rules, written out in the block. Sent as
    /// `settings.yaraQuery`, verbatim.
    #[schemars(extend("tide.template.multiline" = true, "tide.template.required" = true))]
    pub signature: String,
    /// On-access scanning with this rule (`settings.status`). With `false`, the rule serves
    /// on-demand scans only.
    #[serde(default = "on_access")]
    pub on_access: bool,
}

/// Endpoint tags or companies a rule applies to (`BitdefenderTargets`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderTargets", description = "")]
#[from_node(model = "BitdefenderTargets")]
pub struct BitdefenderTargets {
    /// Aliases from the tenant's `endpoint_tags` table. Each resolves to `{tagId, companyId}`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub endpoint_tags: Option<Vec<String>>,
    /// Partner tenants: aliases from the tenant's `companies` table. Each resolves to a company
    /// id.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub companies: Option<Vec<String>>,
}

/// `{include_parent, include_children}` of a process action
/// (`BitdefenderProcessScope`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderProcessScope", description = "")]
#[from_node(model = "BitdefenderProcessScope")]
pub struct BitdefenderProcessScope {
    /// Also act on the parent process.
    #[serde(default)]
    pub include_parent: bool,
    /// Also act on the child processes.
    #[serde(default)]
    pub include_children: bool,
}

/// A process or file action: `true`, or its scope
/// (`Literal[True] | BitdefenderProcessScope`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ProcessAction {
    /// `true`.
    On(bool),
    /// `{include_parent, include_children}`.
    Scoped(BitdefenderProcessScope),
}

impl ProcessAction {
    /// The scope the action acts with: `true` is neither parent nor children.
    pub fn scope(&self) -> BitdefenderProcessScope {
        match self {
            Self::On(_) => BitdefenderProcessScope {
                include_parent: false,
                include_children: false,
            },
            Self::Scoped(scope) => scope.clone(),
        }
    }
}

impl JsonSchema for ProcessAction {
    fn schema_name() -> std::borrow::Cow<'static, str> {
        "ProcessAction".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(generator: &mut schemars::SchemaGenerator) -> schemars::Schema {
        let scope = generator.subschema_for::<BitdefenderProcessScope>();
        schemars::json_schema!({"anyOf": [{"const": true, "type": "boolean"}, scope]})
    }
}

/// The error for a value other than `true`, at the node (`not_a_literal`).
fn not_true(node: Node<'_>, cx: &mut Context) {
    cx.error_with(
        ErrorKind::InvalidValue(ValueRule::NotLiteral),
        crate::from_node::messages::EXPECTED_TRUE,
        node,
        &[("expected", "true".to_owned())],
    );
}

/// `Literal[True] | None`.
pub fn literal_true(node: Node<'_>, cx: &mut Context) -> Option<Option<bool>> {
    match node.value() {
        Value::Null => Some(None),
        Value::Bool(true) => Some(Some(true)),
        _ => {
            not_true(node, cx);
            None
        }
    }
}

/// garde: a `Literal[True]` built in memory is `true`.
pub fn garde_true(value: &Option<bool>, _pins: &Pins) -> garde::Result {
    match value {
        Some(false) => Err(garde::Error::new(crate::from_node::messages::EXPECTED_TRUE)),
        _ => Ok(()),
    }
}

/// `Literal[True] | BitdefenderProcessScope | None`: a smart union,
/// each member's error under its tag when neither takes the value.
pub fn process_action(node: Node<'_>, cx: &mut Context) -> Option<Option<ProcessAction>> {
    match node.value() {
        Value::Null => Some(None),
        Value::Bool(true) => Some(Some(ProcessAction::On(true))),
        Value::Map(_) => BitdefenderProcessScope::from_node(node, cx)
            .map(|scope| Some(ProcessAction::Scoped(scope))),
        _ => {
            cx.at_key("literal[True]", |cx| not_true(node, cx));
            cx.at_key("BitdefenderProcessScope", |cx| {
                cx.error_with(
                    ErrorKind::InvalidType(ExpectedType::Model),
                    crate::from_node::messages::model_type("BitdefenderProcessScope"),
                    node,
                    &[("class_name", "BitdefenderProcessScope".to_owned())],
                );
            });
            None
        }
    }
}

/// garde: a process action built in memory is `true` or a scope.
pub fn garde_process_action(value: &Option<ProcessAction>, _pins: &Pins) -> garde::Result {
    match value {
        Some(ProcessAction::On(false)) => {
            Err(garde::Error::new(crate::from_node::messages::EXPECTED_TRUE))
        }
        _ => Ok(()),
    }
}

/// The schema of `Literal[True] | None`.
fn optional_true(_: &mut schemars::SchemaGenerator) -> schemars::Schema {
    schemars::json_schema!({"anyOf": [{"const": true, "type": "boolean"}, {"type": "null"}]})
}

/// The schema of `Literal[True] | BitdefenderProcessScope | None`.
fn optional_process_action(generator: &mut schemars::SchemaGenerator) -> schemars::Schema {
    let scope = generator.subschema_for::<BitdefenderProcessScope>();
    schemars::json_schema!({
        "anyOf": [{"const": true, "type": "boolean"}, scope, {"type": "null"}]
    })
}

literal_enum! {
    /// `quick` or `full`.
    ScanType { Quick = "quick", Full = "full", }
}

literal_enum! {
    /// `Low`, `Medium`, or `High`.
    Severity { Low = "Low", Medium = "Medium", High = "High", }
}

impl Severity {
    /// GravityZone's `settings.severity`: 1, 2 or 3 (`SEVERITIES`).
    pub const fn level(self) -> i64 {
        match self {
            Self::Low => 1,
            Self::Medium => 2,
            Self::High => 3,
        }
    }
}

/// Automatic actions (`BitdefenderActions`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "BitdefenderActions", description = "")]
#[from_node(model = "BitdefenderActions")]
pub struct BitdefenderActions {
    /// Isolate the endpoint (type 1).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_true")]
    #[from_node(with = "literal_true")]
    #[garde(custom(garde_true))]
    pub isolate: Option<bool>,
    /// Collect an investigation package (type 2).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_true")]
    #[from_node(with = "literal_true")]
    #[garde(custom(garde_true))]
    pub collect_investigation_package: Option<bool>,
    /// Submit to the Sandbox Analyzer (type 3).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_true")]
    #[from_node(with = "literal_true")]
    #[garde(custom(garde_true))]
    pub sandbox: Option<bool>,
    /// Kill the process (type 4): `true`, or `{include_parent, include_children}`. Basic rules
    /// only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_process_action")]
    #[from_node(with = "process_action")]
    #[garde(custom(garde_process_action))]
    pub kill_process: Option<ProcessAction>,
    /// Run an antimalware scan (type 5): `quick` or `full`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "crate::objects::platform::optional_literal::<ScanType>")]
    pub antimalware_scan: Option<ScanType>,
    /// Quarantine the file (type 6): `true`, or `{include_parent, include_children}`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_process_action")]
    #[from_node(with = "process_action")]
    #[garde(custom(garde_process_action))]
    pub quarantine: Option<ProcessAction>,
    /// Run a risk scan (type 7).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "optional_true")]
    #[from_node(with = "literal_true")]
    #[garde(custom(garde_true))]
    pub risk_scan: Option<bool>,
}

/// GravityZone's automatic action `type` of each action key, in type order
/// (bitdefender-1.0, `actions`).
pub const ACTION_TYPES: [(&str, i64); 7] = [
    ("isolate", 1),
    ("collect_investigation_package", 2),
    ("sandbox", 3),
    ("kill_process", 4),
    ("antimalware_scan", 5),
    ("quarantine", 6),
    ("risk_scan", 7),
];

/// Actions that act on a process or a file: a `process` or `file` target or a
/// `*.CreatedBy.*` criterion, on a Basic rule.
pub const PROCESS_ACTIONS: [&str; 3] = ["sandbox", "kill_process", "quarantine"];

/// Actions a YARA rule cannot take.
pub const NOT_ON_YARA: [&str; 1] = ["kill_process"];

/// What a block deploys: a Basic rule or a YARA rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `detection`: `type: 1`, `subtype: 0`.
    Detection,
    /// `yara`: `type: 1`, `subtype: 1`.
    Yara,
}

impl Kind {
    /// `detection` or `yara`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Detection => "detection",
            Self::Yara => "yara",
        }
    }

    /// GravityZone's `subtype`.
    pub const fn subtype(self) -> i64 {
        match self {
            Self::Detection => 0,
            Self::Yara => 1,
        }
    }
}

fn garde_block(block: &BitdefenderConfig, _pins: &Pins) -> garde::Result {
    let value = serde_json::to_value(block).map_err(|error| {
        garde::Error::new(format!("BitdefenderConfig does not serialise: {error}"))
    })?;
    let findings = block_findings(crate::objects::platform::json_node(&value).node());
    match findings.first() {
        None => Ok(()),
        Some(finding) => Err(garde::Error::new(format!(
            "{}: {}",
            finding.code,
            finding.text()
        ))),
    }
}

/// With a `status`, every
/// finding of [`block_findings`] is one error typed by its code, at its path
/// under the block; the block's fields are then not converted.
fn raw_block(node: Node<'_>, cx: &mut Context) -> bool {
    if matches!(
        node.get("status").map(Node::value),
        None | Some(Value::Null)
    ) {
        return true;
    }
    let findings = block_findings(node);
    for finding in &findings {
        finding.report(node, cx);
    }
    findings.is_empty()
}

platform_block! {
    /// Bitdefender GravityZone custom detection rule (`BitdefenderConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[garde(custom(garde_block))]
    #[schemars(rename = "BitdefenderConfig", description = "")]
    #[from_node(model = "BitdefenderConfig", before = "raw_block")]
    pub struct BitdefenderConfig ["platform::bitdefender::1.0"] {
        /// `Low`, `Medium`, or `High`. Derived from `response.alert_severity` when omitted.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(schema_with = "crate::objects::platform::optional_literal::<Severity>")]
        pub severity: Option<Severity>,
        /// Extra GravityZone tags. Deploy adds the derived tags.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub tags: Option<Vec<String>>,
        /// Endpoint tags, or companies on a partner tenant, the rule applies to. Neither means the
        /// whole company. Default: the tenant `targets`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub targets: Option<BitdefenderTargets>,
        /// Automatic actions.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub actions: Option<BitdefenderActions>,
        /// A Basic detection rule (`type: 1`, `subtype: 0`). Exactly one of `detection` and `yara`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub detection: Option<BitdefenderDetection>,
        /// A YARA detection rule (`type: 1`, `subtype: 1`). Exactly one of `detection` and `yara`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub yara: Option<BitdefenderYara>,
    }
}

impl BitdefenderConfig {
    /// The rule kind the block deploys (`kind`).
    pub fn kind(&self) -> Kind {
        if self.yara.is_some() {
            Kind::Yara
        } else {
            Kind::Detection
        }
    }
}

// ---------------------------------------------------------------------------
// GravityZone names: what deploy sends and what the workspace
// check `bitdefender_name_duplicate` compares.
// ---------------------------------------------------------------------------

/// The longest GravityZone rule name.
#[verus_verify]
pub const NAME_LIMIT: usize = 128;

/// GravityZone refuses `< > ' "` and leading whitespace: replace and strip
/// them (`normalise`). The text is exactly `normalise_spec`: none of the
/// four, and no whitespace first.
#[verus_spec(r =>
    ensures
        r@ == normalise_spec(text@),
        forall|i: int| 0 <= i < r@.len() ==> !refused(#[trigger] r@[i]),
        r@.len() == 0 || !is_white_space(r@[0]),
)]
pub fn normalise(text: &str) -> String {
    let mut out = String::new();
    proof_decl! { let ghost mut read: Seq<char> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            read == iter.history(),
            out@ == normalise_spec(read),
    ))]
    for c in text.chars() {
        let m = if c == '<' {
            '\u{2039}'
        } else if c == '>' {
            '\u{203A}'
        } else if c == '\'' {
            '\u{2019}'
        } else if c == '"' {
            '\u{201D}'
        } else {
            c
        };
        proof! {
            lemma_replacement(c);
            assert(replaced(read.push(c)) =~= replaced(read).push(m));
            lemma_trimmed_start_push(replaced(read), m);
            read = read.push(c);
        }
        if !(out.is_empty() && m.is_whitespace()) {
            out.push(m);
        }
    }
    proof! {
        assert(read =~= text@);
        let all = replaced(text@);
        lemma_trimmed_start(all);
        assert forall|i: int| 0 <= i < out@.len() implies !refused(#[trigger] out@[i]) by {
            assert(all.contains(out@[i]));
            let j = choose|j: int| 0 <= j < all.len() && all[j] == out@[i];
            lemma_replacement(text@[j]);
        }
    }
    out
}

/// The first `limit` characters of `text`, counted in code points.
#[verus_spec(r => ensures r@ == cut_spec(text@, limit as int))]
pub fn cut(text: &str, limit: usize) -> String {
    let mut out = String::new();
    let mut n: usize = 0;
    let mut chars = text.chars();
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= limit,
            n <= text@.len(),
            out@ =~= text@.take(n as int),
            vstd::std_specs::iter::IteratorSpec::remaining(&chars) == text@.skip(n as int),
            done ==> n == text@.len(),
        decreases text@.len() - n + if done {
            0int
        } else {
            1int
        },
    ))]
    while n < limit && !done {
        match chars.next() {
            Some(c) => {
                proof! {
                    assert(text@.skip(n as int)[0] == text@[n as int]);
                    assert(text@.skip(n as int).drop_first() =~= text@.skip(n as int + 1));
                    assert(text@.take(n as int + 1) =~= text@.take(n as int).push(c));
                }
                out.push(c);
                n += 1;
            }
            None => {
                done = true;
            }
        }
    }
    proof! {
        if done || n == text@.len() {
            assert(text@.take(n as int) =~= text@);
        }
    }
    out
}

/// The block's `name`, else the rule's, normalised, cut at 128 characters
/// (`gravityzone_name`). The name holds none of `< > ' "`, no whitespace
/// first, and at most [`NAME_LIMIT`] characters.
#[verus_spec(r =>
    ensures
        r@ == cut_spec(
            normalise_spec(chosen_name(rule_name@, text_of(block_name))),
            NAME_LIMIT as int,
        ),
        r@.len() <= NAME_LIMIT,
        forall|i: int| 0 <= i < r@.len() ==> !refused(#[trigger] r@[i]),
        r@.len() == 0 || !is_white_space(r@[0]),
)]
pub fn gravityzone_name(rule_name: &str, block_name: Option<&str>) -> String {
    let name = match block_name {
        Some(name) if !name.is_empty() => name,
        _ => rule_name,
    };
    let normalised = normalise(name);
    let cut_name = cut(&normalised, NAME_LIMIT);
    proof! {
        assert forall|i: int| 0 <= i < cut_name@.len() implies cut_name@[i] == normalised@[i] by {
            if normalised@.len() > NAME_LIMIT {
                assert(cut_name@ == normalised@.take(NAME_LIMIT as int));
            }
        }
        assert forall|i: int| 0 <= i < cut_name@.len() implies !refused(
            #[trigger] cut_name@[i],
        ) by {
            assert(cut_name@[i] == normalised@[i]);
        }
    }
    cut_name
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What GravityZone refuses in names, descriptions and tags: `<` `>` `'` `"`.
pub open spec fn refused(c: char) -> bool {
    c == '<' || c == '>' || c == '\'' || c == '"'
}

/// What deploy sends instead of `c`: `<` `>` `'` `"` as `‹` `›` `’` `”`, any
/// other character as it is.
pub open spec fn replacement(c: char) -> char {
    if c == '<' {
        '\u{2039}'
    } else if c == '>' {
        '\u{203A}'
    } else if c == '\'' {
        '\u{2019}'
    } else if c == '"' {
        '\u{201D}'
    } else {
        c
    }
}

/// `text` with each refused character replaced.
pub open spec fn replaced(text: Seq<char>) -> Seq<char> {
    text.map_values(|c: char| replacement(c))
}

/// `text` without its leading whitespace (`str::trim_start`: Unicode's
/// `White_Space`, as `char::is_whitespace` reads it).
pub open spec fn trimmed_start(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() > 0 && is_white_space(text[0]) {
        trimmed_start(text.skip(1))
    } else {
        text
    }
}

/// What [`normalise`] writes for `text`: refused characters replaced, then
/// the leading whitespace stripped.
pub open spec fn normalise_spec(text: Seq<char>) -> Seq<char> {
    trimmed_start(replaced(text))
}

/// The first `limit` characters of `text`, all of it when it has fewer.
pub open spec fn cut_spec(text: Seq<char>, limit: int) -> Seq<char> {
    if text.len() <= limit {
        text
    } else {
        text.take(limit)
    }
}

/// What [`gravityzone_name`] starts from: the block's name when it is not
/// empty, else the rule's.
pub open spec fn chosen_name(rule_name: Seq<char>, block_name: Option<Seq<char>>) -> Seq<char> {
    match block_name {
        Some(name) => if name.len() > 0 {
            name
        } else {
            rule_name
        },
        None => rule_name,
    }
}

/// The characters of an optional text.
pub open spec fn text_of(text: Option<&str>) -> Option<Seq<char>> {
    match text {
        Some(text) => Some(text@),
        None => None,
    }
}

/// A replacement is never refused, and is whitespace exactly when its
/// character is (none of the four is).
proof fn lemma_replacement(c: char)
    ensures
        !refused(replacement(c)),
        is_white_space(replacement(c)) == is_white_space(c),
{
}

/// Stripping leading whitespace leaves nothing or a first character that is
/// not whitespace, and nothing that was not there.
proof fn lemma_trimmed_start(text: Seq<char>)
    ensures
        trimmed_start(text).len() == 0 || !is_white_space(trimmed_start(text)[0]),
        forall|i: int|
            0 <= i < trimmed_start(text).len() ==> text.contains(#[trigger] trimmed_start(text)[i]),
    decreases text.len(),
{
    if text.len() > 0 && is_white_space(text[0]) {
        lemma_trimmed_start(text.skip(1));
        let t = trimmed_start(text.skip(1));
        assert forall|i: int| 0 <= i < t.len() implies text.contains(#[trigger] t[i]) by {
            assert(text.skip(1).contains(t[i]));
            let j = choose|j: int| 0 <= j < text.skip(1).len() && text.skip(1)[j] == t[i];
            assert(text[j + 1] == t[i]);
        }
    } else {
        assert forall|i: int| 0 <= i < text.len() implies text.contains(#[trigger] text[i]) by {}
    }
}

/// One character more: it is dropped while only whitespace has been seen,
/// and appended after.
proof fn lemma_trimmed_start_push(text: Seq<char>, c: char)
    ensures
        trimmed_start(text.push(c)) == if trimmed_start(text).len() == 0 && is_white_space(c) {
            Seq::<char>::empty()
        } else {
            trimmed_start(text).push(c)
        },
    decreases text.len(),
{
    reveal_with_fuel(trimmed_start, 3);
    if text.len() == 0 {
        assert(text.push(c).skip(1) =~= Seq::<char>::empty());
        assert(text.push(c)[0] == c);
    } else if is_white_space(text[0]) {
        assert(text.push(c).skip(1) =~= text.skip(1).push(c));
        lemma_trimmed_start_push(text.skip(1), c);
    } else {
        assert(text.push(c)[0] == text[0]);
        assert(trimmed_start(text.push(c)) == text.push(c));
        assert(trimmed_start(text) == text);
    }
}

} // verus!

#[cfg(test)]
mod tests;
