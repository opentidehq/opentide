//! HarfangLab Sigma or YARA rule, `platform::harfanglab::1.0`
//! (`HarfangLabConfig` and its nested models), harfanglab-1.0 1.2 and 1.3:
//! one kind per block, and a YARA rule as a whole `signature` or the
//! decomposed form ([`yara`]).
//!
//! | Check | Here |
//! |-------|------|
//! | the block's shape (before the fields) | [`yara::block_codes`], the named check `harfanglab_rule_shape` |
//! | a decomposed YARA rule is complete (after) | `decomposed_form`, the model's `after` |
//! | the YARA rule name deploy derives from the rule's `name` (after) | [`rule_name`], the rule model's `after` |
//! | a Sigma log source sets `category`, `service`, or both, and no empty `service` (after) | [`logsource_problem`], the log source model's `after` |
//! | the Sigma rule name deploy sends is at most [`MAX_SIGMA_NAME`] characters (after) | [`sigma_name`], the rule model's `after` |
//!
//! A `sigma` block's `condition`, modifiers, fields and log source are not checked here: the
//! language server and `validate`'s `queries` check assemble the block into the Sigma document
//! deploy sends and run the Sigma engine on it under the `harfanglab` dialect (harfanglab-1.0,
//! "Sigma language and dialect", #1561).

pub mod document;
pub mod yara;

#[cfg(test)]
mod tests;

use garde::Validate;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::ErrorKind;
use crate::from_node::Context;
use crate::objects::checks::Violation;
use crate::objects::platform::platform_block;
use crate::pins::Pins;
use crate::tree::Node;

/// Sigma logsource (`HarfangLabSigmaLogSource`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[garde(custom(garde_logsource))]
#[schemars(rename = "HarfangLabSigmaLogSource", description = "")]
#[from_node(model = "HarfangLabSigmaLogSource", after = "logsource")]
pub struct HarfangLabSigmaLogSource {
    /// Sigma logsource category (`process_creation`). Required unless `service` is set.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub category: Option<String>,
    /// Sigma logsource product (`windows`).
    pub product: String,
    /// Sigma logsource service: a Windows event log channel (`security`, `system`). Not empty.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub service: Option<String>,
}

/// The code of an empty selection `group` or `logsource.service` (harfanglab-1.0 1.14).
pub const SIGMA_EMPTY: &str = "harfanglab_sigma_empty";

/// What is wrong with a Sigma log source, `None` when nothing is: it names a `category`, a
/// `service`, or both (harfanglab-1.0 1.14, #4205), and a `service` is not the empty string
/// ([`SIGMA_EMPTY`]). Which services HarfangLab takes is the Sigma dialect's check (`sigma_unknown_logsource`), not this.
#[must_use]
pub fn logsource_problem(value: &HarfangLabSigmaLogSource) -> Option<String> {
    if value.service.as_deref() == Some("") {
        return Some(format!(
            "HarfangLabSigmaLogSource validation failed with code(s): {SIGMA_EMPTY} \
             (logsource.service is empty: name the Windows event log, or remove the key)"
        ));
    }
    if value.category.is_none() && value.service.is_none() {
        return Some("a Sigma logsource sets category, service, or both".to_owned());
    }
    None
}

/// After the fields: [`logsource_problem`].
fn logsource(value: &HarfangLabSigmaLogSource, node: Node<'_>, cx: &mut Context) -> bool {
    match logsource_problem(value) {
        Some(message) => {
            Violation::value_error(message).report(node, cx);
            false
        }
        None => true,
    }
}

/// garde: [`logsource_problem`] on a value built in memory.
fn garde_logsource(value: &HarfangLabSigmaLogSource, _pins: &Pins) -> garde::Result {
    match logsource_problem(value) {
        Some(message) => Err(garde::Error::new(message)),
        None => Ok(()),
    }
}

/// YAML `null`: in Sigma, a field that is empty or absent (#4220). It reads only `null` and
/// writes `null`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Null;

impl Serialize for Null {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_unit()
    }
}

impl<'de> Deserialize<'de> for Null {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        <()>::deserialize(deserializer).map(|()| Self)
    }
}

impl JsonSchema for Null {
    fn schema_name() -> std::borrow::Cow<'static, str> {
        "Null".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut schemars::SchemaGenerator) -> schemars::Schema {
        schemars::json_schema!({"type": "null"})
    }
}

impl FromNode for Null {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if matches!(node.value(), crate::tree::Value::Null) {
            return Some(Self);
        }
        cx.error(
            crate::error::ErrorKind::InvalidType(crate::error::ExpectedType::Variant),
            "expected null",
            node,
        );
        None
    }

    fn shape() -> crate::from_node::Shape {
        crate::from_node::Shape::Null
    }
}

/// An item of a selection's Sigma list: `str | int | float | null` (#4220).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
#[schemars(description = "")]
pub enum SelectionItem {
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
    /// `null`: the field is empty or absent.
    #[schemars(description = "")]
    Null(Null),
}

/// A selection's match value: `str | list[str | int | float | null] | bool | int | float | null`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[from_node(union)]
pub enum SelectionValue {
    /// A string.
    #[schemars(description = "")]
    Text(String),
    /// A Sigma list: an OR of its items, or an AND with the `all` modifier.
    #[schemars(description = "")]
    List(Vec<SelectionItem>),
    /// A boolean.
    #[schemars(description = "")]
    Bool(bool),
    /// An integer.
    #[schemars(description = "")]
    Int(i64),
    /// A number.
    #[schemars(
        description = "",
        schema_with = "crate::objects::platform::number_schema"
    )]
    Float(f64),
    /// `null`: the field is empty or absent.
    #[schemars(description = "")]
    Null(Null),
}

/// A named selection (`HarfangLabSigmaSelection`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "HarfangLabSigmaSelection", description = "")]
#[from_node(model = "HarfangLabSigmaSelection")]
pub struct HarfangLabSigmaSelection {
    /// Selection name used by `condition`.
    pub name: String,
    /// Event field (`Image`, `CommandLine`).
    pub field: String,
    /// Match value: a string, a number, a boolean, `null`, or a Sigma list of strings, numbers
    /// and `null`. An unquoted number is sent as a number (`3.10` as `3.1`): quote a number
    /// whose spelling matters.
    pub value: SelectionValue,
    /// Sigma modifiers (`contains`, `endswith`). Empty when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub modifiers: Option<Vec<String>>,
    /// OR group within the selection `name`. The entries of one name that carry a group become
    /// a Sigma list of maps, one map per group in the order each group first appears, which
    /// matches when any map matches; the group names are not written. Either every entry of a
    /// name has a group or none does (`harfanglab_sigma_group_mixed`). Not empty
    /// (`harfanglab_sigma_empty`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub group: Option<String>,
}

/// The codes the `sigma` object reports on its selections' `group` (harfanglab-1.0 1.14,
/// #4204), each at the entry it is about.
pub mod sigma_codes {
    /// A name with entries both with and without a `group`.
    pub const GROUP_MIXED: &str = "harfanglab_sigma_group_mixed";
    /// A `group` that is empty or blank: the code of an empty `logsource.service` too.
    pub const EMPTY: &str = super::SIGMA_EMPTY;
}

/// The codes [`HarfangLabSigma`] reports itself, each at its entry: `validate` attributes them
/// to its `schema` check.
pub const CONSTRAINT_CODES: [&str; 2] = [sigma_codes::GROUP_MIXED, sigma_codes::EMPTY];

/// A selection entry's group finding: the entry's index, its code and its message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupIssue {
    /// The index of the entry in `selections`.
    pub index: usize,
    /// [`sigma_codes::GROUP_MIXED`] or [`sigma_codes::EMPTY`].
    pub code: &'static str,
    /// What the author reads.
    pub message: String,
}

/// The group findings of `selections`, in entry order: each empty `group`, and, once per name,
/// the first entry whose having a `group` differs from the name's first entry.
#[must_use]
pub fn group_issues(selections: &[HarfangLabSigmaSelection]) -> Vec<GroupIssue> {
    let mut issues = Vec::new();
    // Each name's first entry: whether it has a group, and whether the name was reported.
    let mut first: Vec<(&str, bool, bool)> = Vec::new();
    for (index, selection) in selections.iter().enumerate() {
        let grouped = selection.group.is_some();
        if selection
            .group
            .as_deref()
            .is_some_and(|g| g.trim().is_empty())
        {
            issues.push(GroupIssue {
                index,
                code: sigma_codes::EMPTY,
                message: format!(
                    "selection `{}` has an empty group: name the OR group, or leave group out",
                    selection.name
                ),
            });
        }
        match first
            .iter_mut()
            .find(|(name, _, _)| *name == selection.name)
        {
            None => first.push((selection.name.as_str(), grouped, false)),
            Some((_, first_grouped, reported)) => {
                if *first_grouped != grouped && !*reported {
                    *reported = true;
                    issues.push(GroupIssue {
                        index,
                        code: sigma_codes::GROUP_MIXED,
                        message: format!(
                            "selection `{}` has entries with and without a group: give every \
                             entry of the name a group, or none",
                            selection.name
                        ),
                    });
                }
            }
        }
    }
    issues
}

/// After the fields: [`group_issues`], each at `selections[i].group`, or at `selections[i]`
/// when the entry has no `group`.
fn sigma_groups(value: &HarfangLabSigma, node: Node<'_>, cx: &mut Context) -> bool {
    let issues = group_issues(&value.selections);
    let entries: Vec<Node<'_>> =
        match crate::objects::platform::get(Some(node), "selections").map(|n| n.value()) {
            Some(crate::tree::Value::Seq(items)) => items.iter().collect(),
            _ => Vec::new(),
        };
    for issue in &issues {
        let Some(entry) = entries.get(issue.index).copied() else {
            cx.error(
                ErrorKind::Constraint(issue.code),
                issue.message.clone(),
                node,
            );
            continue;
        };
        cx.at_key("selections", |cx| {
            cx.at_index(issue.index, |cx| {
                match crate::objects::platform::get(Some(entry), "group") {
                    Some(group) => cx.at_key("group", |cx| {
                        cx.error(
                            ErrorKind::Constraint(issue.code),
                            issue.message.clone(),
                            group,
                        );
                    }),
                    None => cx.error(
                        ErrorKind::Constraint(issue.code),
                        issue.message.clone(),
                        entry,
                    ),
                }
            });
        });
    }
    issues.is_empty()
}

/// garde: [`group_issues`] on a value built in memory.
fn garde_sigma_groups(value: &HarfangLabSigma, _pins: &Pins) -> garde::Result {
    match group_issues(&value.selections).first() {
        None => Ok(()),
        Some(issue) => Err(garde::Error::new(format!(
            "{}: {}",
            issue.code, issue.message
        ))),
    }
}

/// Behavioural rule (`HarfangLabSigma`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[garde(custom(garde_sigma_groups))]
#[schemars(rename = "HarfangLabSigma", description = "")]
#[from_node(model = "HarfangLabSigma", after = "sigma_groups")]
pub struct HarfangLabSigma {
    /// Sigma logsource: `product`, and `category`, `service`, or both.
    pub logsource: HarfangLabSigmaLogSource,
    /// Named selections.
    pub selections: Vec<HarfangLabSigmaSelection>,
    /// Sigma condition expression (`selection`, `selection1 and selection2`).
    pub condition: String,
    /// Sigma false-positive notes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub false_positives: Option<Vec<String>>,
}

/// The systems a decomposed YARA rule is for: one, or a list of them (`HarfangLabYaraOs`,
/// harfanglab-1.0 1.14, #4222).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[schemars(rename = "HarfangLabYaraOs")]
#[from_node(union)]
pub enum HarfangLabYaraOs {
    /// One system.
    #[schemars(description = "")]
    One(String),
    /// Several systems, each once.
    #[schemars(description = "")]
    Several(Vec<String>),
}

impl HarfangLabYaraOs {
    /// The systems, in the order written: each value split at its commas
    /// ([`yara::os_systems`], harfanglab-1.0 1.33).
    #[must_use]
    pub fn names(&self) -> Vec<&str> {
        match self {
            Self::One(name) => yara::os_systems([name.as_str()]),
            Self::Several(names) => yara::os_systems(names.iter().map(String::as_str)),
        }
    }
}

/// A decomposed YARA rule's score: a severity word, or a number from 0 to 100
/// (`HarfangLabYaraScore`, harfanglab-1.0 1.14, #4222).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, FromNode)]
#[serde(untagged)]
#[schemars(rename = "HarfangLabYaraScore")]
#[from_node(union)]
pub enum HarfangLabYaraScore {
    /// `Informational`, `Low`, `Medium`, `High`, or `Critical`.
    #[schemars(description = "")]
    Word(String),
    /// A number from 0 to 100, written as the meta `score`.
    #[schemars(description = "")]
    Number(i64),
}

/// Scan context, OS, and optional score override (`HarfangLabYaraMeta`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[schemars(rename = "HarfangLabYaraMeta", description = "")]
#[from_node(model = "HarfangLabYaraMeta")]
pub struct HarfangLabYaraMeta {
    /// Scan contexts. The value `file` is rewritten from `os`, each OS in the order written:
    /// `Windows` → `file.pe`, `MacOS` → `file.macho`, `Linux` → `file.elf`, so `os: [Windows,
    /// Linux]` writes `file.pe,file.elf`. Other context values are kept in place.
    pub context: Vec<String>,
    /// `Windows`, `MacOS`, or `Linux`, or a non-empty list of them; a value may join several with
    /// commas and no blanks (`'Windows,Linux'`), as HarfangLab reads it. No system twice. Written to
    /// meta `os`, the systems joined with commas (`os = "Windows,Linux"`).
    pub os: HarfangLabYaraOs,
    /// Architectures, joined with commas.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arch: Option<Vec<String>>,
    /// `Informational`, `Low`, `Medium`, `High`, or `Critical`, or a number from 0 to 100. A
    /// number is written as the meta `score`; a known word overrides the score taken from
    /// `response.alert_severity`. An unknown word falls back to that severity, then to 50.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub score: Option<HarfangLabYaraScore>,
    /// Free-form classification written to meta.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub classification: Option<String>,
}

/// One form: `signature`, or the decomposed `meta`, `strings`, `condition`, and `imports`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(allow_unvalidated)]
#[garde(custom(garde_decomposed_form))]
#[schemars(rename = "HarfangLabYara")]
#[from_node(model = "HarfangLabYara", after = "decomposed_form")]
pub struct HarfangLabYara {
    /// A whole YARA text: imports, then one or more YARA rules, written out in the block. Deploy
    /// sends it as the YaraFile `content`, verbatim.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.multiline" = true))]
    pub signature: Option<String>,
    /// Decomposed form: scan context, OS, and optional score override. Required without
    /// `signature`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub meta: Option<HarfangLabYaraMeta>,
    /// Decomposed form: YARA string section body, one definition per line, without the
    /// `strings:` header. Optional: without it, the rule has no `strings:` section.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub strings: Option<String>,
    /// Decomposed form: YARA condition body, without the `condition:` header. Required without
    /// `signature`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub condition: Option<String>,
    /// Decomposed form: YARA modules (`pe`, `elf`). Each becomes `import "<module>"`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub imports: Option<Vec<String>>,
}

/// The message when a decomposed `yara` object leaves keys out ([`decomposed_form`]).
fn decomposed_form_message(missing: &[&str]) -> String {
    format!(
        "a yara object sets signature, or the decomposed meta and condition; missing {}",
        missing.join(", ")
    )
}

/// The decomposed form's keys a `yara` object without `signature` leaves
/// out.
fn missing_keys(value: &HarfangLabYara) -> Vec<&'static str> {
    if value.signature.is_some() {
        return Vec::new();
    }
    [
        ("meta", value.meta.is_none()),
        ("condition", value.condition.is_none()),
    ]
    .into_iter()
    .filter_map(|(key, absent)| absent.then_some(key))
    .collect()
}

/// After the fields: a `yara` object without `signature` sets `meta` and
/// `condition` (`strings` is optional, harfanglab-1.0 1.14). It runs only once the fields validated.
fn decomposed_form(value: &HarfangLabYara, node: Node<'_>, cx: &mut Context) -> bool {
    let missing = missing_keys(value);
    if missing.is_empty() {
        return true;
    }
    Violation::value_error(decomposed_form_message(&missing)).report(node, cx);
    false
}

/// garde: [`decomposed_form`] on a value built in memory.
fn garde_decomposed_form(value: &HarfangLabYara, _pins: &Pins) -> garde::Result {
    let missing = missing_keys(value);
    if missing.is_empty() {
        Ok(())
    } else {
        Err(garde::Error::new(decomposed_form_message(&missing)))
    }
}

fn experimental() -> String {
    "Experimental".to_owned()
}

fn moderate() -> String {
    "Moderate".to_owned()
}

fn alert() -> String {
    "Alert".to_owned()
}

platform_block! {
    /// HarfangLab Sigma or YARA rule (`HarfangLabConfig`).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[garde(custom(garde_block))]
    #[schemars(rename = "HarfangLabConfig", description = "")]
    #[from_node(model = "HarfangLabConfig", before = "raw_block")]
    pub struct HarfangLabConfig ["platform::harfanglab::1.0"] {
        /// Rule maturity. Mapped to HarfangLab `hl_status`.
        #[serde(default = "experimental")]
        pub maturity: String,
        /// Analyst confidence. Mapped to `rule_confidence_override`.
        #[serde(default = "moderate")]
        pub confidence: String,
        /// What the agent does on a match. Mapped to `global_state`.
        #[serde(default = "alert")]
        pub action: String,
        /// Sigma tags, and the YARA `tags` meta line of the decomposed form.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub tags: Option<Vec<String>>,
        /// Behavioural rule. Not with `yara`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub sigma: Option<HarfangLabSigma>,
        /// File or memory scan rule. Not with `sigma`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub yara: Option<HarfangLabYara>,
    }
}

fn raw_block(node: Node<'_>, cx: &mut Context) -> bool {
    crate::objects::platform::before("HarfangLabConfig", node, cx)
}

fn garde_block(block: &HarfangLabConfig, _pins: &Pins) -> garde::Result {
    crate::objects::platform::garde_named("HarfangLabConfig", block)
}

/// The decomposed HarfangLab YARA form names its YARA rule after the Tide
/// rule `name` (with `uuid`'s digits where the name alone would not do), and libyara refuses a keyword, a non-ASCII letter or more than
/// 128 characters. `None` when the rule has no decomposed HarfangLab YARA block.
#[must_use]
pub fn rule_name(name: &str, uuid: &str, block: Option<&HarfangLabConfig>) -> Option<String> {
    let yara = block?.yara.as_ref()?;
    if yara.signature.is_some() {
        return None;
    }
    let problem = yara::rule_name_problem(name, uuid)?;
    Some(format!(
        "DetectionRule validation failed with code(s): {} (rule {}: {problem})",
        yara::codes::RULE_NAME,
        crate::vocab::quote(name)
    ))
}

/// The longest Sigma rule name a HarfangLab tenant stores, in characters: a longer `name` is
/// answered with an HTTP 500 page, not a validation error (HarfangLab 6.3.25, #4219).
pub const MAX_SIGMA_NAME: usize = 100;

/// The code of a Sigma rule name over [`MAX_SIGMA_NAME`] characters.
pub const SIGMA_NAME: &str = "harfanglab_sigma_name";

/// A HarfangLab Sigma rule is sent under the Tide rule `name` (the `SigmaRule` `name` and the
/// document's `title`), and the tenant refuses one over [`MAX_SIGMA_NAME`] characters, counted
/// as Unicode scalar values. `None` when the rule has no HarfangLab Sigma block or its name fits.
#[must_use]
pub fn sigma_name(name: &str, block: Option<&HarfangLabConfig>) -> Option<String> {
    block?.sigma.as_ref()?;
    let length = name.chars().count();
    if length <= MAX_SIGMA_NAME {
        return None;
    }
    Some(format!(
        "DetectionRule validation failed with code(s): {SIGMA_NAME} (rule {}: HarfangLab takes a \
         Sigma rule name of at most {MAX_SIGMA_NAME} characters, and this one has {length}; \
         shorten the rule's name)",
        crate::vocab::quote(name)
    ))
}

/// The rule-level HarfangLab finding of a rule named `name`: [`rule_name`] for the decomposed
/// YARA form, then [`sigma_name`]. `None` when neither applies.
#[must_use]
pub fn rule_problem(name: &str, uuid: &str, block: Option<&HarfangLabConfig>) -> Option<String> {
    rule_name(name, uuid, block).or_else(|| sigma_name(name, block))
}

/// A block that blocks or quarantines without a stable rule.
pub const BLOCK_NOT_STABLE: &str = "harfanglab_block_not_stable";

/// An `action`, `maturity` or `confidence` that is none of the words deploy
/// knows, so deploy sends another one.
pub const UNKNOWN_SETTING: &str = "harfanglab_unknown_setting";

/// The block-level advisory codes (`ADVISORY_CODES`); the YARA ones are
/// [`yara::ADVISORY_CODES`].
pub const ADVISORY_CODES: [&str; 2] = [UNKNOWN_SETTING, BLOCK_NOT_STABLE];

/// A block setting with a fixed list of words. Deploy sends any other string
/// as [`Self::fallback`] (`opentide-compile`'s `global_state` and `hl_status`,
/// and [`document::confidence`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Setting {
    /// The block's key.
    pub key: &'static str,
    /// The words deploy knows, exactly as they are written.
    pub values: [&'static str; 3],
    /// The one of [`Self::values`] any other string deploys as.
    pub fallback: &'static str,
}

/// The settings with a fixed list of words, in the order they are reported.
pub const SETTINGS: [Setting; 3] = [
    Setting {
        key: "action",
        values: ["Alert", "Alert & Block", "Alert, Block & Quarantine"],
        fallback: "Alert",
    },
    Setting {
        key: "maturity",
        values: ["Stable", "Testing", "Experimental"],
        fallback: "Experimental",
    },
    Setting {
        key: "confidence",
        values: ["Weak", "Moderate", "Strong"],
        fallback: "Moderate",
    },
];

impl Setting {
    /// The word `written` most likely means: the closest one, else the first
    /// that contains it (`Block` is `Alert & Block`), in any case.
    fn meant(&self, written: &str) -> Option<&'static str> {
        let part = written.trim().to_lowercase();
        opentide_core::suggest::closest(written, self.values).or_else(|| {
            self.values
                .into_iter()
                .find(|value| part.len() > 2 && value.to_lowercase().contains(&part))
        })
    }

    /// `harfanglab_unknown_setting` for the value `written`, `None` for a word
    /// deploy knows.
    fn unknown(&self, written: &str) -> Option<super::Advisory> {
        if self.values.contains(&written) {
            return None;
        }
        let [first, second, third] = self.values.map(crate::vocab::quote);
        let meant = self
            .meant(written)
            .map(|value| format!("; did you mean {}?", crate::vocab::quote(value)))
            .unwrap_or_else(|| ".".to_owned());
        Some(super::Advisory {
            code: UNKNOWN_SETTING,
            field_path: ["configurations", "harfanglab", self.key]
                .map(str::to_owned)
                .to_vec(),
            message: format!(
                "HarfangLab has no {} {}, so the rule deploys as {}. Write {first}, \
                 {second} or {third}, exactly{meant}",
                self.key,
                crate::vocab::quote(written),
                crate::vocab::quote(self.fallback),
            ),
        })
    }
}

/// Whether deploy turns `action` into a `global_state` that blocks (`block`)
/// or quarantines (`quarantine`): only these two spellings do, any other
/// value deploys as `alert` (`opentide-compile`'s `global_state`).
#[must_use]
pub fn deploys_blocking(action: &str) -> bool {
    matches!(action, "Alert & Block" | "Alert, Block & Quarantine")
}

/// Whether deploy turns `maturity` into `hl_status: stable`: only `Stable`
/// does, any other value deploys as `experimental` (`opentide-compile`'s
/// `hl_status`, which also maps `Testing`).
#[must_use]
pub fn deploys_stable(maturity: &str) -> bool {
    maturity == "Stable"
}

/// The block's advisories: `harfanglab_unknown_setting` for each of
/// [`SETTINGS`] whose string deploy doesn't know, then
/// `harfanglab_block_not_stable`, on `configurations.harfanglab.action`:
/// HarfangLab blocks or quarantines only with a stable rule, so a block
/// whose deployed `global_state` blocks while its deployed `hl_status` is not
/// stable only alerts. A key left out or null is its default (`maturity:
/// Experimental`, `action: Alert`); a value that is not a string is a type
/// error the model reports, so it earns no advisory.
#[must_use]
pub fn advisories(rule: Node<'_>) -> Vec<super::Advisory> {
    let Some(block) = rule
        .get("configurations")
        .and_then(|configurations| configurations.get("harfanglab"))
    else {
        return Vec::new();
    };
    let mut found: Vec<super::Advisory> = SETTINGS
        .iter()
        .filter_map(|setting| {
            let written = super::text(super::field(block, setting.key))?;
            // Deploy reads an empty `confidence` as one left out.
            if setting.key == "confidence" && written.is_empty() {
                return None;
            }
            setting.unknown(written)
        })
        .collect();
    found.extend(block_not_stable(block));
    found
}

/// `harfanglab_block_not_stable` of a HarfangLab block ([`advisories`]).
fn block_not_stable(block: Node<'_>) -> Option<super::Advisory> {
    let setting = |key: &str, default: &'static str| match super::field(block, key) {
        None => Some(default),
        Some(node) => super::text(Some(node)),
    };
    let (Some(action), Some(maturity)) = (
        setting("action", "Alert"),
        setting("maturity", "Experimental"),
    ) else {
        return None;
    };
    if !deploys_blocking(action) || deploys_stable(maturity) {
        return None;
    }
    let default = if super::field(block, "maturity").is_none() {
        " (the default)"
    } else {
        ""
    };
    Some(super::Advisory {
        code: BLOCK_NOT_STABLE,
        field_path: ["configurations", "harfanglab", "action"]
            .map(str::to_owned)
            .to_vec(),
        message: format!(
            "HarfangLab blocks or quarantines only with a stable rule: this rule's action is {} \
             and its maturity is {}{default}, so, while it is not stable, the agent only alerts. Set maturity: Stable, or \
             action: Alert.",
            crate::vocab::quote(action),
            crate::vocab::quote(maturity),
        ),
    })
}

/// Two rules of one kind with one `name` (`harfanglab_rule_name_duplicate`), a workspace check.
pub const NAME_DUPLICATE: &str = "harfanglab_rule_name_duplicate";

/// The kind of rule a HarfangLab block deploys.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    /// A `sigma` block: a `SigmaRule`.
    Sigma,
    /// A `yara` block: a `YaraFile`.
    Yara,
}

impl Kind {
    /// The block's key for this kind.
    #[must_use]
    pub fn key(self) -> &'static str {
        match self {
            Self::Sigma => "sigma",
            Self::Yara => "yara",
        }
    }
}

/// The kind and the `name` a rule is sent under to HarfangLab: its block's kind (`sigma`
/// before `yara`, a null key left out) and the rule's `name` as written. `None` when the rule
/// has no HarfangLab block of either kind or no string `name`.
#[must_use]
pub fn sent_name(rule: Node<'_>) -> Option<(Kind, &str)> {
    let block = super::field(rule, "configurations").and_then(|c| super::field(c, "harfanglab"))?;
    let kind = [Kind::Sigma, Kind::Yara]
        .into_iter()
        .find(|kind| super::field(block, kind.key()).is_some())?;
    Some((kind, super::text(super::field(rule, "name"))?))
}

/// A rule whose kind and `name` an earlier rule already has ([`NameTable`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NameDuplicate {
    /// The shared `name`.
    pub name: String,
    /// The kind both rules deploy.
    pub kind: Kind,
    /// The UUID of the first rule of that kind and name.
    pub earlier: String,
}

impl NameDuplicate {
    /// The finding's message, `earlier` the first rule's file.
    #[must_use]
    pub fn message(&self, earlier: &str) -> String {
        format!(
            "HarfangLab: the {} rule name {} is already the name of {earlier}'s {} rule; the \
             tenant keeps both and nothing tells them apart",
            self.kind.key(),
            crate::vocab::quote(&self.name),
            self.kind.key()
        )
    }

    /// What to do about it.
    pub const SUGGESTION: &'static str = "Give one of the two rules another name.";
}

/// The rules by kind and `name` ([`sent_name`]), compared exactly as written: each rule after
/// the first of its kind and name, by UUID, with the first's UUID.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct NameTable {
    later: std::collections::HashMap<String, NameDuplicate>,
}

impl NameTable {
    /// Groups `rules` (UUID and document), in index order.
    pub fn new<'n>(rules: impl IntoIterator<Item = (&'n str, Node<'n>)>) -> Self {
        let mut first: std::collections::HashMap<(Kind, &str), &str> =
            std::collections::HashMap::new();
        let mut later = std::collections::HashMap::new();
        for (uuid, rule) in rules {
            let Some((kind, name)) = sent_name(rule) else {
                continue;
            };
            match first.get(&(kind, name)) {
                Some(earlier) if *earlier != uuid => {
                    later.insert(
                        uuid.to_owned(),
                        NameDuplicate {
                            name: name.to_owned(),
                            kind,
                            earlier: (*earlier).to_owned(),
                        },
                    );
                }
                Some(_) => {}
                None => {
                    first.insert((kind, name), uuid);
                }
            }
        }
        Self { later }
    }

    /// The rule `uuid`'s duplicate, when an earlier rule has its kind and name.
    #[must_use]
    pub fn duplicate(&self, uuid: &str) -> Option<&NameDuplicate> {
        self.later.get(uuid)
    }
}
