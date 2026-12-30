//! Rapid7 SIEM custom detection rule, `platform::rapid7::1.0`
//! (`Rapid7Config`, rapid7-1.0, RFC 0037), with the block's constraints
//! ([`block_findings`]), each reported by its own code
//! ([`ErrorKind::Constraint`]) at its path relative to the block.
//!
//! `query` is checked by `opentide-leql` in profile `rule`, its errors
//! reported under their `leql_*` codes. An investigation whose priority is
//! derived from `response.alert_severity` as `INFO` is the rule's to refuse
//! ([`derived_problem`]): the block alone does not know the severity.
//!
//! Proved with Verus (rapid7-1.0, Verification), for every input, without a
//! panic or an overflow:
//! R2, [`counts_fit`] is the constraint table's and [`condition`] reads back
//! to its `min` and `max`, each side empty exactly when absent
//! (`lemma_condition_read_back`);
//! R3, [`window_minutes`] is the minutes of `<n>m` or `<n>h`, read by the
//! durations kernel, and [`window_fits`] holds exactly up to 1,440 of them;
//! R4, [`rule_priority`] refuses exactly what the constraint table refuses,
//! and [`sent_priority`] never gives a priority with `notable` or `assess`,
//! nor `INFO` with `investigation`.
//! The block's reading of YAML mirrors the field table and is held by the
//! fixtures (rule 5).

use garde::Validate;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use opentide_core::codes;
use opentide_core::duration::{count, decimal_of};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{count_spec, dec, decimal_text, is_digits, lemma_decimal_text};
use opentide_leql::catalog::Catalog;

use crate::FromNode;
use crate::error::{ErrorKind, PathSegment};
use crate::from_node::Context;
use crate::objects::platform::{field, literal_enum, platform_block, text};
use crate::pins::Pins;
use crate::tree::{Node, Value};

/// The schema identifier.
pub const SCHEMA: &str = "platform::rapid7::1.0";

/// The most a threshold's `min` or `max` counts.
#[verus_verify]
pub const COUNT_MAX: i64 = 5_000;
/// The longest window, in minutes.
#[verus_verify]
pub const WINDOW_MINUTES_MAX: u64 = 1_440;
/// The most keys a `group_by` lists.
pub const GROUP_BY_LIMIT: usize = 3;
/// The most keys a `count_by` lists.
pub const COUNT_BY_LIMIT: usize = 1;

/// `action: assess` switches itself off after 7 days.
pub const ASSESS_EXPIRES: &str = "rapid7_assess_expires";

/// The block's advisory codes (`ADVISORY_CODES`).
pub const ADVISORY_CODES: [&str; 1] = [ASSESS_EXPIRES];

/// What each of the block's constraint codes says.
pub const CODE_MESSAGES: [(&str, &str); 6] = [
    (
        "rapid7_action",
        "action is alert, investigation, notable or assess",
    ),
    (
        "rapid7_priority",
        "priority is info, low, medium, high or critical; notable and assess take none, and \
         investigation is never info",
    ),
    (
        "rapid7_threshold",
        "threshold has min, max or both, each a whole number from 1 to 5000, min not above max",
    ),
    (
        "rapid7_window",
        "within is a whole number of minutes or hours, at most 24h: 5m, 24h",
    ),
    ("rapid7_group_by", "group_by has at most 3 keys"),
    ("rapid7_count_by", "count_by has at most 1 key"),
];

/// The `leql_*` codes the block reports on `query`.
pub const QUERY_CODES: [&str; 22] = [
    codes::LEQL_PARSE_ERROR,
    codes::LEQL_RULE_NEEDS_FROM,
    codes::LEQL_RULE_NEEDS_WHERE,
    codes::LEQL_CLAUSE_IN_RULE,
    codes::LEQL_KEYWORD_IN_RULE,
    codes::LEQL_IMPLICIT_AND,
    codes::LEQL_BAD_NEGATION,
    codes::LEQL_BAD_CIDR,
    codes::LEQL_BAD_REGEX,
    codes::LEQL_GROUPBY_KEYS,
    codes::LEQL_TIMESLICE,
    codes::LEQL_SELECT,
    codes::LEQL_HAVING,
    codes::LEQL_UNKNOWN_VALUE,
    codes::LEQL_VALUE_CASE,
    codes::LEQL_UNKNOWN_EVENT_TYPE,
    codes::LEQL_UNKNOWN_KEY,
    codes::LEQL_TYPE_MISMATCH,
    codes::LEQL_NOT_PRECEDENCE,
    codes::LEQL_CLAUSE_ORDER,
    codes::LEQL_LOOSE_IN_RULE,
    codes::LEQL_CATALOGUE_NOT_SYNCED,
];

/// Every code [`block_findings`] and [`derived_problem`] report.
pub fn constraint_codes() -> impl Iterator<Item = &'static str> {
    CODE_MESSAGES
        .iter()
        .map(|(code, _)| *code)
        .chain(QUERY_CODES)
}

fn code_message(code: &str) -> &'static str {
    CODE_MESSAGES
        .iter()
        .find(|(known, _)| *known == code)
        .map_or("", |(_, message)| *message)
}

// ---------------------------------------------------------------------------
// The model.
// ---------------------------------------------------------------------------

literal_enum! {
    /// `action`: what a match does.
    Rapid7Action {
        Alert = "alert",
        Investigation = "investigation",
        Notable = "notable",
        Assess = "assess",
    }
}

literal_enum! {
    /// `priority`, and what `response.alert_severity` derives.
    Rapid7Priority {
        Info = "info",
        Low = "low",
        Medium = "medium",
        High = "high",
        Critical = "critical",
    }
}

impl Rapid7Action {
    /// The action `name` writes.
    pub fn parse(name: &str) -> Option<Self> {
        [
            ("alert", Self::Alert),
            ("investigation", Self::Investigation),
            ("notable", Self::Notable),
            ("assess", Self::Assess),
        ]
        .into_iter()
        .find_map(|(written, action)| (written == name).then_some(action))
    }

    /// Rapid7's `rule_action`.
    pub const fn rule_action(self) -> &'static str {
        match self {
            Self::Alert => "CREATES_ALERTS",
            Self::Investigation => "CREATES_INVESTIGATIONS",
            Self::Notable => "TRACKS_NOTABLE_EVENTS",
            Self::Assess => "ASSESS_ACTIVITY",
        }
    }
}

impl Rapid7Priority {
    /// The priority `name` writes in a block.
    pub fn parse(name: &str) -> Option<Self> {
        [
            ("info", Self::Info),
            ("low", Self::Low),
            ("medium", Self::Medium),
            ("high", Self::High),
            ("critical", Self::Critical),
        ]
        .into_iter()
        .find_map(|(written, priority)| (written == name).then_some(priority))
    }

    /// The priority of a `response.alert_severity` (rapid7-1.0, Priority).
    pub fn of_severity(severity: &str) -> Option<Self> {
        [
            ("Informational", Self::Info),
            ("Low", Self::Low),
            ("Medium", Self::Medium),
            ("High", Self::High),
            ("Critical", Self::Critical),
        ]
        .into_iter()
        .find_map(|(written, priority)| (written == severity).then_some(priority))
    }

    /// Rapid7's `priority_level`.
    pub const fn level(self) -> &'static str {
        match self {
            Self::Info => "INFO",
            Self::Low => "LOW",
            Self::Medium => "MEDIUM",
            Self::High => "HIGH",
            Self::Critical => "CRITICAL",
        }
    }
}

/// Declares a nested Rapid7 model (closed, Tide's shape).
macro_rules! model {
    ($(#[$meta:meta])* $name:ident = $model:tt { $($body:tt)* }) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
        #[serde(deny_unknown_fields)]
        #[garde(context(Pins))]
        #[garde(allow_unvalidated)]
        #[schemars(rename = $model, description = "")]
        #[from_node(model = $model)]
        pub struct $name { $($body)* }
    };
}

model! {
    /// Detect on the N-th match within a window (`Rapid7Threshold`).
    Rapid7Threshold = "Rapid7Threshold" {
        /// The first detection comes on the N-th matching event, 1 to 5,000.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub min: Option<i64>,
        /// The last detection comes on the N-th matching event, 1 to 5,000.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub max: Option<i64>,
        /// The window, `<n>m` or `<n>h`, at most `24h`. Sent as `timespan`, in the form of Rapid7's
        /// examples (`24h`, `5m`).
        #[schemars(extend("tide.template.required" = true))]
        pub within: String,
        /// Up to 3 keys: a separate window for each distinct set of values.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub group_by: Option<Vec<String>>,
        /// One key: count distinct values instead of events.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub count_by: Option<Vec<String>>,
    }
}

fn raw_block(node: Node<'_>, cx: &mut Context) -> bool {
    if !super::is_map(Some(node))
        || !super::present(super::get(Some(node), "status"))
        || !super::within_budget(node)
    {
        return true;
    }
    let findings = block_findings(node);
    for finding in &findings {
        report_at(cx, &finding.path, finding, node);
    }
    findings.is_empty()
}

fn report_at(cx: &mut Context, path: &[PathSegment], finding: &Finding, input: Node<'_>) {
    match path.split_first() {
        None => cx.error(ErrorKind::Constraint(finding.code), &finding.message, input),
        Some((head, rest)) => cx.at(head.clone(), |cx| report_at(cx, rest, finding, input)),
    }
}

fn garde_block(block: &Rapid7Config, _pins: &Pins) -> garde::Result {
    let value = serde_json::to_value(block)
        .map_err(|error| garde::Error::new(format!("Rapid7Config does not serialise: {error}")))?;
    let findings = block_findings(super::json_node(&value).node());
    match findings.first() {
        None => Ok(()),
        Some(first) => Err(garde::Error::new(format!(
            "{}: {}",
            first.code, first.message
        ))),
    }
}

platform_block! {
    /// Rapid7 SIEM custom detection rule (`Rapid7Config`, beta).
    #[derive(Debug, Clone, PartialEq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
    #[serde(deny_unknown_fields)]
    #[garde(context(Pins))]
    #[garde(allow_unvalidated)]
    #[garde(custom(garde_block))]
    #[schemars(rename = "Rapid7Config", description = "")]
    #[from_node(model = "Rapid7Config", before = "raw_block")]
    pub struct Rapid7Config ["platform::rapid7::1.0"] {
        /// The whole LEQL rule: `from(event_type = …)` then one `where(…)`. Sent as `match_value`.
        #[schemars(extend(
            "tide.template.multiline" = true,
            "tide.template.required" = true
        ))]
        pub query: String,
        /// What a match does: `alert` (`CREATES_ALERTS`), `investigation`
        /// (`CREATES_INVESTIGATIONS`), `notable` (`TRACKS_NOTABLE_EVENTS`), `assess`
        /// (`ASSESS_ACTIVITY`). `OFF` comes only from a `DISABLEMENT` status. Rapid7's own default
        /// when the field is left out is `CREATES_INVESTIGATIONS` (OpenAPI `RuleAction`); deploy
        /// always sends it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(schema_with = "crate::objects::platform::optional_literal::<Rapid7Action>")]
        pub action: Option<Rapid7Action>,
        /// `info`, `low`, `medium`, `high` or `critical`, sent as `priority_level`. Not used with
        /// `notable` or `assess`. Rapid7's `INHERITED` is never sent.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        #[schemars(schema_with = "crate::objects::platform::optional_literal::<Rapid7Priority>")]
        pub priority: Option<Rapid7Priority>,
        /// Advice shown on each detection. White space is collapsed.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub recommendation: Option<String>,
        /// Detect on the N-th match within a window, instead of on every match.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub threshold: Option<Rapid7Threshold>,
    }
}

impl Rapid7Config {
    /// What a match does: `action`, `alert` when the block leaves it out.
    pub fn action_or_default(&self) -> Rapid7Action {
        self.action.unwrap_or(Rapid7Action::Alert)
    }
}

// ---------------------------------------------------------------------------
// R2: the threshold.
// ---------------------------------------------------------------------------

/// What a block writes for a `min` or a `max`.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Count {
    /// Nothing, or `null`.
    Absent,
    /// A whole number.
    Number(i64),
    /// Anything else.
    Other,
}

/// Whether `min` and `max` are a threshold's: one or both, each a whole
/// number from 1 to 5,000, `min` not above `max`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == counts_ok(min, max))]
pub fn counts_fit(min: Count, max: Count) -> bool {
    let low = match min {
        Count::Absent => None,
        Count::Number(n) => {
            if n < 1 || n > COUNT_MAX {
                return false;
            }
            Some(n)
        }
        Count::Other => return false,
    };
    let high = match max {
        Count::Absent => None,
        Count::Number(n) => {
            if n < 1 || n > COUNT_MAX {
                return false;
            }
            Some(n)
        }
        Count::Other => return false,
    };
    match (low, high) {
        (None, None) => false,
        (Some(low), Some(high)) => low <= high,
        _ => true,
    }
}

/// Rapid7's `threshold.condition`: `"<min>..<max>"`, either side empty when
/// absent.
#[verus_spec(r => ensures r@ == condition_text(min, max))]
pub fn condition(min: Option<u64>, max: Option<u64>) -> String {
    let mut out = match min {
        Some(min) => decimal_of(min),
        None => String::new(),
    };
    proof! { reveal_strlit(".."); }
    out.push_str("..");
    if let Some(max) = max {
        let max = decimal_of(max);
        out.push_str(max.as_str());
    }
    proof! { assert(out@ =~= condition_text(min, max)); }
    out
}

// ---------------------------------------------------------------------------
// R3: the window.
// ---------------------------------------------------------------------------

/// The minutes `within` writes, `<n>m` or `<n>h` with `n` positive and
/// without a leading zero, saturated at `u64::MAX`; `None` for any other
/// text, and for a count past a `u64`.
#[expect(
    clippy::question_mark,
    clippy::while_let_loop,
    reason = "the `else` arms carry the proof"
)]
#[verus_spec(r => ensures r == window_of(within@))]
pub fn window_minutes(within: &str) -> Option<u64> {
    proof_decl! { let ghost t = within@; }
    let mut chars = within.chars();
    let mut digits = String::new();
    let Some(mut last) = chars.next() else {
        return None;
    };
    proof_decl! { let ghost mut i: int = 1; }
    proof! {
        assert(digits@ =~= t.take(0));
        assert(t.skip(0).drop_first() =~= t.skip(1));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == within@,
            1 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            last == t[i - 1],
            digits@ == t.take(i - 1),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(next) = chars.next() else {
            break;
        };
        proof! {
            assert(next == t.skip(i)[0]);
            assert(next == t[i]);
            assert(t.skip(i).drop_first() =~= t.skip(i + 1));
        }
        digits.push(last);
        proof! { assert(digits@ =~= t.take(i)); }
        last = next;
        proof! {
            i = i + 1;
        };
    }
    proof! {
        assert(t.take(t.len() - 1) =~= t.drop_last());
        assert(last == t.last());
    }
    let factor: u64 = if last == 'm' {
        1
    } else if last == 'h' {
        60
    } else {
        return None;
    };
    let n = count(digits.as_str())?;
    Some(n.saturating_mul(factor))
}

/// Whether `within` is a window Rapid7 takes: whole minutes or hours, at most
/// 24 hours.
#[verus_spec(r =>
    ensures
        r == (window_of(within@) matches Some(m) && m <= WINDOW_MINUTES_MAX),
)]
pub fn window_fits(within: &str) -> bool {
    match window_minutes(within) {
        Some(minutes) => minutes <= WINDOW_MINUTES_MAX,
        None => false,
    }
}

// ---------------------------------------------------------------------------
// R4: priority.
// ---------------------------------------------------------------------------

/// Why a rule has no priority to send.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PriorityFault {
    /// A priority is written and the action takes none.
    NotTaken,
    /// An investigation's priority, written or derived, is `info`.
    InfoOnInvestigation,
}

/// Whether `action` takes a priority.
#[verus_spec(r => ensures r == has_priority(action))]
pub fn takes_priority(action: Rapid7Action) -> bool {
    match action {
        Rapid7Action::Alert | Rapid7Action::Investigation => true,
        Rapid7Action::Notable | Rapid7Action::Assess => false,
    }
}

/// The priority of a block: `written`, else the severity's (`derived`), else
/// `INFO`, the rule's default severity's; none with `notable` and `assess`.
#[verus_spec(r => ensures r == priority_spec(action, written, derived))]
pub fn rule_priority(
    action: Rapid7Action,
    written: Option<Rapid7Priority>,
    derived: Option<Rapid7Priority>,
) -> Result<Option<Rapid7Priority>, PriorityFault> {
    if !takes_priority(action) {
        return if written.is_some() {
            Err(PriorityFault::NotTaken)
        } else {
            Ok(None)
        };
    }
    let priority = match written {
        Some(priority) => priority,
        None => match derived {
            Some(priority) => priority,
            None => Rapid7Priority::Info,
        },
    };
    let investigation = matches!(action, Rapid7Action::Investigation);
    if investigation && matches!(priority, Rapid7Priority::Info) {
        return Err(PriorityFault::InfoOnInvestigation);
    }
    Ok(Some(priority))
}

/// The action a create or an update sends for `action`: `PREVIEW` sends
/// `notable` in place of `alert` and `investigation`.
#[verus_spec(r => ensures r == sent_spec(action, preview))]
pub fn sent_action(action: Rapid7Action, preview: bool) -> Rapid7Action {
    if preview && takes_priority(action) {
        Rapid7Action::Notable
    } else {
        action
    }
}

/// The `priority_level` sent: the block's priority, none with the action sent
/// when it takes none, nor under `OFF` (`disabled`).
///
/// # Errors
///
/// The block's own priority is refused ([`rule_priority`]), whatever is sent.
#[verus_spec(r =>
    ensures
        r is Err <==> priority_spec(action, written, derived) is Err,
        r matches Ok(Some(p)) ==> !disabled && has_priority(sent_spec(action, preview))
            && !(sent_spec(action, preview) == Rapid7Action::Investigation
            && p == Rapid7Priority::Info),
        r matches Ok(p) ==> (p is None <==> disabled
            || !has_priority(sent_spec(action, preview))),
)]
pub fn sent_priority(
    action: Rapid7Action,
    preview: bool,
    disabled: bool,
    written: Option<Rapid7Priority>,
    derived: Option<Rapid7Priority>,
) -> Result<Option<Rapid7Priority>, PriorityFault> {
    let priority = rule_priority(action, written, derived)?;
    if disabled || !takes_priority(sent_action(action, preview)) {
        return Ok(None);
    }
    Ok(priority)
}

// ---------------------------------------------------------------------------
// The constraints (`block_findings`).
// ---------------------------------------------------------------------------

/// A code, its path relative to `configurations.rapid7`, and its message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The constraint code (`rapid7_window`).
    pub code: &'static str,
    /// Where, relative to the block.
    pub path: Vec<PathSegment>,
    /// What is wrong.
    pub message: String,
}

impl Finding {
    /// The path as the findings' `field_path`: keys and indexes as strings.
    pub fn field_path(&self) -> Vec<String> {
        self.path.iter().map(ToString::to_string).collect()
    }
}

fn finding(code: &'static str, path: &[&str]) -> Finding {
    Finding {
        code,
        path: path
            .iter()
            .map(|part| PathSegment::Key((*part).to_owned()))
            .collect(),
        message: code_message(code).to_owned(),
    }
}

/// How the block's query is read, against `catalog`.
fn rule_context(catalog: Option<&Catalog>) -> opentide_leql::Context<'_> {
    opentide_leql::Context {
        profile: opentide_leql::Profile::Rule,
        catalog,
        event_types: &[],
    }
}

/// What LEQL finds in `query` under profile `rule`, against the installed
/// catalogue.
fn leql_findings(query: &str) -> Vec<opentide_leql::Finding> {
    let catalog = opentide_leql::catalog::installed();
    // Deploy sends the query trimmed.
    opentide_leql::findings(query.trim(), &rule_context(catalog.as_deref()))
}

/// The keys of `threshold.group_by` and `count_by` the query's event type does
/// not have, checked as the query's own (rapid7-1.0, Constraints).
fn threshold_key_advisories(block: Node<'_>, catalog: Option<&Catalog>) -> Vec<super::Advisory> {
    let (Some(query), Some(threshold)) = (text(field(block, "query")), field(block, "threshold"))
    else {
        return Vec::new();
    };
    if !matches!(threshold.value(), Value::Map(_)) {
        return Vec::new();
    }
    let mut places = Vec::new();
    let mut keys = Vec::new();
    for list in ["group_by", "count_by"] {
        if let Some(Value::Seq(items)) = field(threshold, list).map(Node::value) {
            for (at, item) in items.iter().enumerate() {
                if let Value::Str(key) = item.value() {
                    places.push((list, at));
                    keys.push(key);
                }
            }
        }
    }
    opentide_leql::unknown_keys(query.trim(), &keys, &rule_context(catalog))
        .into_iter()
        .filter_map(|(place, found)| {
            let (list, at) = places.get(place)?;
            Some(super::Advisory {
                code: found.code,
                field_path: ["configurations", "rapid7", "threshold", list]
                    .map(str::to_owned)
                    .into_iter()
                    .chain([at.to_string()])
                    .collect(),
                message: found.message,
            })
        })
        .collect()
}

/// The LEQL errors of `query`; its warnings are [`advisories`].
fn query_findings(query: &str) -> Vec<Finding> {
    leql_findings(query)
        .into_iter()
        .filter(|found| matches!(found.severity, opentide_core::Severity::Error))
        .map(|found| Finding {
            code: found.code,
            path: vec![PathSegment::Key("query".to_owned())],
            message: found.message,
        })
        .collect()
}

fn count_of(node: Option<Node<'_>>) -> Count {
    match node.map(Node::value) {
        None => Count::Absent,
        Some(Value::Int(n)) => Count::Number(n),
        Some(_) => Count::Other,
    }
}

fn too_many(node: Option<Node<'_>>, limit: usize) -> bool {
    matches!(node.map(Node::value), Some(Value::Seq(items)) if items.len() > limit)
}

fn threshold_findings(threshold: Node<'_>, found: &mut Vec<Finding>) {
    if !matches!(threshold.value(), Value::Map(_)) {
        found.push(finding("rapid7_threshold", &["threshold"]));
        return;
    }
    if !counts_fit(
        count_of(field(threshold, "min")),
        count_of(field(threshold, "max")),
    ) {
        found.push(finding("rapid7_threshold", &["threshold"]));
    }
    if !text(field(threshold, "within")).is_some_and(window_fits) {
        found.push(finding("rapid7_window", &["threshold", "within"]));
    }
    if too_many(field(threshold, "group_by"), GROUP_BY_LIMIT) {
        found.push(finding("rapid7_group_by", &["threshold", "group_by"]));
    }
    if too_many(field(threshold, "count_by"), COUNT_BY_LIMIT) {
        found.push(finding("rapid7_count_by", &["threshold", "count_by"]));
    }
}

/// The constraint findings of a `rapid7` block, in the specification's order.
pub fn block_findings(block: Node<'_>) -> Vec<Finding> {
    let mut found = Vec::new();
    if let Some(query) = text(field(block, "query")) {
        found.extend(query_findings(query));
    }
    let action = match field(block, "action") {
        None => Some(Rapid7Action::Alert),
        Some(node) => text(Some(node)).and_then(Rapid7Action::parse),
    };
    if action.is_none() {
        found.push(finding("rapid7_action", &["action"]));
    }
    if let Some(node) = field(block, "priority") {
        let priority = text(Some(node)).and_then(Rapid7Priority::parse);
        // With an action Rapid7 does not have, only the value is judged.
        let refused = match (action, priority) {
            (_, None) => true,
            (Some(action), Some(_)) => rule_priority(action, priority, None).is_err(),
            (None, Some(_)) => false,
        };
        if refused {
            found.push(finding("rapid7_priority", &["priority"]));
        }
    }
    if let Some(threshold) = field(block, "threshold") {
        threshold_findings(threshold, &mut found);
    }
    found
}

/// What is wrong with the priority a valid block derives from the rule's
/// `response.alert_severity`: an investigation never takes `INFO`, and deploy
/// does not raise it on its own.
pub fn derived_problem(block: &Rapid7Config, severity: &str) -> Option<&'static str> {
    if block.priority.is_some() {
        return None;
    }
    // A severity Rapid7 has no priority for derives nothing: compile refuses
    // it, and it is not read as `INFO`.
    let derived = Rapid7Priority::of_severity(severity)?;
    rule_priority(block.action_or_default(), None, Some(derived))
        .is_err()
        .then_some(
            "an investigation never takes INFO, which response.alert_severity Informational (the \
         default) derives: set priority, or a higher severity",
        )
}

/// The rule's `configurations.rapid7`.
fn block_of(rule: Node<'_>) -> Option<Node<'_>> {
    rule.get("configurations")
        .and_then(|configurations| configurations.get("rapid7"))
}

fn at(key: &str) -> Vec<String> {
    ["configurations", "rapid7", key]
        .map(str::to_owned)
        .to_vec()
}

/// The LEQL findings of the block's `query` of one severity.
fn query_advisories(block: Node<'_>, severity: opentide_core::Severity) -> Vec<super::Advisory> {
    text(field(block, "query"))
        .map(leql_findings)
        .into_iter()
        .flatten()
        .filter(|found| found.severity == severity)
        .map(|found| super::Advisory {
            code: found.code,
            field_path: at("query"),
            message: found.message,
        })
        .collect()
}

/// What `validate` says of the checks of `query` that did not run
/// (`leql_catalogue_not_synced`, leql-1.0, Catalogues): information, which
/// `--strict` does not count.
pub fn notes(rule: Node<'_>) -> Vec<super::Advisory> {
    block_of(rule).map_or_else(Vec::new, |block| {
        query_advisories(block, opentide_core::Severity::Information)
    })
}

/// The block's advisories, warnings that never reject the rule: the LEQL
/// warnings of `query`, those of the threshold's keys, then
/// `rapid7_assess_expires`.
pub fn advisories(rule: Node<'_>) -> Vec<super::Advisory> {
    let Some(block) = block_of(rule) else {
        return Vec::new();
    };
    let mut out = query_advisories(block, opentide_core::Severity::Warning);
    out.extend(threshold_key_advisories(
        block,
        opentide_leql::catalog::installed().as_deref(),
    ));
    if text(field(block, "action")) == Some("assess") {
        out.push(super::Advisory {
            code: ASSESS_EXPIRES,
            field_path: at("action"),
            message: "action: assess: Rapid7 switches the rule off after 7 days and files an \
                      assessment report, so the next deploy finds it OFF and sets it back"
                .to_owned(),
        });
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The two literals, variant by variant: `literal_enum!`'s serde derives are
// outside what Verus reads, so the types are declared to it here.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRapid7Action(Rapid7Action);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRapid7Priority(Rapid7Priority);

/// Whether `count` is absent or a whole number from 1 to 5,000.
pub open spec fn count_ok(count: Count) -> bool {
    match count {
        Count::Absent => true,
        Count::Number(n) => 1 <= n <= COUNT_MAX,
        Count::Other => false,
    }
}

/// The constraint table's `rapid7_threshold`, negated: `min`, `max` or both,
/// each from 1 to 5,000, `min` not above `max`.
pub open spec fn counts_ok(min: Count, max: Count) -> bool {
    &&& !(min is Absent && max is Absent)
    &&& count_ok(min)
    &&& count_ok(max)
    &&& (min matches Count::Number(low) ==> (max matches Count::Number(high) ==> low <= high))
}

/// One side of a condition: the number, or nothing.
pub open spec fn side(n: Option<u64>) -> Seq<char> {
    match n {
        Some(n) => decimal_text(n as nat),
        None => Seq::empty(),
    }
}

/// `"<min>..<max>"`.
pub open spec fn condition_text(min: Option<u64>, max: Option<u64>) -> Seq<char> {
    side(min) + seq!['.', '.'] + side(max)
}

/// Where the first `.` of `text` is, its length when it has none.
pub open spec fn first_dot(text: Seq<char>) -> int
    decreases text.len(),
{
    if text.len() == 0 || text[0] == '.' {
        0
    } else {
        1 + first_dot(text.drop_first())
    }
}

/// The number a side writes, `None` for an empty one.
pub open spec fn read_side(text: Seq<char>) -> Option<u64> {
    if text.len() == 0 {
        None
    } else {
        Some(dec(text) as u64)
    }
}

/// A condition read: what stands before the first `.`, and what stands after
/// the two dots.
pub open spec fn read_condition(text: Seq<char>) -> (Option<u64>, Option<u64>) {
    let at = first_dot(text);
    (read_side(text.take(at)), read_side(text.skip(at + 2)))
}

proof fn lemma_first_dot(digits: Seq<char>, rest: Seq<char>)
    requires
        forall|i: int| 0 <= i < digits.len() ==> #[trigger] digits[i] != '.',
        rest.len() > 0,
        rest[0] == '.',
    ensures
        first_dot(digits + rest) == digits.len(),
    decreases digits.len(),
{
    if digits.len() == 0 {
        assert(digits + rest =~= rest);
    } else {
        assert((digits + rest).drop_first() =~= digits.drop_first() + rest);
        assert((digits + rest)[0] == digits[0]);
        lemma_first_dot(digits.drop_first(), rest);
    }
}

proof fn lemma_side(n: Option<u64>)
    ensures
        forall|i: int| 0 <= i < side(n).len() ==> #[trigger] side(n)[i] != '.',
        read_side(side(n)) == n,
{
    if let Some(n) = n {
        lemma_decimal_text(n as nat);
        assert(is_digits(side(Some(n))));
        assert forall|i: int| 0 <= i < side(Some(n)).len() implies #[trigger] side(Some(n))[i]
            != '.' by {
            assert('0' <= side(Some(n))[i] <= '9');
        }
    }
}

/// R2: a condition reads back to the `min` and `max` it was written from,
/// each side empty exactly when absent.
pub proof fn lemma_condition_read_back(min: Option<u64>, max: Option<u64>)
    ensures
        read_condition(condition_text(min, max)) == (min, max),
        min is None <==> side(min).len() == 0,
        max is None <==> side(max).len() == 0,
{
    lemma_side(min);
    lemma_side(max);
    let text = condition_text(min, max);
    let rest = seq!['.', '.'] + side(max);
    assert(text =~= side(min) + rest);
    lemma_first_dot(side(min), rest);
    assert(text.take(side(min).len() as int) =~= side(min));
    assert(text.skip(side(min).len() + 2int) =~= side(max));
}

/// The minutes `<n>m` or `<n>h` writes, saturated.
pub open spec fn window_of(text: Seq<char>) -> Option<u64> {
    if text.len() == 0 || !(text.last() == 'm' || text.last() == 'h') {
        None
    } else {
        match count_spec(text.drop_last()) {
            Some(n) => Some(
                n.saturating_mul(
                    if text.last() == 'h' {
                        60u64
                    } else {
                        1u64
                    },
                ),
            ),
            None => None,
        }
    }
}

/// Whether `action` takes a priority.
pub open spec fn has_priority(action: Rapid7Action) -> bool {
    action == Rapid7Action::Alert || action == Rapid7Action::Investigation
}

/// The action sent: `notable` in place of one with a priority, under
/// `PREVIEW`.
pub open spec fn sent_spec(action: Rapid7Action, preview: bool) -> Rapid7Action {
    if preview && has_priority(action) {
        Rapid7Action::Notable
    } else {
        action
    }
}

/// R4: the priority of a block, or why it has none (rapid7-1.0, Priority and
/// Constraints).
pub open spec fn priority_spec(
    action: Rapid7Action,
    written: Option<Rapid7Priority>,
    derived: Option<Rapid7Priority>,
) -> Result<Option<Rapid7Priority>, PriorityFault> {
    if !has_priority(action) {
        if written is Some {
            Err(PriorityFault::NotTaken)
        } else {
            Ok(None)
        }
    } else {
        let p = match written {
            Some(p) => p,
            None => match derived {
                Some(p) => p,
                None => Rapid7Priority::Info,
            },
        };
        if action == Rapid7Action::Investigation && p == Rapid7Priority::Info {
            Err(PriorityFault::InfoOnInvestigation)
        } else {
            Ok(Some(p))
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "rapid7_tests.rs"]
mod tests;
