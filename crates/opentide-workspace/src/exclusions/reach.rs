//! What an exclusion reaches (exclusions 1.2, "What an exclusion reaches"): an
//! entry only removes alerts, so it is taken only on a rule form that shows it
//! cannot add one. Every other form, one that cannot be read included, is
//! `exclusion_adds_alerts`, and [`Unsafe::message`] says why and what to do
//! instead.
//!
//! What is taken has one thing in common: the rule alerts because certain
//! events, or enough of them, exist. [`Reach::of`] reads the form from the
//! block, and [`Reach::judge`] holds one entry to it. Neither reads the
//! entry's values.
//!
//! Verus: out of scope (rule 3): a finite table of rule forms, each held by the spec's forms.yaml

use opentide_core::json::Json;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::datadog::condition::{self as datadog, Operand};
use opentide_schema::objects::platform::graylog::condition::{self as graylog, Expr};
use opentide_schema::platforms::PlatformId;

use super::Takes;

mod eql;
mod yaral;

/// The longest text of a rule a message quotes, in characters.
const LONGEST_QUOTE: usize = 100;

/// The row of "What the finding says" a refusal takes its advice from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Row {
    /// An EQL missing event or `until`.
    Missing,
    /// A YARA-L negated or bounded event.
    MissingEvent,
    /// An EQL pipe.
    Pipe,
    /// A `new_terms` rule.
    NewTerms,
    /// A Sentinel or Splunk trigger.
    Trigger,
    /// A count from above, two counts compared, or a negation.
    TooFew,
    /// An average, a minimum, a sum and the like.
    Statistic,
    /// A rule that learns what is normal.
    Learned,
    /// A form that cannot be judged.
    Unjudged,
}

impl Row {
    /// What would go wrong.
    const fn wrong(self) -> &'static str {
        match self {
            Self::Missing | Self::MissingEvent => {
                "An excluded event no longer counts as having happened, so the rule can alert \
                 because it is gone"
            }
            Self::Pipe => "The pipe picks other events in place of the excluded ones",
            Self::NewTerms => {
                "The history loses the excluded events too, so a value seen only in them looks new"
            }
            Self::Trigger => "Fewer results is what the rule alerts on",
            Self::TooFew => "Fewer events is what the rule can alert on",
            Self::Statistic => "The statistic can rise when an event is taken away",
            Self::Learned => {
                "What is normal is learned without the excluded events, so normal events can look \
                 new"
            }
            Self::Unjudged => "opentide cannot show that the entry only removes alerts",
        }
    }

    /// What to do instead on a rule that offers nothing for the row's option
    /// to name (no key, no event variable): the advice without that option,
    /// and why. `None` for a row whose advice names nothing of the rule.
    const fn without_offers(self) -> Option<&'static str> {
        match self {
            Self::Missing => Some(
                "write the exception in the query, on a step that has to happen, not on the \
                 missing event or `until` (no field of the rule qualifies as a key to exclude on)",
            ),
            Self::MissingEvent => Some(
                "take the source out of the rule's query, if the rule is not to watch it at all \
                 (no event variable of the rule's condition qualifies for an exclusion)",
            ),
            Self::NewTerms => Some(
                "write the condition in the query, if the rule is not to learn from those events \
                 at all (no field of `new_terms.fields` qualifies for an exclusion)",
            ),
            _ => None,
        }
    }

    /// What to do instead.
    const fn instead(self) -> &'static str {
        match self {
            Self::Missing => {
                "write the exception in the query, on a step that has to happen, not on the \
                 missing event or `until`; or exclude on a key"
            }
            Self::MissingEvent => {
                "exclude on an event variable the condition needs, not on the missing one"
            }
            Self::Pipe => "remove the pipe",
            Self::NewTerms => "exclude on a field of `new_terms.fields`",
            Self::Trigger => {
                "move the test into the query (`| where Total < 3`) and alert on more than 0 \
                 results; the entry then removes result rows, on a column the query returns"
            }
            Self::TooFew => {
                "take the source out of the rule's query, if the rule is not to watch it at all"
            }
            Self::Statistic => {
                "alert on a count or a maximum; or write the condition in the query, if the rule \
                 is not to measure those events at all"
            }
            Self::Learned => {
                "write the condition in the query, if the rule is not to learn from those events \
                 at all"
            }
            Self::Unjudged => {
                "use a form of the first table of `opentide explain exclusion_adds_alerts`"
            }
        }
    }
}

/// Why an entry could make a rule alert where it did not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsafe {
    /// What in the rule makes it unsafe: a clause that quotes the rule.
    pub has: String,
    /// The advice.
    pub row: Row,
    /// The path below the block to the value that holds what `has` quotes,
    /// an index for each step into a list.
    pub at: Vec<String>,
    /// The text of that value an editor marks; empty for the key itself.
    pub find: String,
    /// Which occurrence of `find` in the value is meant, from 0.
    pub nth: usize,
    /// What the rule itself offers the advice: its keys, or its event
    /// variables.
    pub offers: Vec<String>,
}

impl Unsafe {
    fn new(row: Row, at: &[&str], find: &str, has: String) -> Self {
        Self {
            has,
            row,
            at: at.iter().map(|step| (*step).to_owned()).collect(),
            find: find.to_owned(),
            nth: 0,
            offers: Vec::new(),
        }
    }

    /// The same, where `find` is the one that starts at byte `start` of
    /// `value`, the text `at` holds.
    fn starting(mut self, value: &str, start: usize) -> Self {
        if !self.find.is_empty() {
            self.nth = value
                .match_indices(&self.find)
                .take_while(|(at, _)| *at < start)
                .count();
        }
        self
    }

    /// What in the rule makes it unsafe, and what would go wrong.
    fn reason(&self) -> String {
        format!("{}. {}", self.has, self.row.wrong())
    }

    /// The finding's message for the entry `name` on the rule `rule`
    /// ([`rule_label`]), in the spec's four parts: the entry and the rule, the
    /// rule's own text, what would go wrong, and what to do instead. `file`
    /// says the entry is one of `exclusions.toml`.
    pub fn message(&self, name: &str, rule: &str, file: bool) -> String {
        let instead = match self.row.without_offers() {
            Some(without) if self.offers.is_empty() => without.to_owned(),
            _ if self.offers.is_empty() => self.row.instead().to_owned(),
            _ => format!("{} (`{}`)", self.row.instead(), self.offers.join("`, `")),
        };
        format!(
            "exclusion `{name}`{source} cannot be applied to rule {rule}: {has}. {wrong}. \
             Instead: {instead}{leave}.",
            source = if file { " of exclusions.toml" } else { "" },
            has = self.has,
            wrong = self.row.wrong(),
            leave = if file {
                "; or leave the rule out of the entry's `rules` or `flags`"
            } else {
                ""
            },
        )
    }
}

/// How a message names a rule.
pub fn rule_label(name: Option<&str>, uuid: &str) -> String {
    match name.filter(|name| !name.is_empty()) {
        Some(name) => format!("\"{name}\" ({uuid})"),
        None => uuid.to_owned(),
    }
}

/// `text` as a message quotes it: on one line, its start when it is long.
fn quoted(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(LONGEST_QUOTE) {
        Some((cut, _)) => format!("{}…", line.get(..cut).unwrap_or_default()),
        None => line,
    }
}

/// Which entries the form of one rule takes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reach {
    /// Every entry: the rule alerts on a row, an event, or at least so many.
    Every,
    /// No entry.
    No(Unsafe),
    /// Only an entry whose conditions are all on these keys (an Elastic
    /// sequence's or `new_terms` rule's).
    Keys(Vec<String>, Unsafe),
    /// A Google SecOps rule: it depends on the entry's event variable.
    Yaral(Box<yaral::Rule>),
}

impl Reach {
    /// What the `platform` block `block` takes.
    pub fn of(platform: PlatformId, block: Option<&Json>) -> Self {
        let judged = match platform {
            PlatformId::Sentinel
            | PlatformId::Splunk
            | PlatformId::Elastic
            | PlatformId::GoogleSecops
            | PlatformId::Exabeam
            | PlatformId::Datadog
            | PlatformId::Rapid7
            | PlatformId::Graylog => true,
            // Each alerts on a row, on an event, or on at least so many; or
            // takes no exclusion, which its own finding says.
            PlatformId::MicrosoftDefender
            | PlatformId::Crowdstrike
            | PlatformId::SentinelOne
            | PlatformId::CarbonBlackCloud
            | PlatformId::Harfanglab
            | PlatformId::Sysdig
            | PlatformId::Bitdefender => false,
        };
        if !judged {
            return Self::Every;
        }
        let Some(block) = block else {
            return Self::unjudged(&[], "", "opentide cannot read the rule's block".to_owned());
        };
        match platform {
            PlatformId::Sentinel => sentinel(block),
            PlatformId::Splunk => splunk(block),
            PlatformId::Elastic => eql::elastic(block),
            PlatformId::GoogleSecops => yaral::rule(block),
            PlatformId::Exabeam => exabeam(block),
            PlatformId::Datadog => datadog_rule(block),
            _ => graylog_rule(block),
        }
    }

    fn unjudged(at: &[&str], find: &str, has: String) -> Self {
        Self::No(Unsafe::new(Row::Unjudged, at, find, has))
    }

    fn no(row: Row, at: &[&str], find: &str, has: String) -> Self {
        Self::No(Unsafe::new(row, at, find, has))
    }

    /// Which entries the form takes, as a whole: what
    /// [`judge`](Self::judge) holds each one to.
    pub fn takes(&self) -> Takes {
        let why = |why: &Unsafe| Takes::None(why.reason());
        match self {
            Self::Every => Takes::Every,
            Self::No(refused) => why(refused),
            // The keys an entry can be on are those the refusal offers.
            Self::Keys(_, refused) if refused.offers.is_empty() => why(refused),
            Self::Keys(_, refused) => Takes::Keys(refused.offers.clone()),
            Self::Yaral(rule) => match rule.takes_on() {
                Ok(None) => Takes::Every,
                Ok(Some((variables, _))) => Takes::Keys(variables),
                Err(refused) => why(&refused),
            },
        }
    }

    /// Why the form takes only some entries: what in the rule makes the
    /// others unsafe and what would go wrong. `None` unless
    /// [`takes`](Self::takes) is [`Takes::Keys`].
    pub fn limit(&self) -> Option<String> {
        match self {
            Self::Keys(_, why) if !why.offers.is_empty() => Some(why.reason()),
            Self::Yaral(rule) => rule.takes_on().ok()?.map(|(_, why)| why.reason()),
            Self::Every | Self::No(_) | Self::Keys(..) => None,
        }
    }

    /// Why `entry` could add alerts to the rule, or `None` when it is taken.
    pub fn judge(&self, entry: &Exclusion) -> Option<Unsafe> {
        match self {
            Self::Every => None,
            Self::No(why) => Some(why.clone()),
            Self::Keys(keys, why) => eql::on_keys(keys, why, entry),
            Self::Yaral(rule) => rule.judge(entry),
        }
    }
}

/// A scalar of a block as YAML writes it.
fn scalar(value: &Json) -> String {
    value
        .as_str()
        .map_or_else(|| value.to_compact(), str::to_owned)
}

fn sentinel(block: &Json) -> Reach {
    let nrt = block
        .get("scheduling")
        .and_then(|scheduling| scheduling.get("nrt"));
    if matches!(nrt, Some(Json::Bool(true))) {
        return Reach::Every;
    }
    let trigger = match block.get("trigger") {
        None | Some(Json::Null) => return Reach::Every,
        Some(trigger) => trigger,
    };
    match trigger.get("operator").and_then(Json::as_str) {
        Some("GreaterThan") => Reach::Every,
        Some(operator) => Reach::no(
            Row::Trigger,
            &["trigger", "operator"],
            operator,
            format!(
                "the rule has `trigger.operator: {}`, which fewer results can satisfy",
                quoted(operator)
            ),
        ),
        None => Reach::unjudged(
            &["trigger"],
            "",
            "the rule's `trigger` has no `operator` to read".to_owned(),
        ),
    }
}

/// What deploy writes of a Splunk rule's trigger, `advanced` last.
fn splunk(block: &Json) -> Reach {
    let trigger = block.get("trigger");
    let advanced = block.get("advanced");
    let written = |key: &str| {
        trigger
            .and_then(|trigger| trigger.get(key))
            .filter(|value| !matches!(value, Json::Null))
            .map(scalar)
            .filter(|value| !value.trim().is_empty())
    };
    let set = |key: &str| {
        advanced
            .and_then(|advanced| advanced.get(key))
            .map(|value| {
                if matches!(value, Json::Null) {
                    String::new()
                } else {
                    scalar(value)
                }
            })
    };
    // Rule 2.0 writes the alert type as `when` and a search of its own as
    // `condition`; before it, `condition` and `custom_condition`.
    let (kind_key, custom_key) = if written("when").is_some() {
        ("when", "condition")
    } else {
        ("condition", "custom_condition")
    };
    // Where `key` is written, for an editor.
    let no = |key: &str, find: &str, has: String| {
        let at = key
            .strip_prefix("advanced.")
            .map_or(["trigger", key], |key| ["advanced", key]);
        Reach::no(Row::Trigger, &at, find, has)
    };

    let mut kinds: Vec<(String, String)> = Vec::new();
    match set("alert_type") {
        Some(value) => kinds.push(("advanced.alert_type".to_owned(), value)),
        None => kinds.extend(written(kind_key).map(|value| (kind_key.to_owned(), value))),
    }
    kinds.extend(set("counttype").map(|value| ("advanced.counttype".to_owned(), value)));
    if let Some((key, _)) = kinds.iter().find(|(_, kind)| kind == "custom") {
        return no(
            key,
            "custom",
            format!("the rule has `{key}: custom`, a search of its own that decides the alert"),
        );
    }
    let search = match set("alert_condition") {
        Some(value) => Some(("advanced.alert_condition", value)),
        None => written(custom_key).map(|value| (custom_key, value)),
    };
    if let Some((key, search)) = search.filter(|(_, search)| !search.trim().is_empty()) {
        return no(
            key,
            "",
            format!(
                "the rule has `{key}: {}`, a search of its own that decides the alert",
                quoted(&search)
            ),
        );
    }
    let mut comparators: Vec<(&str, String)> = Vec::new();
    match set("alert_comparator") {
        Some(value) => comparators.push(("advanced.alert_comparator", value)),
        None => comparators.extend(written("comparator").map(|value| ("comparator", value))),
    }
    comparators.extend(set("relation").map(|value| ("advanced.relation", value)));
    for (key, kind) in &kinds {
        if kind == "always" {
            continue;
        }
        if !kind.starts_with("number of ") {
            return no(key, kind, format!("the rule has `{key}: {}`", quoted(kind)));
        }
        if let Some((key, comparator)) = comparators
            .iter()
            .find(|(_, comparator)| comparator != "greater than")
        {
            return no(
                key,
                comparator,
                format!("the rule has `{key}: {}`", quoted(comparator)),
            );
        }
        if comparators.is_empty() {
            return no(
                key,
                kind,
                format!(
                    "the rule has `{key}: {}` with no `comparator`",
                    quoted(kind)
                ),
            );
        }
    }
    Reach::Every
}

fn exabeam(block: &Json) -> Reach {
    const AT: &[&str] = &["sequences"];
    let Some(Json::Array(sequences)) = block.get("sequences") else {
        return Reach::unjudged(AT, "", "the rule has no `sequences` to read".to_owned());
    };
    for (index, sequence) in sequences.iter().enumerate() {
        let index = index.to_string();
        let threshold = match sequence.get("threshold") {
            None | Some(Json::Null) => continue,
            Some(threshold) => threshold,
        };
        let text = |key: &str| threshold.get(key).and_then(Json::as_str);
        let (function, operator) = (text("function"), text("operator"));
        let written = |key: &str, value: Option<&str>| {
            format!(
                "the rule has a threshold with `{key}: {}`",
                quoted(value.unwrap_or("?"))
            )
        };
        match (function, operator) {
            (Some("value"), _) | (Some("count" | "unique_count" | "max"), Some("more_than")) => {}
            (Some("count" | "unique_count" | "max"), Some(operator)) => {
                return Reach::no(
                    Row::TooFew,
                    &["sequences", &index, "threshold", "operator"],
                    operator,
                    written("operator", Some(operator)),
                );
            }
            (Some(function @ ("min" | "sum" | "average")), _) => {
                return Reach::no(
                    Row::Statistic,
                    &["sequences", &index, "threshold", "function"],
                    function,
                    written("function", Some(function)),
                );
            }
            _ => {
                let at = ["sequences", &index, "threshold"];
                return Reach::unjudged(&at, "", written("function", function));
            }
        }
    }
    Reach::Every
}

fn datadog_rule(block: &Json) -> Reach {
    let detection = block.get("detection");
    let method = match detection.and_then(|detection| detection.get("method")) {
        None | Some(Json::Null) => "threshold".to_owned(),
        Some(method) => scalar(method),
    };
    let written = format!("the rule has `detection.method: {}`", quoted(&method));
    match method.as_str() {
        "new_value" | "anomaly" | "impossible_travel" => {
            return Reach::no(Row::Learned, &["detection", "method"], &method, written);
        }
        "threshold" | "sequence" | "third_party" => {}
        _ => return Reach::unjudged(&["detection", "method"], &method, written),
    }
    if let Some(Json::Array(queries)) = block.get("queries") {
        for (index, query) in queries.iter().enumerate() {
            if let Some(sum) = query.get("sum").filter(|sum| !matches!(sum, Json::Null)) {
                let sum = scalar(sum);
                return Reach::no(
                    Row::Statistic,
                    &["queries", &index.to_string(), "sum"],
                    "",
                    format!("the rule has `sum: {}` on a query", quoted(&sum)),
                );
            }
        }
    }
    let list = |value: Option<&Json>| match value {
        Some(Json::Array(items)) => items.clone(),
        _ => Vec::new(),
    };
    let steps = if method == "sequence" {
        list(detection.and_then(|detection| detection.get("steps")))
    } else {
        Vec::new()
    };
    let cases = list(block.get("cases"));
    if method != "third_party" && cases.is_empty() {
        return Reach::unjudged(&["cases"], "", "the rule has no `cases` to read".to_owned());
    }
    let listed = |path: &'static [&'static str], items: Vec<Json>| {
        items
            .into_iter()
            .enumerate()
            .map(move |(index, item)| (path, index.to_string(), item))
    };
    let conditions = listed(&["detection", "steps"], steps).chain(listed(&["cases"], cases));
    for (path, index, holder) in conditions {
        let mut at = path.to_vec();
        at.push(&index);
        let text = match holder.get("condition") {
            // A third-party case takes findings, and compares nothing.
            None | Some(Json::Null) if method == "third_party" => continue,
            None | Some(Json::Null) => {
                return Reach::unjudged(
                    &at,
                    "",
                    "the rule has a case or a step with no `condition`".to_owned(),
                );
            }
            Some(text) => scalar(text),
        };
        let has = format!("the rule has `condition: {}`", quoted(&text));
        at.push("condition");
        let Ok(parsed) = datadog::parse(&text) else {
            return Reach::unjudged(&at, &text, has);
        };
        let from_below = parsed.comparisons.iter().all(|comparison| {
            matches!(comparison.op, ">" | ">=")
                && matches!(comparison.right, Operand::Number { .. })
        });
        if !from_below {
            return Reach::no(Row::TooFew, &at, &text, has);
        }
    }
    Reach::Every
}

fn graylog_rule(block: &Json) -> Reach {
    const AT: &[&str] = &["aggregation", "condition"];
    let aggregation = match block.get("aggregation") {
        None | Some(Json::Null) => return Reach::Every,
        Some(aggregation) => aggregation,
    };
    let Some(text) = aggregation.get("condition").and_then(Json::as_str) else {
        return Reach::unjudged(
            &["aggregation"],
            "",
            "the rule's `aggregation` has no `condition` to read".to_owned(),
        );
    };
    let has = format!("the rule has `aggregation.condition: {}`", quoted(text));
    let Ok(parsed) = graylog::parse_condition(text) else {
        return Reach::unjudged(AT, text, has);
    };
    let mut pending = vec![&parsed.expr];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Or(left, right) | Expr::And(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            Expr::Not(_) => return Reach::no(Row::TooFew, AT, text, has),
            Expr::Compare { op, series, .. } => {
                let function = parsed
                    .series
                    .iter()
                    .find(|one| &one.id == series)
                    .map(|one| one.function);
                if !matches!(function, Some("count" | "card" | "max")) {
                    return Reach::no(Row::Statistic, AT, text, has);
                }
                if !matches!(*op, ">" | ">=") {
                    return Reach::no(Row::TooFew, AT, text, has);
                }
            }
        }
    }
    Reach::Every
}
