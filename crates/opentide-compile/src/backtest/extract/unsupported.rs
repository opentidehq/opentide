//! The rules and methods no backtest replays, in one place (`specs/backtest.md`,
//! Scope and Platforms; RFC 0023 section 3 and Appendix A.12 and A.13): they are
//! reported `unsupported` with a reason, never a fake pass.
//!
//! [`kind`] reads a block and no tenant, and does no I/O. [`super::extract`]
//! calls it before it dispatches to a platform's file, so no platform's file
//! decides what it cannot replay. A platform with no backtest at all
//! (HarfangLab, Sysdig, Bitdefender) is not here: its file answers
//! [`Unsupported::Platform`].
//!
//! The reason strings are the stable names `--plan` and `--json` print. They are
//! listed in `docs/internal/backtest.md`; a test holds each of them, so a
//! rewording is a change to that table.
//!
//! The learned methods (Elastic `machine_learning`, Datadog `anomaly` and
//! `impossible_travel`) are `native` where the vendor's engine replays them
//! (#3650 for Elastic's rule preview, 11b; the historical job under
//! `native_jobs` for Datadog, 11j). [`native_candidate`] names them, sharing the
//! predicate with [`kind`], so the planner can go native for exactly these and
//! otherwise report the same reason.

use opentide_schema::platforms::PlatformId;

use opentide_spl::{SyntaxKind as K, SyntaxNode};

use super::Unsupported;
use crate::Json;

/// An Elastic `machine_learning` rule (A.13).
pub const ELASTIC_MACHINE_LEARNING: &str = "an Elastic machine_learning rule depends on an anomaly job's state, which only the \
     vendor's engine replays (RFC 0023 A.13)";

/// A Splunk finding-based (risk) detection (Scope, A.3).
pub const SPLUNK_RISK: &str = "a Splunk finding-based (risk) detection is built on other rules' alerts, \
     which a backtest does not replay (specs/backtest.md, Scope)";

/// A Splunk search that may read the risk index in a way the syntax tree cannot
/// resolve: a macro whose name has `risk` in it, an `index` or `datamodel`
/// that is not a literal (a token, a macro, a subsearch, an `eval`), or a
/// search that does not parse. The safe side: not backtested, never a count.
pub const SPLUNK_RISK_UNRESOLVED: &str = "splunk_risk_unresolved: a Splunk search may read the risk index through a macro or a value \
     that cannot be resolved offline, so it is not backtested (specs/backtest.md, Scope)";

/// A Datadog rule with a `from: signals` query (Scope, A.6).
pub const DATADOG_SIGNALS: &str = "a Datadog rule with a from: signals query is built on other rules' signals, \
     which a backtest does not replay (specs/backtest.md, Scope)";

/// A Datadog `third_party` rule (Scope, A.6).
pub const DATADOG_THIRD_PARTY: &str = "a Datadog third_party rule is built on another product's findings, \
     which a backtest does not replay (specs/backtest.md, Scope)";

/// A Datadog `anomaly` rule (A.13).
pub const DATADOG_ANOMALY: &str = "a Datadog anomaly rule depends on a learned baseline, which only the vendor's engine \
     replays (RFC 0023 A.13)";

/// A Datadog `impossible_travel` rule (A.13).
pub const DATADOG_IMPOSSIBLE_TRAVEL: &str = "a Datadog impossible_travel rule depends on a learned baseline, which only the vendor's \
     engine replays (RFC 0023 A.13)";

/// A Datadog scheduled rule in a zone other than UTC: its runs follow the
/// zone's daylight saving time, which the workspace has no time-zone database to
/// read (opentide#3710, zone-aware schedules, lifts it).
pub const DATADOG_SCHEDULE_ZONE: &str = "a Datadog scheduled rule in a time zone other than UTC is not backtested: its runs follow \
     the zone's daylight saving time";

/// A SentinelOne correlation whose sub-queries need different match counts.
pub const SENTINEL_ONE_MATCH_COUNTS: &str = "a SentinelOne correlation whose sub-queries need different matches_required is not \
     backtested: the alert model holds one count";

/// The `queries[].from` that reads other rules' signals (the model's `SOURCES`
/// names it last).
const SIGNALS: &str = "signals";

/// The reason `block` has no replay but the vendor's own engine may replay it:
/// the learned methods. `None` for every other rule. [`kind`] answers it too.
pub fn native_candidate(platform: PlatformId, block: &Json) -> Option<&'static str> {
    match platform {
        PlatformId::Elastic => (block.get("type").and_then(Json::as_str)
            == Some("machine_learning"))
        .then_some(ELASTIC_MACHINE_LEARNING),
        PlatformId::Datadog => match datadog_method(block) {
            Some("anomaly") => Some(DATADOG_ANOMALY),
            Some("impossible_travel") => Some(DATADOG_IMPOSSIBLE_TRAVEL),
            _ => None,
        },
        _ => None,
    }
}

/// Why `block`, a rule's `platform` block, has no backtest, when the reason is
/// its kind and not its platform; `None` for a rule that has one (or whose
/// platform has none, which its own file says).
pub fn kind(platform: PlatformId, block: &Json) -> Option<Unsupported> {
    let reason = match platform {
        PlatformId::Splunk => splunk(block).map(str::to_owned),
        PlatformId::Datadog => datadog(block).map(str::to_owned),
        _ => None,
    };
    reason
        .or_else(|| native_candidate(platform, block).map(str::to_owned))
        .map(Unsupported::Kind)
}

fn splunk(block: &Json) -> Option<&'static str> {
    let query = block.get("query").and_then(Json::as_str)?;
    match opentide_spl::syntax_tree(query) {
        Some(root) => risk_in_tree(&root),
        None => risk_in_text(query),
    }
}

/// What a search's syntax tree says of the risk index: `index`, `IN` and
/// `datamodel` terms are read from the tree, so a string literal or a comment
/// (`eval x="index=risk"`) is not a read. A literal `risk` is
/// [`SPLUNK_RISK`]; a macro whose name has `risk` in it, and an `index` or
/// `datamodel` that is not a literal, are [`SPLUNK_RISK_UNRESOLVED`]. `risk*`
/// (a glob that starts with `risk`) reads the risk index; `risky` does not;
/// `index=*` and other globs are not read as risk, which is a known hole.
fn risk_in_tree(root: &SyntaxNode) -> Option<&'static str> {
    let mut found = None;
    for node in root.descendants() {
        let seen = match node.kind() {
            K::FIELD_VALUE => field_value(&node),
            K::IN_CLAUSE => in_clause(&node),
            K::COMMAND_OPTION => command_option(&node),
            K::ASSIGNMENT => assignment(&node),
            K::MACRO_CALL => macro_call(&node),
            K::CATALOG_COMMAND => catalog_command(&node),
            K::TSTATS_COMMAND => tstats_datamodel(&node),
            K::FIELDS_COMMAND | K::TABLE_COMMAND => subsearch_field(&node),
            _ => None,
        };
        match seen {
            Some(SPLUNK_RISK) => return Some(SPLUNK_RISK),
            Some(other) => found = Some(other),
            None => {}
        }
    }
    found
}

/// A node's text without the quotes of a string.
fn unquoted(text: &str) -> &str {
    let text = text.trim();
    text.strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .unwrap_or(text)
        .trim()
}

/// Whether `name` is the risk index or data model: `risk`, any case, alone.
fn is_risk(name: &str) -> bool {
    unquoted(name).eq_ignore_ascii_case("risk")
}

/// A data model's name, `Risk.All_Risk` or `Risk`: whether its first segment
/// is the risk data model.
fn is_risk_model(name: &str) -> bool {
    unquoted(name).split('.').next().is_some_and(is_risk)
}

/// What one value of `index` reads: a literal name, a glob, or a value that
/// is not one. `Some` only when it is risk or unresolved.
fn index_value(value: &SyntaxNode) -> Option<&'static str> {
    match value.kind() {
        K::IDENTIFIER => {
            let first = value.first_token()?;
            if first.kind() == K::IDENT || first.kind() == K::NUMBER_TOKEN {
                is_risk(&value.text().to_string()).then_some(SPLUNK_RISK)
            } else {
                // A token (`$idx$`), a template or a dynamic name.
                Some(SPLUNK_RISK_UNRESOLVED)
            }
        }
        K::SEARCH_WORD | K::STR => {
            let text = value.text().to_string();
            if text.contains('$') {
                // A token (`$idx$`) is filled in when the search runs.
                Some(SPLUNK_RISK_UNRESOLVED)
            } else {
                is_risk(&text).then_some(SPLUNK_RISK)
            }
        }
        K::GLOB => value
            .text()
            .to_string()
            .to_ascii_lowercase()
            .starts_with("risk")
            .then_some(SPLUNK_RISK),
        K::VALUE_LIST => values(value),
        // A macro is the macro rule's; its value is not a literal either.
        _ => Some(SPLUNK_RISK_UNRESOLVED),
    }
}

/// The reads of each value a node holds, the risk one first.
fn values(parent: &SyntaxNode) -> Option<&'static str> {
    let mut found = None;
    for child in parent.children() {
        match index_value(&child) {
            Some(SPLUNK_RISK) => return Some(SPLUNK_RISK),
            Some(other) => found = Some(other),
            None => {}
        }
    }
    found
}

fn first_child(node: &SyntaxNode, kind: K) -> Option<SyntaxNode> {
    node.children().find(|child| child.kind() == kind)
}

/// Whether `node` names the field `index`.
fn names_index(field: &SyntaxNode) -> bool {
    unquoted(&field.text().to_string()).eq_ignore_ascii_case("index")
}

/// `index=risk`: the field, then its value.
fn field_value(node: &SyntaxNode) -> Option<&'static str> {
    if !names_index(&first_child(node, K::FIELD_REF)?) {
        return None;
    }
    values(&first_child(node, K::FIELD_VALUE_RHS)?)
}

/// `index IN (a, risk)`.
fn in_clause(node: &SyntaxNode) -> Option<&'static str> {
    if !names_index(&first_child(node, K::FIELD_REF)?) {
        return None;
    }
    index_value(&first_child(node, K::VALUE_LIST)?)
}

/// `| metadata type=hosts index=risk`: the name, then the value.
fn command_option(node: &SyntaxNode) -> Option<&'static str> {
    let mut children = node.children();
    if !names_index(&children.next()?) {
        return None;
    }
    let mut found = None;
    for value in children {
        match index_value(&value) {
            Some(SPLUNK_RISK) => return Some(SPLUNK_RISK),
            Some(other) => found = Some(other),
            None => {}
        }
    }
    found
}

/// `| eval index="risk"`: an index built by `eval` is not a literal.
fn assignment(node: &SyntaxNode) -> Option<&'static str> {
    let name = node.children().next()?;
    let name = unquoted(&name.text().to_string()).to_ascii_lowercase();
    matches!(name.as_str(), "index" | "datamodel").then_some(SPLUNK_RISK_UNRESOLVED)
}

/// A macro whose name has `risk` in it may expand to the risk index.
fn macro_call(node: &SyntaxNode) -> Option<&'static str> {
    let text = node.text().to_string();
    let name = text.trim_matches('`').split('(').next().unwrap_or_default();
    name.to_ascii_lowercase()
        .contains("risk")
        .then_some(SPLUNK_RISK_UNRESOLVED)
}

/// `| datamodel Risk All_Risk search`, `| pivot Risk ...`, `| from
/// datamodel:Risk.All_Risk`, `| from datamodel Risk.All_Risk`.
fn catalog_command(node: &SyntaxNode) -> Option<&'static str> {
    let name = first_child(node, K::CATALOG_COMMAND_NAME)?
        .text()
        .to_string()
        .to_ascii_lowercase();
    let arguments = first_child(node, K::ARGUMENT_LIST)?;
    let words: Vec<String> = arguments
        .children()
        .map(|argument| argument.text().to_string())
        .collect();
    let model = match name.as_str() {
        "datamodel" | "pivot" => words.first().map(String::as_str),
        "from" => {
            let mut model = None;
            let mut expecting = false;
            for word in &words {
                let lower = word.to_ascii_lowercase();
                if expecting && lower != ":" && lower != "=" {
                    model = Some(word.as_str());
                    expecting = false;
                } else if let Some(rest) = lower
                    .strip_prefix("datamodel:")
                    .or_else(|| lower.strip_prefix("datamodel="))
                {
                    if rest.is_empty() {
                        expecting = true;
                    } else {
                        model = Some(word.get(word.len() - rest.len()..).unwrap_or_default());
                    }
                } else if lower == "datamodel" {
                    expecting = true;
                }
            }
            model
        }
        _ => None,
    };
    model.and_then(|model| {
        // The data model's name is a literal here: a macro or a token stands
        // for one the tree cannot read.
        if model.starts_with('`') || model.starts_with('$') {
            Some(SPLUNK_RISK_UNRESOLVED)
        } else {
            is_risk_model(model).then_some(SPLUNK_RISK)
        }
    })
}

/// `| tstats count from datamodel=Risk.All_Risk`.
fn tstats_datamodel(node: &SyntaxNode) -> Option<&'static str> {
    let mut after = false;
    for element in node.children_with_tokens() {
        if let Some(token) = element.as_token() {
            if token.kind() == K::DATAMODEL_KW {
                after = true;
            }
            continue;
        }
        let child = element.as_node()?;
        if after {
            return match child.kind() {
                K::IDENTIFIER | K::STR => {
                    is_risk_model(&child.text().to_string()).then_some(SPLUNK_RISK)
                }
                _ => Some(SPLUNK_RISK_UNRESOLVED),
            };
        }
    }
    None
}

/// A subsearch that returns the field `index` (`| fields index`, `| table
/// index`): the index it builds is not a literal.
fn subsearch_field(node: &SyntaxNode) -> Option<&'static str> {
    let inside = node
        .ancestors()
        .any(|ancestor| ancestor.kind() == K::SUBSEARCH);
    (inside && node.children().any(|field| names_index(&field))).then_some(SPLUNK_RISK_UNRESOLVED)
}

/// A search that does not parse has no tree to read, so its text is: the
/// risk index or data model as [`reads_risk`] finds them (a string or a
/// comment can match here, the safe side), a macro with `risk` in its name,
/// or an `index` or `datamodel` set to a subsearch or a token.
fn risk_in_text(search: &str) -> Option<&'static str> {
    if reads_risk(search) {
        return Some(SPLUNK_RISK);
    }
    let text = squeeze(search);
    let macro_with_risk = text
        .split('`')
        .skip(1)
        .step_by(2)
        .any(|name| name.split('(').next().unwrap_or_default().contains("risk"));
    let built = ["index=[", "index=$", "datamodel=[", "datamodel=$"]
        .iter()
        .any(|pattern| text.contains(pattern));
    (macro_with_risk || built).then_some(SPLUNK_RISK_UNRESOLVED)
}

/// The risk index and data model a finding-based detection aggregates, read
/// from the text of a search that does not parse: blanks around `=` and `:`
/// do not matter (`index = risk`), nor case, and an `IN` list counts.
fn reads_risk(search: &str) -> bool {
    let text = squeeze(search);
    let name_char = |ch: char| ch.is_alphanumeric() || ch == '_' || ch == '-';
    let boundary_before = |at: usize| {
        text.get(..at)
            .and_then(|head| head.chars().next_back())
            .is_none_or(|ch| !(name_char(ch) || ch == '.'))
    };
    let after = |at: usize| text.get(at..).and_then(|tail| tail.chars().next());
    // `index=risk`, `index="risk"`, `datamodel=risk`, `datamodel:risk`,
    // `datamodel risk`, `datamodel:"risk...`.
    let direct = [
        "index=risk",
        "index=\"risk\"",
        "datamodel=risk",
        "datamodel:risk",
        "datamodel risk",
        "datamodel:\"risk",
        "datamodel=\"risk",
    ]
    .iter()
    .any(|pattern| {
        text.match_indices(pattern).any(|(at, _)| {
            boundary_before(at) && after(at + pattern.len()).is_none_or(|ch| !name_char(ch))
        })
    });
    direct || index_in_list(&text)
}

/// `index in (a, risk)`: a list that names the risk index.
fn index_in_list(text: &str) -> bool {
    text.match_indices("index in(").any(|(at, pattern)| {
        let before = text
            .get(..at)
            .and_then(|head| head.chars().next_back())
            .is_none_or(|ch| !(ch.is_alphanumeric() || ch == '_' || ch == '-' || ch == '.'));
        before
            && text
                .get(at + pattern.len()..)
                .and_then(|tail| tail.split(')').next())
                .is_some_and(|list| {
                    list.split(',')
                        .any(|name| name.trim().trim_matches('"') == "risk")
                })
    })
}

/// `search` lower-cased, runs of blanks as one space, and no blank around `=`
/// or `:` or between `in` and `(`: `INDEX  =  Risk` is `index=risk`, `IN (` is
/// `in(`.
fn squeeze(search: &str) -> String {
    let lower = search.to_lowercase();
    let mut text = lower.split_whitespace().collect::<Vec<_>>().join(" ");
    for (from, to) in [
        (" =", "="),
        ("= ", "="),
        (" :", ":"),
        (": ", ":"),
        (" in (", " in("),
    ] {
        while text.contains(from) {
            text = text.replace(from, to);
        }
    }
    text
}

fn datadog_method(block: &Json) -> Option<&str> {
    block
        .get("detection")
        .and_then(|detection| detection.get("method"))
        .and_then(Json::as_str)
}

fn datadog(block: &Json) -> Option<&'static str> {
    if datadog_method(block) == Some("third_party") {
        return Some(DATADOG_THIRD_PARTY);
    }
    block
        .get("queries")
        .and_then(Json::as_array)
        .is_some_and(|queries| {
            queries
                .iter()
                .any(|query| query.get("from").and_then(Json::as_str) == Some(SIGNALS))
        })
        .then_some(DATADOG_SIGNALS)
}
