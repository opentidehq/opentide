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
use vstd::prelude::*;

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

/// A SentinelOne correlation whose sub-queries need different match counts.
pub const SENTINEL_ONE_MATCH_COUNTS: &str = "a SentinelOne correlation whose sub-queries need different matches_required is not \
     backtested: the alert model holds one count";

/// The `queries[].from` that reads other rules' signals (the model's `SOURCES`
/// names it last).
const SIGNALS: &str = "signals";

/// The reason `block` has no replay but the vendor's own engine may replay it:
/// the learned methods. `None` for every other rule. [`kind`] answers it too.
#[verus_spec(r => ensures r is Some ==> has_kinds(platform))]
pub fn native_candidate(platform: PlatformId, block: &Json) -> Option<&'static str> {
    match platform {
        PlatformId::Elastic => {
            let machine_learning = match block.get("type") {
                Some(kind) => match kind.as_str() {
                    Some(kind) => kind == "machine_learning",
                    None => false,
                },
                None => false,
            };
            if machine_learning {
                Some(ELASTIC_MACHINE_LEARNING)
            } else {
                None
            }
        }
        PlatformId::Datadog => match datadog_method(block) {
            Some(method) => {
                if method == "anomaly" {
                    Some(DATADOG_ANOMALY)
                } else if method == "impossible_travel" {
                    Some(DATADOG_IMPOSSIBLE_TRAVEL)
                } else {
                    None
                }
            }
            None => None,
        },
        _ => None,
    }
}

/// Why `block`, a rule's `platform` block, has no backtest, when the reason is
/// its kind and not its platform; `None` for a rule that has one (or whose
/// platform has none, which its own file says).
#[verus_spec(r => ensures r is Some ==> has_kinds(platform))]
pub fn kind(platform: PlatformId, block: &Json) -> Option<Unsupported> {
    let reason = match platform {
        PlatformId::Splunk => splunk(block),
        PlatformId::Datadog => datadog(block),
        _ => None,
    };
    let reason = match reason {
        Some(reason) => Some(reason),
        None => native_candidate(platform, block),
    };
    match reason {
        Some(reason) => Some(Unsupported::Kind(reason.to_owned())),
        None => None,
    }
}

// Ghost only, erased from a normal build.
verus! {

/// The platforms that have a rule kind no backtest replays.
pub open spec fn has_kinds(platform: PlatformId) -> bool {
    platform == PlatformId::Elastic || platform == PlatformId::Splunk || platform
        == PlatformId::Datadog
}

} // verus!

// proved next, #5252
#[verus_verify(external_body)]
fn splunk(block: &Json) -> Option<&'static str> {
    let query = block.get("query").and_then(Json::as_str)?;
    match opentide_spl::syntax_tree(query) {
        Some(root) => risk_in_tree(&root),
        None => risk_in_text(query),
    }
}

/// What one term of a search reads of the risk index.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Read {
    /// A glob that can match `risk` without starting with it (`*`, `r*`,
    /// `*k`): unresolved only when the search also reads risk events.
    Wildcard,
    /// A value or a macro the tree cannot resolve.
    Unresolved,
    /// The risk index or data model, by name.
    Risk,
}

/// The risk-event fields a search over risk events names, by the last segment
/// of a dotted name (`All_Risk.risk_score`) or, for the score, any name that
/// ends in `risk_score` (`calculated_risk_score`); with one of them, or a
/// `sourcetype` that matches `stash`, a bare wildcard `index` may be the risk
/// index.
const RISK_EVENT_FIELDS: [&str; 4] = [
    "risk_object",
    "risk_score",
    "risk_message",
    "risk_object_type",
];

/// What a search's syntax tree says of the risk index: `index`, `IN` and
/// `datamodel` terms are read from the tree, so a string literal or a comment
/// (`eval x="index=risk"`) is not a read. A literal `risk`, quoted or not, and
/// a glob that starts with `risk` (`risk*`) are [`SPLUNK_RISK`]; a macro whose
/// name has `risk` in it, and an `index` or `datamodel` that is not a literal,
/// are [`SPLUNK_RISK_UNRESOLVED`]. `risky` is another index. A glob that can
/// match `risk` without starting with it (`*`, `r*`, `ris*`, `*k`) is
/// unresolved only when the search also reads risk-event fields
/// ([`RISK_EVENT_FIELDS`]) or `sourcetype=stash`: a plain `index=*` rule is
/// replayed, a known hole.
fn risk_in_tree(root: &SyntaxNode) -> Option<&'static str> {
    let mut found: Option<Read> = None;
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
        found = found.max(seen);
    }
    match found? {
        Read::Risk => Some(SPLUNK_RISK),
        Read::Unresolved => Some(SPLUNK_RISK_UNRESOLVED),
        Read::Wildcard => mentions_risk_events(root).then_some(SPLUNK_RISK_UNRESOLVED),
    }
}

/// Whether `name` is a risk-event field: its last dotted segment is one of
/// [`RISK_EVENT_FIELDS`], or it ends in `risk_score`.
fn is_risk_event_field(name: &str) -> bool {
    let name = unquoted(name).to_ascii_lowercase();
    let last = name.rsplit('.').next().unwrap_or_default();
    RISK_EVENT_FIELDS.contains(&last) || name.ends_with("risk_score")
}

/// Whether `value`, a name or glob of `sourcetype`, matches `stash` (a glob
/// needs a literal character: `sourcetype=*` matches everything).
fn matches_stash(value: &str) -> bool {
    let value = unquoted(value);
    if value.contains(['*', '?']) {
        value.chars().any(|ch| ch != '*' && ch != '?') && glob_matches(value, "stash")
    } else {
        value.eq_ignore_ascii_case("stash")
    }
}

/// Whether the search names a risk-event field or reads `sourcetype=stash`
/// (a glob or an `IN` list that matches it too).
// unproved(pending #5394)
fn mentions_risk_events(root: &SyntaxNode) -> bool {
    root.descendants().any(|node| match node.kind() {
        K::IDENTIFIER | K::SEARCH_WORD | K::FIELD_REF => {
            is_risk_event_field(&node.text().to_string())
        }
        K::FIELD_VALUE | K::IN_CLAUSE => {
            let Some(field) = first_child(&node, K::FIELD_REF) else {
                return false;
            };
            if !unquoted(&field.text().to_string()).eq_ignore_ascii_case("sourcetype") {
                return false;
            }
            node.children()
                .filter(|child| matches!(child.kind(), K::FIELD_VALUE_RHS | K::VALUE_LIST))
                .flat_map(|values| values.children())
                .any(|item| {
                    // `TERM(stash)` and `CASE(stash)` are the value they hold.
                    let held = first_child(&item, K::TERM_TEXT);
                    let value = held.as_ref().unwrap_or(&item);
                    matches_stash(&value.text().to_string())
                })
        }
        _ => false,
    })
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

/// Whether the glob `pattern` (`*` any run, `?` any one character) matches
/// `text`, any case.
fn glob_matches(pattern: &str, text: &str) -> bool {
    let pattern: Vec<char> = pattern.to_lowercase().chars().collect();
    let text: Vec<char> = text.to_lowercase().chars().collect();
    // `reach[j]`: the pattern so far matches the first `j` characters of text.
    let mut reach = vec![false; text.len() + 1];
    reach[0] = true;
    for &p in &pattern {
        let mut next = vec![false; text.len() + 1];
        if p == '*' {
            let mut open = false;
            for j in 0..=text.len() {
                open |= reach[j];
                next[j] = open;
            }
        } else {
            for j in 0..text.len() {
                next[j + 1] = reach[j] && (p == '?' || p == text[j]);
            }
        }
        reach = next;
    }
    reach[text.len()]
}

/// A name or glob, quoted or not, as the value of `index`: the risk index, a
/// glob that matches `risk` and has a literal character in it (`risk*`,
/// `ri*k`, `?isk`, `r*`), a glob with none (`*`, `??`), or neither. A glob
/// that matches `risk` is the risk index however else it matches: the price
/// is that `index=r*` meant for `router` is refused, which is the safe side of
/// replaying a risk read. A bare `*` is the narrow net's: it matches every
/// index.
fn named_index(text: &str) -> Option<Read> {
    let text = unquoted(text);
    if !text.contains(['*', '?']) {
        return is_risk(text).then_some(Read::Risk);
    }
    if !glob_matches(text, "risk") {
        return None;
    }
    if text.chars().any(|ch| ch != '*' && ch != '?') {
        Some(Read::Risk)
    } else {
        Some(Read::Wildcard)
    }
}

/// What one value of `index` reads: a literal name, a glob, or a value that
/// is not one.
fn index_value(value: &SyntaxNode) -> Option<Read> {
    match value.kind() {
        K::IDENTIFIER => {
            // A token (`$idx$`), a template or a dynamic name is not a name.
            if value.first_token()?.kind() == K::IDENT {
                named_index(&value.text().to_string())
            } else {
                Some(Read::Unresolved)
            }
        }
        // A number (`index=123`) is a name too: an index may be all digits.
        K::NUMBER | K::SEARCH_WORD | K::STR | K::GLOB => {
            let text = value.text().to_string();
            if text.contains('$') {
                // A token (`$idx$`) is filled in when the search runs.
                Some(Read::Unresolved)
            } else {
                named_index(&text)
            }
        }
        K::VALUE_LIST => values(value),
        // A macro is the macro rule's; its value is not a literal either.
        _ => Some(Read::Unresolved),
    }
}

/// The reads of each value a node holds, the strongest.
fn values(parent: &SyntaxNode) -> Option<Read> {
    parent
        .children()
        .filter_map(|child| index_value(&child))
        .max()
}

fn first_child(node: &SyntaxNode, kind: K) -> Option<SyntaxNode> {
    node.children().find(|child| child.kind() == kind)
}

/// Whether `field` names the field `index`.
fn names_index(field: &SyntaxNode) -> bool {
    unquoted(&field.text().to_string()).eq_ignore_ascii_case("index")
}

/// `index=risk`: the field, then its value.
fn field_value(node: &SyntaxNode) -> Option<Read> {
    if !names_index(&first_child(node, K::FIELD_REF)?) {
        return None;
    }
    values(&first_child(node, K::FIELD_VALUE_RHS)?)
}

/// `index IN (a, risk)`.
fn in_clause(node: &SyntaxNode) -> Option<Read> {
    if !names_index(&first_child(node, K::FIELD_REF)?) {
        return None;
    }
    index_value(&first_child(node, K::VALUE_LIST)?)
}

/// `| metadata type=hosts index=risk`: the name, then the value.
fn command_option(node: &SyntaxNode) -> Option<Read> {
    let mut children = node.children();
    if !names_index(&children.next()?) {
        return None;
    }
    children.filter_map(|value| index_value(&value)).max()
}

/// `| eval index="risk"`: an index built by `eval` is not a literal.
fn assignment(node: &SyntaxNode) -> Option<Read> {
    let name = node.children().next()?;
    let name = unquoted(&name.text().to_string()).to_ascii_lowercase();
    matches!(name.as_str(), "index" | "datamodel").then_some(Read::Unresolved)
}

/// A macro whose name has `risk` in it may expand to the risk index.
fn macro_call(node: &SyntaxNode) -> Option<Read> {
    let text = node.text().to_string();
    let name = text.trim_matches('`').split('(').next().unwrap_or_default();
    name.to_ascii_lowercase()
        .contains("risk")
        .then_some(Read::Unresolved)
}

/// `| datamodel Risk All_Risk search`, `| pivot Risk ...`, `| from
/// datamodel:Risk.All_Risk`, `| from datamodel Risk.All_Risk`.
fn catalog_command(node: &SyntaxNode) -> Option<Read> {
    let name = first_child(node, K::CATALOG_COMMAND_NAME)?
        .text()
        .to_string()
        .to_ascii_lowercase();
    let arguments = first_child(node, K::ARGUMENT_LIST)?;
    // `datamodel = Risk` with blanks around `=` is an option of the command:
    // its name and value, as `datamodel=Risk`.
    let words: Vec<String> = arguments
        .children()
        .map(|argument| {
            let parts: Vec<SyntaxNode> = argument.children().collect();
            // The pattern needs two parts at least: an option with fewer (never
            // produced by the grammar) is kept as written, not as `name=name`.
            match (argument.kind(), parts.as_slice()) {
                (K::COMMAND_OPTION, [name, .., value]) => {
                    format!("{}={}", name.text(), value.text())
                }
                _ => argument.text().to_string(),
            }
        })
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
        if unquoted(model).starts_with('`') || model.starts_with('$') {
            Some(Read::Unresolved)
        } else {
            is_risk_model(model).then_some(Read::Risk)
        }
    })
}

/// `| tstats count from datamodel=Risk.All_Risk`: the name that follows
/// `datamodel`, a literal, or a macro or a token the tree cannot read.
fn tstats_datamodel(node: &SyntaxNode) -> Option<Read> {
    let mut after = false;
    for element in node.children_with_tokens() {
        if let Some(token) = element.as_token() {
            if token.kind() == K::DATAMODEL_KW {
                after = true;
            } else if after && token.kind() == K::MACRO_TOKEN {
                return Some(Read::Unresolved);
            }
            continue;
        }
        let child = element.as_node()?;
        if after {
            return match child.kind() {
                K::IDENTIFIER | K::STR => {
                    let text = child.text().to_string();
                    if text.contains('$') || unquoted(&text).starts_with('`') {
                        Some(Read::Unresolved)
                    } else {
                        is_risk_model(&text).then_some(Read::Risk)
                    }
                }
                _ => Some(Read::Unresolved),
            };
        }
    }
    None
}

/// A subsearch that returns the field `index` (`| fields index`, `| table
/// index`): the index it builds is not a literal.
fn subsearch_field(node: &SyntaxNode) -> Option<Read> {
    let inside = node
        .ancestors()
        .any(|ancestor| ancestor.kind() == K::SUBSEARCH);
    (inside && node.children().any(|field| names_index(&field))).then_some(Read::Unresolved)
}

/// A search that does not parse has no tree to read, so its text is: the
/// risk index or data model as [`reads_risk`] finds them (a string or a
/// comment can match here, the safe side), a macro with `risk` in its name,
/// or an `index` or `datamodel` set to a subsearch, a token or a macro.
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
    let built = [
        "index=[",
        "index=$",
        "index=`",
        "datamodel=[",
        "datamodel=$",
        "datamodel=`",
    ]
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

// proved next, #5252
#[verus_verify(external_body)]
fn datadog_method(block: &Json) -> Option<&str> {
    block
        .get("detection")
        .and_then(|detection| detection.get("method"))
        .and_then(Json::as_str)
}

// proved next, #5252
#[verus_verify(external_body)]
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_index_list_names_risk_at_a_word_boundary() {
        for (text, expected) in [
            ("index in(risk)", true),
            ("| where index in(main, risk)", true),
            ("(index in(\"risk\"))", true),
            ("x.index in(risk)", false),
            ("x-index in(risk)", false),
            ("x_index in(risk)", false),
            ("xindex in(risk)", false),
            ("| where index in(main, other)", false),
        ] {
            assert_eq!(index_in_list(text), expected, "{text}");
        }
    }

    #[test]
    fn a_risk_read_in_text_is_one_at_a_word_boundary() {
        for (text, expected) in [
            ("index=risk", true),
            ("search index=risk", true),
            ("(index=risk)", true),
            ("x|index = risk", true),
            ("datamodel:risk.all_risk", true),
            ("x.index=risk", false),
            ("x-index=risk", false),
            ("x_index=risk", false),
            ("xindex=risk", false),
            ("index=risk-x", false),
            ("index=risk_x", false),
            ("index=riskx", false),
        ] {
            assert_eq!(reads_risk(text), expected, "{text}");
        }
    }

    #[test]
    fn a_glob_matches_at_each_edge() {
        for (pattern, text, expected) in [
            ("*", "risk", true),
            ("*", "", true),
            ("r*", "risk", true),
            ("*k", "risk", true),
            ("r*k", "risk", true),
            ("ris*", "risk", true),
            ("ris?", "risk", true),
            ("?isk", "risk", true),
            ("????", "risk", true),
            ("RIS*", "risk", true),
            ("risk*", "risk", true),
            ("*risk*", "risk", true),
            ("risk", "risk", true),
            ("???", "risk", false),
            ("?????", "risk", false),
            ("risk?", "risk", false),
            ("risks*", "risk", false),
            ("ma*", "risk", false),
            ("*x", "risk", false),
            ("", "risk", false),
            ("", "", true),
            ("é*", "éé", true),
            ("?", "é", true),
            ("??", "é", false),
            ("*東*", "risk", false),
        ] {
            assert_eq!(
                glob_matches(pattern, text),
                expected,
                "{pattern:?} {text:?}"
            );
        }
    }

    #[test]
    fn a_name_is_risk_a_glob_of_it_or_neither() {
        for (text, expected) in [
            ("risk", Some(Read::Risk)),
            ("\"RISK\"", Some(Read::Risk)),
            ("risk*", Some(Read::Risk)),
            ("ris*", Some(Read::Risk)),
            ("?isk", Some(Read::Risk)),
            ("ri*k", Some(Read::Risk)),
            ("ri?k", Some(Read::Risk)),
            ("*isk", Some(Read::Risk)),
            ("r*", Some(Read::Risk)),
            ("\"r*\"", Some(Read::Risk)),
            ("*", Some(Read::Wildcard)),
            ("????", Some(Read::Wildcard)),
            ("*?*", Some(Read::Wildcard)),
            ("risk?", None),
            ("??", None),
            ("r??", None),
            ("risky", None),
            ("riskless", None),
            ("ma*", None),
            ("é*", None),
            ("", None),
        ] {
            assert_eq!(named_index(text), expected, "{text:?}");
        }
    }
}
