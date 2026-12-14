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

use super::Unsupported;
use crate::Json;

/// An Elastic `machine_learning` rule (A.13).
pub const ELASTIC_MACHINE_LEARNING: &str = "an Elastic machine_learning rule depends on an anomaly job's state, which only the \
     vendor's engine replays (RFC 0023 A.13)";

/// A Splunk finding-based (risk) detection (Scope, A.3).
pub const SPLUNK_RISK: &str = "a Splunk finding-based (risk) detection is built on other rules' alerts, \
     which a backtest does not replay (specs/backtest.md, Scope)";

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
    reads_risk(query).then_some(SPLUNK_RISK)
}

/// The risk index and data model a finding-based detection aggregates. A
/// search is read as text, since the block has no field that says it is
/// finding-based: blanks around `=` and `:` do not matter (`index = risk`),
/// nor case, and an `IN` list counts. Not recognised, and listed in
/// `docs/internal/backtest.md`: a macro that expands to the risk index other
/// than `` `get_risk...` ``, a subsearch built from a lookup, and the index
/// named by a `eval`-built field.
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
    // `datamodel risk`, `datamodel:"risk...`, and the macros `get_risk...`.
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
    let macros = text
        .match_indices("`get_risk")
        .any(|(at, _)| boundary_before(at));
    direct || macros || index_in_list(&text)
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
