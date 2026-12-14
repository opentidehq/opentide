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

/// The `queries[].from` that reads other rules' signals (the model's `SOURCES`
/// names it last).
const SIGNALS: &str = "signals";

/// A Datadog `third_party` rule (Scope, A.6).
pub const DATADOG_THIRD_PARTY: &str = "a Datadog third_party rule is built on another product's findings, \
     which a backtest does not replay (specs/backtest.md, Scope)";

/// The reason for a Datadog anomaly-style `method` (A.13), which is `None` for
/// a method that has a baseline-free estimate.
fn datadog_learned(method: &str) -> Option<String> {
    matches!(method, "anomaly" | "impossible_travel").then(|| {
        format!(
            "a Datadog {method} rule depends on a learned baseline, which only the vendor's \
             engine replays (RFC 0023 A.13)"
        )
    })
}

/// Why `block`, a rule's `platform` block, has no backtest, when the reason is
/// its kind and not its platform; `None` for a rule that has one (or whose
/// platform has none, which its own file says).
pub fn kind(platform: PlatformId, block: &Json) -> Option<Unsupported> {
    let reason = match platform {
        PlatformId::Elastic => elastic(block),
        PlatformId::Splunk => splunk(block),
        PlatformId::Datadog => datadog(block),
        PlatformId::Bitdefender
        | PlatformId::CarbonBlackCloud
        | PlatformId::Crowdstrike
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Graylog
        | PlatformId::Harfanglab
        | PlatformId::MicrosoftDefender
        | PlatformId::Sentinel
        | PlatformId::SentinelOne
        | PlatformId::Sysdig => None,
    };
    reason.map(Unsupported::Kind)
}

fn elastic(block: &Json) -> Option<String> {
    (block.get("type").and_then(Json::as_str) == Some("machine_learning"))
        .then(|| ELASTIC_MACHINE_LEARNING.to_owned())
}

fn splunk(block: &Json) -> Option<String> {
    let query = block.get("query").and_then(Json::as_str)?;
    reads_risk(query).then(|| SPLUNK_RISK.to_owned())
}

/// Whether `search` reads the Enterprise Security risk index or its data model
/// (`index=risk`, `datamodel=Risk`, `datamodel:"Risk.All_Risk"`): what a
/// finding-based detection aggregates. A name that only starts with `risk`
/// (`index=risky`) is another index.
fn reads_risk(search: &str) -> bool {
    let lower = search.to_ascii_lowercase();
    let name_char = |ch: char| ch.is_alphanumeric() || ch == '_' || ch == '-';
    [
        "index=risk",
        "index=\"risk\"",
        "datamodel=risk",
        "datamodel:risk",
        "datamodel:\"risk",
    ]
    .iter()
    .any(|pattern| {
        lower.match_indices(pattern).any(|(at, _)| {
            let before = lower.get(..at).and_then(|head| head.chars().next_back());
            let after = lower
                .get(at + pattern.len()..)
                .and_then(|tail| tail.chars().next());
            before.is_none_or(|ch| !(name_char(ch) || ch == '.'))
                && after.is_none_or(|ch| !name_char(ch))
        })
    })
}

fn datadog(block: &Json) -> Option<String> {
    let method = block
        .get("detection")
        .and_then(|detection| detection.get("method"))
        .and_then(Json::as_str);
    if method == Some("third_party") {
        return Some(DATADOG_THIRD_PARTY.to_owned());
    }
    let from_signals = block
        .get("queries")
        .and_then(Json::as_array)
        .is_some_and(|queries| {
            queries
                .iter()
                .any(|query| query.get("from").and_then(Json::as_str) == Some(SIGNALS))
        });
    if from_signals {
        return Some(DATADOG_SIGNALS.to_owned());
    }
    method.and_then(datadog_learned)
}
