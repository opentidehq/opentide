//! `--format sarif`: SARIF 2.1.0, one result on the file of each rule that has
//! a result at level `info` or above, so that the breach shows on the diff
//! (`error` -> `error`, `warning` -> `warning`, `info` -> `note`).
//!
//! The rule id is the status (`backtest/no_data`, `backtest/unreachable`, …),
//! and for an `over` result the first limit it breached (`backtest/daily_mean`,
//! `backtest/daily_peak`, `backtest/max_increase`; the message names them all).
//! A result holds counts, never a grouping key: `--samples` is not here.

use std::collections::BTreeMap;

use opentide_compile::backtest::{BacktestResult, Level, Status};

use super::{Report, flat, limit_text, listed, mean_text, measured, slow_text};
use crate::commands::slow_query::{self, SlowQuery};
use crate::json::{Json, document_text};
use crate::render::report::{SARIF_SCHEMA, SARIF_VERSION, artifact_location};

/// The documentation a rule's `helpUri` points at.
const HELP_URI: &str = "https://opentide.org/docs/cli/backtest";

/// The SARIF `level` of a result level; `None` for `off`, which is not listed.
pub fn sarif_level(level: Level) -> Option<&'static str> {
    match level {
        Level::Off => None,
        Level::Info => Some("note"),
        Level::Warning => Some("warning"),
        Level::Error => Some("error"),
    }
}

/// The rule id of a result: its status, or for `over` the first limit it
/// breached.
pub fn rule_id(result: &BacktestResult) -> String {
    let name = match (result.status, result.breaches.first()) {
        (Status::Over, Some(breach)) => breach.name(),
        (status, _) => status.name(),
    };
    format!("backtest/{name}")
}

/// What a rule id means, for the driver's rule list.
// unproved(pending #5281)
fn rule_text(id: &str) -> &'static str {
    match id.strip_prefix("backtest/").unwrap_or(id) {
        "daily_mean" => "The rule raises more alerts a day on average than its budget allows.",
        "daily_peak" => "The rule raises more alerts on its busiest day than its budget allows.",
        "max_increase" => {
            "The change raises the rule's alerts a day by more than its budget allows."
        }
        "over" => "The rule is over its alert budget.",
        "would_deactivate" => "The platform would have disabled the rule: it crossed a guardrail.",
        "grandfathered" => "The rule is over budget, as it was on the base, and no worse.",
        "excepted" => "The rule is over budget and covered by an exception.",
        "incomplete" => "The count may be too low, or the window too short, to judge the rule.",
        "no_data" => "The rule's source had no events in the window: zero alerts proves nothing.",
        "unreachable" => "The tenant could not be queried.",
        "unsupported" => "opentide cannot backtest this platform or rule type.",
        "skipped" => "Nothing to measure.",
        slow_query::CODE => "The platform says the query ran longer than `max_runtime`.",
        "within" => "The rule is within its alert budget.",
        _ => "A backtest result.",
    }
}

/// The message of one result: counts and limits, no row.
fn message(report: &Report, result: &BacktestResult) -> String {
    let measurement = &result.measurement;
    let mut text = format!(
        "{} on {}: {}",
        flat(&result.rule.name),
        flat(&result.tenant),
        result.status.name()
    );
    if measured(measurement) {
        let at_least = if measurement.is_lower_bound() {
            "at least "
        } else {
            ""
        };
        text.push_str(&format!(
            ", {at_least}{} alerts a day on average",
            mean_text(measurement.daily_mean())
        ));
        if let Some(peak) = measurement.peak() {
            text.push_str(&format!(", {at_least}{} on {}", peak.alerts, peak.date));
        }
        text.push_str(&format!(
            " (budget {} / {})",
            limit_text(result.budget.daily_mean),
            result.budget.daily_peak
        ));
    }
    let breaches: Vec<&str> = result.breaches.iter().map(|breach| breach.name()).collect();
    if !breaches.is_empty() {
        text.push_str(&format!("; over {}", breaches.join(", ")));
    }
    if let Some(fidelity) = measurement.fidelity {
        text.push_str(&format!("; {}", fidelity.name()));
    }
    if let Some(cause) = &result.cause {
        text.push_str(&format!("; not measured: {}", flat(cause)));
    }
    text.push_str(&format!(
        "; window {} to {}",
        report.window.from, report.window.to
    ));
    text
}

/// The result of a slow query, whose rule is the driver's `index`-th.
// unproved(pending #5281)
fn slow(lint: &SlowQuery, index: usize) -> Json {
    let entry = &lint.finding.entry;
    let severity = lint.finding.severity();
    let uuid = entry.uuid.as_deref().unwrap_or_default();
    let fingerprint = opentide_core::text::sha256_hex(
        format!("{uuid}\u{1f}{}\u{1f}{}", lint.tenant, entry.code).as_bytes(),
    );
    let mut result = vec![
        ("ruleId", Json::str(&entry.code)),
        ("ruleIndex", Json::from(index)),
        (
            "level",
            Json::str(match severity {
                "error" | "warning" => severity,
                _ => "note",
            }),
        ),
        (
            "message",
            Json::object([(
                "text",
                Json::str(format!(
                    "{} on {}: {}",
                    flat(&lint.name),
                    flat(&lint.tenant),
                    slow_text(lint)
                )),
            )]),
        ),
        (
            "locations",
            Json::Array(vec![Json::object([(
                "physicalLocation",
                Json::object([
                    ("artifactLocation", artifact_location(&entry.path)),
                    (
                        "region",
                        Json::object([("startLine", Json::from(entry.line.unwrap_or(1)))]),
                    ),
                ]),
            )])]),
        ),
        (
            "partialFingerprints",
            Json::object([("opentide/backtest/v1", Json::str(fingerprint))]),
        ),
    ];
    if severity == "advisory" {
        // SARIF has no such level: the property tells it from a note.
        let level = Json::object([("opentide.level", Json::str(severity))]);
        result.push(("properties", level));
    }
    Json::object(result)
}

/// The log, as text.
pub fn render(report: &Report, results: &[BacktestResult], lints: &[SlowQuery]) -> String {
    document_text(&document(report, results, lints), true)
}

/// The SARIF log.
// unproved(pending #5281)
pub fn document(report: &Report, results: &[BacktestResult], lints: &[SlowQuery]) -> Json {
    let listed: Vec<(&BacktestResult, &'static str)> = results
        .iter()
        .filter(|result| listed(result))
        .filter_map(|result| sarif_level(result.level).map(|level| (result, level)))
        .collect();
    let ids: BTreeMap<String, usize> = {
        let mut ids: Vec<String> = listed.iter().map(|(result, _)| rule_id(result)).collect();
        ids.extend(lints.first().map(|_| slow_query::CODE.to_owned()));
        ids.sort();
        ids.dedup();
        ids.into_iter()
            .enumerate()
            .map(|(index, id)| (id, index))
            .collect()
    };
    let rules: Vec<Json> = ids
        .keys()
        .map(|id| {
            Json::object([
                ("id", Json::str(id)),
                (
                    "shortDescription",
                    Json::object([("text", Json::str(rule_text(id)))]),
                ),
                ("helpUri", Json::str(HELP_URI)),
            ])
        })
        .collect();
    let mut items: Vec<Json> = listed
        .iter()
        .map(|(result, level)| {
            let id = rule_id(result);
            let fingerprint = opentide_core::text::sha256_hex(
                format!(
                    "{}\u{1f}{}\u{1f}{}",
                    result.rule.uuid,
                    result.tenant,
                    result.status.name()
                )
                .as_bytes(),
            );
            Json::object([
                ("ruleId", Json::str(&id)),
                ("ruleIndex", Json::Int(i64::try_from(ids[&id]).unwrap_or(0))),
                ("level", Json::str(*level)),
                (
                    "message",
                    Json::object([("text", Json::str(message(report, result)))]),
                ),
                (
                    "locations",
                    Json::Array(vec![Json::object([(
                        "physicalLocation",
                        Json::object([
                            ("artifactLocation", artifact_location(&result.rule.path)),
                            ("region", Json::object([("startLine", Json::Int(1))])),
                        ]),
                    )])]),
                ),
                (
                    "partialFingerprints",
                    Json::object([("opentide/backtest/v1", Json::str(fingerprint))]),
                ),
            ])
        })
        .collect();
    items.extend(lints.iter().map(|lint| slow(lint, ids[slow_query::CODE])));
    Json::object([
        ("$schema", Json::str(SARIF_SCHEMA)),
        ("version", Json::str(SARIF_VERSION)),
        (
            "runs",
            Json::Array(vec![Json::object([
                (
                    "tool",
                    Json::object([(
                        "driver",
                        Json::object([
                            ("name", Json::str("opentide")),
                            ("version", Json::str(&report.version)),
                            ("informationUri", Json::str(HELP_URI)),
                            ("rules", Json::Array(rules)),
                        ]),
                    )]),
                ),
                (
                    "automationDetails",
                    Json::object([("id", Json::str("opentide/backtest/"))]),
                ),
                ("columnKind", Json::str("unicodeCodePoints")),
                ("results", Json::Array(items)),
            ])]),
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_compile::backtest::Breach;

    #[test]
    fn a_level_maps_to_the_sarif_level_and_off_to_none() {
        assert_eq!(sarif_level(Level::Error), Some("error"));
        assert_eq!(sarif_level(Level::Warning), Some("warning"));
        assert_eq!(sarif_level(Level::Info), Some("note"));
        assert_eq!(sarif_level(Level::Off), None);
    }

    #[test]
    fn every_rule_id_a_result_can_have_has_a_text() {
        for status in Status::ALL.iter().copied() {
            assert_ne!(
                rule_text(&format!("backtest/{}", status.name())),
                "A backtest result.",
                "{status:?}"
            );
        }
        for breach in Breach::ALL.iter().copied() {
            assert_ne!(
                rule_text(&format!("backtest/{}", breach.name())),
                "A backtest result."
            );
        }
        assert_eq!(rule_text("backtest/nothing"), "A backtest result.");
    }
}
