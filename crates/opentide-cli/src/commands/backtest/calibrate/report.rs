//! The report of a calibration: the `--json` document, the table and the
//! Markdown. Counts only: no entity, no row, no vendor text.
//!
//! `data.calibration[]` is one entry per platform and fidelity (`platform`,
//! `fidelity`, `rules`, `ratio`, `median_abs_error`, `p90_abs_error`,
//! `furthest[]`, and `real_zero_rules` and `indicative`); `data.rules[]` is
//! every rule on every tenant that was measured, compared or not;
//! `data.excluded[]` is what was left out and why. Errors and the ratio are
//! fractions rounded to four decimals (`0.1` is 10%).

use std::fmt::Write as _;
use std::path::Path;

use opentide_compile::backtest::RuleRef;

use super::stats::{ENOUGH_RULES, Summary};
use super::{Calibration, Excluded, Outcome, Row};
use crate::commands::result::ExitCode;
use crate::commands::{Block, Report};
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::text::Text;

use super::super::render::Format;
use super::super::{Args, COMMAND, Context, Request};

/// The sentence a report of too few rules carries.
pub const INDICATIVE: &str = "fewer than 20 rules: indicative only";

/// `value` as a JSON number rounded to four decimals.
fn number(value: f64) -> Json {
    Json::Float((value * 10_000.0).round() / 10_000.0)
}

fn count(value: usize) -> Json {
    Json::Int(i64::try_from(value).unwrap_or(i64::MAX))
}

fn rule_json(rule: &RuleRef) -> Json {
    Json::object([
        ("uuid", Json::str(&rule.uuid)),
        ("name", Json::str(&rule.name)),
        ("path", Json::str(&rule.path)),
    ])
}

fn optional(value: Option<u64>) -> Json {
    value.map_or(Json::Null, |value| {
        Json::Int(i64::try_from(value).unwrap_or(i64::MAX))
    })
}

fn row_json(row: &Row) -> Json {
    let error = match (row.backtest, row.real) {
        (Some(backtest), Some(real)) => number(super::stats::abs_error(backtest, real)),
        _ => Json::Null,
    };
    Json::object([
        ("rule", rule_json(&row.rule)),
        ("platform", Json::str(row.platform.as_str())),
        ("tenant", Json::str(&row.tenant)),
        ("status", Json::str(row.outcome.name())),
        (
            "fidelity",
            row.fidelity
                .map_or(Json::Null, |value| Json::str(value.name())),
        ),
        ("backtest", optional(row.backtest)),
        ("real", optional(row.real)),
        ("error", error),
        ("cause", row.cause.as_deref().map_or(Json::Null, Json::str)),
    ])
}

fn excluded_json(excluded: &Excluded) -> Json {
    Json::object([
        ("rule", rule_json(&excluded.rule)),
        (
            "platform",
            excluded
                .platform
                .map_or(Json::Null, |platform| Json::str(platform.as_str())),
        ),
        (
            "tenant",
            excluded.tenant.as_deref().map_or(Json::Null, Json::str),
        ),
        ("reason", Json::str(excluded.reason.name())),
    ])
}

fn group_json(platform: &str, fidelity: &str, summary: &Summary) -> Json {
    let furthest = summary
        .furthest
        .iter()
        .map(|rule| {
            Json::object([
                ("rule", Json::str(&rule.key.0)),
                ("tenant", Json::str(&rule.key.1)),
                ("backtest", optional(Some(rule.backtest))),
                ("real", optional(Some(rule.real))),
                ("error", number(rule.error())),
            ])
        })
        .collect();
    Json::object([
        ("platform", Json::str(platform)),
        ("fidelity", Json::str(fidelity)),
        ("rules", count(summary.rules)),
        ("ratio", summary.ratio.map_or(Json::Null, number)),
        ("median_abs_error", number(summary.median)),
        ("p90_abs_error", number(summary.p90)),
        ("real_zero_rules", count(summary.real_zero)),
        (
            "real_zero",
            Json::Array(
                summary
                    .zero
                    .iter()
                    .map(|rule| {
                        Json::object([
                            ("rule", Json::str(&rule.key.0)),
                            ("tenant", Json::str(&rule.key.1)),
                            ("backtest", optional(Some(rule.backtest))),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("indicative", Json::Bool(summary.rules < ENOUGH_RULES)),
        ("furthest", Json::Array(furthest)),
    ])
}

/// The `--json` document's `data`.
pub fn document(calibration: &Calibration) -> Object {
    let groups = calibration.groups();
    let mut counts = Object::new();
    let named = [
        Outcome::Calibrated,
        Outcome::Unsupported,
        Outcome::Unreachable,
        Outcome::Incomplete,
        Outcome::NoData,
    ];
    for outcome in named {
        let n = calibration
            .rows
            .iter()
            .filter(|row| row.outcome == outcome)
            .count();
        counts.insert(outcome.name().into(), count(n));
    }
    counts.insert("excluded".into(), count(calibration.excluded.len()));
    let mut data = Object::new();
    data.insert("window".into(), calibration.window.to_json());
    data.insert(
        "calibration".into(),
        Json::Array(
            groups
                .iter()
                .map(|((platform, fidelity), summary)| {
                    group_json(platform.as_str(), fidelity.name(), summary)
                })
                .collect(),
        ),
    );
    data.insert(
        "rules".into(),
        Json::Array(calibration.rows.iter().map(row_json).collect()),
    );
    data.insert(
        "excluded".into(),
        Json::Array(calibration.excluded.iter().map(excluded_json).collect()),
    );
    data.insert("summary".into(), Json::Object(counts));
    data
}

fn percent(value: f64) -> String {
    format!("{:.1}%", value * 100.0)
}

fn ratio(value: Option<f64>) -> String {
    value.map_or_else(|| "n/a".to_owned(), |value| format!("{value:.2}"))
}

/// What the table and the Markdown say about what was left out.
fn left_out(calibration: &Calibration) -> Vec<String> {
    let mut lines = Vec::new();
    let mut reasons: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for excluded in &calibration.excluded {
        *reasons.entry(excluded.reason.name()).or_default() += 1;
    }
    if !reasons.is_empty() {
        let listed: Vec<String> = reasons
            .iter()
            .map(|(reason, n)| format!("{reason} {n}"))
            .collect();
        lines.push(format!("Left out: {}", listed.join(", ")));
    }
    let mut outcomes: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for row in calibration
        .rows
        .iter()
        .filter(|row| row.outcome != Outcome::Calibrated)
    {
        *outcomes.entry(row.outcome.name()).or_default() += 1;
    }
    if !outcomes.is_empty() {
        let listed: Vec<String> = outcomes
            .iter()
            .map(|(outcome, n)| format!("{outcome} {n}"))
            .collect();
        lines.push(format!("Not compared: {}", listed.join(", ")));
    }
    lines
}

fn name_of<'a>(calibration: &'a Calibration, uuid: &'a str) -> &'a str {
    calibration
        .rows
        .iter()
        .find(|row| row.rule.uuid == uuid)
        .map_or(uuid, |row| row.rule.name.as_str())
}

/// The table.
pub fn table(calibration: &Calibration) -> String {
    let mut text = String::new();
    let window = calibration.window.to_json();
    let days = window.get("days").and_then(Json::as_i64).unwrap_or(0);
    let _ = writeln!(text, "Calibration over {days} days");
    let groups = calibration.groups();
    if groups.is_empty() {
        text.push_str("No rule was compared.\n");
    }
    for ((platform, fidelity), summary) in &groups {
        let _ = write!(
            text,
            "{} ({}): {} rules, ratio {}, median error {}, p90 error {}",
            platform.as_str(),
            fidelity.name(),
            summary.rules,
            ratio(summary.ratio),
            percent(summary.median),
            percent(summary.p90),
        );
        if summary.rules < ENOUGH_RULES {
            let _ = write!(text, " ({INDICATIVE})");
        }
        text.push('\n');
        for rule in &summary.furthest {
            let _ = writeln!(
                text,
                "  {} on {}: backtest {}, real {}, error {}",
                name_of(calibration, &rule.key.0),
                rule.key.1,
                rule.backtest,
                rule.real,
                percent(rule.error()),
            );
        }
        for rule in &summary.zero {
            let _ = writeln!(
                text,
                "  no real alert: {} on {} (backtest {})",
                name_of(calibration, &rule.key.0),
                rule.key.1,
                rule.backtest,
            );
        }
    }
    for line in left_out(calibration) {
        text.push_str(&line);
        text.push('\n');
    }
    text
}

/// The Markdown.
pub fn markdown(calibration: &Calibration) -> String {
    let mut text =
        String::from("<!-- opentide-backtest-calibration -->\n## Backtest calibration\n\n");
    let groups = calibration.groups();
    if groups.is_empty() {
        text.push_str("No rule was compared.\n");
    } else {
        text.push_str(
            "| Platform | Fidelity | Rules | Ratio | Median error | p90 error |\n|---|---|---|---|---|---|\n",
        );
    }
    for ((platform, fidelity), summary) in &groups {
        let _ = writeln!(
            text,
            "| {} | {} | {} | {} | {} | {} |",
            platform.as_str(),
            fidelity.name(),
            summary.rules,
            ratio(summary.ratio),
            percent(summary.median),
            percent(summary.p90),
        );
    }
    for ((platform, fidelity), summary) in &groups {
        if summary.rules < ENOUGH_RULES {
            let _ = write!(
                text,
                "\n{} ({}): {INDICATIVE}.\n",
                platform.as_str(),
                fidelity.name()
            );
        }
        if !summary.furthest.is_empty() {
            let _ = write!(
                text,
                "\nFurthest off on {} ({}):\n\n",
                platform.as_str(),
                fidelity.name()
            );
            for rule in &summary.furthest {
                let _ = writeln!(
                    text,
                    "- {} on {}: backtest {}, real {}, error {}",
                    name_of(calibration, &rule.key.0),
                    rule.key.1,
                    rule.backtest,
                    rule.real,
                    percent(rule.error()),
                );
            }
        }
    }
    for ((platform, fidelity), summary) in &groups {
        if !summary.zero.is_empty() {
            let _ = write!(
                text,
                "\nNo real alert on {} ({}):\n\n",
                platform.as_str(),
                fidelity.name()
            );
            for rule in &summary.zero {
                let _ = writeln!(
                    text,
                    "- {} on {} (backtest {})",
                    name_of(calibration, &rule.key.0),
                    rule.key.1,
                    rule.backtest,
                );
            }
        }
    }
    for line in left_out(calibration) {
        let _ = write!(text, "\n{line}.\n");
    }
    text
}

/// The report of `calibration`: exit 0, never 1.
pub fn report(
    args: &Args,
    request: &Request,
    calibration: &Calibration,
    cx: &Context<'_>,
) -> Report {
    let data = document(calibration);
    let mut report = Report::completed(COMMAND, data.clone());
    report.outcome.summary = data
        .get("summary")
        .and_then(Json::as_object)
        .cloned()
        .unwrap_or_default();
    let compared = calibration
        .rows
        .iter()
        .filter(|row| row.outcome == Outcome::Calibrated)
        .count();
    report.outcome.message = format!(
        "{compared} of {} measured rules compared with the alert store",
        calibration.rows.len()
    );
    let text = match request.format {
        Format::Markdown => markdown(calibration),
        Format::Json => crate::json::document_text(&Json::Object(data), true),
        Format::Table | Format::Sarif => table(calibration),
    };
    match (args.format.is_some(), args.output.as_deref()) {
        (_, Some(output)) => {
            match crate::commands::findings::write_report(Path::new(output), cx.cwd, &text) {
                Ok(path) => {
                    report
                        .outcome
                        .data
                        .insert("output".into(), Json::str(path.to_string_lossy().as_ref()));
                }
                Err(error) => {
                    return Report::failed(
                        COMMAND,
                        ExitCode::Usage,
                        Failure::new(
                            "output_not_written",
                            format!("{output} could not be written: {error}"),
                        ),
                    );
                }
            }
            report.body = lines(&table(calibration));
        }
        (true, None) => report.whole_stdout = Some(text),
        (false, None) => report.body = lines(&text),
    }
    report
}

fn lines(text: &str) -> Vec<Block> {
    let lines: Vec<Text> = text.lines().map(Text::plain).collect();
    if lines.is_empty() {
        Vec::new()
    } else {
        vec![Block::Lines(lines)]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::backtest::calibrate::Reason;
    use opentide_compile::backtest::Window;
    use opentide_schema::platforms::{Fidelity, PlatformId};

    fn rule(n: u32) -> RuleRef {
        RuleRef {
            uuid: format!("00000000-0000-4000-8047-{n:012}"),
            name: format!("Rule {n}"),
            path: format!("objects/rules/r{n}.yaml"),
        }
    }

    fn row(n: u32, backtest: u64, real: u64) -> Row {
        Row {
            rule: rule(n),
            platform: PlatformId::Sentinel,
            tenant: "prod".into(),
            outcome: Outcome::Calibrated,
            fidelity: Some(Fidelity::Replayed),
            backtest: Some(backtest),
            real: Some(real),
            cause: None,
        }
    }

    fn calibration(rows: Vec<Row>, excluded: Vec<Excluded>) -> Calibration {
        Calibration {
            window: Window::ending_before("2026-12-04T05:00:00Z".parse().unwrap(), 14),
            rows,
            excluded,
        }
    }

    /// A row's error is the gap over the real count, when both counts are
    /// known; `null` otherwise.
    #[test]
    fn a_rows_error_is_its_gap_over_the_real_count() {
        let error = |row: &Row| row_json(row).get("error").cloned();
        assert_eq!(error(&row(1, 15, 10)), Some(Json::Float(0.5)));
        let unknown = Row {
            real: None,
            ..row(2, 15, 10)
        };
        assert_eq!(error(&unknown), Some(Json::Null));
    }

    /// Twenty rules is enough to conclude from; nineteen is indicative only.
    #[test]
    fn twenty_rules_are_not_indicative_and_nineteen_are() {
        let rows = |n: u32| (1..=n).map(|k| row(k, 10, 10)).collect::<Vec<_>>();
        let nineteen = document(&calibration(rows(19), Vec::new()));
        let group = &nineteen["calibration"].as_array().unwrap()[0];
        assert_eq!(group.get("indicative"), Some(&Json::Bool(true)));
        let twenty = document(&calibration(rows(20), Vec::new()));
        let group = &twenty["calibration"].as_array().unwrap()[0];
        assert_eq!(group.get("indicative"), Some(&Json::Bool(false)));
        assert_eq!(group.get("rules"), Some(&Json::Int(20)));
    }

    /// The sentence a small catalogue carries, in the table and the Markdown,
    /// and not one that has enough.
    #[test]
    fn the_table_and_markdown_say_when_the_report_is_indicative() {
        let small = calibration(vec![row(1, 12, 10), row(2, 10, 10)], Vec::new());
        assert!(table(&small).contains(INDICATIVE), "{}", table(&small));
        assert!(markdown(&small).contains(INDICATIVE));
        let enough = calibration((1..=20).map(|k| row(k, 10, 10)).collect(), Vec::new());
        assert!(!table(&enough).contains(INDICATIVE));
        assert!(!markdown(&enough).contains(INDICATIVE));
    }

    /// The table: the group's line with its numbers, the rules furthest off,
    /// and what was left out.
    #[test]
    fn the_table_has_the_numbers_the_furthest_and_what_was_left_out() {
        let excluded = vec![
            Excluded {
                rule: rule(9),
                platform: None,
                tenant: None,
                reason: Reason::Changed,
            },
            Excluded {
                rule: rule(8),
                platform: None,
                tenant: None,
                reason: Reason::Changed,
            },
        ];
        let shown = table(&calibration(vec![row(1, 12, 10), row(2, 10, 10)], excluded));
        assert_eq!(
            shown,
            "Calibration over 14 days\n\
             sentinel (replayed): 2 rules, ratio 1.10, median error 10.0%, p90 error 18.0% (fewer than 20 rules: indicative only)\n\
             \x20 Rule 1 on prod: backtest 12, real 10, error 20.0%\n\
             \x20 Rule 2 on prod: backtest 10, real 10, error 0.0%\n\
             Left out: changed 2\n"
        );
    }

    /// A rule the store raised nothing for is listed on its own, in the
    /// table and in the Markdown; a group with no such rule has no list.
    #[test]
    fn a_rule_with_no_real_alert_is_listed_apart() {
        let with = calibration(vec![row(1, 5, 0), row(2, 10, 10)], Vec::new());
        assert!(
            table(&with).contains("  no real alert: Rule 1 on prod (backtest 5)\n"),
            "{}",
            table(&with)
        );
        assert!(
            markdown(&with).contains(
                "\nNo real alert on sentinel (replayed):\n\n- Rule 1 on prod (backtest 5)\n"
            ),
            "{}",
            markdown(&with)
        );
        let without = calibration(vec![row(1, 5, 5), row(2, 10, 10)], Vec::new());
        // The rules furthest off are listed whether or not one raised nothing.
        assert!(
            markdown(&without).contains(
                "\nFurthest off on sentinel (replayed):\n\n- Rule 1 on prod: backtest 5, real 5, error 0.0%\n- Rule 2 on prod: backtest 10, real 10, error 0.0%\n"
            ),
            "{}",
            markdown(&without)
        );
        assert!(markdown(&with).contains(
            "\nFurthest off on sentinel (replayed):\n\n- Rule 1 on prod: backtest 5, real 0, error"
        ));
        assert!(!table(&without).contains("no real alert"));
        assert!(!markdown(&without).contains("No real alert"));
    }

    /// A calibration with nothing compared says so, in every format.
    #[test]
    fn nothing_compared_is_said() {
        let none = calibration(Vec::new(), Vec::new());
        assert_eq!(
            table(&none),
            "Calibration over 14 days\nNo rule was compared.\n"
        );
        assert!(markdown(&none).contains("No rule was compared."));
        assert_eq!(document(&none)["calibration"], Json::Array(Vec::new()));
    }

    /// Rows that were not compared are counted by status, apart from the
    /// compared ones, and a group is per platform and fidelity.
    #[test]
    fn rows_that_were_not_compared_are_counted_apart() {
        let mut unsupported = row(3, 0, 0);
        unsupported.outcome = Outcome::Unsupported;
        unsupported.fidelity = None;
        unsupported.backtest = None;
        unsupported.real = None;
        unsupported.cause = Some("no_alert_store".into());
        let mut estimated = row(4, 10, 10);
        estimated.fidelity = Some(Fidelity::Estimated);
        let shown = document(&calibration(
            vec![row(1, 10, 10), estimated, unsupported],
            Vec::new(),
        ));
        let groups = shown["calibration"].as_array().unwrap();
        let named: Vec<(&str, &str)> = groups
            .iter()
            .map(|group| {
                (
                    group.get("platform").and_then(Json::as_str).unwrap(),
                    group.get("fidelity").and_then(Json::as_str).unwrap(),
                )
            })
            .collect();
        assert_eq!(named, [("sentinel", "replayed"), ("sentinel", "estimated")]);
        let summary = shown["summary"].as_object().unwrap();
        assert_eq!(summary["calibrated"], Json::Int(2));
        assert_eq!(summary["unsupported"], Json::Int(1));
        assert_eq!(summary["excluded"], Json::Int(0));
    }

    /// What was left out is counted per reason, and the rows not compared per
    /// outcome, each name once with its count, in name order.
    #[test]
    fn what_was_left_out_and_not_compared_is_counted_by_name() {
        let excluded = |n: u32, reason: Reason| Excluded {
            rule: rule(n),
            platform: None,
            tenant: None,
            reason,
        };
        let not_compared = |n: u32, outcome: Outcome| Row {
            outcome,
            fidelity: None,
            backtest: None,
            real: None,
            ..row(n, 0, 0)
        };
        let shown = calibration(
            vec![
                row(1, 10, 10),
                not_compared(2, Outcome::Unsupported),
                not_compared(3, Outcome::Unreachable),
                not_compared(4, Outcome::Unsupported),
                not_compared(5, Outcome::Unsupported),
                not_compared(6, Outcome::NoData),
            ],
            vec![
                excluded(7, Reason::NotDeployed),
                excluded(8, Reason::Changed),
                excluded(9, Reason::NotDeployed),
            ],
        );
        assert_eq!(
            left_out(&shown),
            [
                "Left out: changed 1, not_deployed 2",
                "Not compared: no_data 1, unreachable 1, unsupported 3",
            ]
        );
        assert_eq!(
            left_out(&calibration(vec![row(1, 10, 10)], Vec::new())),
            Vec::<String>::new()
        );
    }
}
