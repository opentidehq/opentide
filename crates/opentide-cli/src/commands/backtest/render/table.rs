//! `--format table`: one row per result above level `off`, then the grouping
//! keys of `--samples N` (the table and the JSON are the only places they
//! print) and what each exclusion removed (`--exclusions`).
//!
//! ```text
//! rule                     tenant         status  alerts/day  peak  budget  base  fidelity
//! -----------------------  -------------  ------  ----------  ----  ------  ----  --------
//! Rare parent of rundll32  sentinel-prod  over         41.2*   97*  5 / 25   3.2  replayed
//! ```
//!
//! A `*` marks the limit a result breached: the mean, the busiest day, or (for
//! `max_increase`) the base it rose from. `≥` marks a count that is a lower
//! bound. A rule with no base on the tenant has `new`; a result nothing was
//! measured for (`unsupported`, `unreachable`) has `-` where a measurement
//! would be.

use opentide_compile::backtest::{BacktestResult, Breach};

use super::{
    breached, effect_text, flat, key_text, limit_text, listed, mean_text, measured, reproduce,
    slow_text,
};
use crate::commands::slow_query::SlowQuery;
use crate::render::table::{Column, Table};

/// The table, its footer and the samples, as text ending in a newline.
// unproved(pending #5281)
pub fn render(results: &[BacktestResult], slow: &[SlowQuery]) -> String {
    let rows: Vec<&BacktestResult> = results.iter().filter(|result| listed(result)).collect();
    if rows.is_empty() {
        let plural = if results.len() == 1 { "" } else { "s" };
        return format!(
            "Nothing to report: {} result{plural} at level off.\n{}",
            results.len(),
            slow_lines(slow)
        );
    }
    let mut table = Table {
        columns: vec![
            Column::new("rule"),
            Column::new("tenant"),
            Column::new("status"),
            Column::new("alerts/day").right(),
            Column::new("peak").right(),
            Column::new("budget"),
            Column::new("base").right(),
            Column::new("fidelity"),
        ],
        ..Table::default()
    };
    for result in &rows {
        table.rows.push(row(result));
    }
    let mut lines: Vec<String> = table
        .render(None)
        .iter()
        .map(crate::render::text::Text::as_plain)
        .collect();
    if let Some(first) = rows.iter().find(|result| !result.breaches.is_empty()) {
        lines.push(String::new());
        lines.push(format!("* over budget. Reproduce: {}", reproduce(first)));
    }
    for result in rows.iter().filter(|result| result.cause.is_some()) {
        if let Some(cause) = &result.cause {
            lines.push(String::new());
            lines.push(format!(
                "Not measured, {} on {}: {}",
                flat(&result.rule.name),
                flat(&result.tenant),
                flat(cause)
            ));
        }
    }
    for result in rows.iter().filter(|result| !result.samples.is_empty()) {
        lines.push(String::new());
        lines.push(format!(
            "Noisiest entities, {} on {}:",
            flat(&result.rule.name),
            flat(&result.tenant)
        ));
        for sample in &result.samples {
            lines.push(format!("  {:>6}  {}", sample.alerts, key_text(sample)));
        }
    }
    for result in &rows {
        let Some(effects) = result
            .exclusions
            .as_ref()
            .filter(|effects| !effects.is_empty())
        else {
            continue;
        };
        lines.push(String::new());
        lines.push(format!(
            "Exclusions, {} on {}:",
            flat(&result.rule.name),
            flat(&result.tenant)
        ));
        for effect in effects {
            lines.push(format!(
                "  {}: {}",
                flat(&effect.entry.name),
                effect_text(effect, flat, flat)
            ));
        }
    }
    let mut text = lines.join("\n");
    text.push('\n');
    text.push_str(&slow_lines(slow));
    text
}

/// The slow queries, a line each, after an empty one; nothing without one.
// unproved(pending #5281)
fn slow_lines(lints: &[SlowQuery]) -> String {
    if lints.is_empty() {
        return String::new();
    }
    let mut text = "\nSlow queries:\n".to_owned();
    for lint in lints {
        text.push_str(&format!(
            "  {} on {}: {} ({})\n",
            flat(&lint.name),
            flat(&lint.tenant),
            slow_text(lint),
            lint.finding.severity()
        ));
    }
    text
}

/// A cell's number with its mark.
fn mark(text: String, marked: bool, lower_bound: bool) -> String {
    let text = if lower_bound {
        format!("≥{text}")
    } else {
        text
    };
    if marked { format!("{text}*") } else { text }
}

fn row(result: &BacktestResult) -> Vec<String> {
    let measurement = &result.measurement;
    let was_measured = measured(measurement);
    let lower = measurement.is_lower_bound();
    let (mean, peak) = if was_measured {
        (
            mark(
                mean_text(measurement.daily_mean()),
                breached(result, Breach::DailyMean),
                lower,
            ),
            measurement.peak().map_or_else(
                || "-".to_owned(),
                |peak| {
                    mark(
                        peak.alerts.to_string(),
                        breached(result, Breach::DailyPeak),
                        lower,
                    )
                },
            ),
        )
    } else {
        ("-".to_owned(), "-".to_owned())
    };
    let base = match (&result.base, was_measured) {
        (Some(base), _) => mark(
            mean_text(base.daily_mean),
            breached(result, Breach::MaxIncrease),
            false,
        ),
        (None, true) => "new".to_owned(),
        (None, false) => "-".to_owned(),
    };
    vec![
        flat(&result.rule.name),
        flat(&result.tenant),
        result.status.name().to_owned(),
        mean,
        peak,
        format!(
            "{} / {}",
            limit_text(result.budget.daily_mean),
            result.budget.daily_peak
        ),
        base,
        measurement
            .fidelity
            .map_or_else(|| "-".to_owned(), |fidelity| fidelity.name().to_owned()),
    ]
}
