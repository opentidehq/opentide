//! `--format markdown`: the pull-request summary, also a CI comment and a step
//! summary (`$GITHUB_STEP_SUMMARY`).
//!
//! Results at `error` first, then `warning`, then `info`; a result at `off` is
//! not listed. Per result: the limits breached, the base, a sparkline of
//! `daily`, the budget and where each limit came from, the command that
//! reproduces it locally and, for an `over` result, the `[[exceptions]]` block
//! to merge first (`specs/backtest.md`, Exceptions).
//!
//! The text is deterministic: it holds no time but the window, so a re-run
//! writes the same bytes. It never holds a grouping key (`--samples`): a
//! comment is readable by everyone with access to the repository.

use std::fmt::Write as _;

use jiff::Span;
use opentide_compile::backtest::{BacktestResult, Breach, Key, Level, Measurement, Status};
use opentide_core::escape::{self, Escapes};

use super::prose;
use super::sparkline::sparkline;
use super::{
    Report, breached, effect_text, flat, limit_text, listed, mean_text, measured, reproduce,
    slow_text,
};
use crate::commands::drift::markdown::code;
use crate::commands::slow_query::SlowQuery;

/// The first line of every report: a pipeline that keeps one comment finds it
/// by this marker.
pub const MARKER: &str = "<!-- opentide-backtest -->";

/// The headroom an exception to merge adds over what was measured: 20%.
const HEADROOM: f64 = 1.2;

/// The report; `results` are the report's own, redacted.
// unproved(pending #5281)
pub fn render(report: &Report, results: &[BacktestResult], lints: &[SlowQuery]) -> String {
    let listed: Vec<&BacktestResult> = results.iter().filter(|result| listed(result)).collect();
    let at = |level: Level| -> Vec<&BacktestResult> {
        listed
            .iter()
            .copied()
            .filter(|result| result.level == level)
            .collect()
    };
    let (errors, warnings, notes) = (at(Level::Error), at(Level::Warning), at(Level::Info));

    let mut out = String::new();
    out.push_str(MARKER);
    out.push_str("\n\n");
    let skipped = results
        .iter()
        .filter(|result| result.status == Status::Skipped)
        .count();
    out.push_str(&title(
        errors.len(),
        warnings.len(),
        notes.len(),
        results.len(),
        skipped,
    ));
    let window = &report.window;
    let _ = write!(
        out,
        "\nWindow: `{}` to `{}` ({} day{}), UTC.\n",
        window.from,
        window.to,
        window.days(),
        if window.days() == 1 { "" } else { "s" }
    );
    for (heading, group) in [
        ("Errors", &errors),
        ("Warnings", &warnings),
        ("Notes", &notes),
    ] {
        if group.is_empty() {
            continue;
        }
        let _ = write!(out, "\n## {heading}\n");
        for result in group {
            out.push('\n');
            out.push_str(&section(report, result));
        }
    }
    if !lints.is_empty() {
        out.push_str("\n## Slow queries\n\n");
    }
    for lint in lints {
        let _ = writeln!(
            out,
            "- {} on {}, level `{}`: {}. Rule file: {}",
            code(&lint.name),
            code(&lint.tenant),
            lint.finding.severity(),
            slow_text(lint),
            code(lint.finding.path())
        );
    }
    out
}

fn plural(count: usize, word: &str) -> String {
    format!("{count} {word}{}", if count == 1 { "" } else { "s" })
}

/// The heading: what the reader must act on first.
fn title(errors: usize, warnings: usize, notes: usize, all: usize, skipped: usize) -> String {
    let head = "# opentide backtest";
    if errors + warnings > 0 {
        let mut parts = Vec::new();
        if errors > 0 {
            parts.push(plural(errors, "error"));
        }
        if warnings > 0 {
            parts.push(plural(warnings, "warning"));
        }
        format!("{head}: {}\n", parts.join(", "))
    } else if notes > 0 {
        format!("{head}: no errors or warnings\n")
    } else if all == 0 {
        format!("{head}: no rules selected\n")
    } else if skipped == all {
        format!("{head}: nothing to measure\n")
    } else {
        format!("{head}: within budget\n")
    }
}

/// One result: its heading and its lines.
fn section(report: &Report, result: &BacktestResult) -> String {
    let measurement = &result.measurement;
    let mut out = format!(
        "### {} on {}\n\n",
        code(&result.rule.name),
        code(&result.tenant)
    );
    let _ = writeln!(out, "- Rule file: {}", code(&result.rule.path));
    let mut status = format!(
        "- Status: `{}`, level `{}`",
        result.status.name(),
        result.level.name()
    );
    if let (Some(fidelity), Some(plan)) = (measurement.fidelity, measurement.plan) {
        let _ = write!(status, "; {} (`{}`)", fidelity.name(), plan.name());
    } else if let Some(fidelity) = measurement.fidelity {
        let _ = write!(status, "; {}", fidelity.name());
    }
    status.push('\n');
    out.push_str(&status);
    if let Some(reason) = result.reason {
        let _ = writeln!(out, "- Reason: `{}`", reason.name());
    }
    if let Some(cause) = &result.cause {
        let _ = writeln!(out, "- Not measured: {}", prose(cause));
    }
    for breach in &result.breaches {
        let _ = writeln!(out, "- Breached: {}", breach_text(result, *breach));
    }
    if measured(measurement) {
        let _ = write!(
            out,
            "- Measured: {} alerts over {} day{}, a mean of {} a day",
            measurement.alerts,
            measurement.daily.len(),
            if measurement.daily.len() == 1 {
                ""
            } else {
                "s"
            },
            mean_text(measurement.daily_mean()),
        );
        if let Some(peak) = measurement.peak() {
            let _ = write!(out, ", busiest day {} ({})", peak.alerts, peak.date);
        }
        out.push_str(".\n");
        if !measurement.daily.is_empty() {
            let _ = writeln!(
                out,
                "- Per day, oldest first: `{}`",
                sparkline(measurement.daily.as_slice())
            );
        }
        match &result.base {
            Some(base) => {
                let _ = writeln!(
                    out,
                    "- Base: a mean of {} a day, busiest day {} ({})",
                    mean_text(base.daily_mean),
                    base.daily_peak.alerts,
                    base.daily_peak.date
                );
            }
            None => out.push_str("- Base: none measured (a new rule, or not needed)\n"),
        }
    }
    cut_read_line(&mut out, measurement);
    for effect in result.exclusions.iter().flatten() {
        let _ = writeln!(
            out,
            "- Exclusion {}: {}",
            code(&effect.entry.name),
            effect_text(effect, code, prose)
        );
    }
    if !measurement.notes.is_empty() {
        let notes: Vec<&str> = measurement.notes.iter().map(|note| note.name()).collect();
        let _ = writeln!(out, "- Notes: {}", notes.join(", "));
    }
    let _ = writeln!(out, "- Budget: {}", budget_text(result));
    if let Some(exception) = &result.exception {
        let _ = writeln!(
            out,
            "- Exception: {} (owner {}, until {})",
            code(&exception.name),
            code(&exception.owner),
            exception.expires
        );
    }
    let _ = writeln!(out, "- Reproduce: {}", code(&reproduce(result)));
    if result.status == Status::Over {
        out.push('\n');
        out.push_str(&exception_block(report, result));
    }
    out
}

/// The line for a read that was cut short: a lower bound, or, under a `<`,
/// `<=`, `==` or `!=` trigger, no bound at all.
fn cut_read_line(out: &mut String, measurement: &Measurement) {
    if !measurement.is_cut() {
        return;
    }
    let reasons: Vec<&str> = measurement
        .lower_bound
        .iter()
        .map(|reason| reason.name())
        .collect();
    let reasons = reasons.join(", ");
    let _ = if measurement.non_monotone {
        writeln!(
            out,
            "- Cut read: the count may be too low or too high ({reasons}); it is no bound under this trigger"
        )
    } else {
        writeln!(out, "- Lower bound: the count may be too low ({reasons})")
    };
}

/// A breached limit, with the budget it is over.
fn breach_text(result: &BacktestResult, breach: Breach) -> String {
    let measurement = &result.measurement;
    let at_least = if measurement.is_lower_bound() {
        "at least "
    } else {
        ""
    };
    match breach {
        Breach::DailyMean => format!(
            "`daily_mean` {at_least}{} is over {}",
            mean_text(measurement.daily_mean()),
            limit_text(result.budget.daily_mean)
        ),
        Breach::DailyPeak => {
            let peak = measurement.peak();
            format!(
                "`daily_peak` {at_least}{}{} is over {}",
                peak.map_or(0, |peak| peak.alerts),
                peak.map_or_else(String::new, |peak| format!(" on {}", peak.date)),
                result.budget.daily_peak
            )
        }
        Breach::MaxIncrease => {
            let base = result.base.map_or(0.0, |base| base.daily_mean);
            format!(
                "`max_increase`: the mean rose by {} a day over the base, over {}",
                mean_text(measurement.daily_mean() - base),
                result
                    .budget
                    .max_increase
                    .map_or_else(String::new, limit_text)
            )
        }
    }
}

/// The limits the result is held to, each with where it came from.
fn budget_text(result: &BacktestResult) -> String {
    let budget = &result.budget;
    let from = |key: Key| -> String {
        budget
            .from
            .get(&key)
            .map_or_else(String::new, |source| format!(" ({})", code(&source.text())))
    };
    let mut parts = vec![
        format!(
            "`daily_mean` {}{}",
            limit_text(budget.daily_mean),
            from(Key::DailyMean)
        ),
        format!("`daily_peak` {}{}", budget.daily_peak, from(Key::DailyPeak)),
    ];
    if let Some(increase) = budget.max_increase {
        parts.push(format!(
            "`max_increase` {}{}",
            limit_text(increase),
            from(Key::MaxIncrease)
        ));
    }
    parts.push(format!(
        "`breach` {}{}",
        budget.breach.name(),
        from(Key::Breach)
    ));
    parts.join(", ")
}

/// `value` plus 20%, rounded up to a whole number; never below `floor`.
fn with_headroom(value: f64, floor: u64) -> u64 {
    // The tiny allowance keeps `5 * 1.2`, a hair over 6 in binary, at 6.
    let padded = (value * HEADROOM - 1e-9).ceil();
    // A float-to-integer `as` saturates: what is negative or NaN is 0. An
    // infinity, which no count of alerts is, is 0 too rather than `u64::MAX`.
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "a count of alerts: finite, and `as` takes a negative one to 0"
    )]
    let padded = if padded.is_finite() { padded as u64 } else { 0 };
    padded.max(floor)
}

/// The characters a TOML basic string names an escape for, each with its code.
const TOML_NAMED: [(char, char); 5] = [
    ('\\', '\\'),
    ('"', '"'),
    ('\n', 'n'),
    ('\r', 'r'),
    ('\t', 't'),
];

/// `text` as a TOML basic string: the shared escape kernel
/// ([`opentide_core::escape`]) writes the named escapes, and any other control
/// character, which a basic string may not hold bare, is `\uXXXX`.
fn toml_string(text: &str) -> String {
    let table = Escapes {
        escape: '\\',
        named: &TOML_NAMED,
    };
    let mut out = String::from("\"");
    for character in escape::write(&table, text).chars() {
        if character.is_control() {
            let _ = write!(out, "\\u{:04X}", u32::from(character));
        } else {
            out.push(character);
        }
    }
    out.push('"');
    out
}

/// A key and value with the comment's `#` at column 32, as the spec's example
/// sets it; one space apart when the assignment is longer than that.
fn commented(assignment: &str, comment: &str) -> String {
    if assignment.chars().count() < 31 {
        format!("{assignment:<31}# {comment}")
    } else {
        format!("{assignment} # {comment}")
    }
}

/// The exception to merge first for an `over` result: the measured values
/// plus 20% headroom, rounded up, so that the exception covers them. A sampled
/// result is checked on the upper bound of its 90% interval, so that is what the
/// exception covers.
fn exception_block(report: &Report, result: &BacktestResult) -> String {
    let measurement = &result.measurement;
    let (mean, peak, sampled) = match &measurement.interval {
        Some(interval) => (interval.daily_mean.high, interval.daily_peak.high, true),
        None => (
            measurement.daily_mean(),
            f64::from(measurement.peak().map_or(0, |peak| peak.alerts)),
            false,
        ),
    };
    let daily_mean = with_headroom(mean, 0);
    let daily_peak = with_headroom(peak, daily_mean);
    let measured_text = |value: f64, whole: bool| -> String {
        let value = if whole {
            limit_text(value)
        } else {
            mean_text(value)
        };
        if sampled {
            format!("measured {value}, upper bound of the 90% interval, plus 20% headroom")
        } else {
            format!("measured {value}, plus 20% headroom")
        }
    };
    let expires = report
        .today
        .checked_add(Span::new().days(i64::from(report.max_exception_days)))
        .map_or_else(|_| report.today.to_string(), |date| date.to_string());

    let mut toml = String::new();
    let _ = writeln!(
        toml,
        "# Over budget on {}. To accept it, merge this into backtest.toml first:",
        flat(&result.tenant)
    );
    toml.push_str("[[exceptions]]\n");
    toml.push_str("name = \"TODO-ticket\"\n");
    let _ = writeln!(toml, "rule = {}", toml_string(&result.rule.uuid));
    let _ = writeln!(toml, "tenants = [{}]", toml_string(&result.tenant));
    let _ = writeln!(
        toml,
        "{}",
        commented(
            &format!("daily_mean = {daily_mean}"),
            &measured_text(mean, false)
        )
    );
    let _ = writeln!(
        toml,
        "{}",
        commented(
            &format!("daily_peak = {daily_peak}"),
            &measured_text(peak, true)
        )
    );
    if breached(result, Breach::MaxIncrease) {
        let base = result.base.map_or(0.0, |base| base.daily_mean);
        let rise = (measurement.daily_mean() - base).max(0.0);
        // One decimal, rounded up: `max_increase` is a number, not a count.
        let increase = ((rise * HEADROOM * 10.0 - 1e-9).ceil() / 10.0).max(0.0);
        let _ = writeln!(
            toml,
            "{}",
            commented(
                &format!("max_increase = {}", limit_text(increase)),
                &format!(
                    "measured +{} over the base, plus 20% headroom",
                    mean_text(rise)
                )
            )
        );
    }
    toml.push_str("reason = \"TODO\"\n");
    toml.push_str("owner = \"TODO\"\n");
    let _ = writeln!(
        toml,
        "{}",
        commented(
            &format!("expires = {expires}"),
            &format!("today + {} days", report.max_exception_days)
        )
    );
    let fence = fence(&toml);
    format!("{fence}toml\n{toml}{fence}\n")
}

/// A code fence longer than any run of backticks in `text`.
fn fence(text: &str) -> String {
    let mut longest = 0;
    let mut run = 0;
    for character in text.chars() {
        run = if character == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    "`".repeat(longest.max(2) + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headroom_is_twenty_percent_rounded_up_and_never_below_the_floor() {
        assert_eq!(with_headroom(41.214_285, 0), 50);
        assert_eq!(with_headroom(97.0, 0), 117);
        assert_eq!(with_headroom(5.0, 0), 6);
        assert_eq!(with_headroom(10.0, 0), 12);
        assert_eq!(with_headroom(25.0, 0), 30);
        assert_eq!(with_headroom(2.5, 0), 3);
        assert_eq!(with_headroom(0.0, 0), 0);
        assert_eq!(with_headroom(97.0, 200), 200);
        assert_eq!(with_headroom(0.01, 0), 1);
    }

    /// What is no count of alerts (negative, NaN, infinite) has no headroom:
    /// the floor alone.
    #[test]
    fn a_value_that_is_no_count_has_only_the_floor() {
        for value in [-5.0, -0.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert_eq!(with_headroom(value, 0), 0, "{value}");
            assert_eq!(with_headroom(value, 3), 3, "{value}");
        }
    }

    #[test]
    fn a_toml_string_escapes_quotes_backslashes_and_control_characters() {
        assert_eq!(toml_string("plain"), "\"plain\"");
        assert_eq!(toml_string("a\"b\\c"), "\"a\\\"b\\\\c\"");
        assert_eq!(toml_string("a\nb\tc\rd"), "\"a\\nb\\tc\\rd\"");
        assert_eq!(toml_string("\u{1b}é✓"), "\"\\u001Bé✓\"");
    }

    #[test]
    fn a_fence_is_longer_than_any_backtick_run() {
        assert_eq!(fence("no ticks"), "```");
        assert_eq!(fence("a ``` b"), "````");
        assert_eq!(fence("`````"), "``````");
        assert_eq!(fence("`` ```` `"), "`````");
    }

    #[test]
    fn a_comment_starts_at_column_32_and_a_long_assignment_keeps_one_space() {
        assert_eq!(
            commented("a = 1", "c"),
            format!("a = 1{}# c", " ".repeat(26))
        );
        let thirty = "x".repeat(30);
        assert_eq!(commented(&thirty, "c"), format!("{thirty} # c"));
        let thirty_one = "x".repeat(31);
        assert_eq!(commented(&thirty_one, "c"), format!("{thirty_one} # c"));
        let thirty_two = "x".repeat(32);
        assert_eq!(commented(&thirty_two, "c"), format!("{thirty_two} # c"));
        let long = "x".repeat(40);
        assert_eq!(commented(&long, "c"), format!("{long} # c"));
    }

    #[test]
    fn plural_is_singular_only_for_one() {
        assert_eq!(plural(0, "error"), "0 errors");
        assert_eq!(plural(1, "error"), "1 error");
        assert_eq!(plural(2, "error"), "2 errors");
    }

    #[test]
    fn the_title_names_errors_then_warnings_then_what_is_left() {
        assert_eq!(
            title(1, 2, 3, 9, 0),
            "# opentide backtest: 1 error, 2 warnings\n"
        );
        assert_eq!(title(0, 1, 0, 9, 0), "# opentide backtest: 1 warning\n");
        assert_eq!(title(2, 0, 0, 9, 0), "# opentide backtest: 2 errors\n");
        assert_eq!(
            title(0, 0, 1, 9, 0),
            "# opentide backtest: no errors or warnings\n"
        );
        assert_eq!(title(0, 0, 0, 1, 0), "# opentide backtest: within budget\n");
        assert_eq!(title(0, 0, 0, 2, 1), "# opentide backtest: within budget\n");
        assert_eq!(
            title(0, 0, 0, 2, 2),
            "# opentide backtest: nothing to measure\n"
        );
        assert_eq!(
            title(0, 0, 0, 0, 0),
            "# opentide backtest: no rules selected\n"
        );
    }
}
