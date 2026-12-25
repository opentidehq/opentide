//! How a backtest reads (`specs/backtest.md`, Output): the `--json`
//! document that scripts and the MCP tool share, the table a person reads,
//! the Markdown a pull request carries and SARIF that puts a breach on the
//! diff.
//!
//! [`emit`] is the one entry the command calls: a [`Format`] and a [`Report`]
//! in, the text out. `--output` semantics are the command's (as drift's): the
//! text goes to the file, stdout keeps the command's result.
//!
//! **Data stays out of reports.** A result carries counts, never rows. The
//! grouping keys of `--samples N` ([`BacktestResult::samples`]) print in the
//! JSON and the table only, never in Markdown or SARIF: a pull-request comment
//! is readable by everyone with access to the repository.
//!
//! **Redaction.** Every text a report prints from a rule file, a tenant's data
//! or an error passes [`opentide_core::mask`] first, over [`Report::secrets`].
//! A tenant's name is not redacted (RFC 0023, question 9): it is the key of the
//! configuration and what the reader needs to find it.

pub mod json;
pub mod markdown;
pub mod sarif;
pub mod sparkline;
pub mod table;

use jiff::civil::Date;
use opentide_compile::backtest::exclusions::{Effect, Outcome};
use opentide_compile::backtest::{
    BacktestResult, Breach, Level, Measurement, Sample, Source, Status, Window,
};
use opentide_core::mask::mask_secrets;

use crate::commands::slow_query::SlowQuery;

/// What a redacted value becomes.
pub const REDACTED: &str = "***";

/// `--format`'s values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// The table a person reads (the default).
    Table,
    /// The `data` document of the `--json` envelope.
    Json,
    /// The pull-request summary.
    Markdown,
    /// SARIF 2.1.0.
    Sarif,
}

impl Format {
    /// Every format, as `--format` lists them.
    pub const ALL: [Self; 4] = [Self::Table, Self::Json, Self::Markdown, Self::Sarif];

    /// Its `--format` spelling.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Table => "table",
            Self::Json => "json",
            Self::Markdown => "markdown",
            Self::Sarif => "sarif",
        }
    }

    /// The format a `--format` value names; the exact lowercase name only.
    pub fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|format| format.name() == text)
    }
}

/// What a report is made of: the window, every result, and what the Markdown's
/// exception block and the redaction need besides.
#[derive(Clone, Debug)]
pub struct Report {
    /// The window the run measured.
    pub window: Window,
    /// Every result, in the order the report lists them. Results at level
    /// `off` are in the JSON only.
    pub results: Vec<BacktestResult>,
    /// The slow queries the run measured, in the order of the results.
    pub lints: Vec<SlowQuery>,
    /// The UTC date of the run: an exception to merge expires `max_exception_days`
    /// after it.
    pub today: Date,
    /// `[backtest] max_exception_days`.
    pub max_exception_days: u32,
    /// Values a report must never print: credentials the run used.
    pub secrets: Vec<String>,
    /// opentide's version, for the SARIF driver.
    pub version: String,
}

impl Report {
    /// The slow queries, by platform, tenant and rule, with every secret
    /// masked: the free texts are the rule's name, its path and its UUID.
    // unproved(pending #5281)
    pub fn masked_lints(&self) -> Vec<SlowQuery> {
        let secrets = usable(&self.secrets);
        let mut lints = self.lints.clone();
        for lint in &mut lints {
            lint.name = mask(&lint.name, &secrets);
            let entry = &mut lint.finding.entry;
            entry.path = mask(&entry.path, &secrets);
            entry.uuid = entry.uuid.as_ref().map(|uuid| mask(uuid, &secrets));
        }
        lints.sort_by(|a, b| {
            let key = |lint: &SlowQuery| {
                let entry = &lint.finding.entry;
                (
                    entry.field_path.clone(),
                    lint.tenant.clone(),
                    entry.uuid.clone(),
                )
            };
            key(a).cmp(&key(b))
        });
        lints
    }
}

/// What a slow query says in a line: what it is on, and how long it ran.
pub fn slow_text(lint: &SlowQuery) -> &str {
    &lint.finding.diagnostic.message
}

/// The secrets a text can hold: an empty one would mask everything.
// unproved(pending #5281)
fn usable(secrets: &[String]) -> Vec<&str> {
    secrets
        .iter()
        .map(String::as_str)
        .filter(|secret| !secret.is_empty())
        .collect()
}

/// The report as text in `format`.
// unproved(pending #5281)
pub fn emit(format: Format, report: &Report) -> String {
    let mut sorted = report.results.clone();
    // The same bytes whatever order the results were measured in.
    sorted.sort_by(|a, b| {
        (a.platform, &a.tenant, &a.rule.uuid).cmp(&(b.platform, &b.tenant, &b.rule.uuid))
    });
    let results = redacted(&sorted, &report.secrets);
    let lints = report.masked_lints();
    match format {
        Format::Table => table::render(&results, &lints),
        Format::Json => json::render(&report.window, &results, &lints),
        Format::Markdown => markdown::render(report, &results, &lints),
        Format::Sarif => sarif::render(report, &results, &lints),
    }
}

/// The statuses in the order `summary` counts them (the spec's sample).
pub const SUMMARY_ORDER: [Status; 10] = [
    Status::Within,
    Status::Over,
    Status::Grandfathered,
    Status::Excepted,
    Status::Incomplete,
    Status::NoData,
    Status::Unsupported,
    Status::Unreachable,
    Status::WouldDeactivate,
    Status::Skipped,
];

/// How many results have each status, every status listed, zeros included.
pub fn summary(results: &[BacktestResult]) -> Vec<(Status, usize)> {
    SUMMARY_ORDER
        .into_iter()
        .map(|status| {
            (
                status,
                results
                    .iter()
                    .filter(|result| result.status == status)
                    .count(),
            )
        })
        .collect()
}

/// `text` with every secret masked.
fn mask(text: &str, secrets: &[&str]) -> String {
    mask_secrets(text, secrets, REDACTED)
}

/// A copy of `results` whose every free text (the rule's name and path, the
/// exception's name and owner, the override names a budget cites, the
/// grouping keys, the cause) has its secrets masked. The tenant's name stays.
// unproved(pending #5281)
pub fn redacted(results: &[BacktestResult], secrets: &[String]) -> Vec<BacktestResult> {
    let secrets = usable(secrets);
    results
        .iter()
        .map(|result| {
            let mut result = result.clone();
            result.rule.uuid = mask(&result.rule.uuid, &secrets);
            result.rule.name = mask(&result.rule.name, &secrets);
            result.rule.path = mask(&result.rule.path, &secrets);
            result.cause = result.cause.map(|cause| mask(&cause, &secrets));
            if let Some(exception) = &mut result.exception {
                exception.name = mask(&exception.name, &secrets);
                exception.owner = mask(&exception.owner, &secrets);
            }
            for source in result.budget.from.values_mut() {
                match source {
                    Source::Override(name) | Source::Exception(name) => {
                        *name = mask(name, &secrets);
                    }
                    Source::Budget | Source::AsBreach => {}
                }
            }
            for effect in result.exclusions.iter_mut().flatten() {
                effect.entry.name = mask(&effect.entry.name, &secrets);
                effect.entry.owner = mask(&effect.entry.owner, &secrets);
                for name in &mut effect.overlaps_with {
                    *name = mask(name, &secrets);
                }
                effect.cause = effect.cause.take().map(|cause| mask(&cause, &secrets));
            }
            for sample in &mut result.samples {
                for part in &mut sample.key {
                    *part = mask(part, &secrets);
                }
            }
            result
        })
        .collect()
}

/// Whether the result is listed in the table and the Markdown: above level
/// `off`.
pub fn listed(result: &BacktestResult) -> bool {
    result.level > Level::Off
}

/// `value` rounded to one decimal, written with it (`41.2`, `0.0`, `3.4`).
pub fn mean_text(value: f64) -> String {
    format!("{:.1}", (value * 10.0).round() / 10.0)
}

/// A limit as `backtest.toml` writes it: `5` for a whole value, `2.5` for one
/// with a fraction.
pub fn limit_text(value: f64) -> String {
    format!("{value}")
}

/// Whether `result` breached `limit`.
pub fn breached(result: &BacktestResult, limit: Breach) -> bool {
    result.breaches.contains(&limit)
}

/// What a measurement printed: nothing was measured for a result with no
/// fidelity (`skipped`, `unreachable`, `unsupported`).
pub fn measured(measurement: &Measurement) -> bool {
    measurement.fidelity.is_some()
}

/// The command that reproduces `result` locally, with the grouping keys a
/// reader may look at (`--samples 5`).
pub fn reproduce(result: &BacktestResult) -> String {
    let uuid = opentide_core::text::shell_word(&result.rule.uuid);
    let tenant = opentide_core::text::shell_word(&result.tenant);
    format!("opentide backtest --uuid {uuid} --tenant {tenant} --samples 5")
}

/// What `effect` says of its exclusion, the names it overlaps with through
/// `name` and its cause through `words`.
pub fn effect_text(
    effect: &Effect,
    name: impl Fn(&str) -> String,
    words: impl Fn(&str) -> String,
) -> String {
    match effect.outcome {
        Outcome::Removes => {
            let alerts = effect.alerts_removed.unwrap_or_default();
            let about = match (effect.at_least, effect.estimated) {
                (true, _) => "at least ",
                (false, true) => "about ",
                (false, false) => "",
            };
            let plural = if alerts == 1 { "" } else { "s" };
            format!("removed {about}{alerts} alert{plural}")
        }
        Outcome::RemovesNothing => "removed nothing: a candidate for removal".to_owned(),
        Outcome::Overlaps => {
            let others: Vec<String> = effect
                .overlaps_with
                .iter()
                .map(|other| name(other))
                .collect();
            format!(
                "removed nothing on its own, but overlaps with {}: remove one, then measure again",
                others.join(", ")
            )
        }
        Outcome::Unknown => format!(
            "not known: {}",
            words(effect.cause.as_deref().unwrap_or("the counts do not tell"))
        ),
    }
}

/// `text` on one line, with control characters as spaces and the bidirectional
/// overrides and isolates (U+202A to U+202E, U+2066 to U+2069) dropped: a
/// tenant chooses its keys and its values, and an override would reorder what
/// follows it in a terminal.
pub fn flat(text: &str) -> String {
    text.chars()
        .filter(|character| !matches!(character, '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'))
        .map(|character| {
            if character.is_control() {
                ' '
            } else {
                character
            }
        })
        .collect()
}

/// Free text as Markdown prose that cannot format, link, mention or inject
/// HTML: one line, with backticks, angle brackets, `&`, `@`, `|` and the
/// characters Markdown gives a meaning escaped.
pub fn prose(text: &str) -> String {
    let mut out = String::new();
    for character in flat(text).chars() {
        match character {
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '@' => out.push_str("@\u{200b}"),
            '`' | '\\' | '*' | '_' | '[' | ']' | '|' | '#' | '~' => {
                out.push('\\');
                out.push(character);
            }
            other => out.push(other),
        }
    }
    out
}

/// A grouping key as one line: its columns joined by ` / `.
pub fn key_text(sample: &Sample) -> String {
    flat(&sample.key.join(" / "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flat_turns_control_characters_into_spaces_and_drops_bidi_overrides() {
        assert_eq!(flat("a\nb\tc\u{1b}[31md\r"), "a b c [31md ");
        assert_eq!(
            flat("host\u{202E}evil\u{202C}\u{2066}x\u{2069}"),
            "hostevilx"
        );
        // Other text, accents and right-to-left letters included, is kept.
        assert_eq!(flat("é שלום"), "é שלום");
    }

    #[test]
    fn a_format_parses_from_its_exact_name_only() {
        for format in Format::ALL {
            assert_eq!(Format::parse(format.name()), Some(format));
        }
        for bad in ["", "Table", "JSON", "md", "sarif ", " table", "text"] {
            assert_eq!(Format::parse(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_mean_prints_one_decimal_and_a_limit_prints_as_the_file_writes_it() {
        assert_eq!(mean_text(0.0), "0.0");
        assert_eq!(mean_text(3.44), "3.4");
        assert_eq!(mean_text(3.45), "3.5");
        assert_eq!(mean_text(41.2142), "41.2");
        assert_eq!(limit_text(5.0), "5");
        assert_eq!(limit_text(2.5), "2.5");
    }

    #[test]
    fn prose_cannot_format_link_mention_or_inject_html() {
        assert_eq!(
            prose("a `b` <i>&</i>"),
            "a \\`b\\` &lt;i&gt;&amp;&lt;/i&gt;"
        );
        assert_eq!(
            prose("ping @octo [x](y) *z* _w_ | #1 ~s"),
            "ping @\u{200b}octo \\[x\\](y) \\*z\\* \\_w\\_ \\| \\#1 \\~s"
        );
        assert_eq!(prose("a\nb\\c"), "a b\\\\c");
        assert_eq!(prose("héllo ✓"), "héllo ✓");
    }

    #[test]
    fn a_line_has_no_control_character() {
        assert_eq!(flat("a\nb\tc\r\u{1b}[31md"), "a b c  [31md");
        assert_eq!(flat("héllo ✓"), "héllo ✓");
    }
}
