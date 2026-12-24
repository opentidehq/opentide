//! `backtest.toml`, as the command reads it: the bundled default, then each
//! configuration folder's file, folded (`specs/backtest.md`, Layers and
//! trust). A file that fails validation at `error` stops the run with exit 2
//! before any query, never a pass.
//!
//! With `--changed` the budgets and exceptions are the base's: the command
//! reads the base commit's `.opentide/configurations/` through git (see
//! `trusted`) and this module reads the workspace it hands over, so the change
//! being judged never sets its own budget.

use opentide_schema::configuration::backtest::{self, BacktestConfig};
use opentide_schema::configuration::{Severity, bundled, toml};
use opentide_workspace::Workspace;

use super::COMMAND;
use crate::commands::Report;
use crate::commands::result::ExitCode;
use crate::envelope::Failure;
use crate::json::Json;

/// The file's name in a configuration folder.
pub const FILE: &str = "backtest.toml";

/// The code of a run stopped by a `backtest.toml` with an error-level finding
/// is the first finding's own (`backtest_invalid_value`, ...).
///
/// The configuration of `workspace`, read against `now`'s UTC day.
///
/// # Errors
///
/// The report of a file that fails validation: exit 2, the failure naming each
/// finding at its file, and `diagnostics` holding them.
pub fn load(workspace: &Workspace, now: jiff::Timestamp) -> Result<BacktestConfig, Box<Report>> {
    let today = jiff::tz::Offset::UTC.to_datetime(now).date();
    let fs = workspace.fs().as_ref();
    let mut layers: Vec<(String, Option<String>)> = vec![(
        format!("<bundled>/{FILE}"),
        bundled::text(FILE).map(str::to_owned),
    )];
    for folder in &workspace.configuration().folders {
        if !fs.is_dir(folder) {
            continue;
        }
        let file = folder.join(FILE);
        let text = if fs.is_file(&file) {
            Some(read_file(fs, &file, workspace.root())?)
        } else if fs.is_dir(&file) {
            return Err(unreadable(&file, workspace.root(), "it is a directory"));
        } else if let Err(error) = fs.kind_if_present(&file) {
            return Err(unreadable(&file, workspace.root(), &error.to_string()));
        } else {
            None
        };
        layers.push((file.to_string_lossy().into_owned(), text));
    }
    read(&layers, workspace.root(), today)
}

/// The text of `file`, which exists.
///
/// # Errors
///
/// A file that cannot be read, or is not UTF-8: exit 2 naming it, never the
/// defaults in its place.
fn read_file(
    fs: &dyn opentide_workspace::FileSystem,
    file: &std::path::Path,
    root: &std::path::Path,
) -> Result<String, Box<Report>> {
    let bytes = fs
        .read(file)
        .map_err(|error| unreadable(file, root, &error.to_string()))?;
    String::from_utf8(bytes).map_err(|_| unreadable(file, root, "it is not valid UTF-8"))
}

/// The report of a `backtest.toml` that cannot be read.
fn unreadable(file: &std::path::Path, root: &std::path::Path, why: &str) -> Box<Report> {
    let shown = file.strip_prefix(root).map_or_else(
        |_| file.to_string_lossy().into_owned(),
        |relative| relative.to_string_lossy().replace('\\', "/"),
    );
    Box::new(Report::failed(
        COMMAND,
        ExitCode::Usage,
        Failure::new(
            "backtest_invalid_value",
            format!("{shown} cannot be read: {why}"),
        ),
    ))
}

/// [`load`], from the layers' text: `(file, its text if it exists)`.
fn read(
    layers: &[(String, Option<String>)],
    root: &std::path::Path,
    today: jiff::civil::Date,
) -> Result<BacktestConfig, Box<Report>> {
    let findings = opentide_schema::configuration::checks::backtest_config_issues(layers, today);
    let errors: Vec<_> = findings
        .iter()
        .filter(|finding| finding.severity == Severity::Error)
        .collect();
    if errors.is_empty() {
        let documents: Vec<_> = layers
            .iter()
            .filter_map(|(_, text)| text.as_deref())
            .filter_map(|text| toml::parse(text.trim_start_matches('\u{feff}')).ok())
            .collect();
        let nodes: Vec<_> = documents.iter().map(|document| document.node()).collect();
        if let Some(config) = backtest::read_layers(&nodes, today).config {
            return Ok(config);
        }
    }
    let shown = |file: Option<&str>| {
        file.map(|file| {
            std::path::Path::new(file).strip_prefix(root).map_or_else(
                |_| file.to_owned(),
                |relative| relative.to_string_lossy().replace('\\', "/"),
            )
        })
    };
    let mut messages = Vec::new();
    let mut diagnostics = Vec::new();
    for finding in &errors {
        let file = shown(finding.file_path.as_deref());
        let place = if finding.field_path.is_empty() {
            String::new()
        } else {
            format!(" ({})", finding.field_path.join("."))
        };
        messages.push(format!(
            "{}{place}: {}",
            file.as_deref().unwrap_or(FILE),
            finding.message
        ));
        diagnostics.push(Json::object([
            ("code", Json::str(&finding.code)),
            ("severity", Json::str("error")),
            ("message", Json::str(&finding.message)),
            ("path", Json::str(file.as_deref().unwrap_or(FILE))),
            (
                "key",
                Json::Array(finding.field_path.iter().map(Json::str).collect()),
            ),
        ]));
    }
    // `read_layers` finds no more than `backtest_config_issues` does, so a
    // fold with no config has an error to name; the fixed text covers a bug.
    if errors.is_empty() {
        messages.push("backtest.toml could not be read as a configuration".to_owned());
    }
    let code = errors
        .first()
        .map_or("backtest_invalid_value", |finding| finding.code.as_str());
    let mut report = Report::failed(
        COMMAND,
        ExitCode::Usage,
        Failure::new(code, messages.join("; ")),
    );
    report
        .outcome
        .data
        .insert("diagnostics".to_owned(), Json::Array(diagnostics));
    Err(Box::new(report))
}

/// The name of the exception a resolved budget took a key from.
fn exception_name(budget: &opentide_compile::backtest::ResolvedBudget) -> Option<&str> {
    budget.from.values().find_map(|source| match source {
        opentide_compile::backtest::Source::Exception(name) => Some(name.as_str()),
        _ => None,
    })
}

/// The exception `config` applies to `facts`' rule and tenant, as a result
/// names it, or `None` when none applies.
pub fn exception_of(
    config: &BacktestConfig,
    facts: &opentide_compile::backtest::RuleFacts,
    now: jiff::Timestamp,
) -> Option<opentide_compile::backtest::ExceptionRef> {
    let today = jiff::tz::Offset::UTC.to_datetime(now).date();
    let budget = opentide_compile::backtest::budget::resolve(config, facts, today);
    let name = exception_name(&budget)?;
    let exception = config.exceptions.iter().find(|found| found.name == name)?;
    Some(opentide_compile::backtest::ExceptionRef {
        name: exception.name.clone(),
        owner: exception.owner.clone(),
        expires: exception.expires,
    })
}

/// The exception the **head's** `backtest.toml` (`head_text`, which the change
/// edits) applies to the rule, with the budget the head resolves with it:
/// the caller grades the result under that budget, and when the exception
/// would cover it the result is `over` still and notes `exception_pending`.
/// The head's file is read for that note alone, layered over the bundled
/// default: a head file that fails validation is `validate`'s to report, so it
/// adds nothing. `None` when the head applies no exception.
pub fn adds_exception(
    head_text: &str,
    facts: &opentide_compile::backtest::RuleFacts,
    now: jiff::Timestamp,
) -> Option<(
    opentide_compile::backtest::ExceptionRef,
    opentide_compile::backtest::ResolvedBudget,
)> {
    let today = jiff::tz::Offset::UTC.to_datetime(now).date();
    let bundled = toml::parse(bundled::text(FILE)?).ok()?;
    let head = toml::parse(head_text.trim_start_matches('\u{feff}')).ok()?;
    let nodes = [bundled.node(), head.node()];
    let config = backtest::read_layers(&nodes, today).config?;
    let found = exception_of(&config, facts, now)?;
    let budget = opentide_compile::backtest::budget::resolve(&config, facts, today);
    Some((found, budget))
}
