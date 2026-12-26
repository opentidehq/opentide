//! `lint.toml`: which `opentide lint` checks run, the level of each lint, and
//! what the checks demand (`specs/linting.md`, "The file" to "Validation").
//!
//! A run reads the file layer by layer ([`Layers::read`]): each layer is
//! checked alone, with every fault it holds ([`Issue`]), then the tables merge
//! key by key, a code's setting whichever table spells it, and `[[overrides]]`
//! by name. [`super::resolver`] gives a finding its level from the result. A
//! reader of the merged tree alone, for what the checks demand, uses
//! [`parse_lint_config`].
//!
//! A `[filenames]` `pattern` is compiled by the `regex` crate, which has no
//! look-around or back-reference: such a pattern is refused with the crate's
//! own reason. That is an intended difference, recorded as
//! `lint-pattern-regex` in `tests/oracle/config_cases.toml` and in the
//! CHANGELOG entry "Configuration files are read as TOML 1.0".

use std::collections::BTreeSet;
use std::time::Duration;

use regex::Regex;

use super::conditions::merge_by_name;
use super::level::Level;
use super::lints::{CATALOGUE, Entry, GROUPS, LEVELS};
use super::{Severity, codes, repr};
use crate::platforms::PlatformId;
use crate::tree::{Node, NodeRef, Value};

/// Check names, in the order `opentide lint` runs them.
pub const CHECK_NAMES: [&str; 7] = [
    "filenames",
    "metadata",
    "recommended",
    "placeholders",
    "queries",
    "rules",
    "tests",
];
/// The severities `conditions.severity` takes (exact case).
pub const ALERT_SEVERITIES: [&str; 5] = ["Informational", "Low", "Medium", "High", "Critical"];
/// The kinds `conditions.kinds` takes.
pub const KINDS: [&str; 3] = ["threat", "objective", "rule"];
/// What `conditions.uses` takes.
pub const USES: [&str; 5] = ["aggregate", "threshold", "join", "sequence", "baseline"];
/// The keys of `conditions`, in the order of the specification.
pub const CONDITION_KEYS: [&str; 9] = [
    "kinds",
    "paths",
    "objective_priority",
    "platforms",
    "tenants",
    "severity",
    "status",
    "flags",
    "uses",
];
/// How `[filenames]` derives a stem from `name`.
pub const FILENAME_STYLES: [&str; 3] = ["slug", "name", "none"];
/// The object kinds a `[filenames.<kind>]` table configures.
pub const FILENAME_KINDS: [&str; 3] = ["threats", "objectives", "rules"];
/// `metadata.required` when nothing configures it.
pub const DEFAULT_REQUIRED_METADATA: [&str; 2] = ["author", "organisation"];
/// Every key an object's `metadata` block can hold, across schemas
/// (`tests/oracle/config_table.json` records the same list).
pub const METADATA_KEYS: [&str; 10] = [
    "uuid",
    "schema",
    "version",
    "created",
    "modified",
    "tlp",
    "author",
    "contributors",
    "organisation",
    "reviewed",
];

const SOURCE: &str = "lint.toml";
const COMMON_KEYS: [&str; 3] = ["enabled", "severity", "codes"];
/// Codes nothing reports any more (`opentide explain` keeps their pages), each
/// with what replaced it. A table of codes that still names one is accepted
/// with a warning, so an old `lint.toml` keeps working: the entry has no effect.
pub const RETIRED_CODES: [(&str, &str); 7] = [
    (
        "sysdig_source",
        "a source Sysdig does not run is sysdig_source_unknown",
    ),
    (
        "crowdstrike_unsupported",
        "CrowdStrike queries are checked as CQL, with the cql_* codes",
    ),
    (
        "microsoft_defender_xdr_schedule",
        "Graph accepts a frequency or lookback outside the documented ones, so nothing reports it",
    ),
    (
        "yara_x_incompatible",
        "what YARA-X refuses has its own yara_* codes",
    ),
    (
        "filename_slug",
        "lint reports it as filename_mismatch, under [filenames.codes]",
    ),
    (
        "missing_author",
        "lint reports it as metadata_recommended, under [metadata.codes]",
    ),
    (
        "missing_organisation",
        "lint reports it as metadata_recommended, under [metadata.codes]",
    ),
];

/// The check that reports `code`, `None` for a code lint does not report.
// unproved(pending #5360)
pub fn check_of_code(code: &str) -> Option<&'static str> {
    CATALOGUE.lint(code).map(|lint| lint.check.as_str())
}

// unproved(pending #5360)
fn check_keys(name: &str) -> Vec<&'static str> {
    let mut keys: Vec<&'static str> = COMMON_KEYS.to_vec();
    match name {
        "filenames" => {
            keys.extend(["style", "pattern"]);
            keys.extend(FILENAME_KINDS);
        }
        "metadata" => keys.push("required"),
        "queries" => keys.push("max_runtime"),
        _ => {}
    }
    keys.sort_unstable();
    keys
}

/// Settings shared by every check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckConfig {
    /// Whether the check runs.
    pub enabled: bool,
    /// The level of every finding of the check, when set.
    pub severity: Option<Level>,
}

/// A table of codes and groups with their levels, as written.
pub type Levels = Vec<(String, Level)>;

/// When an `[[overrides]]` entry applies: every key that is written must
/// match, and one of its values is enough.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Conditions {
    /// The kinds of object.
    pub kinds: Option<Vec<String>>,
    /// Path patterns.
    pub paths: Option<Vec<String>>,
    /// Priorities of the objective.
    pub objective_priority: Option<Vec<String>>,
    /// Platform ids.
    pub platforms: Option<Vec<String>>,
    /// Tenant names.
    pub tenants: Option<Vec<String>>,
    /// Alert severities.
    pub severity: Option<Vec<String>>,
    /// Statuses.
    pub status: Option<Vec<String>>,
    /// Flags.
    pub flags: Option<Vec<String>>,
    /// What the query does.
    pub uses: Option<Vec<String>>,
}

/// One `[[overrides]]` entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Override {
    /// Its name.
    pub name: String,
    /// When it applies.
    pub conditions: Conditions,
    /// The levels it sets.
    pub codes: Levels,
    /// Whether a comment may allow a finding of these codes, when it says so.
    pub allow: Option<bool>,
}

/// The `[filenames]` convention.
#[derive(Debug, Clone)]
pub struct FilenameConfig {
    /// `slug`, `name` or `none`.
    pub style: String,
    /// The pattern the whole stem must match, as written.
    pub pattern: Option<String>,
    /// The pattern, anchored at both ends.
    pub regex: Option<Regex>,
    /// The convention of each kind with a `[filenames.<kind>]` table.
    pub kinds: Vec<(String, FilenameConfig)>,
    /// The `lint.toml` key the pattern came from, for messages.
    pub pattern_key: String,
}

impl Default for FilenameConfig {
    fn default() -> Self {
        Self {
            style: "slug".to_owned(),
            pattern: None,
            regex: None,
            kinds: Vec::new(),
            pattern_key: "[filenames].pattern".to_owned(),
        }
    }
}

/// Resolved lint settings.
#[derive(Debug, Clone)]
pub struct LintConfig {
    /// The checks a table configures, by name.
    pub checks: Vec<(String, CheckConfig)>,
    /// `metadata.required`.
    pub required_metadata: Vec<String>,
    /// `[filenames]`.
    pub filenames: FilenameConfig,
    /// `[queries]` `max_runtime`.
    pub max_runtime: Option<Duration>,
    /// `[codes]` and every `[<check>.codes]`: one table, whichever spells a
    /// code. Codes only `validate` reports are left out.
    pub codes: Levels,
    /// `[[overrides]]`, in order.
    pub overrides: Vec<Override>,
    /// What the file asks of the reader without refusing it: a retired
    /// code, or one only `validate` reports.
    pub warnings: Vec<String>,
}

impl Default for LintConfig {
    fn default() -> Self {
        Self {
            checks: Vec::new(),
            required_metadata: DEFAULT_REQUIRED_METADATA.map(str::to_owned).to_vec(),
            filenames: FilenameConfig::default(),
            max_runtime: None,
            codes: Vec::new(),
            overrides: Vec::new(),
            warnings: Vec::new(),
        }
    }
}

/// A `lint.toml` value opentide cannot use; the message names the key.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{message}")]
pub struct LintConfigError {
    /// The code of the fault (`lint_*`).
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
}

/// One fault of a layer, or something it asks of the reader (a warning).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Issue {
    /// The code (`lint_*`).
    pub code: &'static str,
    /// `error`, or `warning` for what loads.
    pub severity: Severity,
    /// What is wrong, naming the table.
    pub message: String,
    /// The key path in the layer's file, list indexes as decimal strings.
    pub field_path: Vec<String>,
}

/// The names of the workspace that `conditions` may use; `None` leaves them
/// unchecked.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Names {
    /// Every configured tenant.
    pub tenants: Option<BTreeSet<String>>,
    /// The statuses of `deployment.toml`.
    pub statuses: Option<BTreeSet<String>>,
}

fn quoted(names: &[String]) -> String {
    names
        .iter()
        .map(|name| repr::quote(name))
        .collect::<Vec<_>>()
        .join(", ")
}

fn entries(node: Node<'_>) -> crate::tree::Entries<'_> {
    match node.value() {
        Value::Map(entries) => entries,
        _ => crate::tree::Entries::default(),
    }
}

fn key_of(entry: crate::tree::Entry<'_>) -> String {
    entry.key.to_string()
}

/// What a layer's reading collects.
#[derive(Default)]
struct Reading {
    issues: Vec<Issue>,
}

impl Reading {
    // unproved(no-decision): one issue is put at the end of the list
    fn error(&mut self, code: &'static str, path: &[&str], message: String) {
        self.issues.push(Issue {
            code,
            severity: Severity::Error,
            message,
            field_path: path.iter().map(|part| (*part).to_owned()).collect(),
        });
    }

    // unproved(pending #5360)
    fn warning(&mut self, code: &'static str, path: &[&str], message: String) {
        self.error(code, path, message);
        if let Some(issue) = self.issues.last_mut() {
            issue.severity = Severity::Warning;
        }
    }

    /// `result`'s value, its error kept as an invalid value at `path`.
    // unproved(pending #5360)
    fn keep<T>(&mut self, path: &[&str], result: Result<T, String>) -> Option<T> {
        result
            .map_err(|message| self.error(codes::LINT_INVALID_VALUE, path, message))
            .ok()
    }
}

/// A layer's own part of what merges in a way of its own.
#[derive(Default)]
struct Layer {
    codes: Levels,
    overrides: Vec<Override>,
}

/// The layers of `lint.toml`, the first read first: each the table of one
/// file.
#[derive(Debug, Clone, Default)]
pub struct Layers(pub Vec<NodeRef>);

/// What [`Layers::read`] read.
#[derive(Debug, Clone)]
pub struct Read {
    /// The settings; `None` when a layer has an error.
    pub config: Option<LintConfig>,
    /// The issues of each layer, in the layers' order.
    pub issues: Vec<Vec<Issue>>,
}

impl Layers {
    /// Reads the layers, each checked alone, and merges them. `merged` is the
    /// tree the layers' tables merge to key by key.
    #[must_use]
    // unproved(pending #5360)
    pub fn read(&self, merged: Option<Node<'_>>, names: &Names) -> Read {
        let mut issues = Vec::with_capacity(self.0.len());
        let mut codes: Levels = Vec::new();
        let mut overrides: Vec<Override> = Vec::new();
        for layer in &self.0 {
            let mut reading = Reading::default();
            let own = read_layer(layer.node(), names, true, &mut reading);
            for (name, level) in own.codes {
                set_level(&mut codes, name, level);
            }
            overrides = merge_by_name(overrides, own.overrides, |entry| &entry.name);
            issues.push(reading.issues);
        }
        let all = || issues.iter().flatten();
        let failed = all().any(|issue| issue.severity == Severity::Error);
        let config = (!failed).then(|| {
            let warnings = all().map(|issue| issue.message.clone()).collect();
            LintConfig {
                codes,
                overrides,
                warnings,
                ..tables(merged)
            }
        });
        Read { config, issues }
    }

    /// [`Layers::read`] for a run, which stops on the first error.
    ///
    /// # Errors
    ///
    /// The first error of the layers, with how many more there are.
    // unproved(pending #5360)
    pub fn config(
        &self,
        merged: Option<Node<'_>>,
        names: &Names,
    ) -> Result<LintConfig, LintConfigError> {
        let read = self.read(merged, names);
        read.config
            .ok_or_else(|| first_error(read.issues.into_iter().flatten()))
    }
}

/// The first error of `issues`, saying how many more there are.
// unproved(pending #5360)
fn first_error(issues: impl Iterator<Item = Issue>) -> LintConfigError {
    let mut errors = issues.filter(|issue| issue.severity == Severity::Error);
    let Some(first) = errors.next() else {
        return LintConfigError {
            code: codes::LINT_INVALID_VALUE,
            message: format!("{SOURCE} cannot be read"),
        };
    };
    let message = match errors.count() {
        0 => first.message,
        more => format!("{} (and {more} more)", first.message),
    };
    LintConfigError {
        code: first.code,
        message,
    }
}

/// Reads one `lint` table on its own, or the merged one, for a reader that
/// needs what the checks demand. A code set in two tables is not a fault here:
/// two layers may have set it.
///
/// # Errors
///
/// The first problem, in the order of the file, with a message naming the key.
// unproved(pending #5360)
pub fn parse_lint_config(raw: Option<Node<'_>>) -> Result<LintConfig, LintConfigError> {
    let Some(raw) = raw else {
        return Ok(LintConfig::default());
    };
    let mut reading = Reading::default();
    let own = read_layer(raw, &Names::default(), false, &mut reading);
    if reading
        .issues
        .iter()
        .any(|issue| issue.severity == Severity::Error)
    {
        return Err(first_error(reading.issues.into_iter()));
    }
    Ok(LintConfig {
        codes: own.codes,
        overrides: own.overrides,
        warnings: reading
            .issues
            .into_iter()
            .map(|issue| issue.message)
            .collect(),
        ..tables(Some(raw))
    })
}

/// Sets `name` to `level`: a code has one setting.
// unproved(pending #5360)
fn set_level(levels: &mut Levels, name: String, level: Level) {
    match levels.iter_mut().find(|(known, _)| *known == name) {
        Some((_, own)) => *own = level,
        None => levels.push((name, level)),
    }
}

/// The checks' tables of a tree whose layers hold no error.
// unproved(pending #5360)
fn tables(raw: Option<Node<'_>>) -> LintConfig {
    let mut config = LintConfig::default();
    for name in CHECK_NAMES {
        let Some(table) = raw.and_then(|raw| raw.get(name)) else {
            continue;
        };
        let place = format!("{SOURCE} [{name}]");
        config.checks.push((
            name.to_owned(),
            CheckConfig {
                enabled: !matches!(
                    table.get("enabled").map(Node::value),
                    Some(Value::Bool(false))
                ),
                severity: table
                    .get("severity")
                    .and_then(|node| Level::parse(node.as_str()?)),
            },
        ));
        match name {
            "metadata" => {
                if let Some(Ok(required)) = table
                    .get("required")
                    .map(|required| required_metadata(required, &place))
                {
                    config.required_metadata = required;
                }
            }
            "filenames" => {
                if let Ok(filenames) = filename_config(table, "filenames", None) {
                    config.filenames = filenames;
                }
            }
            "queries" => {
                config.max_runtime = table
                    .get("max_runtime")
                    .and_then(|node| max_runtime(node, &place).ok());
            }
            _ => {}
        }
    }
    config
}

/// Checks one layer, and reads what merges in a way of its own. `whole` says
/// that the layer is one file, where a code has one place.
// unproved(pending #5360)
fn read_layer(raw: Node<'_>, names: &Names, whole: bool, out: &mut Reading) -> Layer {
    let mut layer = Layer::default();
    if !matches!(raw.value(), Value::Map(_)) {
        out.error(
            codes::LINT_INVALID_VALUE,
            &[],
            format!("{SOURCE} must hold tables"),
        );
        return layer;
    }
    let known = || CHECK_NAMES.into_iter().chain(["codes", "overrides"]);
    for entry in entries(raw) {
        let key = key_of(entry);
        if !known().any(|table| table == key) {
            let hint = ending(&key, known());
            out.error(
                codes::LINT_UNKNOWN_KEY,
                &[&key],
                format!(
                    "{SOURCE}: unknown table {}{hint} Known tables: {}",
                    repr::quote(&key),
                    known().collect::<Vec<_>>().join(", ")
                ),
            );
        }
    }
    if let Some(table) = raw.get("codes") {
        let place = format!("{SOURCE} [codes]");
        layer.codes = levels(table, &place, &["codes"], Table::Any, out);
    }
    for name in CHECK_NAMES {
        let Some(table) = raw.get(name) else {
            continue;
        };
        for (code, level) in check_table(table, name, out) {
            if whole && layer.codes.iter().any(|(known, _)| *known == code) {
                out.error(
                    codes::LINT_CODE_TWICE,
                    &[name, "codes", &code],
                    format!(
                        "{SOURCE} sets {} in [codes] and in [{name}.codes]: keep one",
                        repr::quote(&code)
                    ),
                );
            }
            set_level(&mut layer.codes, code, level);
        }
    }
    if let Some(list) = raw.get("overrides") {
        layer.overrides = overrides(list, names, out);
    }
    let reported = || CATALOGUE.lints.values().filter(|lint| lint.is_reported());
    several_old_codes(reported(), &layer.codes, "[codes]", &["codes"], out);
    for entry in &layer.overrides {
        let place = format!("[[overrides]] {}", repr::quote(&entry.name));
        several_old_codes(reported(), &entry.codes, &place, &["overrides"], out);
    }
    layer
}

/// Says which entry to write where a table sets several codes that one of
/// `lints` took over in one language or platform: the most severe of them counts.
// unproved(pending #5360)
fn several_old_codes<'a>(
    lints: impl Iterator<Item = &'a Entry>,
    levels: &Levels,
    place: &str,
    path: &[&str],
    out: &mut Reading,
) {
    let set = |code: &str| {
        levels
            .iter()
            .find_map(|(name, level)| (name == code).then_some(*level))
    };
    for lint in lints {
        if set(&lint.code).is_some() {
            continue;
        }
        for (scope, old) in &lint.replaces {
            let found: Vec<(&str, Level)> = old
                .iter()
                .filter_map(|code| Some((code.as_str(), set(code)?)))
                .collect();
            let [(_, first), _, ..] = found.as_slice() else {
                continue;
            };
            let level = found
                .iter()
                .fold(*first, |most, (_, level)| most.most_severe(*level));
            let names: Vec<&str> = found.iter().map(|(code, _)| *code).collect();
            out.warning(
                codes::LINT_CODE_WITHOUT_EFFECT,
                path,
                format!(
                    "{SOURCE} {place}: {} replaced {} for {scope}, and the most severe level \
                     counts. Write {} = {}",
                    lint.code,
                    names.join(" and "),
                    lint.code,
                    repr::quote(level.name())
                ),
            );
        }
    }
}

/// Checks a `[<check>]` table, and returns its `codes`.
// unproved(pending #5360)
fn check_table(table: Node<'_>, name: &str, out: &mut Reading) -> Levels {
    let place = format!("{SOURCE} [{name}]");
    if !matches!(table.value(), Value::Map(_)) {
        out.error(
            codes::LINT_INVALID_VALUE,
            &[name],
            format!("{place} must be a table"),
        );
        return Vec::new();
    }
    let known = check_keys(name);
    for entry in entries(table) {
        let key = key_of(entry);
        if known.contains(&key.as_str()) {
            continue;
        }
        let message = if name == "filenames" && matches!(entry.value.value(), Value::Map(_)) {
            format!(
                "{SOURCE} [filenames.{key}]: unknown object kind {}. Known kinds: {}",
                repr::quote(&key),
                FILENAME_KINDS.join(", ")
            )
        } else {
            format!(
                "{place}: unknown key {}. Known keys: {}",
                repr::quote(&key),
                known.join(", ")
            )
        };
        out.error(codes::LINT_UNKNOWN_KEY, &[name, &key], message);
    }
    if let Some(node) = table.get("enabled")
        && !matches!(node.value(), Value::Bool(_))
    {
        out.error(
            codes::LINT_INVALID_VALUE,
            &[name, "enabled"],
            format!(
                "{place}.enabled must be true or false, got {}",
                repr::node(node)
            ),
        );
    }
    if let Some(node) = table.get("severity")
        && !node
            .as_str()
            .and_then(Level::parse)
            .is_some_and(|level| level != Level::Off)
    {
        out.error(
            codes::LINT_INVALID_VALUE,
            &[name, "severity"],
            format!(
                "{place}.severity must be one of {}, got {}",
                level_names(&LEVELS[..4]),
                repr::node(node)
            ),
        );
    }
    match name {
        "metadata" => {
            if let Some(node) = table.get("required") {
                out.keep(&[name, "required"], required_metadata(node, &place));
            }
        }
        "filenames" => {
            if let Err((path, code, message)) = filename_config(table, "filenames", None) {
                let path: Vec<&str> = path.iter().map(String::as_str).collect();
                out.error(code, &path, message);
            }
        }
        "queries" => {
            if let Some(node) = table.get("max_runtime") {
                out.keep(&[name, "max_runtime"], max_runtime(node, &place));
            }
        }
        _ => {}
    }
    table.get("codes").map_or_else(Vec::new, |node| {
        let place = format!("{SOURCE} [{name}.codes]");
        levels(node, &place, &[name, "codes"], Table::Check(name), out)
    })
}

/// `max_runtime`: a duration above zero.
// unproved(pending #5360)
fn max_runtime(node: Node<'_>, place: &str) -> Result<Duration, String> {
    node.as_str()
        .and_then(|text| opentide_core::duration::duration_seconds(text, false).ok())
        .and_then(|seconds| u64::try_from(seconds).ok())
        .map(Duration::from_secs)
        .ok_or_else(|| {
            format!(
                "{place}.max_runtime must be a duration such as \"60s\", got {}",
                repr::node(node)
            )
        })
}

// unproved(no-promise): the wording of a list in a message
fn level_names(levels: &[Level]) -> String {
    levels
        .iter()
        .map(|level| level.name())
        .collect::<Vec<_>>()
        .join(", ")
}

/// The end of a sentence on an unknown name: `. Did you mean "x"?` with the name
/// of `known` nearest to it, or a full stop.
// unproved(no-promise): the wording of the end of a message
fn ending<'a>(name: &str, known: impl IntoIterator<Item = &'a str>) -> String {
    let near = nearest(name, known);
    if near.is_empty() {
        ".".to_owned()
    } else {
        near
    }
}

/// `. Did you mean "x"?` for the name of `known` nearest to `name`.
// unproved(no-promise): the wording around a suggested name
fn nearest<'a>(name: &str, known: impl IntoIterator<Item = &'a str>) -> String {
    opentide_core::suggest::closest(name, known).map_or_else(String::new, |near| {
        format!(". Did you mean {}?", repr::quote(near))
    })
}

/// Which names a table of levels takes.
#[derive(Clone, Copy)]
enum Table<'a> {
    /// Every code and every group.
    Any,
    /// The codes of one check.
    Check(&'a str),
}

/// A table of levels: each key a code or a group, each value a level. A code
/// that sets nothing here is left out, with a warning.
// unproved(pending #5360)
fn levels(
    node: Node<'_>,
    place: &str,
    path: &[&str],
    table: Table<'_>,
    out: &mut Reading,
) -> Levels {
    if !matches!(node.value(), Value::Map(_)) {
        out.error(
            codes::LINT_INVALID_VALUE,
            path,
            format!("{place} must be a table"),
        );
        return Vec::new();
    }
    let mut levels = Vec::new();
    for entry in entries(node) {
        let name = key_of(entry);
        let mut at = path.to_vec();
        at.push(&name);
        if let Some((_, replacement)) = RETIRED_CODES.iter().find(|(old, _)| *old == name) {
            out.warning(
                codes::LINT_CODE_WITHOUT_EFFECT,
                &at,
                format!(
                    "{place}: code {} is retired and has no effect: {replacement}",
                    repr::quote(&name)
                ),
            );
            continue;
        }
        let sets = known_name(&name, place, &at, table, out);
        let level = entry.value.as_str().and_then(Level::parse);
        match level {
            Some(level) if sets => levels.push((name, level)),
            Some(_) => {}
            None => out.error(
                codes::LINT_INVALID_VALUE,
                &at,
                format!(
                    "{place}.{name} must be one of {}, got {}",
                    level_names(&LEVELS),
                    repr::node(entry.value)
                ),
            ),
        }
    }
    levels
}

/// Whether a setting on `name` in `table` sets the level of a lint; a name the
/// table does not take is reported.
// unproved(pending #5360)
fn known_name(name: &str, place: &str, at: &[&str], table: Table<'_>, out: &mut Reading) -> bool {
    let any = matches!(table, Table::Any);
    if any && GROUPS.contains(&name) {
        return true;
    }
    let validate_only = CATALOGUE.validate_only.contains(name);
    let owner = if validate_only {
        // The queries check is where such a code was accepted before.
        "queries"
    } else if let Some(lint) = CATALOGUE.lint(name) {
        lint.check.as_str()
    } else {
        let groups = GROUPS.into_iter().filter(|_| any);
        let hint = nearest(name, CATALOGUE.codes().chain(groups));
        out.error(
            codes::LINT_UNKNOWN_CODE,
            at,
            format!("{place}: unknown code {}{hint}", repr::quote(name)),
        );
        return false;
    };
    if let Table::Check(check) = table
        && check != owner
    {
        out.error(
            codes::LINT_UNKNOWN_CODE,
            at,
            format!(
                "{place}: code {} belongs to the {owner} check; set it under [{owner}.codes]",
                repr::quote(name)
            ),
        );
        return false;
    }
    if validate_only {
        out.warning(
            codes::LINT_CODE_WITHOUT_EFFECT,
            at,
            format!(
                "{place}: code {} has no effect: only opentide validate reports it",
                repr::quote(name)
            ),
        );
    }
    !validate_only
}

/// `[[overrides]]`: the entries that hold no error.
// unproved(pending #5360)
fn overrides(list: Node<'_>, names: &Names, out: &mut Reading) -> Vec<Override> {
    let Value::Seq(items) = list.value() else {
        out.error(
            codes::LINT_INVALID_VALUE,
            &["overrides"],
            format!("{SOURCE} [[overrides]] must be a list of tables"),
        );
        return Vec::new();
    };
    let mut read: Vec<Override> = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let at = index.to_string();
        let Some(entry) = override_entry(item, &at, index, names, out) else {
            continue;
        };
        if read.iter().any(|known| known.name == entry.name) {
            out.error(
                codes::LINT_DUPLICATE_NAME,
                &["overrides", &at, "name"],
                format!(
                    "{SOURCE} [[overrides]] #{}: name {} is used by an earlier entry of the \
                     same file",
                    index + 1,
                    repr::quote(&entry.name)
                ),
            );
        }
        read.push(entry);
    }
    read
}

// unproved(pending #5360)
fn override_entry(
    item: Node<'_>,
    at: &str,
    index: usize,
    names: &Names,
    out: &mut Reading,
) -> Option<Override> {
    const KEYS: [&str; 4] = ["name", "conditions", "codes", "allow"];
    let place = format!("{SOURCE} [[overrides]] #{}", index + 1);
    if !matches!(item.value(), Value::Map(_)) {
        out.error(
            codes::LINT_INVALID_VALUE,
            &["overrides", at],
            format!("{place} must be a table"),
        );
        return None;
    }
    for entry in entries(item) {
        let key = key_of(entry);
        if !KEYS.contains(&key.as_str()) {
            out.error(
                codes::LINT_UNKNOWN_KEY,
                &["overrides", at, &key],
                format!(
                    "{place}: unknown key {}. Known keys: {}",
                    repr::quote(&key),
                    KEYS.join(", ")
                ),
            );
        }
    }
    for key in &KEYS[..3] {
        if item.get(key).is_none() {
            out.error(
                codes::LINT_MISSING_KEY,
                &["overrides", at],
                format!("{place}: missing {key}"),
            );
        }
    }
    let name = item.get("name").and_then(|node| {
        let name = node.as_str().filter(|name| !name.trim().is_empty());
        if name.is_none() {
            out.error(
                codes::LINT_INVALID_VALUE,
                &["overrides", at, "name"],
                format!(
                    "{place}.name must be a text that is not blank, got {}",
                    repr::node(node)
                ),
            );
        }
        name.map(str::to_owned)
    });
    let conditions = item
        .get("conditions")
        .map(|node| conditions(node, &place, at, names, out));
    let levels = item.get("codes").map(|node| {
        let place = format!("{place}.codes");
        if matches!(node.value(), Value::Map(set) if set.is_empty()) {
            out.error(
                codes::LINT_MISSING_KEY,
                &["overrides", at, "codes"],
                format!("{place} is empty: name at least one code or group"),
            );
        }
        levels(node, &place, &["overrides", at, "codes"], Table::Any, out)
    });
    let allow = item.get("allow").and_then(|node| match node.value() {
        Value::Bool(allow) => Some(allow),
        _ => {
            out.error(
                codes::LINT_INVALID_VALUE,
                &["overrides", at, "allow"],
                format!(
                    "{place}.allow must be true or false, got {}",
                    repr::node(node)
                ),
            );
            None
        }
    });
    Some(Override {
        name: name?,
        conditions: conditions?,
        codes: levels?,
        allow,
    })
}

/// An entry's `conditions`.
// unproved(pending #5360)
fn conditions(
    node: Node<'_>,
    place: &str,
    at: &str,
    names: &Names,
    out: &mut Reading,
) -> Conditions {
    let place = format!("{place}.conditions");
    let mut read = Conditions::default();
    let Value::Map(keys) = node.value() else {
        out.error(
            codes::LINT_INVALID_VALUE,
            &["overrides", at, "conditions"],
            format!("{place} must be a table"),
        );
        return read;
    };
    if keys.is_empty() {
        out.error(
            codes::LINT_EMPTY_CONDITIONS,
            &["overrides", at, "conditions"],
            format!("{place} is empty: [codes] is for every object"),
        );
    }
    for entry in keys {
        let key = key_of(entry);
        let path = ["overrides", at, "conditions", key.as_str()];
        let slot = match key.as_str() {
            "kinds" => &mut read.kinds,
            "paths" => &mut read.paths,
            "objective_priority" => &mut read.objective_priority,
            "platforms" => &mut read.platforms,
            "tenants" => &mut read.tenants,
            "severity" => &mut read.severity,
            "status" => &mut read.status,
            "flags" => &mut read.flags,
            "uses" => &mut read.uses,
            _ => {
                let hint = ending(&key, CONDITION_KEYS);
                out.error(
                    codes::LINT_UNKNOWN_KEY,
                    &path,
                    format!(
                        "{place}: unknown key {}{hint} Known keys: {}",
                        repr::quote(&key),
                        CONDITION_KEYS.join(", ")
                    ),
                );
                continue;
            }
        };
        let Some(values) = texts(entry.value) else {
            out.error(
                codes::LINT_INVALID_VALUE,
                &path,
                format!(
                    "{place}.{key} must be a list of texts that are not empty, got {}",
                    repr::node(entry.value)
                ),
            );
            continue;
        };
        if values.is_empty() {
            out.error(
                codes::LINT_EMPTY_CONDITIONS,
                &path,
                format!("{place}.{key} is empty, so nothing matches it"),
            );
        }
        for value in &values {
            condition_value(&key, value, &place, &path, names, out);
        }
        *slot = Some(values);
    }
    read
}

/// A list of texts, none empty.
// unproved(pending #5360)
fn texts(node: Node<'_>) -> Option<Vec<String>> {
    let Value::Seq(items) = node.value() else {
        return None;
    };
    items
        .iter()
        .map(|item| match item.value() {
            Value::Str(text) if !text.is_empty() => Some(text.to_string()),
            _ => None,
        })
        .collect()
}

/// Reports a value of a condition that names nothing, and a path that can
/// match nothing. An objective's priority is free text, and so is a flag.
// unproved(pending #5360)
fn condition_value(
    key: &str,
    value: &str,
    place: &str,
    path: &[&str],
    names: &Names,
    out: &mut Reading,
) {
    if key == "paths" {
        if value.split('/').any(|part| matches!(part, "" | "." | "..")) {
            out.error(
                codes::LINT_INVALID_VALUE,
                path,
                format!(
                    "{place}.paths: {} can match no path. Write it from the workspace root, \
                     such as \"objects/rules/*.yaml\"",
                    repr::quote(value)
                ),
            );
        }
        return;
    }
    let held = |names: &'_ Option<BTreeSet<String>>| {
        names
            .as_ref()
            .map(|names| names.iter().cloned().collect::<Vec<String>>())
    };
    let listed = |names: &[&str]| Some(names.iter().map(|name| (*name).to_owned()).collect());
    let known: Option<Vec<String>> = match key {
        "kinds" => listed(&KINDS),
        "severity" => listed(&ALERT_SEVERITIES),
        "uses" => listed(&USES),
        "platforms" => listed(&PlatformId::ALL.map(PlatformId::as_str)),
        "tenants" => held(&names.tenants),
        "status" => held(&names.statuses),
        _ => None,
    };
    let Some(known) = known else {
        return;
    };
    if !known.iter().any(|name| name == value) {
        let hint = ending(value, known.iter().map(String::as_str));
        out.error(
            codes::LINT_UNKNOWN_SELECTOR,
            path,
            format!(
                "{place}.{key}: {} does not exist{hint} Known values: {}",
                repr::quote(value),
                known.join(", ")
            ),
        );
    }
}

// unproved(pending #5360)
fn compile(raw: &str, place: &str) -> Result<Regex, String> {
    // The pattern is checked as written, then anchored on its parsed form
    // (`fullmatch`): wrapping the text would accept an unbalanced `a)(b`,
    // and a verbose (`(?x)`) comment at its end would swallow the wrapper's
    // `)`. The HIR prints as an equivalent pattern without flags or comments.
    Regex::new(raw)
        .and_then(|_| {
            let hir = regex_syntax::Parser::new()
                .parse(raw)
                .map_err(|error| regex::Error::Syntax(error.to_string()))?;
            Regex::new(&format!(r"\A(?:{hir})\z"))
        })
        .map_err(|error| {
            let reason = error
                .to_string()
                .lines()
                .rev()
                .find(|line| !line.trim().is_empty())
                .unwrap_or_default()
                .trim()
                .to_owned();
            format!("{place}.pattern: invalid regular expression {raw:?}: {reason}")
        })
}

/// What is wrong with a `[filenames]` table: where, the code, and why.
type FilenamesFault = (Vec<String>, &'static str, String);

// unproved(pending #5360)
fn filename_config(
    table: Node<'_>,
    key: &str,
    base: Option<&FilenameConfig>,
) -> Result<FilenameConfig, FilenamesFault> {
    let place = format!("{SOURCE} [{key}]");
    let invalid = |name: &str, message: String| {
        let path = key.split('.').chain([name]).map(str::to_owned).collect();
        (path, codes::LINT_INVALID_VALUE, message)
    };
    let style = match table.get("style") {
        None => base.map_or_else(|| "slug".to_owned(), |base| base.style.clone()),
        Some(node) => match node.as_str() {
            Some(text) if FILENAME_STYLES.contains(&text) => text.to_owned(),
            _ => {
                return Err(invalid(
                    "style",
                    format!(
                        "{place}.style must be one of {}, got {}",
                        FILENAME_STYLES.join(", "),
                        repr::node(node)
                    ),
                ));
            }
        },
    };
    let mut pattern = base.and_then(|base| base.pattern.clone());
    let mut regex = base.and_then(|base| base.regex.clone());
    let mut pattern_key = base.map_or_else(
        || format!("[{key}].pattern"),
        |base| base.pattern_key.clone(),
    );
    if let Some(node) = table.get("pattern") {
        let Value::Str(raw) = node.value() else {
            return Err(invalid(
                "pattern",
                format!("{place}.pattern must be a string, got {}", repr::node(node)),
            ));
        };
        if raw.is_empty() {
            return Err(invalid(
                "pattern",
                format!("{place}.pattern must not be empty"),
            ));
        }
        regex = Some(compile(raw, &place).map_err(|message| invalid("pattern", message))?);
        pattern = Some(raw.to_string());
        pattern_key = format!("[{key}].pattern");
    }
    let mut config = FilenameConfig {
        style,
        pattern,
        regex,
        kinds: Vec::new(),
        pattern_key,
    };
    if base.is_some() {
        return Ok(config);
    }
    for kind in FILENAME_KINDS {
        let Some(own) = table.get(kind) else {
            continue;
        };
        if !matches!(own.value(), Value::Map(_)) {
            return Err(invalid(
                kind,
                format!("{place}.{kind} must be a table, got {}", repr::node(own)),
            ));
        }
        let mut unknown: Vec<String> = entries(own)
            .iter()
            .map(key_of)
            .filter(|name| name != "style" && name != "pattern")
            .collect();
        unknown.sort();
        if let Some(first) = unknown.first() {
            return Err((
                vec![key.to_owned(), kind.to_owned(), first.clone()],
                codes::LINT_UNKNOWN_KEY,
                format!(
                    "{SOURCE} [{key}.{kind}]: unknown key(s) {}. Known keys: pattern, style",
                    quoted(&unknown)
                ),
            ));
        }
        let own_config = filename_config(own, &format!("{key}.{kind}"), Some(&config))?;
        config.kinds.push((kind.to_owned(), own_config));
    }
    Ok(config)
}

// unproved(pending #5360)
fn required_metadata(value: Node<'_>, place: &str) -> Result<Vec<String>, String> {
    let Value::Seq(items) = value.value() else {
        return Err(format!("{place}.required must be a list of metadata keys"));
    };
    let mut names = Vec::with_capacity(items.len());
    for item in items {
        let Value::Str(name) = item.value() else {
            return Err(format!("{place}.required must be a list of metadata keys"));
        };
        names.push(name.to_string());
    }
    let unknown: Vec<String> = names
        .iter()
        .filter(|name| !METADATA_KEYS.contains(&name.as_str()))
        .cloned()
        .collect();
    if !unknown.is_empty() {
        return Err(format!(
            "{place}.required: unknown metadata field(s) {}. Known fields: {}",
            quoted(&unknown),
            METADATA_KEYS.join(", ")
        ));
    }
    let mut unique: Vec<String> = Vec::new();
    for name in names {
        if !unique.contains(&name) {
            unique.push(name);
        }
    }
    Ok(unique)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;

    fn filenames(text: &str) -> Result<LintConfig, LintConfigError> {
        let document = parse(text).unwrap();
        parse_lint_config(Some(document.node()))
    }

    #[test]
    fn a_pattern_is_checked_as_written_and_matches_the_whole_stem() {
        assert!(filenames("[filenames]\npattern = \"a)(b\"\n").is_err());
        let config = filenames("[filenames]\npattern = \"a|b\"\n").unwrap();
        let regex = config.filenames.regex.unwrap();
        assert!(regex.is_match("a"));
        assert!(!regex.is_match("ab"));
        assert!(!regex.is_match("xa"));
        let either = filenames("[filenames]\npattern = \"a|ab\"\n").unwrap();
        assert!(either.filenames.regex.unwrap().is_match("ab"));
    }

    #[test]
    fn a_verbose_pattern_ending_in_a_comment_is_anchored() {
        // Wrapped as text, `\A(?:(?x)a # c)\z` has its `)` commented out.
        let config = filenames("[filenames]\npattern = '(?x)a # c'\n").unwrap();
        assert_eq!(config.filenames.pattern.as_deref(), Some("(?x)a # c"));
        let regex = config.filenames.regex.unwrap();
        assert!(regex.is_match("a"));
        assert!(!regex.is_match("a # c"));
        assert!(!regex.is_match("ab"));
        let flags = filenames("[filenames]\npattern = '(?i)r-[a-z]+'\n").unwrap();
        let regex = flags.filenames.regex.unwrap();
        assert!(regex.is_match("R-ABC"));
        assert!(!regex.is_match("R-ABC-"));
    }

    #[test]
    fn codes_tables_set_a_level_per_code_whichever_table_spells_it() {
        let config = filenames(
            "[codes]\nevasion = \"advisory\"\n[queries]\nseverity = \"warning\"\n[queries.codes]\nkql_join_summarize_before_project = \"info\"\nkql_unknown_table = \"off\"\n[filenames.codes]\nfilename_mismatch = \"error\"\n",
        )
        .unwrap();
        let queries = CheckConfig {
            enabled: true,
            severity: Some(Level::Warning),
        };
        let names = CheckConfig {
            enabled: true,
            severity: None,
        };
        assert_eq!(
            config.checks,
            [
                ("filenames".to_owned(), names),
                ("queries".to_owned(), queries)
            ]
        );
        let set: Vec<(&str, Level)> = config
            .codes
            .iter()
            .map(|(name, level)| (name.as_str(), *level))
            .collect();
        assert_eq!(
            set,
            [
                ("evasion", Level::Advisory),
                ("filename_mismatch", Level::Error),
                ("kql_join_summarize_before_project", Level::Info),
                ("kql_unknown_table", Level::Off),
            ]
        );
    }

    #[test]
    fn an_unknown_code_is_refused_with_the_nearest_known_one() {
        let error = filenames("[queries.codes]\nkql_unknown_tabel = \"off\"\n").unwrap_err();
        assert_eq!(
            error.message,
            "lint.toml [queries.codes]: unknown code \"kql_unknown_tabel\". Did you mean \"kql_unknown_table\"?"
        );
        let far = filenames("[queries.codes]\nzzzzzzzzzzzzzzzz = \"off\"\n").unwrap_err();
        assert_eq!(
            far.message,
            "lint.toml [queries.codes]: unknown code \"zzzzzzzzzzzzzzzz\""
        );
    }

    #[test]
    fn a_code_under_the_wrong_check_is_refused_naming_its_own() {
        let error = filenames("[filenames.codes]\nkql_unknown_table = \"off\"\n").unwrap_err();
        assert_eq!(
            error.message,
            "lint.toml [filenames.codes]: code \"kql_unknown_table\" belongs to the queries check; set it under [queries.codes]"
        );
        assert!(filenames("[queries.codes]\nfilename_mismatch = \"off\"\n").is_err());
    }

    #[test]
    fn a_codes_value_is_a_severity_or_off() {
        let error = filenames("[queries.codes]\nkql_unknown_table = \"fatal\"\n").unwrap_err();
        assert_eq!(
            error.message,
            "lint.toml [queries.codes].kql_unknown_table must be one of error, warning, advisory, info, off, got \"fatal\""
        );
        assert!(filenames("[queries.codes]\nkql_unknown_table = true\n").is_err());
        let table = filenames("[queries]\ncodes = \"off\"\n").unwrap_err();
        assert_eq!(table.message, "lint.toml [queries.codes] must be a table");
    }

    #[test]
    fn every_lint_names_its_check() {
        for lint in CATALOGUE.lints.values() {
            assert!(CHECK_NAMES.contains(&lint.check.as_str()), "{}", lint.code);
            assert_eq!(check_of_code(&lint.code), Some(lint.check.as_str()));
        }
        assert_eq!(check_of_code("kql_unknown_table"), Some("queries"));
        assert_eq!(check_of_code("nope"), None);
    }

    #[test]
    fn a_retired_code_is_accepted_with_a_warning_naming_its_replacement() {
        let config =
            filenames("[filenames.codes]\nfilename_slug = \"off\"\nfilename_mismatch = \"info\"\n")
                .unwrap();
        assert_eq!(
            config.codes,
            [("filename_mismatch".to_owned(), Level::Info)]
        );
        assert_eq!(
            config.warnings,
            [
                "lint.toml [filenames.codes]: code \"filename_slug\" is retired and has no effect: lint reports it as filename_mismatch, under [filenames.codes]"
            ]
        );
        // Under any check, and whatever its value: it is not read.
        let anywhere = filenames("[queries.codes]\nmissing_author = \"nonsense\"\n").unwrap();
        assert_eq!(anywhere.warnings.len(), 1);
        for (code, _) in RETIRED_CODES {
            assert_eq!(check_of_code(code), None, "{code} is retired, not known");
        }
    }

    #[test]
    fn a_lint_that_took_over_several_set_codes_names_the_entry_to_write() {
        let lint = CATALOGUE.lint("schedule_gap").unwrap();
        let said = |levels: &[(&str, Level)]| {
            let levels: Levels = levels
                .iter()
                .map(|(code, level)| ((*code).to_owned(), *level))
                .collect();
            let mut out = Reading::default();
            several_old_codes(
                std::iter::once(lint),
                &levels,
                "[codes]",
                &["codes"],
                &mut out,
            );
            out.issues
        };
        let old = [
            ("eql_maxspan_lookback", Level::Info),
            ("eql_maxspan_window", Level::Warning),
        ];
        let issues = said(&old);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, codes::LINT_CODE_WITHOUT_EFFECT);
        assert_eq!(issues[0].severity, Severity::Warning);
        assert_eq!(issues[0].field_path, ["codes"]);
        assert_eq!(
            issues[0].message,
            "lint.toml [codes]: schedule_gap replaced eql_maxspan_lookback and eql_maxspan_window \
             for eql, and the most severe level counts. Write schedule_gap = \"warning\""
        );
        // One old code alone is its setting, and the lint's own entry wins.
        assert!(said(&old[..1]).is_empty());
        assert!(said(&[old[0], old[1], ("schedule_gap", Level::Off)]).is_empty());
    }
}
