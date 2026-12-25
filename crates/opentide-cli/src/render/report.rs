//! Findings as report files: SARIF 2.1.0 for code scanning, Code Climate JSON for GitLab.
//!
//! `validate --format sarif` and `lint --format codequality` build their
//! document here from the same [`Diagnostic`]s the code frames print. SARIF's
//! rules are every code validation and lint can emit, each described by its
//! `opentide explain` page, so an alert links to what the code means and how
//! to fix it. Columns are Unicode code points, and the run says so
//! (`columnKind: unicodeCodePoints`). Paths are relative to the repository
//! (the CI checkout when known, else the workspace), percent-encoded and based
//! on `%SRCROOT%`. A finding that names no file is left out of both reports:
//! code scanning and Code Quality both need a file; the job log and the
//! summary still carry it.

use super::codeframe::PATH_SAFE;
use super::diagnostic::{Diagnostic, Severity};
use super::summary::{DIAGNOSTICS_DOCS_URL, explain_url};
use crate::envelope::{Failure, code};
use crate::json::Json;
use regex::Regex;
use std::collections::{BTreeSet, HashMap};
use std::sync::LazyLock;

/// The SARIF schema a log names.
pub const SARIF_SCHEMA: &str = "https://json.schemastore.org/sarif-2.1.0.json";
/// The `version` a SARIF log declares.
pub const SARIF_VERSION: &str = "2.1.0";
/// The base every `artifactLocation.uri` resolves against: the repository root.
pub const SRCROOT: &str = "%SRCROOT%";

/// `--format`: the code frames people read, or a report file for a CI service.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ReportFormat {
    /// Code frames.
    #[default]
    Text,
    /// SARIF 2.1.0.
    Sarif,
    /// GitLab Code Quality.
    Codequality,
}

impl ReportFormat {
    /// `text`, `sarif` or `codequality`.
    pub fn as_str(self) -> &'static str {
        match self {
            ReportFormat::Text => "text",
            ReportFormat::Sarif => "sarif",
            ReportFormat::Codequality => "codequality",
        }
    }
}

/// `--format`'s help.
pub const FORMAT_HELP: &str = "text: code frames. sarif: SARIF 2.1.0 for code scanning. codequality: GitLab Code Quality (Code Climate JSON). A report goes to --output, or to stdout instead of the text";
/// `--output`'s help.
pub const OUTPUT_HELP: &str =
    "Write the --format report to this file and print the usual text output too";

/// The usage error (exit 2) for report options that would write nothing or break stdout.
///
/// `--output` writes the `--format` report, so it needs a report format;
/// `--json` owns stdout, so a report needs `--output` there.
pub fn check_report_options(format: ReportFormat, output: bool, json: bool) -> Option<Failure> {
    let message = if format == ReportFormat::Text && output {
        "--output needs --format sarif or --format codequality".to_owned()
    } else if json && format != ReportFormat::Text && !output {
        format!(
            "--format {} with --json needs --output: stdout holds the JSON document",
            format.as_str()
        )
    } else {
        return None;
    };
    let mut failure = Failure::new(code::USAGE_INVALID_VALUE, message);
    failure.argument = Some("--output".to_owned());
    Some(failure)
}

/// One code's `opentide explain` page, as a SARIF rule describes it.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize)]
pub struct RulePage {
    /// The code.
    pub code: String,
    /// Whether nothing reports it any more (it stays explainable, plan §3).
    #[serde(default)]
    pub retired: bool,
    /// The page's one-sentence summary; `None` without a page.
    #[serde(default)]
    pub summary: Option<String>,
    /// The page's Markdown.
    #[serde(default)]
    pub markdown: Option<String>,
}

/// Every code validation and lint can emit, and every code with a page, in code order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleCatalogue {
    /// The pages, sorted by code.
    pub rules: Vec<RulePage>,
}

static PAGE_SEVERITY: LazyLock<Regex> = LazyLock::new(|| {
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    Regex::new(r"(?m)^Severity: (error|warning|advisory|info|note)\b").expect("valid regex")
});
/// An explain page as the plain text SARIF wants in `help.text`
/// (`opentide_core::markdown`): its lines kept, a link as `text (url)`.
pub fn plain_text(markdown: &str) -> String {
    use opentide_core::markdown::{Lines, Links, Options, to_text};
    to_text(
        markdown,
        Options {
            links: Links::TextAndUrl,
            lines: Lines::Keep,
        },
    )
}

/// `vocab_unknown` as `VocabUnknown`.
fn rule_name(code: &str) -> String {
    code.split('_')
        .map(|part| {
            let mut chars = part.chars();
            chars.next().map_or_else(String::new, |first| {
                first.to_uppercase().collect::<String>() + &chars.as_str().to_lowercase()
            })
        })
        .collect()
}

/// A SARIF `reportingDescriptor` from a code's page.
// unproved(pending #5285)
pub fn sarif_rule(page: &RulePage) -> Json {
    let mut rule = vec![
        ("id", Json::str(&page.code)),
        ("name", Json::str(rule_name(&page.code))),
        ("helpUri", Json::str(explain_url(&page.code))),
    ];
    if page.retired {
        // Kept so a baseline or suppression that names it still resolves (plan §3).
        rule.push((
            "properties",
            Json::object([("tags", Json::Array(vec![Json::str("retired")]))]),
        ));
    }
    if let (Some(summary), Some(markdown)) = (&page.summary, &page.markdown) {
        rule.push((
            "shortDescription",
            Json::object([("text", Json::str(summary))]),
        ));
        rule.push((
            "fullDescription",
            Json::object([("text", Json::str(summary))]),
        ));
        rule.push((
            "help",
            Json::object([
                ("text", Json::str(plain_text(markdown))),
                ("markdown", Json::str(markdown)),
            ]),
        ));
        // A retired code's page names the severity it had while it was
        // reported; nothing reports it now, so it has no level to configure
        // (0.28.1 writes none for these codes).
        if !page.retired
            && let Some(found) = PAGE_SEVERITY.captures(markdown)
        {
            rule.push((
                "defaultConfiguration",
                Json::object([(
                    "level",
                    // SARIF has no `advisory` and no `info`.
                    Json::str(match &found[1] {
                        "advisory" | "info" => "note",
                        level => level,
                    }),
                )]),
            ));
        }
    }
    Json::object(rule)
}

fn int(value: usize) -> Json {
    i64::try_from(value).map_or(Json::UInt(value as u64), Json::Int)
}

/// A repository-relative path as a SARIF `artifactLocation`: a URI reference,
/// so a space, `#` or `%` is percent-encoded and `/` stays a separator.
pub fn artifact_location(path: &str) -> Json {
    Json::object([
        (
            "uri",
            Json::str(percent_encoding::utf8_percent_encode(path, PATH_SAFE).to_string()),
        ),
        ("uriBaseId", Json::str(SRCROOT)),
    ])
}

/// Stable across runs, line moves and rewordings; repeated findings get their
/// occurrence number. A schema error is hashed by its kind (`missing_field`,
/// `expected_string`), the engine's code, so the engine rewording a message
/// does not open every code-scanning alert again; a finding with no kind is
/// hashed by its message. A finding on the workspace is hashed by what it is
/// about (a table), wherever it is shown.
// unproved(pending #5285)
fn fingerprint(diagnostic: &Diagnostic, path: &str, seen: &mut HashMap<String, usize>) -> String {
    let field = diagnostic.field_path.join("/");
    let (path, field, what) = match (&diagnostic.subject, &diagnostic.kind) {
        // Shown in the first file it is found in, which another rule can take.
        (Some(subject), _) => ("", "", subject),
        (None, kind) => (
            path,
            field.as_str(),
            kind.as_ref().unwrap_or(&diagnostic.message),
        ),
    };
    let key = [diagnostic.code.as_str(), path, field, what].join("\u{1f}");
    let occurrence = seen.entry(key.clone()).or_insert(0);
    let digest = opentide_core::text::sha256_hex(format!("{key}\u{1f}{occurrence}").as_bytes());
    *occurrence += 1;
    digest
}

fn region(diagnostic: &Diagnostic) -> Option<Json> {
    let line = diagnostic.line?;
    let mut region = vec![("startLine", int(line))];
    if diagnostic.multiline()
        && let Some(last) = diagnostic.last_line()
    {
        region.push(("endLine", int(last)));
    }
    if let Some(column) = diagnostic.column {
        region.push(("startColumn", int(column)));
        if let Some(end_column) = diagnostic.end_column
            && (diagnostic.multiline() || end_column > column)
        {
            // SARIF's endColumn is exclusive, like ours, and on endLine.
            region.push(("endColumn", int(end_column)));
        }
    }
    Some(Json::object(region))
}

fn sarif_fixes(diagnostic: &Diagnostic, path: &str) -> Option<Json> {
    let fix = diagnostic
        .fix
        .as_ref()
        .filter(|fix| !fix.edits.is_empty())?;
    let replacements = fix
        .edits
        .iter()
        .map(|edit| {
            Json::object([
                (
                    "deletedRegion",
                    Json::object([
                        ("startLine", int(edit.line)),
                        ("startColumn", int(edit.column)),
                        ("endLine", int(edit.last_line())),
                        ("endColumn", int(edit.end_column)),
                    ]),
                ),
                (
                    "insertedContent",
                    Json::object([("text", Json::str(&edit.replacement))]),
                ),
            ])
        })
        .collect();
    let values: Vec<String> = fix
        .edits
        .iter()
        .map(|edit| format!("{:?}", edit.replacement))
        .collect();
    let mut description = format!("Replace with {}", values.join(", "));
    if fix.safe {
        description.push_str(" (safe to apply without review)");
    }
    Some(Json::Array(vec![Json::object([
        (
            "description",
            Json::object([("text", Json::str(description))]),
        ),
        (
            "artifactChanges",
            Json::Array(vec![Json::object([
                ("artifactLocation", artifact_location(path)),
                ("replacements", Json::Array(replacements)),
            ])]),
        ),
    ])]))
}

/// The path to report a diagnostic under, or `None` when it names no file.
pub type PathFor<'a> = &'a dyn Fn(&Diagnostic) -> Option<String>;

/// A diagnostic's own workspace path.
pub fn own_path(diagnostic: &Diagnostic) -> Option<String> {
    diagnostic.path.clone()
}

/// One SARIF 2.1.0 log with one run of opentide `command`.
///
/// The driver lists a rule for every code of `catalogue`, then any code a
/// finding carries that is not there. `automationDetails.id` is
/// `opentide/<command>/`, so code scanning keeps `validate` and `lint` apart.
/// A finding about one object names its UUID as a logical location.
// unproved(pending #5285)
pub fn sarif_report(
    diagnostics: &[Diagnostic],
    command: &str,
    version: &str,
    catalogue: &RuleCatalogue,
    path_for: PathFor<'_>,
) -> Json {
    let mut pages: Vec<RulePage> = catalogue.rules.clone();
    let known: BTreeSet<&str> = catalogue
        .rules
        .iter()
        .map(|page| page.code.as_str())
        .collect();
    let extra: BTreeSet<&str> = diagnostics
        .iter()
        .map(|item| item.code.as_str())
        .filter(|code| !known.contains(code))
        .collect();
    pages.extend(extra.into_iter().map(|code| RulePage {
        code: code.to_owned(),
        retired: false,
        summary: None,
        markdown: None,
    }));
    let index: HashMap<&str, usize> = pages
        .iter()
        .enumerate()
        .map(|(position, page)| (page.code.as_str(), position))
        .collect();
    let mut seen = HashMap::new();
    let mut results = Vec::new();
    for diagnostic in diagnostics {
        let Some(path) = path_for(diagnostic) else {
            continue;
        };
        let mut location = vec![physical_location(diagnostic, &path)];
        location.extend(logical_locations(diagnostic).map(|at| ("logicalLocations", at)));
        let mut text = diagnostic.message.clone();
        if let Some(help) = diagnostic.help.as_ref().filter(|help| !help.is_empty()) {
            text.push_str(&format!("\nhelp: {help}"));
        }
        let mut result = vec![
            ("ruleId", Json::str(&diagnostic.code)),
            (
                "ruleIndex",
                int(index.get(diagnostic.code.as_str()).copied().unwrap_or(0)),
            ),
            ("level", Json::str(sarif_level(diagnostic.severity))),
            ("message", Json::object([("text", Json::str(text))])),
            ("locations", Json::Array(vec![Json::object(location)])),
            (
                "partialFingerprints",
                Json::object([(
                    "opentide/v1",
                    Json::str(fingerprint(diagnostic, &path, &mut seen)),
                )]),
            ),
        ];
        result.extend(related_locations(diagnostic, path_for));
        if let Some(fixes) = sarif_fixes(diagnostic, &path) {
            result.push(("fixes", fixes));
        }
        if let Some(reason) = &diagnostic.allowed {
            let suppression = Json::object([
                ("kind", Json::str("inSource")),
                ("justification", Json::str(reason)),
            ]);
            result.push(("suppressions", Json::Array(vec![suppression])));
        }
        if diagnostic.severity == Severity::Advisory {
            // SARIF has no such level: the property tells it from a note.
            let level = Json::str(diagnostic.severity.as_str());
            result.push(("properties", Json::object([("opentide.level", level)])));
        }
        results.push(Json::object(result));
    }
    let slug = command.split_whitespace().collect::<Vec<_>>().join("-");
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
                            ("version", Json::str(version)),
                            ("informationUri", Json::str(DIAGNOSTICS_DOCS_URL)),
                            ("rules", Json::Array(pages.iter().map(sarif_rule).collect())),
                        ]),
                    )]),
                ),
                (
                    "automationDetails",
                    Json::object([("id", Json::str(format!("opentide/{slug}/")))]),
                ),
                ("columnKind", Json::str("unicodeCodePoints")),
                ("results", Json::Array(results)),
            ])]),
        ),
    ])
}

/// The other places of a finding on the workspace, where it has any.
// unproved(pending #5285)
fn related_locations(
    diagnostic: &Diagnostic,
    path_for: PathFor<'_>,
) -> Option<(&'static str, Json)> {
    let also: Vec<Json> = diagnostic
        .also
        .iter()
        .filter_map(|place| Some(physical_location(place, &path_for(place)?)))
        .map(|location| Json::object([location]))
        .collect();
    (!also.is_empty()).then(|| ("relatedLocations", Json::Array(also)))
}

/// Where a finding is, in the file at `path`.
// unproved(pending #5285)
fn physical_location(diagnostic: &Diagnostic, path: &str) -> (&'static str, Json) {
    let mut physical = vec![("artifactLocation", artifact_location(path))];
    if let Some(region) = region(diagnostic) {
        physical.push(("region", region));
    }
    ("physicalLocation", Json::object(physical))
}

/// The object a finding is on, by its UUID.
// unproved(pending #5285)
fn logical_locations(diagnostic: &Diagnostic) -> Option<Json> {
    let uuid = diagnostic.object_uuid.as_ref()?;
    (!uuid.is_empty()).then(|| {
        Json::Array(vec![Json::object([
            ("name", Json::str(uuid)),
            ("kind", Json::str("object")),
        ])])
    })
}

/// SARIF's level of a severity: an advisory is a `note`.
// unproved(pending #5285)
const fn sarif_level(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Advisory | Severity::Note => "note",
    }
}

/// GitLab Code Quality severities: `info`, `minor`, `major`.
// unproved(pending #5285)
pub fn codequality_severity(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "major",
        Severity::Warning | Severity::Advisory => "minor",
        Severity::Note => "info",
    }
}

/// The array GitLab reads from `artifacts:reports:codequality`.
pub fn codequality_report(diagnostics: &[Diagnostic], path_for: PathFor<'_>) -> Json {
    let mut seen = HashMap::new();
    let mut issues = Vec::new();
    for diagnostic in diagnostics {
        let Some(path) = path_for(diagnostic) else {
            continue;
        };
        let mut description = diagnostic.message.clone();
        if let Some(help) = diagnostic.help.as_ref().filter(|help| !help.is_empty()) {
            description.push_str(&format!(" (help: {help})"));
        }
        let category = if diagnostic.severity == Severity::Error {
            "Bug Risk"
        } else {
            "Style"
        };
        let begin = diagnostic.line.filter(|line| *line != 0).unwrap_or(1);
        issues.push(Json::object([
            ("type", Json::str("issue")),
            ("check_name", Json::str(&diagnostic.code)),
            ("description", Json::str(description)),
            ("categories", Json::Array(vec![Json::str(category)])),
            (
                "severity",
                Json::str(codequality_severity(diagnostic.severity)),
            ),
            (
                "fingerprint",
                Json::str(fingerprint(diagnostic, &path, &mut seen)),
            ),
            (
                "location",
                Json::object([
                    ("path", Json::str(&path)),
                    ("lines", Json::object([("begin", int(begin))])),
                ]),
            ),
        ]));
    }
    Json::Array(issues)
}

/// The report's text, indented by two spaces, ending in one newline: what
/// `--output` writes, and what stdout gets without it. `None` for `text`.
pub fn report_text(
    format: ReportFormat,
    diagnostics: &[Diagnostic],
    command: &str,
    version: &str,
    catalogue: &RuleCatalogue,
    path_for: PathFor<'_>,
) -> Option<String> {
    let document = match format {
        ReportFormat::Text => return None,
        ReportFormat::Sarif => sarif_report(diagnostics, command, version, catalogue, path_for),
        ReportFormat::Codequality => codequality_report(diagnostics, path_for),
    };
    Some(crate::json::document_text(&document, true))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// SARIF's `help.text` of a page: its lines kept, a link as `text
    /// (url)`, a code block as written (#1957).
    #[test]
    fn plain_text_drops_markdown() {
        let markdown =
            "# code\n\nA **bold** and __x__ [link](https://x.y) `c`.\n\n```yaml\nk: v\n```\n**open";
        assert_eq!(
            plain_text(markdown),
            "code\n\nA bold and x link (https://x.y) c.\n\nk: v\n\n**open"
        );
        assert_eq!(plain_text("# a\r\nb\n"), "a\n\nb");
        for (markdown, text) in [
            (
                "# Título\n\nUne **règle** et __gras__ avec `code` 😀.\n",
                "Título\n\nUne règle et gras avec code 😀.",
            ),
            (
                "Voir [la page](https://exemple.fr/é) et <https://x.y>.",
                "Voir la page (https://exemple.fr/é) et https://x.y.",
            ),
            (
                "Ligne une\nligne deux\n\nParagraphe 2",
                "Ligne une\nligne deux\n\nParagraphe 2",
            ),
            (
                "- élément un\n- élément *deux*\n\n1. premier\n2. second",
                "- élément un\n- élément deux\n\n1. premier\n2. second",
            ),
            // A code block keeps its `#` comments and backticks.
            (
                "```toml\n# lint.toml\nk = \"`é`\"\n```\nAprès",
                "# lint.toml\nk = \"`é`\"\n\nAprès",
            ),
            (
                "_italique_ et snake_case_name et **open",
                "italique et snake_case_name et **open",
            ),
            (
                "## Section\nTexte sous le titre:\n\n**Label:** valeur",
                "Section\n\nTexte sous le titre:\n\nLabel: valeur",
            ),
            ("a\\*b &amp; c", "a*b & c"),
            (
                "| a | b |\n|---|---|\n| `x` | y |",
                "| a | b |\n|---|---|\n| x | y |",
            ),
            ("> cité 😀", "cité 😀"),
        ] {
            assert_eq!(plain_text(markdown), text, "{markdown:?}");
        }
    }

    /// SARIF has no `advisory` and no `info`: a lint of either is a `note`.
    #[test]
    fn a_rules_level_is_one_of_sarifs() {
        for (severity, level) in [
            ("error", "error"),
            ("warning, or info when it is new", "warning"),
            ("advisory", "note"),
            ("info", "note"),
            ("note", "note"),
        ] {
            let rule = sarif_rule(&RulePage {
                code: "a_code".to_owned(),
                retired: false,
                summary: Some("A summary.".to_owned()),
                markdown: Some(format!("# a_code\n\nSeverity: {severity}.\n")),
            });
            let text = crate::json::document_text(&rule, false);
            assert!(
                text.replace(' ', "")
                    .contains(&format!("\"level\":\"{level}\"")),
                "{severity}: {text}"
            );
        }
    }

    #[test]
    fn rules_and_names() {
        assert_eq!(rule_name("vocab_unknown"), "VocabUnknown");
        assert_eq!(rule_name("kql_PARSE"), "KqlParse");
        let retired = RulePage {
            code: "old_code".into(),
            retired: true,
            summary: None,
            markdown: None,
        };
        let rule = crate::json::document_text(&sarif_rule(&retired), false);
        assert!(
            rule.contains("\"properties\":{\"tags\":[\"retired\"]}"),
            "{rule}"
        );
        // A retired code's page names its old severity; its rule has no level.
        let page = |retired: bool| RulePage {
            code: "old_code".into(),
            retired,
            summary: Some("Retired.".into()),
            markdown: Some(
                "# old_code\n\nRetired.\n\nSeverity: warning, while it was reported.\n".into(),
            ),
        };
        let rule = crate::json::document_text(&sarif_rule(&page(true)), false);
        assert!(!rule.contains("defaultConfiguration"), "{rule}");
        let rule = crate::json::document_text(&sarif_rule(&page(false)), false);
        assert!(
            rule.contains("\"defaultConfiguration\":{\"level\":\"warning\"}"),
            "{rule}"
        );
    }

    #[test]
    fn report_options() {
        assert!(check_report_options(ReportFormat::Text, false, true).is_none());
        assert!(check_report_options(ReportFormat::Sarif, true, true).is_none());
        let failure = check_report_options(ReportFormat::Text, true, false).unwrap();
        assert_eq!(
            failure.message,
            "--output needs --format sarif or --format codequality"
        );
        assert_eq!(failure.code, "usage_invalid_value");
        assert_eq!(
            check_report_options(ReportFormat::Codequality, false, true)
                .unwrap()
                .message,
            "--format codequality with --json needs --output: stdout holds the JSON document"
        );
        assert_eq!(
            report_text(
                ReportFormat::Text,
                &[],
                "x",
                "1",
                &RuleCatalogue::default(),
                &own_path
            ),
            None
        );
    }

    #[test]
    fn codequality_line_defaults_to_one() {
        let mut item = Diagnostic::new("x", Severity::Note, "m");
        item.path = Some("a b.yaml".into());
        let text = crate::json::document_text(&codequality_report(&[item], &own_path), false);
        assert!(text.contains("\"lines\":{\"begin\":1}"), "{text}");
        assert!(text.contains("\"severity\":\"info\""));
    }

    fn parsed(json: &Json) -> serde_json::Value {
        serde_json::from_str(&crate::json::document_text(json, false)).unwrap_or_default()
    }

    #[test]
    fn identical_findings_get_distinct_stable_fingerprints() {
        let mut item = Diagnostic::new("vocab_unknown", Severity::Error, "m");
        item.path = Some("a.yaml".into());
        item.field_path = vec!["tlp".into()];
        let items = [item.clone(), item];
        let sarif = |items: &[Diagnostic]| -> Vec<String> {
            let report = parsed(&sarif_report(
                items,
                "validate",
                "1",
                &RuleCatalogue::default(),
                &own_path,
            ));
            report["runs"][0]["results"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|result| result["partialFingerprints"]["opentide/v1"].to_string())
                .collect()
        };
        let quality = |items: &[Diagnostic]| -> Vec<String> {
            parsed(&codequality_report(items, &own_path))
                .as_array()
                .into_iter()
                .flatten()
                .map(|issue| issue["fingerprint"].to_string())
                .collect()
        };
        for fingerprints in [sarif(&items), quality(&items)] {
            assert_eq!(fingerprints.len(), 2);
            assert_ne!(fingerprints[0], fingerprints[1]);
        }
        // The same input, the same pair: stable across runs.
        assert_eq!(sarif(&items), sarif(&items));
        assert_eq!(quality(&items), quality(&items));
        // The first occurrence is the one a single finding gets.
        assert_eq!(sarif(&items[..1])[0], sarif(&items)[0]);
    }

    /// A schema finding's fingerprints hash its kind, so rewording the
    /// message leaves them alone; a finding with no kind keeps hashing the
    /// message.
    #[test]
    fn a_fingerprint_does_not_change_when_the_message_is_reworded() {
        let make = |message: &str, kind: Option<&str>| {
            let mut item = Diagnostic::new("schema_validation", Severity::Error, message);
            item.path = Some("a.yaml".into());
            item.field_path = vec!["name".into()];
            item.kind = kind.map(str::to_owned);
            item
        };
        let sarif = |item: Diagnostic| -> String {
            parsed(&sarif_report(
                &[item],
                "validate",
                "1",
                &RuleCatalogue::default(),
                &own_path,
            ))["runs"][0]["results"][0]["partialFingerprints"]["opentide/v1"]
                .to_string()
        };
        let quality = |item: Diagnostic| -> String {
            parsed(&codequality_report(&[item], &own_path))[0]["fingerprint"].to_string()
        };
        for print in [sarif, quality] {
            assert_eq!(
                print(make("Field required", Some("missing_field"))),
                print(make("missing required field", Some("missing_field")))
            );
            assert_ne!(
                print(make("m", Some("missing_field"))),
                print(make("m", Some("expected_string")))
            );
            assert_ne!(print(make("one", None)), print(make("two", None)));
        }
    }

    /// A finding on the workspace is known by its code and its subject: not by
    /// the file, the field or the words it is shown with.
    #[test]
    fn a_finding_on_the_workspace_is_known_by_its_subject() {
        let print = |code: &str, subject: &str, path: &str| {
            let mut item = Diagnostic::new(code, Severity::Note, &format!("read in {path}"));
            item.field_path = vec![path.to_owned()];
            item.kind = Some(path.to_owned());
            item.subject = Some(subject.to_owned());
            fingerprint(&item, path, &mut HashMap::new())
        };
        let table = print("kql_unknown_table", "sentinel::A_CL", "a.yaml");
        assert_eq!(table.len(), 64);
        assert_eq!(
            table,
            print("kql_unknown_table", "sentinel::A_CL", "b.yaml")
        );
        assert_ne!(
            table,
            print("kql_unknown_table", "sentinel::B_CL", "a.yaml")
        );
        assert_ne!(
            table,
            print("kql_table_not_declared", "sentinel::A_CL", "a.yaml")
        );
    }

    #[test]
    fn a_zero_width_region_has_no_end_column() {
        let mut item = Diagnostic::new("x", Severity::Error, "m");
        item.line = Some(3);
        item.column = Some(5);
        item.end_column = Some(5);
        let shown = |item: &Diagnostic| {
            crate::json::document_text(&region(item).unwrap_or(Json::Null), false)
                .trim_end()
                .to_owned()
        };
        assert_eq!(shown(&item), "{\"startLine\":3,\"startColumn\":5}");
        item.end_column = Some(6);
        assert_eq!(
            shown(&item),
            "{\"startLine\":3,\"startColumn\":5,\"endColumn\":6}"
        );
        item.end_column = Some(2);
        item.end_line = Some(4);
        assert_eq!(
            shown(&item),
            "{\"startLine\":3,\"endLine\":4,\"startColumn\":5,\"endColumn\":2}"
        );
    }

    #[test]
    fn a_report_format_is_named_as_it_is_asked_for() {
        assert_eq!(
            [
                ReportFormat::Text,
                ReportFormat::Sarif,
                ReportFormat::Codequality
            ]
            .map(ReportFormat::as_str),
            ["text", "sarif", "codequality"]
        );
    }

    #[test]
    fn sarif_says_when_a_fix_is_safe_to_apply() {
        use crate::render::diagnostic::{Fix, TextEdit};

        let described = |safe: bool| {
            let mut diagnostic = Diagnostic::new("x", Severity::Error, "m");
            diagnostic.fix = Some(Fix {
                safe,
                edits: vec![TextEdit {
                    line: 1,
                    column: 1,
                    end_line: None,
                    end_column: 2,
                    replacement: "a".to_owned(),
                }],
            });
            format!("{:?}", sarif_fixes(&diagnostic, "a.yaml").unwrap())
        };
        assert!(described(true).contains(r#""Replace with \"a\" (safe to apply without review)""#));
        assert!(described(false).contains(r#""Replace with \"a\"""#));
    }
}
