//! `opentide info`: the repository and the platforms; with a section, the
//! objects of a family, a technique's coverage, the vocabularies or the
//! catalogue.

use std::collections::{BTreeSet, HashMap};
use std::path::Path;

use opentide_schema::vocab::Vocabularies;
use opentide_workspace::catalogue::{self, EDGE_KINDS};
use opentide_workspace::coverage::{
    CoveredObjectives, covered_objectives, match_technique, rule_technique_index,
};
use opentide_workspace::fields::{get, platforms as object_platforms};
use opentide_workspace::index::holds_name;
use opentide_workspace::info::{self as data, ExclusionState, PlatformInfo};
use opentide_workspace::{Index, RootOptions, Workspace};

use super::{
    Block, ISSUES_FOUND, Report, USAGE_INVALID_CHOICE, USAGE_INVALID_VALUE, USAGE_MISSING_OPTION,
    counted, json, placement,
};
use crate::commands::result::{ExitCode, Status};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::glyphs::SEPARATOR;
use crate::render::table::{Column, Table, columns};
use crate::render::text::Text;
use anstyle::{AnsiColor, Style};

/// The sections, in the order the usage error lists them.
pub const SECTIONS: [&str; 6] = [
    "rules",
    "threats",
    "objectives",
    "coverage",
    "vocab",
    "catalog",
];

/// The command's arguments.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--platform`.
    pub platform: Option<String>,
    /// The section to show, one of [`SECTIONS`]; `None` for the repository and
    /// the platforms.
    pub section: Option<String>,
    /// The vocabulary, with `vocab`.
    pub name: Option<String>,
    /// `--technique`.
    pub technique: Option<String>,
    /// `--strict`.
    pub strict: bool,
}

impl From<&crate::tree::InfoArgs> for Args {
    fn from(args: &crate::tree::InfoArgs) -> Self {
        Self {
            platform: args.platform.as_ref().map(crate::tree::spelled),
            section: args.section.clone(),
            name: args.name.clone(),
            technique: args.technique.clone(),
            strict: args.strict,
        }
    }
}

/// What the run knows about where it is.
pub struct Context<'a> {
    /// `--repo`, as typed.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// opentide's version.
    pub version: &'a str,
    /// Whether the text modes print a body (not `--json`).
    pub text: bool,
}

const COMMAND: &str = "info";

/// The arguments that do not go together, as the usage error they make.
fn argument_error(args: &Args, section: Option<&str>) -> Option<Report> {
    if let Some(section) = section
        && !SECTIONS.contains(&section)
    {
        return Some(Report::usage(
            COMMAND,
            format!(
                "Unknown info section: {section}. Choose {}.",
                SECTIONS.join(", ")
            ),
            USAGE_INVALID_CHOICE,
            "section",
            Some(section),
            &SECTIONS,
        ));
    }
    if section == Some("coverage") && args.technique.as_deref().is_none_or(str::is_empty) {
        return Some(Report::usage(
            COMMAND,
            "The coverage section requires --technique",
            USAGE_MISSING_OPTION,
            "--technique",
            None,
            &[],
        ));
    }
    if let Some(name) = &args.name
        && section != Some("vocab")
    {
        return Some(Report::usage(
            COMMAND,
            format!(
                "Only the vocab section takes a name; got {name:?} after {}",
                section.map_or_else(|| "no section".to_owned(), |section| format!("{section:?}"))
            ),
            USAGE_INVALID_VALUE,
            "name",
            None,
            &[],
        ));
    }
    if let (Some(platform), Some(section)) = (&args.platform, section) {
        return Some(Report::usage(
            COMMAND,
            format!(
                "--platform filters the platform table of `info` without a section; got {platform:?} after {section:?}"
            ),
            USAGE_INVALID_VALUE,
            "--platform",
            None,
            &[],
        ));
    }
    None
}

/// The workspace, its catalogue warmed in a thread when the section is the
/// catalogue.
fn open_workspace(section: Option<&str>, options: RootOptions) -> Result<Workspace, Box<Report>> {
    // The catalogue's ATT&CK matrix and field roles are parsed while the
    // workspace loads: both are cached for the run.
    if crate::threads::AVAILABLE {
        std::thread::scope(|scope| {
            if section == Some("catalog") {
                scope.spawn(catalogue::warm);
            }
            super::open_for(COMMAND, options)
        })
    } else {
        // Without threads (WASI) the catalogue warms after the load.
        super::open_for(COMMAND, options)
    }
}

/// What a section adds to the document, the summary and the text body.
struct Parts {
    out: Object,
    summary: Object,
    body: Vec<Block>,
}

/// A family's section: its objects' uuids and a table of them.
fn family_section(parts: &mut Parts, index: &Index, family: &str) {
    let uuids = uuids(index, singular(family));
    parts.out.insert(family.to_owned(), json(&uuids));
    parts.body.push(if uuids.is_empty() {
        Block::Lines(vec![Text::plain(&format!("No {family} found"))])
    } else {
        Block::Table(objects_table(index, family, &uuids))
    });
}

/// The catalogue section.
fn catalog_section(parts: &mut Parts, workspace: &Workspace, text: bool) {
    let catalogue = catalogue::build(workspace);
    parts.out.insert("objects".into(), json(&catalogue.objects));
    parts.out.insert("edges".into(), json(&catalogue.edges));
    parts.out.insert("signals".into(), json(&catalogue.signals));
    parts.out.insert("attack".into(), json(&catalogue.attack));
    if let Json::Object(members) = json(&catalogue.summary) {
        for (key, value) in members {
            parts.summary.insert(key, value);
        }
    }
    if text {
        parts.body.push(Block::Lines(catalogue_lines(&catalogue)));
    }
    crate::app::release(catalogue);
}

/// The coverage section: the rules that cover the technique.
fn coverage_section(parts: &mut Parts, args: &Args, index: &Index) {
    let technique = args.technique.clone().unwrap_or_default();
    let found = match_technique(&technique, &rule_technique_index(index));
    let covered = covered_objectives(index, found.rules.iter().map(String::as_str));
    let mut document = json(&found);
    if let Json::Object(members) = &mut document {
        members.insert("rule_coverage".into(), json(&covered));
    }
    parts.out.insert("coverage".into(), document);
    let split = if found.count > 0 {
        format!(
            " ({} own, {} inherited)",
            found.own.len(),
            found.inherited.len()
        )
    } else {
        String::new()
    };
    parts.body.push(Block::Lines(vec![Text::plain(&format!(
        "Coverage for {}: {} rule{}{split}",
        found.technique,
        found.count,
        if found.count == 1 { "" } else { "s" }
    ))]));
    if !found.rules.is_empty() {
        parts
            .body
            .push(Block::Table(objects_table(index, "rules", &found.rules)));
    }
    if let Some(table) = indirect_table(index, &covered) {
        parts.body.push(Block::Table(table));
    }
}

/// The indirect section of the coverage text: one row per rule and objective
/// it covers through shared signals, or `None` when no rule does.
fn indirect_table(index: &Index, covered: &[CoveredObjectives]) -> Option<Table> {
    let rows: Vec<Vec<String>> = covered
        .iter()
        .flat_map(|rule| {
            rule.indirect.iter().map(move |objective| {
                // The objective's UUID is lower case here, whatever case the file writes.
                let name = index
                    .object("objective", &objective.objective)
                    .and_then(opentide_workspace::Object::root)
                    .and_then(|root| get(root, "name"))
                    .filter(|node| holds_name(*node))
                    .map(|node| node.to_string())
                    .unwrap_or_default();
                vec![
                    rule.rule.clone(),
                    objective.objective.clone(),
                    name,
                    objective.reason.as_str().to_owned(),
                    counted(objective.via.len(), "signal"),
                ]
            })
        })
        .collect();
    if rows.is_empty() {
        return None;
    }
    Some(Table {
        title: Some(format!("Indirect coverage, partial ({})", rows.len())),
        caption: Some(
            "Other objectives that include a signal these rules implement: only those signals are covered."
                .to_owned(),
        ),
        columns: vec![
            Column::new("Rule").no_wrap(),
            Column::new("Objective").no_wrap(),
            Column::new("Name"),
            Column::new("Reason"),
            Column::new("Via"),
        ],
        rows,
    })
}

/// The vocabulary section: the list, or one vocabulary's detail (a usage
/// error for a name that is none).
fn vocab_section(parts: &mut Parts, args: &Args, workspace: &Workspace) -> Option<Report> {
    let vocabularies = Vocabularies::bundled();
    let files = data::file_vocabularies(&vocabularies, &workspace.configuration().families);
    match &args.name {
        None => {
            let rows: Vec<data::VocabOverview> = files.iter().map(|v| data::overview(v)).collect();
            parts.out.insert("vocabularies".into(), json(&rows));
            parts.body.push(Block::Table(vocab_list_table(&rows)));
        }
        Some(name) => {
            let Some(vocabulary) = files.iter().find(|v| v.field() == name) else {
                let available: Vec<&str> = files.iter().map(|v| v.field()).collect();
                return Some(Report::usage(
                    COMMAND,
                    format!(
                        "Unknown vocabulary: {name}. Available: {}",
                        available.join(", ")
                    ),
                    USAGE_INVALID_CHOICE,
                    "name",
                    Some(name),
                    &available,
                ));
            };
            let detail = data::detail(vocabulary);
            parts.out.insert("vocabulary".into(), json(&detail));
            parts
                .body
                .extend(vocab_detail_tables(&detail).into_iter().map(Block::Table));
        }
    }
    None
}

/// Runs `opentide info`.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let section = args.section.as_deref();
    if let Some(report) = argument_error(args, section) {
        return report;
    }
    let (repo, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match open_workspace(section, options) {
        Ok(workspace) => workspace,
        Err(report) => return *report,
    };
    let index = workspace.index();
    let is_set = |name: &str| cx.env.get(name).is_some_and(|value| !value.is_empty());
    let platforms = data::platforms(
        workspace.configuration().resolved.platforms(),
        args.platform.as_deref(),
        &is_set,
    );
    let count = |family: &str| index.objects.get(family).map_or(0, indexmap::IndexMap::len);
    let load_errors = index.load_errors.len() + index.duplicates.len();
    // Without a section the document is the overview; with one it holds
    // only that section's keys (`info vocab --json | jq .vocabularies`).
    let overview = Object::from([
        ("version".into(), Json::str(cx.version)),
        ("repo".into(), Json::str(&repo)),
        (
            "counts".into(),
            Json::object([
                ("rules", count_json(count("rule"))),
                ("threats", count_json(count("threat"))),
                ("objectives", count_json(count("objective"))),
            ]),
        ),
        ("parse_error_count".into(), count_json(load_errors)),
        ("platforms".into(), json(&platforms)),
    ]);
    let mut parts = Parts {
        out: Object::new(),
        summary: Object::from([
            ("rules".into(), count_json(count("rule"))),
            ("threats".into(), count_json(count("threat"))),
            ("objectives".into(), count_json(count("objective"))),
            ("load_errors".into(), count_json(load_errors)),
        ]),
        body: Vec::new(),
    };
    match section {
        Some(family @ ("rules" | "threats" | "objectives")) => {
            family_section(&mut parts, index, family);
        }
        Some("catalog") => catalog_section(&mut parts, &workspace, cx.text),
        Some("coverage") => coverage_section(&mut parts, args, index),
        Some("vocab") => {
            if let Some(report) = vocab_section(&mut parts, args, &workspace) {
                return report;
            }
        }
        _ => parts
            .body
            .push(Block::Lines(summary_lines(cx.version, &platforms))),
    }
    let Parts { out, summary, body } = parts;

    let outcome = outcome_line(
        count("rule"),
        count("threat"),
        count("objective"),
        load_errors,
    );
    let mut report = Report::completed(COMMAND, if section.is_some() { out } else { overview });
    report.outcome.summary = Object::from_iter(summary);
    report.outcome_line = Some(outcome);
    if load_errors > 0 {
        report.next("opentide validate", "show where each object failed to load");
        report.outcome.status = Status::Issues;
    }
    if args.strict && load_errors > 0 {
        report.outcome.status = Status::Failed;
        report.outcome.message = "Repository has objects that failed to load".into();
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.failure = Some(Failure::new(
            ISSUES_FOUND,
            "Repository has objects that failed to load",
        ));
    }
    if cx.text {
        report.body = body;
    }
    // The index is a document tree per object (see `release`).
    crate::app::release(workspace);
    report
}

fn count_json(count: usize) -> Json {
    Json::Int(i64::try_from(count).unwrap_or(i64::MAX))
}

fn singular(section: &str) -> &str {
    match section {
        "rules" => "rule",
        "threats" => "threat",
        _ => "objective",
    }
}

fn uuids(index: &Index, family: &str) -> Vec<String> {
    index
        .objects
        .get(family)
        .map(|objects| objects.keys().cloned().collect())
        .unwrap_or_default()
}

/// `1 rule · 1 threat · 1 objective · 0 load errors`.
fn outcome_line(rules: usize, threats: usize, objectives: usize, load_errors: usize) -> String {
    [
        counted(rules, "rule"),
        counted(threats, "threat"),
        counted(objectives, "objective"),
        counted(load_errors, "load error"),
    ]
    .join(&format!(" {SEPARATOR} "))
}

/// The version and every platform, enabled first. The labels share a
/// column; the version follows its label on its own, so a long build
/// version (`0.23.1.dev726+g34227995`) does not widen the platforms' name
/// column.
fn summary_lines(version: &str, platforms: &[PlatformInfo]) -> Vec<Text> {
    const GAP: usize = 2;
    let label = Style::new().bold().dimmed();
    let dim = Style::new().dimmed();
    let mut rows = vec![vec![Text::styled("version", &label)]];
    let mut ordered: Vec<&PlatformInfo> = platforms.iter().collect();
    ordered.sort_by_key(|platform| !platform.enabled);
    for (number, platform) in ordered.into_iter().enumerate() {
        let mut caps = Vec::new();
        if platform.can_deploy {
            caps.push("deploy");
        }
        if platform.can_validate {
            caps.push("validate");
        }
        if platform.can_query {
            caps.push("query");
        }
        if platform.exclusions.state == ExclusionState::Available {
            caps.push("exclusions");
        }
        let mut detail = Text::default();
        if platform.enabled {
            detail.append("enabled", &AnsiColor::Green.on_default());
        } else {
            detail.append("disabled", &dim);
        }
        detail.append(&format!(" {SEPARATOR} "), &dim);
        let caps = if caps.is_empty() {
            "none".to_owned()
        } else {
            caps.join(", ")
        };
        detail.append(&caps, &dim);
        rows.push(vec![
            Text::styled(if number == 0 { "platforms" } else { "" }, &label),
            Text::styled(
                data::label(&platform.name),
                &if platform.enabled {
                    Style::new().bold()
                } else {
                    Style::new().dimmed()
                },
            ),
            detail,
        ]);
    }
    let mut lines = columns(&rows, GAP, &[0]);
    if let Some(first) = lines.first_mut() {
        first.push_str(&" ".repeat(GAP));
        first.push_str(version);
    }
    lines
}

fn title(section: &str) -> &str {
    match section {
        "rules" => "Rules",
        "threats" => "Threats",
        _ => "Objectives",
    }
}

/// UUID and name per object; rules also list their platforms.
fn objects_table(index: &Index, section: &str, uuids: &[String]) -> Table {
    let family = singular(section);
    let mut columns = vec![Column::new("UUID").no_wrap(), Column::new("Name")];
    if family == "rule" {
        columns.push(Column::new("Platforms"));
    }
    let rows = uuids
        .iter()
        .map(|uuid| {
            let root = index
                .objects
                .get(family)
                .and_then(|objects| objects.get(uuid))
                .and_then(opentide_workspace::Object::root);
            let name = root
                .and_then(|root| get(root, "name"))
                .filter(|node| holds_name(*node))
                .map(|node| node.to_string())
                .unwrap_or_default();
            let mut row = vec![uuid.clone(), name];
            if family == "rule" {
                let platforms: Vec<String> = root
                    .map(object_platforms)
                    .unwrap_or_default()
                    .into_iter()
                    .collect();
                row.push(platforms.join(", "));
            }
            row
        })
        .collect();
    Table {
        title: Some(format!("{} ({})", title(section), uuids.len())),
        caption: None,
        columns,
        rows,
    }
}

/// The catalogue in a few lines: objects, signals, edges by kind, ATT&CK.
fn catalogue_lines(catalogue: &catalogue::Catalogue) -> Vec<Text> {
    let label = Style::new().bold().dimmed();
    let dim = Style::new().dimmed();
    let row = |name: &str, value: String, detail: String| {
        vec![
            Text::styled(name, &label),
            Text::plain(&value),
            Text::styled(&detail, &dim),
        ]
    };
    let mut families: HashMap<&str, usize> = HashMap::new();
    let mut errors = 0;
    let mut covered: BTreeSet<&str> = BTreeSet::new();
    for object in &catalogue.objects {
        match object.loaded_family() {
            Some(family) => *families.entry(family).or_default() += 1,
            None => errors += 1,
        }
        let techniques = object.techniques();
        covered.extend(
            techniques
                .own
                .iter()
                .chain(&techniques.inherited)
                .map(String::as_str),
        );
    }
    let mut kinds: HashMap<&str, usize> = HashMap::new();
    for edge in &catalogue.edges {
        *kinds.entry(edge.kind).or_default() += 1;
    }
    let missing = catalogue.edges.iter().filter(|edge| edge.missing).count();
    let separator = format!(" {SEPARATOR} ");
    let matrix = &catalogue.attack.techniques;
    let reached = covered.iter().filter(|t| matrix.contains_key(**t)).count();
    let mut rows = vec![
        row(
            "objects",
            catalogue.objects.len().to_string(),
            ["threat", "objective", "rule"]
                .iter()
                .map(|family| counted(families.get(family).copied().unwrap_or(0), family))
                .collect::<Vec<_>>()
                .join(&separator),
        ),
        row(
            "signals",
            catalogue.signals.len().to_string(),
            String::new(),
        ),
        row("edges", catalogue.edges.len().to_string(), String::new()),
    ];
    for kind in EDGE_KINDS {
        if let Some(count) = kinds.get(kind).filter(|count| **count > 0) {
            rows.push(row("", count.to_string(), kind.to_owned()));
        }
    }
    if missing > 0 {
        rows.push(row(
            "",
            missing.to_string(),
            "missing: name no object".into(),
        ));
    }
    rows.push(row(
        "att&ck",
        format!("{reached} of {} techniques", matrix.len()),
        format!("{} tactics", catalogue.attack.tactics.len()),
    ));
    rows.push(row("load errors", errors.to_string(), String::new()));
    columns(&rows, 2, &[0])
}

fn yes_no(value: Option<bool>) -> String {
    match value {
        None => "?",
        Some(true) => "yes",
        Some(false) => "no",
    }
    .to_owned()
}

fn vocab_list_table(rows: &[data::VocabOverview]) -> Table {
    Table {
        title: Some(format!("Vocabularies ({})", rows.len())),
        caption: None,
        columns: vec![
            Column::new("Name").no_wrap(),
            Column::new("Entries").right(),
            Column::new("Removed").right(),
            Column::new("Latest revision"),
            Column::new("Staged"),
        ],
        rows: rows
            .iter()
            .map(|vocab| {
                vec![
                    vocab.name.clone(),
                    vocab.entries.to_string(),
                    vocab.removed.to_string(),
                    vocab.latest_revision.clone().unwrap_or_else(|| "-".into()),
                    yes_no(Some(vocab.staged)),
                ]
            })
            .collect(),
    }
}

fn vocab_detail_tables(vocab: &data::VocabDetail) -> Vec<Table> {
    let overview = &vocab.overview;
    let mut summary = vec![
        vec!["Title".to_owned(), overview.title.clone()],
        vec!["Keyed by".to_owned(), vocab.key.to_owned()],
        vec!["Entries".to_owned(), overview.entries.to_string()],
        vec!["Removed keys".to_owned(), overview.removed.to_string()],
        vec![
            "Latest revision".to_owned(),
            overview
                .latest_revision
                .clone()
                .unwrap_or_else(|| "-".into()),
        ],
        vec!["Staged".to_owned(), yes_no(Some(overview.staged))],
    ];
    if !vocab.stages.is_empty() {
        summary.push(vec!["Stages".to_owned(), vocab.stages.join(", ")]);
    }
    vec![
        Table {
            title: Some(format!("Vocabulary {}", overview.name)),
            caption: None,
            columns: vec![Column::new("Key"), Column::new("Value")],
            rows: summary,
        },
        Table {
            title: Some("Revisions".into()),
            caption: None,
            columns: vec![
                Column::new("Revision"),
                Column::new("Introduced").right(),
                Column::new("Removed").right(),
                Column::new("Admitted").right(),
            ],
            rows: vocab
                .revisions
                .iter()
                .map(|r| {
                    vec![
                        r.revision.clone(),
                        r.introduced.to_string(),
                        r.removed.to_string(),
                        r.admitted.to_string(),
                    ]
                })
                .collect(),
        },
        Table {
            title: Some("Pins".into()),
            caption: vocab
                .pins
                .is_empty()
                .then(|| "No object schema pins this vocabulary".to_owned()),
            columns: vec![
                Column::new("Schema").no_wrap(),
                Column::new("Field"),
                Column::new("Revision"),
                Column::new("Admitted").right(),
                Column::new("Scoped"),
            ],
            rows: vocab
                .pins
                .iter()
                .map(|pin| {
                    vec![
                        pin.schema.clone(),
                        pin.field.clone(),
                        if pin.defined {
                            pin.revision.clone()
                        } else {
                            format!("{} (undefined)", pin.revision)
                        },
                        pin.admitted.to_string(),
                        yes_no(pin.scoped),
                    ]
                })
                .collect(),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// RFC 0011's conformance workspace (`valid/`) in memory.
    fn signal_reuse() -> Workspace {
        use opentide_workspace::{FileSystem, MemoryFs, Options};
        let fs = std::sync::Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/specifications/signal-reuse/valid");
        for family in ["threats", "objectives", "rules"] {
            for entry in std::fs::read_dir(root.join(family)).unwrap() {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                fs.write(
                    format!("/ws/objects/{family}/{name}"),
                    std::fs::read_to_string(&path).unwrap(),
                );
            }
        }
        Workspace::open(
            std::sync::Arc::clone(&fs) as std::sync::Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    #[test]
    fn the_coverage_text_lists_each_indirect_objective_with_its_reason_and_signals() {
        let workspace = signal_reuse();
        let index = workspace.index();
        let found = match_technique("T1059", &rule_technique_index(index));
        let covered = covered_objectives(index, found.rules.iter().map(String::as_str));
        let table = indirect_table(index, &covered).expect("rules cover other objectives");
        assert_eq!(
            table.title.as_deref(),
            Some("Indirect coverage, partial (9)")
        );
        assert_eq!(table.rows.len(), 9);
        // Credential Access's rule: Lateral Movement and Exfiltration share
        // its logon signal; Privilege Escalation owns two of its signals.
        let rule = "00000000-0000-4000-8003-000000000102";
        let rows: Vec<&Vec<String>> = table.rows.iter().filter(|row| row[0] == rule).collect();
        assert_eq!(rows.len(), 2, "{:?}", table.rows);
        assert_eq!(rows[0][1], "00000000-0000-4000-8002-000000000102");
        assert_eq!(rows[0][2], "Lateral Movement");
        assert_eq!(rows[0][3], "shares");
        assert_eq!(rows[0][4], "1 signal");
        // Lateral Movement's rule covers Privilege Escalation, which owns two
        // of the signals it implements.
        let owns = table
            .rows
            .iter()
            .find(|row| {
                row[0] == "00000000-0000-4000-8003-000000000101"
                    && row[3] == "owns"
                    && row[4] == "2 signals"
            })
            .expect("an owner covered through two signals");
        assert_eq!(owns[2], "Privilege Escalation");
    }

    #[test]
    fn a_workspace_without_reused_signals_has_no_indirect_section() {
        let covered = vec![CoveredObjectives {
            rule: "r".into(),
            direct: "o".into(),
            scope: None,
            indirect: Vec::new(),
        }];
        let workspace = signal_reuse();
        assert!(indirect_table(workspace.index(), &covered).is_none());
        assert!(indirect_table(workspace.index(), &[]).is_none());
    }

    #[test]
    fn an_indirect_objective_written_in_upper_case_shows_its_name() {
        use opentide_workspace::coverage::{IndirectObjective, IndirectReason};
        use opentide_workspace::{FileSystem, MemoryFs, Options};
        let fs = std::sync::Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        let upper = "0000000C-0000-4000-8002-00000000000D";
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "metadata:\n  uuid: {upper}\nname: Lateral Movement\nobjective:\n  signals: []\n"
            ),
        );
        let workspace = Workspace::open(
            std::sync::Arc::clone(&fs) as std::sync::Arc<dyn FileSystem>,
            Options {
                roots: RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        // The coverage derivation names the objective in lower case.
        let covered = vec![CoveredObjectives {
            rule: "r".into(),
            direct: "o".into(),
            scope: None,
            indirect: vec![IndirectObjective {
                objective: upper.to_lowercase(),
                reason: IndirectReason::Shares,
                partial: true,
                via: vec!["s-1".into()],
                threats: Vec::new(),
            }],
        }];
        let table = indirect_table(workspace.index(), &covered).expect("one row");
        assert_eq!(table.rows[0][1], upper.to_lowercase());
        assert_eq!(table.rows[0][2], "Lateral Movement");
    }

    #[test]
    fn the_version_does_not_widen_the_platform_column() {
        let platform = |name: &str, enabled: bool| {
            let mut platform = PlatformInfo::default();
            platform.name = name.into();
            platform.enabled = enabled;
            platform.can_deploy = true;
            platform.can_query = true;
            platform
        };
        let platforms = [platform("sentinel", false), platform("splunk", true)];
        let plain = |version: &str| -> Vec<String> {
            summary_lines(version, &platforms)
                .iter()
                .map(Text::as_plain)
                .collect()
        };
        let short = plain("0.23.0");
        let long = plain("0.23.1.dev726+g34227995.d20261110");
        assert_eq!(short[0], "  version  0.23.0");
        assert_eq!(long[0], "  version  0.23.1.dev726+g34227995.d20261110");
        // The platform rows are the same whatever the version's length.
        assert_eq!(short[1..], long[1..]);
        assert_eq!(short.len(), 3);
        // Enabled first, the names padded to the widest name only.
        let enabled = data::label("splunk");
        let disabled = data::label("sentinel");
        let width = enabled.chars().count().max(disabled.chars().count());
        assert_eq!(
            short[1],
            format!("platforms  {enabled:<width$}  enabled · deploy, query")
        );
        assert_eq!(
            short[2],
            format!("           {disabled:<width$}  disabled · deploy, query")
        );
    }

    #[test]
    fn the_outcome_line() {
        assert_eq!(
            outcome_line(1, 0, 2, 1),
            "1 rule · 0 threats · 2 objectives · 1 load error"
        );
    }

    #[test]
    fn usage_errors_come_before_the_workspace() {
        let env = Env::default();
        let cx = Context {
            repo: Some("/nonexistent/opentide-test"),
            env: &env,
            cwd: Path::new("/"),
            version: "0",
            text: false,
        };
        let report = run(
            &Args {
                section: Some("rulez".into()),
                ..Args::default()
            },
            &cx,
        );
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, USAGE_INVALID_CHOICE);
        assert_eq!(failure.suggestion.as_deref(), Some("rules"));
        let report = run(
            &Args {
                section: Some("coverage".into()),
                ..Args::default()
            },
            &cx,
        );
        assert_eq!(report.outcome.failure.unwrap().code, USAGE_MISSING_OPTION);
        let report = run(
            &Args {
                name: Some("it's".into()),
                ..Args::default()
            },
            &cx,
        );
        assert_eq!(
            report.outcome.message,
            "Only the vocab section takes a name; got \"it's\" after no section"
        );
        let report = run(
            &Args {
                section: Some("rules".into()),
                name: Some("a\nb".into()),
                ..Args::default()
            },
            &cx,
        );
        assert_eq!(
            report.outcome.message,
            "Only the vocab section takes a name; got \"a\\nb\" after \"rules\""
        );
        assert_eq!(report.outcome.failure.unwrap().code, USAGE_INVALID_VALUE);
        // A platform filter only has a table to filter without a section.
        let report = run(
            &Args {
                section: Some("vocab".into()),
                platform: Some("sentinel".into()),
                ..Args::default()
            },
            &cx,
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(report.outcome.failure.unwrap().code, USAGE_INVALID_VALUE);
    }

    /// A workspace in a fresh folder holding `files`.
    fn workspace_of(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide/configurations")).unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    fn info(dir: &Path, args: &Args) -> Report {
        let env = Env::default();
        let repo = dir.to_string_lossy().into_owned();
        run(
            args,
            &Context {
                repo: Some(&repo),
                env: &env,
                cwd: dir,
                version: "0",
                text: true,
            },
        )
    }

    fn section(name: &str) -> Args {
        Args {
            section: Some(name.into()),
            ..Args::default()
        }
    }

    fn printed(report: &Report) -> Vec<String> {
        report
            .body
            .iter()
            .flat_map(|block| match block {
                Block::Lines(lines) => lines.iter().map(Text::as_plain).collect(),
                _ => Vec::new(),
            })
            .collect()
    }

    #[test]
    fn a_family_with_no_object_says_none_was_found() {
        let dir = workspace_of(&[]);
        for family in ["rules", "threats", "objectives"] {
            let report = info(dir.path(), &section(family));
            assert_eq!(printed(&report), [format!("No {family} found")]);
        }
    }

    #[test]
    fn an_unknown_vocabulary_is_refused_with_the_closest_name() {
        let dir = workspace_of(&[]);
        let report = info(
            dir.path(),
            &Args {
                name: Some("tlpp".into()),
                ..section("vocab")
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert!(
            report
                .outcome
                .message
                .starts_with("Unknown vocabulary: tlpp. Available: "),
            "{}",
            report.outcome.message
        );
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, USAGE_INVALID_CHOICE);
        assert_eq!(failure.argument.as_deref(), Some("name"));
        assert_eq!(failure.suggestion.as_deref(), Some("tlp"));
    }

    #[test]
    fn strict_fails_the_run_when_a_file_did_not_load() {
        let dir = workspace_of(&[("objects/rules/broken.yaml", "name: [unclosed\n")]);
        let lax = info(dir.path(), &Args::default());
        assert_eq!(lax.outcome.status, Status::Issues);
        assert_eq!(lax.outcome.exit_code, ExitCode::Success);
        let strict = info(
            dir.path(),
            &Args {
                strict: true,
                ..Args::default()
            },
        );
        assert_eq!(strict.outcome.status, Status::Failed);
        assert_eq!(strict.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            strict.outcome.message,
            "Repository has objects that failed to load"
        );
        let failure = strict.outcome.failure.unwrap();
        assert_eq!(
            (failure.code.as_ref(), failure.message.as_str()),
            (ISSUES_FOUND, "Repository has objects that failed to load")
        );
    }

    #[test]
    fn the_catalogue_text_counts_objects_signals_edges_and_techniques() {
        let threat = "name: Actor\nmetadata:\n  uuid: 00000000-0000-4000-8001-000000000001\n  \
                      schema: threat::1.0\nthreat:\n  mitre_attack: [T1059, T9999]\n";
        let objective = "name: Detect\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  \
                         schema: objective::1.0\nobjective:\n  \
                         threats: [00000000-0000-4000-8001-000000000001]\n  signals:\n    \
                         - name: Logon\n      uuid: 00000000-0000-4000-8099-000000000001\n";
        let rule = "name: Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  \
                    schema: rule::1.0\n\
                    detection_model: 00000000-0000-4000-8002-000000000001\n";
        let lost = "name: Lost\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000002\n  \
                    schema: rule::1.0\n\
                    detection_model: 00000000-0000-4000-8002-00000000ffff\n";
        let dir = workspace_of(&[
            ("objects/threats/t.yaml", threat),
            ("objects/objectives/o.yaml", objective),
            ("objects/rules/r.yaml", rule),
            ("objects/rules/lost.yaml", lost),
            ("objects/rules/broken.yaml", "name: [unclosed\n"),
        ]);
        let lines = printed(&info(dir.path(), &section("catalog")));
        let matrix = catalogue::build(
            &crate::commands::open(placement(dir.path().to_str(), &Env::default(), dir.path()).1)
                .unwrap(),
        )
        .attack;
        // The counts sit in a column as wide as the ATT&CK line's.
        let attack = format!("1 of {} techniques", matrix.techniques.len());
        let row = |name: &str, value: &str, detail: &str| {
            let width = attack.len();
            format!("{name:>11}  {value:<width$}  {detail}")
                .trim_end()
                .to_owned()
        };
        assert_eq!(
            lines,
            [
                row("objects", "5", "1 threat · 1 objective · 2 rules"),
                row("signals", "1", ""),
                row("edges", "5", ""),
                row("", "1", "covers"),
                row("", "2", "implements"),
                row("", "2", "technique"),
                row("", "1", "missing: name no object"),
                row(
                    "att&ck",
                    &attack,
                    &format!("{} tactics", matrix.tactics.len())
                ),
                row("load errors", "1", ""),
            ]
        );
    }

    #[test]
    fn a_platform_with_no_capability_says_none() {
        let mut platform = PlatformInfo::default();
        platform.name = "acme".into();
        let lines: Vec<String> = summary_lines("0", &[platform])
            .iter()
            .map(Text::as_plain)
            .collect();
        assert_eq!(
            lines[1],
            format!("platforms  {}  disabled · none", data::label("acme"))
        );
    }

    #[test]
    fn a_pin_to_an_undefined_revision_of_a_field_no_model_has_says_both() {
        let detail = data::VocabDetail {
            overview: data::VocabOverview {
                name: "tlp".into(),
                title: "TLP".into(),
                entries: 0,
                removed: 0,
                latest_revision: None,
                staged: false,
            },
            key: "name",
            stages: Vec::new(),
            revisions: Vec::new(),
            pins: vec![data::Pin {
                schema: "rule::9.0".into(),
                field: "metadata.tlp".into(),
                revision: "1.9".into(),
                defined: false,
                admitted: 0,
                scoped: None,
            }],
        };
        let tables = vocab_detail_tables(&detail);
        assert_eq!(
            tables[2].rows,
            [["rule::9.0", "metadata.tlp", "1.9 (undefined)", "0", "?"]]
        );
    }
}
