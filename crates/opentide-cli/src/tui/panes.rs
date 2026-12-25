//! The tabs beside the catalogue (`tui_tabs/`): Coverage, Visibility,
//! Configuration and Chains, as lines and rows for ratatui.

use std::collections::BTreeMap;

use opentide_workspace::views::chains::{
    ChainEdge, ChainNode, Facts, Neighbourhood, STAGES, neighbourhood,
};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};

use super::configuration::{
    ConfigFile, ConfigFinding, ConfigurationView, Credential, HIDDEN, PlatformCard, Setting,
    TenantCard,
};
use super::model::{Catalogue, Kind, LogSource, TechniqueCoverage, Undeclared, Visibility};

fn dim() -> Style {
    Style::new().add_modifier(Modifier::DIM)
}

fn bold() -> Style {
    Style::new().add_modifier(Modifier::BOLD)
}

fn yellow() -> Style {
    Style::new().fg(Color::Yellow)
}

/// `13  2 own · 11 inherited`: how many rules cover a technique, and how;
/// `0` in red is a gap.
pub fn coverage_count(row: &TechniqueCoverage) -> Line<'static> {
    if row.rules.is_empty() {
        return Line::styled("0", bold().fg(Color::Red));
    }
    Line::from(vec![
        Span::raw(row.rules.len().to_string()),
        Span::styled(
            format!(
                "  {} own · {} inherited",
                row.own.len(),
                row.inherited.len()
            ),
            dim(),
        ),
    ])
}

/// The cells of a coverage row: technique, count, the rules that detect it,
/// the threats and objectives that name it.
pub fn coverage_cells(catalogue: &Catalogue, row: &TechniqueCoverage) -> [Line<'static>; 4] {
    let names = |uuids: &[String]| -> String {
        uuids
            .iter()
            .filter_map(|uuid| catalogue.entries.get(uuid))
            .map(|entry| entry.name.clone())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let rules = names(&row.rules);
    [
        Line::raw(row.technique.clone()),
        coverage_count(row),
        if rules.is_empty() {
            Line::styled("no rule", dim())
        } else {
            Line::raw(rules)
        },
        Line::raw(names(&row.referenced_by)),
    ]
}

// -- Visibility ---------------------------------------------------------------

/// The tiles: log sources per system, how many declare columns, and what
/// needs attention.
pub fn visibility_tiles(report: &Visibility) -> Vec<Line<'static>> {
    if let Some(problem) = &report.problem {
        return vec![Line::styled(problem.clone(), Style::new().fg(Color::Red))];
    }
    if !report.present {
        return vec![Line::styled(
            "This workspace has no .opentide/configurations/visibility.toml: no log source is declared.",
            dim(),
        )];
    }
    let mut first = Vec::new();
    let mut second = Vec::new();
    for (system, (logsources, with_columns, used)) in &report.systems {
        let head = format!("{logsources} {system}");
        let foot = format!("{with_columns} with columns · {used} used");
        let width = head.chars().count().max(foot.chars().count()) + 3;
        first.push(Span::styled(format!("{head:<width$}"), bold()));
        second.push(Span::styled(format!("{foot:<width$}"), dim()));
    }
    let no_columns = report
        .logsources
        .iter()
        .filter(|source| source.columns.is_empty())
        .count();
    let unused = report
        .logsources
        .iter()
        .filter(|source| !source.used())
        .count();
    let missing = report.undeclared.len();
    let flag = |count: usize, bad: Color| bold().fg(if count > 0 { bad } else { Color::Green });
    let attention = vec![
        Span::styled(no_columns.to_string(), flag(no_columns, Color::Yellow)),
        Span::raw(" without columns  "),
        Span::styled(unused.to_string(), flag(unused, Color::Yellow)),
        Span::raw(" unused  "),
        Span::styled(missing.to_string(), flag(missing, Color::Red)),
        Span::raw(" read but not declared"),
    ];
    let mut lines = Vec::new();
    if !first.is_empty() {
        lines.push(Line::from(first));
        lines.push(Line::from(second));
    }
    lines.push(Line::from(attention));
    lines
}

/// Whether a row answers the filter: `system:<id>` narrows by system, other
/// words by name or description.
pub fn matches(query: &str, system: &str, name: &str, description: &str) -> bool {
    query.to_lowercase().split_whitespace().all(|word| {
        if let Some(wanted) = word.strip_prefix("system:") {
            system.to_lowercase() == wanted
        } else {
            name.to_lowercase().contains(word) || description.to_lowercase().contains(word)
        }
    })
}

/// A row of the Visibility table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisibilityRow<'a> {
    /// A declared log source.
    Declared(&'a LogSource),
    /// A dataset rules read that nothing declares.
    Undeclared(&'a Undeclared),
}

impl VisibilityRow<'_> {
    /// The rules that use it.
    pub fn rules(&self) -> &[String] {
        match self {
            Self::Declared(source) => &source.rules,
            Self::Undeclared(item) => &item.rules,
        }
    }
}

/// The rows the filter keeps: the log sources, then what is read and not
/// declared.
pub fn visibility_rows<'a>(report: &'a Visibility, query: &str) -> Vec<VisibilityRow<'a>> {
    report
        .logsources
        .iter()
        .filter(|source| matches(query, &source.system, &source.name, &source.description))
        .map(VisibilityRow::Declared)
        .chain(
            report
                .undeclared
                .iter()
                .filter(|item| matches(query, &item.system, &item.name, ""))
                .map(VisibilityRow::Undeclared),
        )
        .collect()
}

/// The cells of a Visibility row.
pub fn visibility_cells(row: VisibilityRow<'_>) -> [Line<'static>; 6] {
    match row {
        VisibilityRow::Declared(source) => {
            let mut flags = Vec::new();
            if source.columns.is_empty() {
                flags.push(Span::styled("no columns ", yellow()));
            }
            if !source.used() {
                flags.push(Span::styled("unused", yellow()));
            }
            let warn = |empty: bool| if empty { yellow() } else { Style::new() };
            [
                Line::styled(source.name.clone(), bold()),
                Line::raw(source.system.clone()),
                Line::styled(
                    source.columns.len().to_string(),
                    warn(source.columns.is_empty()),
                ),
                Line::styled(
                    source.rules.len().to_string(),
                    warn(source.rules.is_empty()),
                ),
                Line::from(flags),
                Line::raw(source.description.clone()),
            ]
        }
        VisibilityRow::Undeclared(item) => [
            Line::styled(item.name.clone(), bold().fg(Color::Red)),
            Line::raw(item.system.clone()),
            Line::styled("—", dim()),
            Line::raw(item.rules.len().to_string()),
            Line::styled("read, not declared", Style::new().fg(Color::Red)),
            Line::default(),
        ],
    }
}

/// The highlighted row drilled into.
pub fn visibility_detail(
    row: Option<VisibilityRow<'_>>,
    catalogue: &Catalogue,
    report: &Visibility,
) -> Vec<Line<'static>> {
    match row {
        None => {
            if let Some(why) = &report.reads_unavailable {
                return vec![Line::styled(
                    format!("Datasets queries read are not known: {why}"),
                    dim(),
                )];
            }
            vec![Line::styled(
                "Highlight a log source to see its columns and the detections that use it.",
                dim(),
            )]
        }
        Some(VisibilityRow::Undeclared(item)) => undeclared_detail(item, catalogue),
        Some(VisibilityRow::Declared(source)) => declared_detail(source, catalogue),
    }
}

/// `label` followed by the names of `uuids` (the UUID when the catalogue does
/// not know it), `none` when there are none.
fn labelled_names(label: &str, uuids: &[String], catalogue: &Catalogue) -> Line<'static> {
    let mut spans = vec![Span::styled(label.to_owned(), bold())];
    if uuids.is_empty() {
        spans.push(Span::styled("none", dim()));
    }
    for (index, uuid) in uuids.iter().enumerate() {
        if index > 0 {
            spans.push(Span::raw(", "));
        }
        match catalogue.entries.get(uuid) {
            Some(entry) => spans.push(Span::styled(entry.name.clone(), bold())),
            None => spans.push(Span::styled(uuid.clone(), dim())),
        }
    }
    Line::from(spans)
}

/// A dataset rules read that no log source declares.
fn undeclared_detail(item: &Undeclared, catalogue: &Catalogue) -> Vec<Line<'static>> {
    let mut lines = vec![
        Line::from(vec![
            Span::styled(item.name.clone(), bold()),
            Span::styled(format!("  {}", item.system), dim()),
        ]),
        Line::styled(
            "Read by rules, declared by no log source",
            bold().fg(Color::Red),
        ),
    ];
    if !item.system_declares {
        lines.push(Line::styled(
            format!(
                "{} declares no log source, so the query checks do not warn about it.",
                item.system
            ),
            dim(),
        ));
    }
    lines.push(labelled_names("Rules: ", &item.rules, catalogue));
    lines
}

/// A declared log source: who reads it, and its columns.
fn declared_detail(source: &LogSource, catalogue: &Catalogue) -> Vec<Line<'static>> {
    let mut lines = vec![
        Line::from(vec![
            Span::styled(source.name.clone(), bold()),
            Span::styled(format!("  {}", source.system), dim()),
        ]),
        Line::styled(
            if source.description.is_empty() {
                "No description.".to_owned()
            } else {
                source.description.clone()
            },
            Style::new().add_modifier(Modifier::ITALIC),
        ),
    ];
    if !source.tenants.is_empty() {
        lines.push(Line::styled(
            format!("Tenants: {}", source.tenants.join(", ")),
            dim(),
        ));
    }
    lines.push(labelled_names(
        "Read by queries: ",
        &source.read_by,
        catalogue,
    ));
    lines.push(labelled_names(
        "Rules through signals: ",
        &source.signal_rules,
        catalogue,
    ));
    lines.push(labelled_names(
        "Objectives: ",
        &source.objectives,
        catalogue,
    ));
    if source.columns.is_empty() {
        lines.push(Line::styled(
            "No columns declared: the column checks cannot run on this source.",
            yellow(),
        ));
    } else {
        lines.push(Line::styled(
            format!("Columns ({})", source.columns.len()),
            bold(),
        ));
        let name_width = source
            .columns
            .iter()
            .map(|(name, _, _)| name.chars().count())
            .max()
            .unwrap_or(0);
        let type_width = source
            .columns
            .iter()
            .map(|(_, kind, _)| kind.chars().count())
            .max()
            .unwrap_or(0);
        for (name, kind, description) in &source.columns {
            lines.push(Line::from(vec![
                Span::styled(format!("  {name:<name_width$}  "), bold()),
                Span::styled(
                    format!("{kind:<type_width$}  "),
                    Style::new().fg(Color::Cyan),
                ),
                Span::raw(description.clone()),
            ]));
        }
    }
    lines
}

// -- Configuration ------------------------------------------------------------

/// The style of a finding's severity.
fn severity_style(severity: &str) -> Style {
    match severity {
        "error" => bold().fg(Color::Red),
        "warning" => bold().fg(Color::Yellow),
        _ => bold(),
    }
}

/// The file list's row of `item`: its key (dim without a workspace file),
/// how many settings the workspace sets, and its findings.
pub fn configuration_cells(item: &ConfigFile) -> [Line<'static>; 3] {
    let set_here = item
        .settings
        .iter()
        .filter(|setting| setting.set_here)
        .count();
    let findings = item.findings.len();
    [
        Line::styled(
            item.key.clone(),
            if item.path.is_some() { bold() } else { dim() },
        ),
        Line::raw(set_here.to_string()),
        Line::styled(
            findings.to_string(),
            if findings > 0 {
                bold().fg(Color::Red)
            } else {
                dim()
            },
        ),
    ]
}

/// A setting's value: a credential as its variable and whether it is set,
/// or hidden.
fn setting_value(setting: &Setting) -> Vec<Span<'static>> {
    if setting.secret {
        let Some(variable) = &setting.variable else {
            return vec![Span::styled(HIDDEN, dim())];
        };
        let set = setting.variable_set == Some(true);
        return vec![
            Span::styled(format!("${{{variable}}}"), bold()),
            Span::styled(
                format!("  {}", if set { "set" } else { "unset" }),
                if set {
                    Style::new().fg(Color::Green)
                } else {
                    bold().fg(Color::Yellow)
                },
            ),
        ];
    }
    vec![Span::raw(if setting.shown.is_empty() {
        "\"\"".to_owned()
    } else {
        setting.shown.clone()
    })]
}

/// The names of `uuids`, six at most (`platform_card`'s `names`).
fn rule_names(uuids: &[String], catalogue: Option<&Catalogue>) -> String {
    if uuids.is_empty() {
        return "none".to_owned();
    }
    let shown: Vec<String> = uuids
        .iter()
        .take(6)
        .map(|uuid| {
            catalogue
                .and_then(|catalogue| catalogue.entries.get(uuid))
                .map_or_else(|| uuid.clone(), |entry| entry.name.clone())
        })
        .collect();
    let more = if uuids.len() > 6 {
        format!(" and {} more", uuids.len() - 6)
    } else {
        String::new()
    };
    format!("{}{more}", shown.join(", "))
}

/// A platform as a card: enabled or not, its tenants, and what reaches each
/// (`platform_card`).
pub fn platform_card(card: &PlatformCard, catalogue: Option<&Catalogue>) -> Vec<Line<'static>> {
    let border = if card.enabled {
        Style::new().fg(Color::Green)
    } else {
        Style::new().fg(Color::DarkGray)
    };
    let mut lines = vec![Line::from(vec![
        Span::styled("╭─ ", border),
        Span::styled(card.platform.clone(), bold()),
        Span::styled(" ─", border),
    ])];
    let rules = card.rules.len();
    let mut body: Vec<Line<'static>> = vec![Line::from(vec![
        Span::styled(
            if card.enabled { "enabled" } else { "disabled" },
            if card.enabled {
                bold().fg(Color::Green)
            } else {
                dim()
            },
        ),
        Span::styled(
            format!(
                "  ·  {rules} rule{} with a block",
                if rules == 1 { "" } else { "s" }
            ),
            dim(),
        ),
    ])];
    if card.tenants.is_empty() {
        body.push(Line::styled("No tenant configured.", yellow()));
    }
    for tenant in &card.tenants {
        body.extend(tenant_box(tenant, catalogue));
    }
    for line in body {
        let mut spans = vec![Span::styled("│ ", border)];
        spans.extend(line.spans);
        lines.push(Line::from(spans));
    }
    lines.push(Line::styled("╰─", border));
    lines
}

/// A credential's value: its flag, or its variable and whether it is set.
fn credential_value(credential: &Credential) -> Vec<Span<'static>> {
    match (&credential.flag, &credential.variable) {
        (Some(flag), _) => vec![Span::raw(if *flag { "true" } else { "false" })],
        (None, None) => vec![Span::styled(
            format!("{HIDDEN}  (a literal in the file)"),
            dim(),
        )],
        (None, Some(variable)) => {
            let set = credential.is_set == Some(true);
            vec![
                Span::styled(format!("${{{variable}}}"), bold()),
                Span::styled(
                    if set { "  set" } else { "  unset" },
                    if set {
                        Style::new().fg(Color::Green)
                    } else {
                        bold().fg(Color::Yellow)
                    },
                ),
            ]
        }
    }
}

/// One tenant's box in a platform card.
fn tenant_box(tenant: &TenantCard, catalogue: Option<&Catalogue>) -> Vec<Line<'static>> {
    let mut rows: Vec<(String, Vec<Span<'static>>)> = vec![(
        "strategies".to_owned(),
        vec![if tenant.strategies.is_empty() {
            Span::styled("none", yellow())
        } else {
            Span::raw(tenant.strategies.join(", "))
        }],
    )];
    if tenant.manual {
        rows.push((
            "manual".to_owned(),
            vec![Span::raw("only the rules that list it reach it")],
        ));
    }
    for credential in &tenant.credentials {
        rows.push((credential.key.clone(), credential_value(credential)));
    }
    rows.push((
        format!("rules ({})", tenant.rules.len()),
        vec![Span::raw(rule_names(&tenant.rules, catalogue))],
    ));
    let width = rows
        .iter()
        .map(|(label, _)| label.chars().count())
        .max()
        .unwrap_or(0);
    let grey = Style::new().fg(Color::DarkGray);
    let mut body = vec![Line::from(vec![
        Span::styled("╭─ ", grey),
        Span::styled(tenant.name.clone(), bold()),
        Span::styled(" ─", grey),
    ])];
    for (label, value) in rows {
        let mut spans = vec![
            Span::styled("│ ", grey),
            Span::styled(format!("{label:<width$}  "), bold()),
        ];
        spans.extend(value);
        body.push(Line::from(spans));
    }
    body.push(Line::styled("╰─", grey));
    body
}

/// A section's rule: `── deployment ─────`.
fn rule(title: &str) -> Line<'static> {
    let grey = Style::new().fg(Color::DarkGray);
    Line::from(vec![
        Span::styled("── ", grey),
        Span::styled(title.to_owned(), bold()),
        Span::styled(" ──────────", grey),
    ])
}

fn finding_spans(finding: &ConfigFinding) -> Vec<Span<'static>> {
    vec![
        Span::styled(
            format!("{}[{}]", finding.severity, finding.code),
            severity_style(&finding.severity),
        ),
        Span::raw(format!(": {}", finding.message)),
    ]
}

/// The findings at `key`, taken out of `findings`.
fn take_findings<'a>(
    findings: &mut Vec<(String, Vec<&'a ConfigFinding>)>,
    key: &str,
) -> Vec<&'a ConfigFinding> {
    findings
        .iter()
        .position(|(path, _)| path == key)
        .map(|at| findings.remove(at).1)
        .unwrap_or_default()
}

/// One configuration file, read: its card, its settings by section, what it
/// leaves unset (`file_view`).
pub fn file_view(
    item: &ConfigFile,
    card: Option<&PlatformCard>,
    catalogue: Option<&Catalogue>,
) -> Vec<Line<'static>> {
    let mut lines = vec![
        Line::styled(item.key.clone(), bold()),
        Line::styled(
            item.path.as_ref().map_or_else(
                || "not in this workspace: the bundled defaults apply".to_owned(),
                |path| path.display().to_string(),
            ),
            dim(),
        ),
    ];
    if let Some(card) = card {
        lines.extend(platform_card(card, catalogue));
    }
    let mut findings: Vec<(String, Vec<&ConfigFinding>)> = Vec::new();
    for finding in &item.findings {
        let key = finding.field_path.join(".");
        match findings.iter_mut().find(|(path, _)| *path == key) {
            Some((_, found)) => found.push(finding),
            None => findings.push((key, vec![finding])),
        }
    }
    for finding in take_findings(&mut findings, "") {
        lines.push(Line::from(finding_spans(finding)));
    }
    let mut sections: Vec<(String, Vec<&Setting>)> = Vec::new();
    for setting in &item.settings {
        let section = setting
            .path
            .split_once('.')
            .map_or("", |(head, _)| head)
            .to_owned();
        match sections.iter_mut().find(|(name, _)| *name == section) {
            Some((_, settings)) => settings.push(setting),
            None => sections.push((section, vec![setting])),
        }
    }
    for (section, settings) in sections {
        lines.push(Line::default());
        lines.push(rule(if section.is_empty() {
            "top level"
        } else {
            &section
        }));
        settings_lines(&settings, &mut findings, &mut lines);
    }
    for (path, found) in findings {
        for finding in found {
            lines.push(Line::from(vec![
                Span::styled(
                    format!("{}[{}]", finding.severity, finding.code),
                    severity_style(&finding.severity),
                ),
                Span::raw(format!(" at {path}: {}", finding.message)),
            ]));
        }
    }
    if !item.unset.is_empty() {
        lines.push(Line::default());
        lines.push(rule(&format!("Not set ({})", item.unset.len())));
        let width = item
            .unset
            .iter()
            .map(|(path, _)| path.chars().count())
            .max()
            .unwrap_or(0);
        for (path, description) in &item.unset {
            lines.push(Line::from(vec![
                Span::styled(format!("{path:<width$}  "), bold()),
                Span::styled(description.clone(), dim()),
            ]));
        }
    }
    lines
}

/// The settings of one section, each followed by its own findings.
fn settings_lines(
    settings: &[&Setting],
    findings: &mut Vec<(String, Vec<&ConfigFinding>)>,
    lines: &mut Vec<Line<'static>>,
) {
    let label = |setting: &Setting| {
        setting
            .path
            .split_once('.')
            .map_or(setting.path.clone(), |(_, rest)| rest.to_owned())
    };
    let width = settings
        .iter()
        .map(|setting| label(setting).chars().count().min(40))
        .max()
        .unwrap_or(0);
    for setting in settings {
        let mut spans = vec![Span::styled(
            format!("{:<width$}  ", label(setting)),
            bold(),
        )];
        spans.extend(setting_value(setting));
        spans.push(Span::raw("  "));
        spans.push(if setting.set_here {
            Span::styled("set here", Style::new().fg(Color::Cyan))
        } else {
            Span::styled("default", dim())
        });
        if !setting.description.is_empty() {
            spans.push(Span::styled(
                format!("  {}", setting.description),
                dim().add_modifier(Modifier::ITALIC),
            ));
        }
        lines.push(Line::from(spans));
        for finding in take_findings(findings, &setting.path) {
            let mut spans = vec![
                Span::raw(" ".repeat(width + 2)),
                Span::styled("╰─ ", Style::new().fg(Color::Blue)),
            ];
            spans.extend(finding_spans(finding));
            lines.push(Line::from(spans));
        }
    }
}

/// The workspace's file `item`, redacted, its lines numbered; why it has
/// none when it cannot be shown. Never the content of a file whose
/// redaction is not proven.
pub fn raw_view(item: &ConfigFile) -> Vec<Line<'static>> {
    match (&item.raw, &item.raw_problem) {
        (None, Some(problem)) => vec![Line::styled(format!("{}: {problem}", item.key), yellow())],
        (None, None) => vec![Line::styled(
            format!("The workspace has no {}.", item.key),
            dim(),
        )],
        (Some(raw), _) => {
            let lines: Vec<&str> = raw.lines().collect();
            let width = lines.len().to_string().len();
            lines
                .iter()
                .enumerate()
                .map(|(index, line)| {
                    Line::from(vec![
                        Span::styled(format!("{:>width$} ", index + 1), dim()),
                        Span::raw((*line).to_owned()),
                    ])
                })
                .collect()
        }
    }
}

/// What the tab shows for the file `key`: read, or raw.
pub fn configuration_detail(
    view: &ConfigurationView,
    key: Option<&str>,
    raw: bool,
    catalogue: Option<&Catalogue>,
) -> Vec<Line<'static>> {
    if let Some(problem) = &view.problem {
        return vec![Line::styled(problem.clone(), Style::new().fg(Color::Red))];
    }
    let Some(item) = key.and_then(|key| view.file(key)) else {
        return Vec::new();
    };
    if raw {
        return raw_view(item);
    }
    let card = if item.key.starts_with("platforms/") {
        view.card(&item.key)
    } else {
        None
    };
    file_view(item, card, catalogue)
}

// -- Chains -------------------------------------------------------------------

/// Each relation stage's style, for its links and their labels.
pub fn stage_style(stage: &str) -> Style {
    match stage {
        "sequence" => bold().fg(Color::White),
        "atomicity" => Style::new().fg(Color::Magenta),
        "support" => Style::new().fg(Color::Cyan),
        _ => Style::new(),
    }
}

/// The most hops the tab shows.
pub const MAX_HOPS: usize = 4;

/// The Chains tab's state: the threat it is drawn around and how.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chains {
    /// The threat the chain is drawn around.
    pub focus: Option<String>,
    /// The threat highlighted in the list.
    pub selected: Option<String>,
    /// How many hops it reaches.
    pub hops: usize,
    /// The relation stage shown, or all.
    pub stage: Option<&'static str>,
    /// The list's cursor.
    pub cursor: usize,
}

impl Default for Chains {
    fn default() -> Self {
        Self {
            focus: None,
            selected: None,
            hops: 1,
            stage: None,
            cursor: 0,
        }
    }
}

impl Chains {
    /// Draws the chain around `selected` when it is a threat, else around
    /// the last focus, else the first threat with links.
    pub fn show(&mut self, catalogue: &Catalogue, selected: Option<&str>) {
        let threats: Vec<String> = catalogue
            .of_kind(Kind::Threat)
            .iter()
            .map(|entry| entry.uuid.clone())
            .collect();
        if let Some(uuid) = selected.filter(|uuid| threats.iter().any(|threat| threat == uuid)) {
            self.focus = Some(uuid.to_owned());
        } else if !self
            .focus
            .as_ref()
            .is_some_and(|focus| threats.contains(focus))
        {
            let chained = |uuid: &String| {
                catalogue
                    .chains
                    .iter()
                    .any(|edge| &edge.source == uuid || &edge.target == uuid)
            };
            self.focus = threats
                .iter()
                .find(|uuid| chained(uuid))
                .or(threats.first())
                .cloned();
        }
        let view = self.view(catalogue);
        if !view.as_ref().is_some_and(|view| {
            self.selected
                .as_ref()
                .is_some_and(|selected| view.nodes.contains_key(selected))
        }) {
            self.selected = self.focus.clone();
        }
        self.cursor = view
            .as_ref()
            .and_then(|view| {
                ordered(view)
                    .iter()
                    .position(|node| Some(&node.uuid) == self.selected.as_ref())
            })
            .unwrap_or(0);
    }

    /// The neighbourhood shown.
    pub fn view(&self, catalogue: &Catalogue) -> Option<Neighbourhood> {
        let focus = self.focus.as_ref()?;
        let names = catalogue
            .of_kind(Kind::Threat)
            .iter()
            .map(|entry| (entry.uuid.clone(), entry.name.clone()))
            .collect();
        let rules = catalogue.threat_rules();
        let techniques = catalogue.threat_techniques();
        Some(neighbourhood(
            focus,
            &catalogue.chains,
            Facts {
                names: &names,
                rules: &rules,
                techniques: &techniques,
            },
            self.hops,
            self.stage,
        ))
    }

    /// `+` and `-`: one hop more or fewer, from 1 to [`MAX_HOPS`].
    pub fn change_hops(&mut self, catalogue: &Catalogue, more: bool) {
        self.hops = if more {
            (self.hops + 1).min(MAX_HOPS)
        } else {
            self.hops.saturating_sub(1).max(1)
        };
        self.show(catalogue, None);
    }

    /// `l`: all relations, then each stage in turn.
    pub fn cycle_stage(&mut self, catalogue: &Catalogue) {
        self.stage = match self.stage {
            None => Some(STAGES[0]),
            Some(stage) => STAGES
                .iter()
                .position(|known| *known == stage)
                .and_then(|at| STAGES.get(at + 1))
                .copied(),
        };
        self.show(catalogue, None);
    }

    /// `c`: centres the chain on the highlighted threat.
    pub fn centre(&mut self, catalogue: &Catalogue) {
        if let Some(selected) = self.selected.clone() {
            self.focus = Some(selected);
            self.show(catalogue, None);
        }
    }

    /// Moves the list's cursor by `step` rows.
    pub fn step(&mut self, catalogue: &Catalogue, step: isize) {
        let Some(view) = self.view(catalogue) else {
            return;
        };
        let nodes = ordered(&view);
        if nodes.is_empty() {
            return;
        }
        self.cursor = self.cursor.saturating_add_signed(step).min(nodes.len() - 1);
        self.selected = Some(nodes[self.cursor].uuid.clone());
    }
}

/// The list's rows: by hops, then by name.
pub fn ordered(view: &Neighbourhood) -> Vec<&ChainNode> {
    let mut nodes: Vec<&ChainNode> = view.nodes.values().collect();
    nodes.sort_by_key(|node| (node.distance, node.name.to_lowercase()));
    nodes
}

/// The header: the focus, the hops and relations shown, the links by stage.
pub fn chains_header(view: &Neighbourhood, chains: &Chains) -> Vec<Line<'static>> {
    let name = view
        .nodes
        .get(&view.focus)
        .map_or_else(|| view.focus.clone(), |node| node.name.clone());
    let plural = if chains.hops == 1 { "" } else { "s" };
    let mut lines = vec![Line::from(vec![
        Span::styled(name, bold()),
        Span::styled(format!("   {} hop{plural} (+/-)", chains.hops), dim()),
        Span::styled(
            format!("   relations: {} (l)", chains.stage.unwrap_or("all")),
            dim(),
        ),
    ])];
    let mut counts = STAGES
        .iter()
        .map(|stage| format!("{stage} {}", view.totals.get(*stage).copied().unwrap_or(0)))
        .collect::<Vec<_>>()
        .join("  ");
    if view.hidden > 0 {
        let plural = if view.hidden == 1 { "" } else { "s" };
        counts.push_str(&format!("   {} more threat{plural} beyond", view.hidden));
    }
    lines.push(Line::styled(counts, dim()));
    if view.edges.is_empty() {
        lines.push(Line::styled(
            "This threat chains to no other at this distance.",
            dim(),
        ));
    }
    lines
}

/// The width of a threat's box.
const BOX: usize = 30;

/// A threat as a box: its name, its rules (red when none: an undetected
/// step) and how many of its techniques some rule covers.
fn node_box(node: &ChainNode, focus: bool, selected: bool) -> Vec<Line<'static>> {
    let mut border = if focus {
        Style::new().fg(Color::White)
    } else {
        Style::new().fg(Color::DarkGray)
    };
    if node.rules == 0 && !node.missing {
        border = Style::new().fg(Color::Red);
    }
    if selected {
        border = bold().fg(Color::Yellow);
    }
    let inner = BOX - 4;
    let title = super::text::fit_label(&Line::raw(node.name.clone()), inner - 1, 0);
    let title_width = title.width();
    let mut top = vec![Span::styled("╭─", border)];
    top.push(Span::styled(
        super::text::plain(&title),
        if focus { bold() } else { Style::new() },
    ));
    top.push(Span::styled(
        format!("{}╮", "─".repeat(BOX - 3 - title_width)),
        border,
    ));
    let body: Vec<Span<'static>> = if node.missing {
        vec![Span::styled(
            "not in the catalogue",
            dim().add_modifier(Modifier::ITALIC),
        )]
    } else {
        let plural = if node.rules == 1 { "" } else { "s" };
        vec![Span::styled(
            format!("{} rule{plural}", node.rules),
            if node.rules == 0 {
                bold().fg(Color::Red)
            } else {
                Style::new().fg(Color::Green)
            },
        )]
    };
    let (covered, total) = node.techniques;
    let second: Vec<Span<'static>> = if total > 0 && !node.missing {
        vec![Span::styled(
            format!("{covered}/{total} techniques"),
            Style::new().fg(if covered == total {
                Color::Green
            } else {
                Color::Yellow
            }),
        )]
    } else {
        Vec::new()
    };
    let row = |spans: Vec<Span<'static>>| {
        let used: usize = spans.iter().map(Span::width).sum();
        let mut out = vec![Span::styled("│ ", border)];
        out.extend(spans);
        out.push(Span::raw(" ".repeat(inner.saturating_sub(used))));
        out.push(Span::styled(" │", border));
        Line::from(out)
    };
    vec![
        Line::from(top),
        row(body),
        row(second),
        Line::styled(format!("╰{}╯", "─".repeat(BOX - 2)), border),
    ]
}

/// Columns of lines side by side, `between` drawn on the first line of
/// each box's middle row.
fn side_by_side(
    columns: &[Vec<Line<'static>>],
    arrow: Option<Span<'static>>,
) -> Vec<Line<'static>> {
    let height = columns.iter().map(Vec::len).max().unwrap_or(0);
    let arrow_width = arrow.as_ref().map_or(1, Span::width);
    (0..height)
        .map(|row| {
            let mut spans = Vec::new();
            for (index, column) in columns.iter().enumerate() {
                if index > 0 {
                    match &arrow {
                        Some(arrow) if row == 1 => spans.push(arrow.clone()),
                        _ => spans.push(Span::raw(" ".repeat(arrow_width))),
                    }
                }
                match column.get(row) {
                    Some(line) => spans.extend(line.spans.clone()),
                    None => spans.push(Span::raw(" ".repeat(BOX))),
                }
            }
            Line::from(spans)
        })
        .collect()
}

/// Sequence links as columns, left to right; every other threat beside.
pub fn chains_flow(view: &Neighbourhood, selected: Option<&str>) -> Vec<Line<'static>> {
    let boxed = |uuid: &str| {
        view.nodes
            .get(uuid)
            .map(|node| node_box(node, uuid == view.focus, Some(uuid) == selected))
    };
    let mut lines = Vec::new();
    if !view.layers.is_empty() {
        let columns: Vec<Vec<Line<'static>>> = view
            .layers
            .iter()
            .map(|layer| {
                layer
                    .iter()
                    .filter_map(|uuid| boxed(uuid))
                    .flatten()
                    .collect()
            })
            .collect();
        lines.extend(side_by_side(
            &columns,
            Some(Span::styled(" ──▶ ", stage_style("sequence"))),
        ));
    }
    let in_flow: Vec<&String> = view.layers.iter().flatten().collect();
    let others: Vec<Vec<Line<'static>>> = view
        .nodes
        .keys()
        .filter(|uuid| !in_flow.contains(uuid))
        .filter_map(|uuid| boxed(uuid))
        .collect();
    if !others.is_empty() {
        if !view.layers.is_empty() {
            lines.push(Line::styled("Linked, outside the sequence", dim()));
        }
        lines.extend(side_by_side(&others, None));
    }
    lines
}

fn edge_line(edge: &ChainEdge, names: &BTreeMap<String, String>) -> Line<'static> {
    let name = |uuid: &String| names.get(uuid).cloned().unwrap_or_else(|| uuid.clone());
    let arrow = if edge.directed { "─▶" } else { "◀─▶" };
    let mut spans = vec![
        Span::styled(name(&edge.source), bold()),
        Span::styled(
            format!("  ─{}{arrow}  ", edge.label),
            stage_style(&edge.stage),
        ),
        Span::styled(name(&edge.target), bold()),
    ];
    if edge.merged {
        spans.push(Span::styled("  (written from both ends)", dim()));
    }
    if edge.missing {
        spans.push(Span::styled(
            "  (names no threat)",
            Style::new().fg(Color::Red),
        ));
    }
    Line::from(spans)
}

/// Each link shown, by stage; the highlighted threat's with their
/// descriptions.
pub fn chains_links(view: &Neighbourhood, selected: Option<&str>) -> Vec<Line<'static>> {
    let names: BTreeMap<String, String> = view
        .nodes
        .iter()
        .map(|(uuid, node)| (uuid.clone(), node.name.clone()))
        .collect();
    let mut lines = Vec::new();
    for stage in STAGES {
        let edges: Vec<&ChainEdge> = view
            .edges
            .iter()
            .filter(|edge| edge.stage == stage)
            .collect();
        if edges.is_empty() {
            continue;
        }
        lines.push(Line::default());
        lines.push(Line::styled(
            format!("{stage} ({})", edges.len()),
            stage_style(stage).add_modifier(Modifier::UNDERLINED),
        ));
        for edge in edges {
            lines.push(edge_line(edge, &names));
            if selected.is_some_and(|uuid| uuid == edge.source || uuid == edge.target) {
                for description in &edge.descriptions {
                    lines.push(Line::styled(
                        format!("    {description}"),
                        dim().add_modifier(Modifier::ITALIC),
                    ));
                }
            }
        }
    }
    if lines.is_empty() {
        return vec![Line::styled("No chaining links at this distance.", dim())];
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_filter_narrows_by_name_description_or_system() {
        assert!(matches("", "sentinel", "SecurityEvent", ""));
        assert!(matches("security", "sentinel", "SecurityEvent", ""));
        assert!(matches(
            "logon",
            "sentinel",
            "SecurityEvent",
            "Windows logon events"
        ));
        assert!(matches(
            "system:sentinel secur",
            "sentinel",
            "SecurityEvent",
            ""
        ));
        assert!(!matches("system:splunk", "sentinel", "SecurityEvent", ""));
        assert!(!matches("process", "sentinel", "SecurityEvent", ""));
    }

    #[test]
    fn a_gap_is_a_red_zero_and_coverage_says_how() {
        let mut row = TechniqueCoverage {
            technique: "T1059".into(),
            rules: Vec::new(),
            referenced_by: Vec::new(),
            own: Vec::new(),
            inherited: Vec::new(),
        };
        let gap = coverage_count(&row);
        assert_eq!(super::super::text::plain(&gap), "0");
        assert_eq!(gap.style.fg, Some(Color::Red));
        row.rules = vec!["a".into(), "b".into()];
        row.own = vec!["a".into()];
        row.inherited = vec!["b".into()];
        assert_eq!(
            super::super::text::plain(&coverage_count(&row)),
            "2  1 own · 1 inherited"
        );
    }

    use std::collections::HashMap;

    use super::super::model::Entry;
    use super::super::text::plain;

    fn texts(lines: &[Line<'_>]) -> Vec<String> {
        lines.iter().map(plain).collect()
    }

    fn owned(items: &[&str]) -> Vec<String> {
        items.iter().map(|item| (*item).to_owned()).collect()
    }

    fn entry(catalogue: &mut Catalogue, kind: Kind, uuid: &str, name: &str) {
        catalogue.entries.insert(
            uuid.to_owned(),
            Entry {
                uuid: uuid.to_owned(),
                kind,
                name: name.to_owned(),
                path: None,
                parents: Vec::new(),
            },
        );
    }

    #[test]
    fn a_technique_no_known_rule_detects_says_no_rule() {
        let mut catalogue = Catalogue::default();
        entry(&mut catalogue, Kind::Threat, "t", "Actor");
        let row = TechniqueCoverage {
            technique: "T1059".into(),
            rules: Vec::new(),
            referenced_by: owned(&["t"]),
            own: Vec::new(),
            inherited: Vec::new(),
        };
        assert_eq!(
            texts(&coverage_cells(&catalogue, &row)),
            ["T1059", "0", "no rule", "Actor"]
        );
    }

    #[test]
    fn the_tiles_say_why_there_is_no_log_source() {
        let mut report = Visibility::default();
        assert_eq!(
            texts(&visibility_tiles(&report)),
            [
                "This workspace has no .opentide/configurations/visibility.toml: \
              no log source is declared."
            ]
        );
        report.problem = Some("visibility.toml: line 2".into());
        let lines = visibility_tiles(&report);
        assert_eq!(texts(&lines), ["visibility.toml: line 2"]);
        assert_eq!(lines[0].style.fg, Some(Color::Red));
    }

    fn undeclared(system_declares: bool) -> Undeclared {
        Undeclared {
            system: "splunk".into(),
            name: "index=web".into(),
            rules: owned(&["r1", "r2"]),
            system_declares,
        }
    }

    #[test]
    fn a_dataset_read_and_not_declared_has_its_row_and_its_detail() {
        let mut catalogue = Catalogue::default();
        entry(&mut catalogue, Kind::Rule, "r1", "First");
        let report = Visibility {
            undeclared: vec![undeclared(false)],
            ..Visibility::default()
        };
        let rows = visibility_rows(&report, "web");
        assert_eq!(rows, [VisibilityRow::Undeclared(&report.undeclared[0])]);
        assert_eq!(rows[0].rules(), ["r1", "r2"]);
        assert_eq!(
            texts(&visibility_cells(rows[0])),
            ["index=web", "splunk", "—", "2", "read, not declared", ""]
        );
        // A rule the catalogue does not have is named by its UUID.
        assert_eq!(
            texts(&visibility_detail(Some(rows[0]), &catalogue, &report)),
            [
                "index=web  splunk",
                "Read by rules, declared by no log source",
                "splunk declares no log source, so the query checks do not warn about it.",
                "Rules: First, r2",
            ]
        );
        let declaring = undeclared(true);
        assert_eq!(
            texts(&visibility_detail(
                Some(VisibilityRow::Undeclared(&declaring)),
                &catalogue,
                &report
            )),
            [
                "index=web  splunk",
                "Read by rules, declared by no log source",
                "Rules: First, r2",
            ]
        );
    }

    #[test]
    fn with_no_row_highlighted_the_detail_says_what_is_not_known() {
        let catalogue = Catalogue::default();
        let mut report = Visibility::default();
        assert_eq!(
            texts(&visibility_detail(None, &catalogue, &report)),
            ["Highlight a log source to see its columns and the detections that use it."]
        );
        report.reads_unavailable = Some("the engine failed".into());
        assert_eq!(
            texts(&visibility_detail(None, &catalogue, &report)),
            ["Datasets queries read are not known: the engine failed"]
        );
    }

    #[test]
    fn a_log_source_without_a_description_says_so_and_names_its_tenants() {
        let source = LogSource {
            name: "Syslog".into(),
            system: "sentinel".into(),
            tenants: owned(&["lab", "prod"]),
            ..LogSource::default()
        };
        assert_eq!(
            texts(&visibility_detail(
                Some(VisibilityRow::Declared(&source)),
                &Catalogue::default(),
                &Visibility::default()
            )),
            [
                "Syslog  sentinel",
                "No description.",
                "Tenants: lab, prod",
                "Read by queries: none",
                "Rules through signals: none",
                "Objectives: none",
                "No columns declared: the column checks cannot run on this source.",
            ]
        );
    }

    #[test]
    fn a_tenant_box_names_six_rules_and_says_when_no_strategy_is_accepted() {
        let card = PlatformCard {
            platform: "splunk".into(),
            enabled: true,
            tenants: vec![TenantCard {
                name: "lab".into(),
                strategies: Vec::new(),
                manual: false,
                credentials: Vec::new(),
                rules: (1..=8).map(|n| format!("r{n}")).collect(),
            }],
            rules: owned(&["r1"]),
        };
        assert_eq!(
            texts(&platform_card(&card, None))[2..6],
            [
                "│ ╭─ lab ─",
                "│ │ strategies  none",
                "│ │ rules (8)   r1, r2, r3, r4, r5, r6 and 2 more",
                "│ ╰─",
            ]
        );
    }

    fn finding(severity: &str, path: &[&str], message: &str) -> ConfigFinding {
        ConfigFinding {
            code: "code".into(),
            severity: severity.into(),
            message: message.into(),
            field_path: owned(path),
        }
    }

    #[test]
    fn every_finding_of_a_setting_is_under_it_in_its_severity_s_colour() {
        let item = ConfigFile {
            key: "lint.toml".into(),
            settings: vec![Setting {
                path: "style".into(),
                key: "style".into(),
                shown: "stem".into(),
                set_here: true,
                description: String::new(),
                secret: false,
                variable: None,
                variable_set: None,
            }],
            findings: vec![
                finding("warning", &["style"], "first"),
                finding("note", &["style"], "second"),
            ],
            ..ConfigFile::default()
        };
        let lines = file_view(&item, None, None);
        assert_eq!(
            texts(&lines)[4..],
            [
                "style  stem  set here",
                "       ╰─ warning[code]: first",
                "       ╰─ note[code]: second",
            ]
        );
        assert_eq!(lines[5].spans[2].style, bold().fg(Color::Yellow));
        assert_eq!(lines[6].spans[2].style, bold());
    }

    #[test]
    fn a_configuration_that_could_not_be_read_shows_why_and_no_file_shows_nothing() {
        let mut view = ConfigurationView::default();
        assert!(configuration_detail(&view, None, false, None).is_empty());
        assert!(configuration_detail(&view, Some("lint.toml"), true, None).is_empty());
        view.problem = Some("deployment.toml: not a table".into());
        let lines = configuration_detail(&view, Some("lint.toml"), false, None);
        assert_eq!(texts(&lines), ["deployment.toml: not a table"]);
        assert_eq!(lines[0].style.fg, Some(Color::Red));
    }

    #[test]
    fn each_relation_stage_has_its_colour() {
        assert_eq!(stage_style("sequence"), bold().fg(Color::White));
        assert_eq!(stage_style("atomicity"), Style::new().fg(Color::Magenta));
        assert_eq!(stage_style("support"), Style::new().fg(Color::Cyan));
        assert_eq!(stage_style("other"), Style::new());
    }

    fn link(source: &str, target: &str, stage: &str, label: &'static str) -> ChainEdge {
        ChainEdge {
            source: source.into(),
            target: target.into(),
            stage: stage.into(),
            label,
            relations: Vec::new(),
            descriptions: Vec::new(),
            merged: false,
            missing: false,
            directed: true,
        }
    }

    /// Threats `names`, chained by `edges`.
    fn chained(names: &[(&str, &str)], edges: Vec<ChainEdge>) -> Catalogue {
        let mut catalogue = Catalogue::default();
        for (uuid, name) in names {
            entry(&mut catalogue, Kind::Threat, uuid, name);
        }
        catalogue.chains = edges;
        catalogue
    }

    #[test]
    fn the_chain_is_drawn_around_the_first_threat_that_has_a_link() {
        let names = [("a", "Alpha"), ("b", "Bravo"), ("c", "Charlie")];
        let mut chains = Chains::default();
        chains.show(
            &chained(&names, vec![link("c", "b", "sequence", "then")]),
            None,
        );
        assert_eq!(chains.focus.as_deref(), Some("b"));
        let mut chains = Chains::default();
        chains.show(&chained(&names, Vec::new()), None);
        assert_eq!(chains.focus.as_deref(), Some("a"));
    }

    #[test]
    fn the_hops_stay_between_one_and_the_most_and_l_takes_each_stage_in_turn() {
        let catalogue = chained(&[("a", "Alpha")], Vec::new());
        let mut chains = Chains::default();
        chains.show(&catalogue, None);
        let hops: Vec<usize> = [true, true, true, true, false, false, false, false]
            .into_iter()
            .map(|more| {
                chains.change_hops(&catalogue, more);
                chains.hops
            })
            .collect();
        assert_eq!(hops, [2, 3, 4, 4, 3, 2, 1, 1]);
        let stages: Vec<Option<&str>> = (0..4)
            .map(|_| {
                chains.cycle_stage(&catalogue);
                chains.stage
            })
            .collect();
        assert_eq!(
            stages,
            [Some("sequence"), Some("atomicity"), Some("support"), None]
        );
    }

    #[test]
    fn with_nothing_drawn_centre_and_the_arrows_do_nothing() {
        let catalogue = chained(&[("a", "Alpha")], Vec::new());
        let mut chains = Chains::default();
        chains.centre(&catalogue);
        chains.step(&catalogue, 1);
        assert_eq!(chains, Chains::default());
        chains.selected = Some("a".into());
        chains.centre(&catalogue);
        assert_eq!(chains.focus.as_deref(), Some("a"));
    }

    /// The neighbourhood of `focus`, `hops` links out: `a` has two
    /// techniques, one covered; `b` one rule and its one technique covered.
    fn around(focus: &str, edges: &[ChainEdge], hops: usize) -> Neighbourhood {
        let names = [("a", "Alpha"), ("b", "Bravo"), ("c", "Charlie")]
            .map(|(uuid, name)| (uuid.to_owned(), name.to_owned()))
            .into_iter()
            .collect();
        neighbourhood(
            focus,
            edges,
            Facts {
                names: &names,
                rules: &HashMap::from([("b".to_owned(), 1), ("c".to_owned(), 2)]),
                techniques: &HashMap::from([("a".to_owned(), (1, 2)), ("b".to_owned(), (1, 1))]),
            },
            hops,
            None,
        )
    }

    #[test]
    fn the_header_counts_what_is_beyond_and_says_when_nothing_is_linked() {
        let edges = [
            link("a", "b", "sequence", "then"),
            link("b", "c", "sequence", "then"),
            link("b", "d", "support", "enables"),
        ];
        let chains = Chains::default();
        assert_eq!(
            texts(&chains_header(&around("a", &edges[..2], 1), &chains))[1],
            "sequence 1  atomicity 0  support 0   1 more threat beyond"
        );
        assert_eq!(
            texts(&chains_header(&around("a", &edges, 1), &chains))[1],
            "sequence 1  atomicity 0  support 0   2 more threats beyond"
        );
        assert_eq!(
            texts(&chains_header(&around("a", &[], 1), &chains)),
            [
                "Alpha   1 hop (+/-)   relations: all (l)",
                "sequence 0  atomicity 0  support 0",
                "This threat chains to no other at this distance.",
            ]
        );
        assert_eq!(
            texts(&chains_links(&around("a", &[], 1), None)),
            ["No chaining links at this distance."]
        );
    }

    #[test]
    fn links_say_when_both_ends_wrote_them_and_when_one_names_no_threat() {
        let mut both = link("a", "b", "support", "synergizes with");
        both.merged = true;
        both.directed = false;
        let mut dangling = link("a", "d", "atomicity", "implemented by");
        dangling.missing = true;
        assert_eq!(
            texts(&chains_links(&around("a", &[both, dangling], 1), None)),
            [
                "",
                "atomicity (1)",
                "Alpha  ─implemented by─▶  d  (names no threat)",
                "",
                "support (1)",
                "Alpha  ─synergizes with◀─▶  Bravo  (written from both ends)",
            ]
        );
    }

    #[test]
    fn a_shorter_column_is_padded_and_what_is_outside_the_sequence_is_beside() {
        // `a` then `b` and `c`; `d`, no threat of the catalogue, supports `a`.
        let edges = [
            link("a", "b", "sequence", "then"),
            link("a", "c", "sequence", "then"),
            link("d", "a", "support", "enables"),
        ];
        let lines = chains_flow(&around("a", &edges, 1), Some("c"));
        assert_eq!(
            texts(&lines),
            [
                "╭─Alpha──────────────────────╮     ╭─Bravo──────────────────────╮",
                "│ 0 rules                    │ ──▶ │ 1 rule                     │",
                "│ 1/2 techniques             │     │ 1/1 techniques             │",
                "╰────────────────────────────╯     ╰────────────────────────────╯",
                "                                   ╭─Charlie────────────────────╮",
                "                                   │ 2 rules                    │",
                "                                   │                            │",
                "                                   ╰────────────────────────────╯",
                "Linked, outside the sequence",
                "╭─d──────────────────────────╮",
                "│ not in the catalogue       │",
                "│                            │",
                "╰────────────────────────────╯",
            ]
        );
        // Some techniques uncovered are yellow, all covered green; a step no
        // rule detects is red, the highlighted box yellow.
        let styled = |row: usize, text: &str| {
            lines[row]
                .spans
                .iter()
                .find(|span| span.content == text)
                .map(|span| span.style.fg)
        };
        assert_eq!(styled(2, "1/2 techniques"), Some(Some(Color::Yellow)));
        assert_eq!(styled(2, "1/1 techniques"), Some(Some(Color::Green)));
        assert_eq!(lines[1].spans[0].style.fg, Some(Color::Red));
        assert_eq!(lines[4].spans[2].style.fg, Some(Color::Yellow));
    }
}
