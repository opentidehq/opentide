//! What `opentide tui` shows, without a terminal:
//! a snapshot of the workspace, built off the UI thread and read on it.
//!
//! The catalogue comes from the workspace's index, the coverage table from
//! the lookup behind `opentide info coverage --technique …` (own and
//! inherited techniques), the language server's findings from what `opentide
//! lsp start` publishes (`validate`'s findings by file, and the engine's
//! analysis of each object file), the Visibility tab from the report `generate
//! explorer --include-visibility` writes, the Chains tab and the object page
//! from `opentide_workspace::views`.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_analysis::{LanguageId, LineStarts, MemoryWorkspace};
use opentide_schema::node::Document;
use opentide_schema::tree::{Node, Value};
use opentide_workspace::Workspace;
use opentide_workspace::views::chains::{ChainEdge, chain_edges};
use opentide_workspace::views::object::{
    FieldNodes, LinkTarget, ObjectView, build_object_view, catalogue_links,
};

use super::Launch;

/// An object family, in the order the tree nests them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    /// A threat.
    Threat,
    /// An objective.
    Objective,
    /// A rule.
    Rule,
}

impl Kind {
    /// The family's name.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Threat => "threat",
            Self::Objective => "objective",
            Self::Rule => "rule",
        }
    }
}

/// One object as the tree shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// Its UUID.
    pub uuid: String,
    /// Its family.
    pub kind: Kind,
    /// Its name, or its UUID when it has none.
    pub name: String,
    /// The file it was read from.
    pub path: Option<PathBuf>,
    /// The threats an objective covers; the objective a rule implements.
    pub parents: Vec<String>,
}

/// One ATT&CK technique: the rules that detect it and the objects that name it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TechniqueCoverage {
    /// The technique, upper-cased.
    pub technique: String,
    /// Every rule that covers it: those that list it, then those that inherit it.
    pub rules: Vec<String>,
    /// Threats and objectives that list it.
    pub referenced_by: Vec<String>,
    /// Rules that list it (or a sub-technique) themselves.
    pub own: Vec<String>,
    /// Rules that cover it only through their objective or its threats.
    pub inherited: Vec<String>,
}

/// An object file the index could not read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadError {
    /// The file.
    pub path: Option<PathBuf>,
    /// Why.
    pub message: String,
}

/// Who reported a finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// A validate run.
    Validate,
    /// A validate run's queries check: the engine's, which the language
    /// server reports too.
    Engine,
    /// The language server.
    LanguageServer,
}

/// Codes whose suggestion is the value to write instead: an object UUID or
/// a vocabulary entry. Every other code's suggestion is prose.
const VALUE_SUGGESTION_CODES: [&str; 3] =
    ["invalid_ref", "vocab_unknown", "chaining_relation_unknown"];

/// A finding as the detail pane shows it. `line` and `column` are 1-based.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its code.
    pub code: String,
    /// `error`, `warning` or `note`.
    pub severity: String,
    /// One sentence.
    pub message: String,
    /// The object it is about, when known.
    pub object_uuid: String,
    /// The file it is in.
    pub path: Option<PathBuf>,
    /// Its line.
    pub line: Option<usize>,
    /// Its column.
    pub column: Option<usize>,
    /// Where its span ends on `line`, exclusive.
    pub end_column: Option<usize>,
    /// The field it is about.
    pub field_path: Vec<String>,
    /// The suggestion or help.
    pub help: Option<String>,
    /// Who reported it.
    pub source: Source,
}

fn text_at<'v>(value: &'v serde_json::Value, key: &str) -> Option<&'v str> {
    value.get(key).and_then(serde_json::Value::as_str)
}

fn number_at(value: &serde_json::Value, key: &str) -> Option<usize> {
    value
        .get(key)
        .and_then(serde_json::Value::as_u64)
        .and_then(|number| usize::try_from(number).ok())
}

/// A 1-based `line` or `column`: a 0 is no place (the detail view counts
/// from 1), so it reads as absent.
fn position_at(value: &serde_json::Value, key: &str) -> Option<usize> {
    number_at(value, key).filter(|&number| number > 0)
}

/// What an absent `context` or `position` reads as.
static NONE: serde_json::Value = serde_json::Value::Null;

impl Finding {
    /// From one entry of `report.issues` or `report.warnings` in the
    /// validate document.
    pub fn from_issue(issue: &serde_json::Value) -> Self {
        let context = issue.get("context").unwrap_or(&NONE);
        // Where the finding points: the entry's own `line` and `column`
        // (validate's and lint's, the block's key for a block, #922), else
        // the engine's `context.position`; `yaml_line + 1` is the line a
        // block's value starts on, one below its key, so it is the last
        // resort.
        let place = if position_at(issue, "line").is_some() {
            issue
        } else {
            context.get("position").unwrap_or(&NONE)
        };
        let end_column = if place.get("end_line") == place.get("line") {
            number_at(place, "end_column")
        } else {
            None
        };
        Self {
            code: text_at(issue, "code").unwrap_or("invalid").to_owned(),
            severity: text_at(issue, "severity").unwrap_or("error").to_owned(),
            message: text_at(issue, "message").unwrap_or_default().to_owned(),
            object_uuid: text_at(issue, "object_uuid").unwrap_or_default().to_owned(),
            path: text_at(issue, "file_path")
                .filter(|path| !path.is_empty())
                .map(PathBuf::from),
            line: position_at(place, "line")
                .or_else(|| number_at(issue, "yaml_line").map(|line| line + 1)),
            field_path: issue
                .get("field_path")
                .and_then(serde_json::Value::as_array)
                .map(|parts| {
                    parts
                        .iter()
                        .map(|part| match part {
                            serde_json::Value::String(text) => text.clone(),
                            other => other.to_string(),
                        })
                        .collect()
                })
                .unwrap_or_default(),
            help: text_at(issue, "suggestion")
                .filter(|text| !text.is_empty())
                .map(str::to_owned),
            column: position_at(place, "column"),
            end_column,
            source: if text_at(context, "source") == Some("engine") {
                Source::Engine
            } else {
                Source::Validate
            },
        }
    }

    /// `did you mean 'clear'?` when the suggestion is a value, else the
    /// suggestion as written.
    pub fn help_text(&self) -> Option<String> {
        let help = self.help.as_deref()?;
        if self.source == Source::Validate && VALUE_SUGGESTION_CODES.contains(&self.code.as_str()) {
            return Some(format!(
                "did you mean {}?",
                opentide_schema::vocab::quote(help)
            ));
        }
        Some(help.to_owned())
    }

    /// Whether this finding is about `entry`: by UUID, else by file.
    pub fn concerns(&self, entry: &Entry) -> bool {
        if !self.object_uuid.is_empty() {
            return self.object_uuid == entry.uuid;
        }
        same_file(self.path.as_deref(), entry.path.as_deref())
    }
}

fn same_file(left: Option<&Path>, right: Option<&Path>) -> bool {
    let (Some(left), Some(right)) = (left, right) else {
        return false;
    };
    match (left.canonicalize(), right.canonicalize()) {
        (Ok(left), Ok(right)) => left == right,
        _ => left == right,
    }
}

/// The issues, then the warnings, of a validate document (`report`).
pub fn findings_from(document: &serde_json::Value) -> Vec<Finding> {
    let report = document.get("report").cloned().unwrap_or_default();
    ["issues", "warnings"]
        .iter()
        .filter_map(|key| report.get(*key).and_then(serde_json::Value::as_array))
        .flatten()
        .map(Finding::from_issue)
        .collect()
}

/// What the language server reports for each object file, as an editor
/// shows it.
#[derive(Clone, Default)]
pub struct LanguageServer {
    /// Resolved object file → its findings, in file order.
    pub findings: HashMap<PathBuf, Vec<Finding>>,
    /// Why nothing was checked, when it was not.
    pub unavailable: Option<String>,
    /// What to do about it.
    pub advice: Option<String>,
    /// The engine's view of the workspace, for [`LanguageServer::hover`].
    host: Option<Arc<MemoryWorkspace>>,
    /// The workspace's catalog, which [`LanguageServer::hover`] enters on
    /// its thread as the checks did (#1142).
    catalog: Option<opentide_analysis::Catalog>,
    /// The workspace's snapshotted Sysdig tenants, which the checks and
    /// [`LanguageServer::hover`] resolve a Sysdig block's names against, as
    /// `validate`, `lint` and the editor do (sysdig-1.1 1.7, #3493).
    sysdig_tenants: Option<Arc<opentide_core::sysdig::Tenants>>,
}

impl std::fmt::Debug for LanguageServer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LanguageServer")
            .field("findings", &self.findings)
            .field("unavailable", &self.unavailable)
            .finish_non_exhaustive()
    }
}

impl LanguageServer {
    /// The findings on `path`.
    pub fn for_path(&self, path: Option<&Path>) -> &[Finding] {
        path.and_then(|path| path.canonicalize().ok())
            .and_then(|path| self.findings.get(&path))
            .map_or(&[], Vec::as_slice)
    }

    /// What an editor's hover shows at 1-based `line` and `column` of
    /// `text`, as Markdown; `None` where it has nothing to say.
    pub fn hover(&self, text: &str, line: usize, column: usize) -> Option<String> {
        let host = self.host.as_ref()?;
        let _catalog = self
            .catalog
            .as_ref()
            .and_then(|catalog| opentide_analysis::enter_catalog(catalog).ok());
        let offset = LineStarts::new(text).offset(text, line, column);
        opentide_analysis::tide::with_sysdig_tenants(self.sysdig_tenants.clone(), || {
            opentide_analysis::hover(host.as_ref(), LanguageId::TideYaml, text, offset)
        })
    }
}

/// One declared log source, and what uses it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LogSource {
    /// The dataset.
    pub name: String,
    /// Its system.
    pub system: String,
    /// What it records.
    pub description: String,
    /// `(name, type, description)` of each column.
    pub columns: Vec<(String, String, String)>,
    /// The tenants that hold it.
    pub tenants: Vec<String>,
    /// Rules whose queries read it.
    pub read_by: Vec<String>,
    /// Objectives one of whose signals names it.
    pub objectives: Vec<String>,
    /// Rules that implement such a signal, or its objective.
    pub signal_rules: Vec<String>,
    /// Every rule that uses it.
    pub rules: Vec<String>,
}

impl LogSource {
    /// Whether a rule or an objective uses it.
    pub fn used(&self) -> bool {
        !self.rules.is_empty() || !self.objectives.is_empty()
    }
}

/// A dataset rules read that no log source of its system declares.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Undeclared {
    /// Its system.
    pub system: String,
    /// The dataset.
    pub name: String,
    /// The rules that read it.
    pub rules: Vec<String>,
    /// Whether the workspace declares any log source for the system.
    pub system_declares: bool,
}

/// The Visibility tab's report.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Visibility {
    /// Whether the workspace declares its log sources.
    pub present: bool,
    /// Why `visibility.toml` could not be read.
    pub problem: Option<String>,
    /// Why the datasets queries read are not known.
    pub reads_unavailable: Option<String>,
    /// Per system: `(log sources, with columns, used)`.
    pub systems: Vec<(String, (usize, usize, usize))>,
    /// The declared log sources.
    pub logsources: Vec<LogSource>,
    /// What rules read that nothing declares.
    pub undeclared: Vec<Undeclared>,
}

fn strings(value: &serde_json::Value, key: &str) -> Vec<String> {
    value
        .get(key)
        .and_then(serde_json::Value::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(serde_json::Value::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

impl Visibility {
    /// From the report `generate explorer --include-visibility` writes.
    pub fn from_report(report: &serde_json::Value) -> Self {
        let text = |value: &serde_json::Value, key: &str| {
            text_at(value, key).unwrap_or_default().to_owned()
        };
        let list = |key: &str| {
            report
                .get(key)
                .and_then(serde_json::Value::as_array)
                .cloned()
                .unwrap_or_default()
        };
        Self {
            present: report.get("present").and_then(serde_json::Value::as_bool) == Some(true),
            problem: text_at(report, "problem").map(str::to_owned),
            reads_unavailable: text_at(report, "reads_unavailable").map(str::to_owned),
            systems: report
                .get("systems")
                .and_then(serde_json::Value::as_object)
                .map(|systems| {
                    systems
                        .iter()
                        .map(|(name, counts)| {
                            let count = |key: &str| number_at(counts, key).unwrap_or(0);
                            (
                                name.clone(),
                                (count("logsources"), count("with_columns"), count("used")),
                            )
                        })
                        .collect()
                })
                .unwrap_or_default(),
            logsources: list("logsources")
                .iter()
                .map(|source| LogSource {
                    name: text(source, "name"),
                    system: text(source, "system"),
                    description: text(source, "description"),
                    columns: source
                        .get("columns")
                        .and_then(serde_json::Value::as_array)
                        .map(|columns| {
                            columns
                                .iter()
                                .map(|column| {
                                    (
                                        text(column, "name"),
                                        text(column, "type"),
                                        text(column, "description"),
                                    )
                                })
                                .collect()
                        })
                        .unwrap_or_default(),
                    tenants: strings(source, "tenants"),
                    read_by: strings(source, "read_by"),
                    objectives: strings(source, "objectives"),
                    signal_rules: strings(source, "signal_rules"),
                    rules: strings(source, "rules"),
                })
                .collect(),
            undeclared: list("undeclared")
                .iter()
                .map(|item| Undeclared {
                    system: text(item, "system"),
                    name: text(item, "name"),
                    rules: strings(item, "rules"),
                    system_declares: item
                        .get("system_declares")
                        .and_then(serde_json::Value::as_bool)
                        == Some(true),
                })
                .collect(),
        }
    }
}

/// A snapshot of the workspace. Built off the UI thread, read on it.
#[derive(Debug, Clone, Default)]
pub struct Catalogue {
    /// The workspace's root.
    pub repo: PathBuf,
    /// Every object, by UUID.
    pub entries: IndexMap<String, Entry>,
    /// One row per technique, sorted.
    pub coverage: Vec<TechniqueCoverage>,
    /// The files that did not load.
    pub load_errors: Vec<LoadError>,
    /// What the language server reports.
    pub language_server: LanguageServer,
    /// The Visibility tab.
    pub visibility: Visibility,
    /// Every threat chaining link, each once (the Chains tab).
    pub chains: Vec<ChainEdge>,
    /// The Configuration tab: every credential redacted.
    pub configuration: super::configuration::ConfigurationView,
    /// Each object's document, for its page.
    documents: HashMap<String, Arc<Document>>,
    /// What each UUID a reference can name is: the objects and every signal.
    links: std::collections::BTreeMap<String, LinkTarget>,
    /// The fields of each revision, from the field catalog.
    fields: Arc<FieldNodes>,
}

impl Catalogue {
    /// Objects of `kind`, by name.
    pub fn of_kind(&self, kind: Kind) -> Vec<&Entry> {
        let mut found: Vec<&Entry> = self
            .entries
            .values()
            .filter(|entry| entry.kind == kind)
            .collect();
        found.sort_by_key(|entry| (entry.name.to_lowercase(), entry.uuid.clone()));
        found
    }

    /// Objectives under a threat, rules under an objective.
    pub fn children(&self, uuid: &str) -> Vec<&Entry> {
        let mut found: Vec<&Entry> = self
            .entries
            .values()
            .filter(|entry| entry.parents.iter().any(|parent| parent == uuid))
            .collect();
        found.sort_by_key(|entry| (entry.name.to_lowercase(), entry.uuid.clone()));
        found
    }

    /// Objects of `kind` whose parent is not in the catalogue (or that name none).
    pub fn unlinked(&self, kind: Kind) -> Vec<&Entry> {
        self.of_kind(kind)
            .into_iter()
            .filter(|entry| {
                !entry
                    .parents
                    .iter()
                    .any(|parent| self.entries.contains_key(parent))
            })
            .collect()
    }

    /// How many objects of `kind`.
    pub fn count(&self, kind: Kind) -> usize {
        self.entries
            .values()
            .filter(|entry| entry.kind == kind)
            .count()
    }

    /// The page of `uuid`.
    pub fn object_view(&self, uuid: &str) -> Option<ObjectView> {
        let entry = self.entries.get(uuid)?;
        let root = self.documents.get(uuid)?.root_node()?;
        Some(build_object_view(
            root,
            entry.kind.as_str(),
            &self.links,
            &self.fields,
        ))
    }

    /// `1 threat · 1 objective · 1 rule`, plus load errors when there are any.
    pub fn summary_line(&self) -> String {
        use crate::commands::counted;
        let mut parts = vec![
            counted(self.count(Kind::Threat), "threat"),
            counted(self.count(Kind::Objective), "objective"),
            counted(self.count(Kind::Rule), "rule"),
        ];
        if !self.load_errors.is_empty() {
            parts.push(counted(self.load_errors.len(), "load error"));
        }
        parts.join(" · ")
    }

    /// The rules under each threat's objectives, by threat.
    pub fn threat_rules(&self) -> HashMap<String, usize> {
        self.of_kind(Kind::Threat)
            .into_iter()
            .map(|threat| {
                let rules: BTreeSet<&str> = self
                    .children(&threat.uuid)
                    .into_iter()
                    .flat_map(|objective| self.children(&objective.uuid))
                    .map(|rule| rule.uuid.as_str())
                    .collect();
                (threat.uuid.clone(), rules.len())
            })
            .collect()
    }

    /// Per threat: how many of the techniques it names some rule covers.
    pub fn threat_techniques(&self) -> HashMap<String, (usize, usize)> {
        let mut found: HashMap<String, (usize, usize)> = HashMap::new();
        for row in &self.coverage {
            for uuid in &row.referenced_by {
                let counts = found.entry(uuid.clone()).or_default();
                counts.1 += 1;
                if !row.rules.is_empty() {
                    counts.0 += 1;
                }
            }
        }
        found
    }
}

/// The text of a node, for names and references.
fn scalar_text(node: Node<'_>) -> Option<String> {
    match node.value() {
        Value::Null | Value::Seq(_) | Value::Map(_) => None,
        _ => Some(node.to_string()),
    }
}

/// A reference field as UUIDs: `detection_model` may be a string or a list.
fn uuids(node: Option<Node<'_>>) -> Vec<String> {
    match node.map(Node::value) {
        Some(Value::Str(text)) if !text.is_empty() => vec![text.to_string()],
        Some(Value::Seq(items)) => items
            .iter()
            .filter_map(|item| item.as_str())
            .filter(|text| !text.is_empty())
            .map(str::to_owned)
            .collect(),
        _ => Vec::new(),
    }
}

/// The parents an object names, each by its own UUID: a reference names its object in any case
/// (RFC 0011), and a signal's is its objective.
fn parents(kind: Kind, root: Node<'_>, index: &opentide_workspace::Index) -> Vec<String> {
    let own = |reference: String| index.canonical(&reference).map_or(reference, str::to_owned);
    match kind {
        Kind::Threat => Vec::new(),
        Kind::Objective => uuids(
            root.get("objective")
                .and_then(|section| section.get("threats")),
        )
        .into_iter()
        .map(own)
        .collect(),
        Kind::Rule => {
            let mut found: Vec<String> = Vec::new();
            for reference in uuids(root.get("detection_model")) {
                let parent = match index.signal(&reference) {
                    Some(signal) => signal.owner.clone(),
                    None => own(reference),
                };
                if !found.contains(&parent) {
                    found.push(parent);
                }
            }
            found
        }
    }
}

/// The families of the index, in the order the tree nests them.
const FAMILIES: [(&str, Kind); 3] = [
    ("threat", Kind::Threat),
    ("objective", Kind::Objective),
    ("rule", Kind::Rule),
];

/// Opens the workspace `launch` names and snapshots what the UI shows.
///
/// # Errors
///
/// The workspace's configuration does not resolve: the message.
pub fn load(launch: &Launch) -> Result<Catalogue, String> {
    let (_, options) = crate::commands::placement(launch.repo.as_deref(), &launch.env, &launch.cwd);
    let workspace = crate::commands::open(options)?;
    let index = workspace.index();
    let mut entries: IndexMap<String, Entry> = IndexMap::new();
    let mut documents = HashMap::new();
    for (family, kind) in FAMILIES {
        for (uuid, object) in index.objects.get(family).into_iter().flatten() {
            let Some(root) = object.root() else {
                continue;
            };
            documents.insert(uuid.clone(), Arc::clone(&object.document));
            entries.insert(
                uuid.clone(),
                Entry {
                    uuid: uuid.clone(),
                    kind,
                    name: root
                        .get("name")
                        .and_then(scalar_text)
                        .unwrap_or_else(|| uuid.clone()),
                    path: index.file_paths.get(uuid).cloned(),
                    parents: parents(kind, root, index),
                },
            );
        }
    }
    let coverage = coverage(&workspace);
    let names: std::collections::BTreeMap<String, (String, String)> = entries
        .values()
        .map(|entry| {
            (
                entry.uuid.clone(),
                (entry.name.clone(), entry.kind.as_str().to_owned()),
            )
        })
        .collect();
    let links = catalogue_links(index, &names);
    let threats: IndexMap<String, Node<'_>> = index
        .objects
        .get("threat")
        .into_iter()
        .flatten()
        .filter_map(|(uuid, object)| Some((uuid.clone(), object.root()?)))
        .collect();
    let chains = chain_edges(&threats);
    let load_errors = index
        .load_errors
        .iter()
        .map(|error| LoadError {
            path: Some(error.path.clone()),
            message: error.message.clone().unwrap_or_else(|| error.error.clone()),
        })
        .collect();
    let root = workspace.root().to_path_buf();
    let rules: Vec<(String, Node<'_>)> = index
        .objects
        .get("rule")
        .into_iter()
        .flatten()
        .filter_map(|(uuid, object)| Some((uuid.clone(), object.root()?)))
        .collect();
    let configuration = super::configuration::load(
        Some(&root),
        workspace.configuration().resolved.tree.node(),
        &workspace.configuration().folders,
        &rules,
        &launch.env,
    );
    // The Visibility tab reads the datasets the queries read (it installs a
    // probe in the engines, then the workspace's declarations again): before
    // the language server's checks, which hold the engines.
    let visibility = visibility(&workspace, &root);
    let (catalog, fields) = field_nodes(&workspace, &launch.version);
    let language_server = language_server(&workspace, &root, &catalog);
    Ok(Catalogue {
        repo: root,
        entries,
        coverage,
        load_errors,
        language_server,
        visibility,
        chains,
        configuration,
        documents,
        links,
        fields,
    })
}

/// One row per technique named by a threat, an objective or a rule.
fn coverage(workspace: &Workspace) -> Vec<TechniqueCoverage> {
    use opentide_workspace::coverage::{match_technique, own_techniques, rule_technique_index};
    let index = workspace.index();
    let mut referenced: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut techniques: BTreeSet<String> = BTreeSet::new();
    for (family, _) in FAMILIES {
        for (uuid, object) in index.objects.get(family).into_iter().flatten() {
            let Some(root) = object.root() else {
                continue;
            };
            for technique in own_techniques(root) {
                let key = technique.trim().to_uppercase();
                techniques.insert(key.clone());
                if family != "rule" {
                    referenced.entry(key).or_default().insert(uuid.clone());
                }
            }
        }
    }
    let rules = rule_technique_index(index);
    techniques
        .into_iter()
        .map(|technique| {
            let found = match_technique(&technique, &rules);
            TechniqueCoverage {
                referenced_by: referenced
                    .get(&technique)
                    .map(|uuids| uuids.iter().cloned().collect())
                    .unwrap_or_default(),
                technique,
                rules: found.rules,
                own: found.own,
                inherited: found.inherited,
            }
        })
        .collect()
}

fn visibility(workspace: &Workspace, root: &Path) -> Visibility {
    let report = crate::commands::generate::visibility_report(workspace, workspace.index(), root);
    serde_json::to_value(&report)
        .map(|report| Visibility::from_report(&report))
        .unwrap_or_default()
}

/// The field catalog the models generate for the workspace (`fields.json`,
/// as `generate schemas` writes it), and its fields by revision.
fn field_nodes(
    workspace: &Workspace,
    version: &str,
) -> (opentide_analysis::Catalog, Arc<FieldNodes>) {
    use opentide_schema::generate::catalog::{dump, fields_catalog};
    let sources = crate::commands::generate::schema_sources(workspace);
    let fields = fields_catalog(version, &sources);
    let text = dump(&fields);
    let nodes = serde_json::from_str::<serde_json::Value>(&text)
        .map(|document| FieldNodes::from_catalog(&document))
        .unwrap_or_default();
    let catalog = opentide_analysis::Catalog {
        fields: Some(text),
        visibility: None,
    };
    (catalog, Arc::new(nodes))
}

/// What the language server reports for every object file of the workspace,
/// with the catalog the models generate for it.
fn language_server(
    workspace: &Workspace,
    root: &Path,
    catalog: &opentide_analysis::Catalog,
) -> LanguageServer {
    let checked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check_files(workspace, root, catalog)
    }));
    checked.unwrap_or_else(|payload| LanguageServer {
        unavailable: Some(format!(
            "The language server failed: {}",
            crate::crash::panic_message(payload.as_ref())
        )),
        advice: Some("opentide doctor checks the analysis engine and its catalogs".into()),
        ..LanguageServer::default()
    })
}

// unproved(pending #5285)
fn check_files(
    workspace: &Workspace,
    root: &Path,
    catalog: &opentide_analysis::Catalog,
) -> LanguageServer {
    // The catalog the models generate for this workspace (its Tide fields
    // and declared datasets), entered on this thread for these checks only
    // (#1142): nothing is installed for the process, so no lock is needed
    // and nothing is left behind when the scope drops. A catalog that does
    // not parse leaves the process's in use.
    let _catalog = opentide_analysis::enter_catalog(catalog).ok();
    // The workspace's declared datasets, Elastic tenants and Sysdig
    // snapshots, as the editor reads them.
    let profiles = crate::queries::Profiles::install(&opentide_workspace::OsFs, Some(root));
    // The engine checks this thread runs below use them (#1142).
    let datasets = profiles.enter();
    let index = workspace.index();
    let mut paths: Vec<PathBuf> = index.file_paths.values().cloned().collect();
    paths.sort();
    paths.dedup();
    let mut files: Vec<(String, String)> = Vec::new();
    // The object files first: the configuration file after them is not one.
    for path in &paths {
        if let Some(text) = opentide_workspace::read_bounded(path)
            .ok()
            .and_then(|bytes| crate::queries::decode(&bytes).ok())
        {
            files.push((path.to_string_lossy().into_owned(), text));
        }
    }
    let objects_read = files.len();
    let elastic = root.join(crate::queries::ELASTIC_CONFIGURATION);
    if let Some(text) = opentide_workspace::read_bounded(&elastic)
        .ok()
        .and_then(|bytes| crate::queries::decode(&bytes).ok())
    {
        files.push((crate::queries::ELASTIC_CONFIGURATION.to_owned(), text));
    }
    let host = Arc::new(MemoryWorkspace { files });
    let objects = opentide_lsp::ObjectFindings::validate(root);
    let mut findings = HashMap::new();
    for (path, text) in &host.files[..objects_read] {
        let file = Path::new(path);
        let analysis =
            opentide_analysis::tide::with_sysdig_tenants(profiles.sysdig_tenants.clone(), || {
                opentide_analysis::analyze(
                    host.as_ref(),
                    opentide_analysis::AnalyzeRequest {
                        uri: path.clone(),
                        language: LanguageId::TideYaml,
                        text: text.clone(),
                    },
                )
            })
            .diagnostics;
        let found = objects.for_file(file, text, &analysis);
        let lines = LineStarts::new(text);
        let styles = opentide_analysis::tide::ShownStyles::new(text);
        let placed = found
            .into_iter()
            .map(|diagnostic| {
                let item = crate::queries::finding_in(text, &lines, &styles, diagnostic);
                let help = crate::queries::engine_help(
                    &item.code,
                    item.shown_suggestion
                        .as_deref()
                        .or(item.suggestion.as_deref()),
                );
                Finding {
                    severity: match item.severity {
                        opentide_core::Severity::Error => "error",
                        opentide_core::Severity::Warning => "warning",
                        opentide_core::Severity::Information => "advisory",
                        opentide_core::Severity::Hint => "note",
                    }
                    .to_owned(),
                    end_column: Some(if item.end_line == item.line {
                        item.end_column
                    } else {
                        item.column + 1
                    }),
                    code: item.code,
                    message: item.message,
                    object_uuid: String::new(),
                    path: Some(file.to_path_buf()),
                    line: Some(item.line),
                    column: Some(item.column),
                    field_path: item.field_path,
                    help: Some(help),
                    source: Source::LanguageServer,
                }
            })
            .collect();
        let key = file.canonicalize().unwrap_or_else(|_| file.to_path_buf());
        findings.insert(key, placed);
    }
    drop(datasets);
    LanguageServer {
        findings,
        unavailable: None,
        advice: None,
        host: Some(host),
        catalog: Some(catalog.clone()),
        sysdig_tenants: profiles.sysdig_tenants.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The tree nests an object under the object a reference names, in any case (RFC 0011,
    /// #4071), by that object's own UUID.
    #[test]
    fn a_parent_named_in_capitals_is_the_objects_own_uuid() {
        let mut index = opentide_workspace::Index::default();
        for (family, uuid, text) in [
            ("threat", "aaaa", "metadata: {uuid: aaaa}\n"),
            (
                "objective",
                "bbbb",
                "metadata: {uuid: bbbb}\nobjective: {threats: [AAAA, gone]}\n",
            ),
        ] {
            index.objects.entry(family.to_owned()).or_default();
            index.overlay(
                family,
                uuid,
                PathBuf::from(format!("{uuid}.yaml")),
                std::sync::Arc::new(opentide_schema::node::load(text).expect("loads")),
            );
        }
        let rule = opentide_schema::node::load("metadata: {uuid: cccc}\ndetection_model: BBBB\n")
            .expect("loads");
        let objective = index.object("objective", "bbbb").and_then(|o| o.root());
        assert_eq!(
            parents(Kind::Objective, objective.expect("the objective"), &index),
            ["aaaa", "gone"]
        );
        assert_eq!(
            parents(Kind::Rule, rule.root_node().expect("a root"), &index),
            ["bbbb"]
        );
    }

    /// #3493 (c), sysdig-1.1 1.7: the TUI's checks and hover read the
    /// workspace's Sysdig snapshots, as `validate`, `lint` and the editor
    /// do: a macro the tenant lacks is an error, and one it defines is
    /// shown with the tenant's condition.
    #[test]
    fn the_language_server_tab_reads_the_sysdig_snapshots() {
        let scratch = tempfile::tempdir().expect("a scratch directory");
        let root = scratch.path();
        let original =
            std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(
                "../testdata/workspaces/falco/objects/rules/terminal-shell-in-container.yaml",
            ))
            .expect("the Falco fixture");
        let (start, end) = (
            original.find("    condition: >\n").expect("a condition"),
            original.find("    output: >-\n").expect("an output"),
        );
        let condition = "    condition: tenant_spawn and proc.tty != 0\n";
        let (before, after) = (
            original.get(..start).expect("the text before"),
            original.get(end..).expect("the text after"),
        );
        let rule = format!("{before}{condition}{after}");
        std::fs::create_dir_all(root.join("objects/rules")).expect("objects/rules");
        let rule_path = root.join("objects/rules/rule.yaml");
        std::fs::write(&rule_path, &rule).expect("the rule");
        let snapshot = |macros: &str| {
            let tenant = root.join(".opentide/catalogs/sysdig/eu3");
            std::fs::create_dir_all(&tenant).expect("the snapshot");
            let write = |name: &str, text: &str| {
                std::fs::write(tenant.join(name), text).expect("a snapshot file");
            };
            write(
                "meta.json",
                r#"{"taken": "t", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
            );
            for name in ["policies.json", "rules.json", "lists.json"] {
                write(name, "[]");
            }
            write("macros.json", macros);
        };
        let launch = super::super::Launch {
            repo: Some(root.to_string_lossy().into_owned()),
            env: crate::env::Env::default(),
            cwd: root.to_path_buf(),
            version: "0.0.0".into(),
        };
        let unknown_macro = |catalogue: &Catalogue| -> Vec<String> {
            catalogue
                .language_server
                .for_path(Some(&rule_path))
                .iter()
                .filter(|f| f.code == "falco_unknown_macro")
                .map(|f| f.severity.clone())
                .collect()
        };
        // The snapshot lacks the macro: an error, where without one it is a
        // warning.
        snapshot("[]");
        let catalogue = load(&launch).expect("the catalogue");
        assert_eq!(unknown_macro(&catalogue), ["error"]);
        // The snapshot defines it: no finding, and hover shows the tenant's
        // condition.
        snapshot(
            r#"[{"name": "tenant_spawn", "condition": "evt.type = execve and proc.name = sh"}]"#,
        );
        let catalogue = load(&launch).expect("the catalogue");
        assert!(unknown_macro(&catalogue).is_empty());
        let line = rule
            .lines()
            .position(|l| l.contains("tenant_spawn"))
            .expect("the line")
            + 1;
        let column = rule
            .lines()
            .nth(line - 1)
            .and_then(|l| l.find("tenant_spawn"))
            .expect("the column")
            + 2;
        let hover = catalogue
            .language_server
            .hover(&rule, line, column)
            .expect("a hover");
        assert!(hover.contains("proc.name = sh"), "{hover}");
        assert!(hover.contains("eu3"), "{hover}");
    }

    /// A block's finding is shown on the block's key, where `validate` and
    /// `lint` point it, not on `yaml_line + 1`, the line its value starts on
    /// (#922): the entry `opentide --json validate` writes for the Bitdefender
    /// fixture's `bitdefender_severity_collapsed`.
    #[test]
    fn a_block_finding_is_on_its_key_line() {
        let entry = serde_json::json!({
            "code": "bitdefender_severity_collapsed",
            "severity": "warning",
            "message": "GravityZone has three severities",
            "object_uuid": "00000000-0000-4000-8003-000000000052",
            "file_path": "/w/objects/rules/rule-bitdefender-yara-1.0.yaml",
            "yaml_line": 18,
            "field_path": ["configurations", "bitdefender"],
            "line": 18,
            "column": 3,
            "end_line": 18,
            "end_column": 14,
        });
        let finding = Finding::from_issue(&entry);
        assert_eq!(
            (finding.line, finding.column, finding.end_column),
            (Some(18), Some(3), Some(14))
        );
    }

    /// An engine finding is placed where it says, as the engine writes it: a
    /// top-level place and the same one in `context.position`.
    #[test]
    fn an_engine_finding_keeps_its_position() {
        let engine = serde_json::json!({
            "code": "kql_unknown_table",
            "yaml_line": 32,
            "line": 33,
            "column": 7,
            "end_line": 33,
            "end_column": 12,
            "context": {
                "source": "engine",
                "position": {"line": 33, "column": 7, "end_line": 33, "end_column": 12},
            },
        });
        let finding = Finding::from_issue(&engine);
        assert_eq!(
            (
                finding.line,
                finding.column,
                finding.end_column,
                finding.source
            ),
            (Some(33), Some(7), Some(12), Source::Engine)
        );
    }

    /// A `null` place, or a 0, is no place: the position, then the line after
    /// `yaml_line`, stand in.
    #[test]
    fn a_null_or_zero_place_falls_back() {
        let nulls = serde_json::json!({
            "code": "invalid",
            "yaml_line": 4,
            "line": null,
            "column": null,
            "end_line": null,
            "end_column": null,
        });
        let finding = Finding::from_issue(&nulls);
        assert_eq!(
            (finding.line, finding.column, finding.end_column),
            (Some(5), None, None)
        );
        let zero = serde_json::json!({
            "code": "invalid",
            "yaml_line": 4,
            "line": 0,
            "column": 0,
            "context": {"position": {"line": 9, "column": 2}},
        });
        let finding = Finding::from_issue(&zero);
        assert_eq!((finding.line, finding.column), (Some(9), Some(2)));
        let bare = serde_json::json!({"code": "invalid", "yaml_line": 4, "line": 0});
        let finding = Finding::from_issue(&bare);
        assert_eq!((finding.line, finding.column), (Some(5), None));
    }

    #[test]
    fn a_field_path_s_list_index_is_read_as_its_number() {
        let finding = Finding::from_issue(&serde_json::json!({
            "field_path": ["objective", "signals", 2, "severity"],
        }));
        assert_eq!(
            finding.field_path,
            ["objective", "signals", "2", "severity"]
        );
    }

    #[test]
    fn a_finding_that_names_no_object_is_about_its_file_however_spelt() {
        let dir = tempfile::tempdir().expect("a scratch directory");
        let file = dir.path().join("r.yaml");
        std::fs::write(&file, "name: R\n").expect("the file");
        let missing = dir.path().join("gone.yaml");
        let entry = |path: Option<&Path>| Entry {
            uuid: "u".into(),
            kind: Kind::Rule,
            name: "R".into(),
            path: path.map(Path::to_path_buf),
            parents: Vec::new(),
        };
        let at = |path: Option<PathBuf>| {
            let mut finding = Finding::from_issue(&serde_json::json!({}));
            finding.path = path;
            finding
        };
        let respelt = dir.path().join(".").join("r.yaml");
        for (path, object, concerns) in [
            (Some(respelt), Some(file.as_path()), true),
            (Some(missing.clone()), Some(missing.as_path()), true),
            (Some(missing.clone()), Some(file.as_path()), false),
            (None, Some(file.as_path()), false),
            (Some(file.clone()), None, false),
            (None, None, false),
        ] {
            assert_eq!(
                at(path.clone()).concerns(&entry(object)),
                concerns,
                "{path:?} {object:?}"
            );
        }
    }

    #[test]
    fn the_language_server_s_debug_form_leaves_its_workspace_out() {
        let server = LanguageServer {
            unavailable: Some("off".into()),
            ..LanguageServer::default()
        };
        assert_eq!(
            format!("{server:?}"),
            "LanguageServer { findings: {}, unavailable: Some(\"off\"), .. }"
        );
    }

    /// A workspace of one objective with a signal and one rule that names it
    /// by the signal, both with names that are no text, and an Elastic
    /// platform file.
    #[test]
    fn a_rule_of_a_signal_is_under_its_objective_and_a_name_that_is_no_text_is_the_uuid() {
        const OBJECTIVE: &str = "00000000-0000-4000-8002-000000000001";
        const SIGNAL: &str = "00000000-0000-4000-8004-000000000001";
        const RULE: &str = "00000000-0000-4000-8003-000000000001";
        let scratch = tempfile::tempdir().expect("a scratch directory");
        let root = scratch.path();
        let write = |path: &str, text: &str| {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("the folder");
            std::fs::write(path, text).expect("the file");
        };
        write(
            "objects/objectives/o.yaml",
            &format!(
                "name: [a, b]\nmetadata:\n  uuid: {OBJECTIVE}\n  schema: objective::1.0\n\
                 objective:\n  signals:\n    - name: S\n      uuid: {SIGNAL}\n"
            ),
        );
        write(
            "objects/rules/r.yaml",
            &format!(
                "name: {{}}\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n\
                 detection_model: {SIGNAL}\n"
            ),
        );
        write(
            crate::queries::ELASTIC_CONFIGURATION,
            "[platform]\nenabled = true\n",
        );
        let launch = super::super::Launch {
            repo: Some(root.to_string_lossy().into_owned()),
            env: crate::env::Env::default(),
            cwd: root.to_path_buf(),
            version: "0.0.0".into(),
        };
        let catalogue = load(&launch).expect("the catalogue");
        let shown: Vec<(&str, &str)> = [OBJECTIVE, RULE]
            .iter()
            .map(|uuid| {
                let entry = &catalogue.entries[*uuid];
                (entry.uuid.as_str(), entry.name.as_str())
            })
            .collect();
        assert_eq!(shown, [(OBJECTIVE, OBJECTIVE), (RULE, RULE)]);
        assert_eq!(catalogue.entries[RULE].parents, [OBJECTIVE]);
        let children: Vec<&str> = catalogue
            .children(OBJECTIVE)
            .iter()
            .map(|entry| entry.uuid.as_str())
            .collect();
        assert_eq!(children, [RULE]);
        let checked = catalogue.language_server.host.as_ref().expect("checked");
        assert!(
            checked
                .files
                .iter()
                .any(|(path, text)| path == crate::queries::ELASTIC_CONFIGURATION
                    && text == "[platform]\nenabled = true\n"),
            "{:?}",
            checked.files
        );
    }

    /// The language server's finding that runs onto a second line is
    /// underlined on its first character only.
    #[test]
    fn a_finding_over_two_lines_ends_after_its_first_character() {
        let scratch = tempfile::tempdir().expect("a scratch directory");
        let root = scratch.path();
        std::fs::create_dir_all(root.join("objects/rules")).expect("objects/rules");
        let path = root.join("objects/rules/r.yaml");
        std::fs::write(
            &path,
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  \
             schema: rule::1.0\nconfigurations:\n  sentinel:\n    status: STAGING\n    \
             query: |\n      T\n      | wher\n      a == 1\n",
        )
        .expect("the rule");
        let launch = super::super::Launch {
            repo: Some(root.to_string_lossy().into_owned()),
            env: crate::env::Env::default(),
            cwd: root.to_path_buf(),
            version: "0.0.0".into(),
        };
        let catalogue = load(&launch).expect("the catalogue");
        let spans: Vec<(Option<usize>, Option<usize>, Option<usize>)> = catalogue
            .language_server
            .for_path(Some(&path))
            .iter()
            .filter(|finding| finding.code == "kql_unknown_operator")
            .map(|finding| (finding.line, finding.column, finding.end_column))
            .collect();
        assert_eq!(spans, [(Some(10), Some(9), Some(10))]);
    }

    #[test]
    fn a_finding_that_is_only_information_is_a_note() {
        let scratch = tempfile::tempdir().expect("a scratch directory");
        let root = scratch.path();
        std::fs::create_dir_all(root.join("objects/rules")).expect("objects/rules");
        let path = root.join("objects/rules/r.yaml");
        std::fs::write(
            &path,
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  \
             schema: rule::1.0\nconfigurations:\n  microsoft_defender:\n    status: STAGING\n    \
             query: |\n      DeviceEvents\n      | where ActionType == 'x'\n    \
             entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        )
        .expect("the rule");
        let launch = super::super::Launch {
            repo: Some(root.to_string_lossy().into_owned()),
            env: crate::env::Env::default(),
            cwd: root.to_path_buf(),
            version: "0.0.0".into(),
        };
        let catalogue = load(&launch).expect("the catalogue");
        let severities: Vec<&str> = catalogue
            .language_server
            .for_path(Some(&path))
            .iter()
            .filter(|finding| finding.code == "microsoft_defender_unprojected_output")
            .map(|finding| finding.severity.as_str())
            .collect();
        assert_eq!(severities, ["note"]);
    }
}
