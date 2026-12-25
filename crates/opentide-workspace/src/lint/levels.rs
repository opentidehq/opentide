//! The level of a finding: what `lint.toml`'s `conditions` read of an object
//! ([`object_facts`]), and the one call every host makes with it
//! ([`level_of`]): `opentide lint`, the language server and the MCP server.
//!
//! The decision is [`Resolver`]'s (`opentide_schema::configuration::resolver`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use opentide_schema::configuration::allow::{Allow, FAULTS, Found, MARKER, judge, read};
use opentide_schema::configuration::conditions::{Block, Object, text};
use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lint::check_of_code;
use opentide_schema::configuration::lints::CATALOGUE;
use opentide_schema::configuration::resolver::{Finding, Resolution, Resolver};
use opentide_schema::objects::response::DEFAULT_ALERT_SEVERITY;
use opentide_schema::tree::{Node, Value};

use super::LintCheck;
use crate::fields;
use crate::fs::FileSystem;
use crate::index::Index;
use crate::{Diagnostic, Severity};

/// Where a rule's platform block deploys, which the host knows: the routing
/// sits above this crate.
pub trait TenantReach: Sync {
    /// The tenants of `platform` that a deploy sends the block to.
    fn tenants(&self, platform: &str, block: Node<'_>) -> Vec<String>;

    /// Whether the workspace has a tenant of `platform`: without one,
    /// [`tenants`](Self::tenants) has nothing to say of a block.
    fn has_tenants(&self, platform: &str) -> bool;
}

/// What the conditions of `lint.toml` read of an object.
#[derive(Clone, Copy, Default)]
pub struct Reading<'a> {
    /// The workspace's index, for the objective a rule is linked to.
    pub index: Option<&'a Index>,
    /// Where its blocks deploy.
    pub reach: Option<&'a dyn TenantReach>,
}

/// The facts of the object `root` of `kind` (`rule`) at `path`, from the
/// workspace root: its path and kind alone for a file that does not parse.
#[must_use]
// unproved(pending #5360)
pub fn object_facts(
    kind: &str,
    path: &str,
    root: Option<Node<'_>>,
    reading: Reading<'_>,
) -> Object {
    let here = Object {
        kinds: vec![text(kind)],
        paths: vec![text(path)],
        ..Object::default()
    };
    let Some(root) = root else {
        return here;
    };
    let priority = |objective: Node<'_>| {
        fields::string(fields::mapping(objective, "objective")?.get("priority"))
    };
    let priority = match kind {
        "objective" => priority(root),
        "rule" => reading
            .index
            .and_then(|index| crate::coverage::rule_objective(root, index))
            .and_then(priority),
        _ => None,
    };
    let severity = fields::mapping(root, "response")
        .and_then(|response| response.get("alert_severity")?.as_str())
        .unwrap_or(DEFAULT_ALERT_SEVERITY);
    let configurations = fields::mapping(root, "configurations").filter(|_| kind == "rule");
    let blocks = match configurations.map(Node::value) {
        Some(Value::Map(entries)) => entries
            .iter()
            .filter(|entry| matches!(entry.value.value(), Value::Map(_)))
            .map(|entry| {
                let platform = entry.key.to_string();
                let tenants = reading
                    .reach
                    .map(|reach| reach.tenants(&platform, entry.value))
                    .unwrap_or_default();
                Block {
                    tenants: tenants.iter().map(|tenant| text(tenant)).collect(),
                    severity: vec![text(severity)],
                    status: fields::status(entry.value.get("status"))
                        .iter()
                        .map(|status| text(status))
                        .collect(),
                    flags: fields::as_list(entry.value.get("flags"))
                        .into_iter()
                        .filter_map(|flag| Some(text(flag.as_str()?)))
                        .collect(),
                    platforms: vec![text(&platform)],
                    uses: Vec::new(),
                }
            })
            .collect(),
        _ => Vec::new(),
    };
    Object {
        objective_priority: priority.iter().map(|priority| text(priority)).collect(),
        blocks,
        ..here
    }
}

/// The platform of a finding on a rule's block, from its field path
/// (`configurations.sentinel.query`).
#[must_use]
// unproved(pending #5360)
pub fn block_platform(field_path: &[String]) -> Option<&str> {
    match field_path {
        [first, platform, ..] if first == "configurations" => Some(platform),
        _ => None,
    }
}

/// The field path of the block of `platform`, or of the whole object.
// unproved(no-decision): two names, or none
#[must_use]
pub(super) fn block_path(platform: Option<&str>) -> Vec<String> {
    platform
        .map(|platform| vec!["configurations".to_owned(), platform.to_owned()])
        .unwrap_or_default()
}

/// The level of a finding of `code` at `field_path` of `object`, or `None` for
/// a code that is no lint's. `note` says that the engine reported it as a note;
/// `platform` is the platform of a query that is in no block.
#[must_use]
// unproved(pending #5360)
pub fn level_of(
    resolver: &Resolver,
    code: &str,
    note: bool,
    field_path: &[String],
    platform: Option<&str>,
    object: &Object,
) -> Option<Resolution> {
    let own = block_platform(field_path);
    let named = own.map(text);
    let block = named.and_then(|named| {
        object
            .blocks
            .iter()
            .position(|block| block.platforms.contains(&named))
    });
    let case = CATALOGUE
        .lint(code)?
        .note_case()
        .filter(|_| note)
        .map(|case| case.when.as_str());
    resolver.resolve(
        &Finding {
            code,
            case,
            language: None,
            platform: own.or(platform),
            block,
        },
        object,
    )
}

/// The file that says which datasets a workspace has.
const VISIBILITY: &str = ".opentide/configurations/visibility.toml";

/// Whether the workspace at `root` has a `visibility.toml`: the file the query
/// engines read its datasets from. One that cannot be read is there.
// unproved(pending #5360)
pub(super) fn has_visibility(fs: &dyn FileSystem, root: &Path) -> bool {
    !matches!(fs.kind_if_present(&root.join(VISIBILITY)), Ok(None))
}

/// The settings of a workspace and what they read of its objects: what a host
/// asks for the level of a finding it did not get from a lint run. The default
/// one, for a text of no workspace, has the catalogue's levels.
#[derive(Debug)]
pub struct Levels {
    resolver: Resolver,
    /// By the resolved path of its file.
    objects: HashMap<PathBuf, Object>,
    follows_objectives: bool,
    /// The checks that `lint.toml` turns off.
    disabled: Vec<LintCheck>,
}

/// A finding that the editor shows on an object, for [`Levels::settle`].
#[derive(Debug, Clone, Copy)]
pub struct Shown<'a> {
    /// Its code.
    pub code: &'a str,
    /// Whether the engine reported it as a note.
    pub note: bool,
    /// Its field path.
    pub field_path: &'a [String],
    /// Its line, from 1.
    pub line: usize,
    /// Whether it is an error of `validate`, which no comment allows.
    pub error: bool,
}

impl Default for Levels {
    fn default() -> Self {
        Self {
            resolver: Resolver::default().with_visibility(false),
            objects: HashMap::new(),
            follows_objectives: false,
            disabled: Vec::new(),
        }
    }
}

impl Levels {
    /// The levels of `lint.toml` alone, or the catalogue's for one that cannot
    /// be used: `lint` refuses to run on it, and `validate` reports it.
    #[must_use]
    // unproved(pending #5360)
    pub fn of_configuration(workspace: &crate::Workspace) -> Self {
        let config = workspace.configuration().resolved.lint_config();
        let config = config.unwrap_or_default();
        let enabled = super::enabled_checks(&config);
        Self {
            disabled: LintCheck::ALL
                .into_iter()
                .filter(|check| !enabled.contains(check))
                .collect(),
            resolver: Resolver::new(&config)
                .with_visibility(has_visibility(workspace.fs().as_ref(), workspace.root())),
            objects: HashMap::new(),
            follows_objectives: config
                .overrides
                .iter()
                .any(|entry| entry.conditions.objective_priority.is_some()),
        }
    }

    /// The levels of the object files `files` (resolved), or of every one.
    #[must_use]
    // unproved(pending #5360)
    pub fn of(
        workspace: &crate::Workspace,
        files: Option<&[PathBuf]>,
        reach: Option<&dyn TenantReach>,
    ) -> Self {
        let mut levels = Self::of_configuration(workspace);
        if !levels.resolver.reads_objects() {
            return levels;
        }
        let tree = super::Tree::of(workspace);
        let fs = workspace.fs();
        let target = fs.resolve(tree.root);
        let reading = Reading {
            index: Some(workspace.index().as_ref()),
            reach,
        };
        for source in &workspace.index().sources {
            let Some(folder) = super::folder_of(&tree.folders, &source.path) else {
                continue;
            };
            let resolved = fs.resolve(&source.path);
            if files.is_some_and(|files| !files.contains(&resolved)) {
                continue;
            }
            let object = object_facts(
                super::kind_of(folder.kind),
                &super::relative(&target, &source.path),
                workspace
                    .document(&source.path)
                    .and_then(|document| document.root_node()),
                reading,
            );
            levels.objects.insert(resolved, object);
        }
        levels
    }

    /// The levels where a host may have given the text of a `visibility.toml` that
    /// is in no file: `visibility` says that it did.
    #[must_use]
    // unproved(pending #5360)
    pub fn supplied(mut self, visibility: bool) -> Self {
        if visibility {
            self.resolver = self.resolver.with_visibility(true);
        }
        self
    }

    /// Whether the level of a finding on a rule can change with its objective,
    /// another file.
    #[must_use]
    pub const fn follows_objectives(&self) -> bool {
        self.follows_objectives
    }

    /// The facts of the object in `file` (resolved): none for a file of no
    /// object, or where no setting reads one.
    #[must_use]
    pub fn object(&self, file: &Path) -> Object {
        self.objects.get(file).cloned().unwrap_or_default()
    }

    /// [`level_of`] a finding on the object in `file` (resolved), or on a query
    /// of no object.
    #[must_use]
    // unproved(pending #5360)
    pub fn level_of(
        &self,
        file: Option<&Path>,
        code: &str,
        note: bool,
        field_path: &[String],
        platform: Option<&str>,
    ) -> Option<Resolution> {
        let nowhere = Object::default();
        let object = file.and_then(|file| self.objects.get(file));
        level_of(
            &self.resolver,
            code,
            note,
            field_path,
            platform,
            object.unwrap_or(&nowhere),
        )
    }
}

impl Levels {
    /// Whether a comment in `file` (resolved) could allow `shown`: a lint's
    /// finding, where `lint.toml` does not say `allow = false`. An error is one
    /// only where `lint.toml` raised the lint to it.
    // unproved(library): the answer of the proved resolver, for the object looked up in a `HashMap`
    #[must_use]
    pub fn accepts(&self, file: Option<&Path>, shown: &Shown<'_>) -> bool {
        let accepted = |note: bool| {
            self.level_of(file, shown.code, note, shown.field_path, None)
                .is_some_and(|found| found.allow && (!shown.error || found.level == Level::Error))
        };
        !FAULTS.contains(&shown.code) && (accepted(shown.note) || accepted(false))
    }

    /// What the allow comments of `text`, the object in `file` (resolved), do
    /// to the findings the editor shows on it: for each of `shown`, whether a
    /// comment allows it, and the findings about the comments themselves, as
    /// `opentide lint` reports them.
    // unproved(library): which findings are allowed is
    // `opentide_schema::configuration::allow::split`'s, which is proved
    #[must_use]
    pub fn settle(
        &self,
        file: Option<&Path>,
        text: &str,
        shown: &[Shown<'_>],
    ) -> (Vec<bool>, Vec<Diagnostic>) {
        let comments = comments(text);
        if comments.is_empty() {
            return (vec![false; shown.len()], Vec::new());
        }
        let found: Vec<Found<'_>> = shown
            .iter()
            .map(|finding| Found {
                code: finding.code,
                line: Some(finding.line),
                allow: !finding.error
                    && self
                        .level_of(file, finding.code, finding.note, finding.field_path, None)
                        .is_some_and(|level| level.allow),
            })
            .collect();
        let checks: Vec<LintCheck> = LintCheck::ALL
            .into_iter()
            .filter(|check| !self.disabled.contains(check))
            .collect();
        let judged = judge(&comments, &found, |code, comment| {
            let level = |platform: Option<&str>, note: bool| {
                self.level_of(file, code, note, &block_path(platform), None)
                    .map(|found| found.level)
            };
            // Of the lints that are no engine's, the editor shows a few, and
            // those of the comments, which are given below.
            let in_editor = super::EDITOR_CODES.contains(&code)
                || !super::LINT_CODES.contains(&code)
                || check_of_code(code) == Some(LintCheck::Rules.name());
            // Whether a rule has a copy, the file alone does not say.
            let in_editor = in_editor && code != super::codes::QUERY_COPIED;
            in_editor && super::allow::looks_for(&checks, code, comment.platform.as_deref(), level)
        });
        let faults = judged
            .faults
            .into_iter()
            .filter(|_| checks.contains(&LintCheck::Rules))
            .filter_map(|fault| {
                let level = self.level_of(file, fault.code, false, &[], None)?.level;
                let comment = comments.get(fault.comment)?;
                let mut diagnostic =
                    Diagnostic::new(fault.code, severity_of(level)?, fault.message);
                diagnostic.line = Some(comment.line);
                diagnostic.end_line = Some(comment.line);
                diagnostic.column = Some(comment.column);
                diagnostic.end_column = Some(comment.end_column);
                diagnostic.help = Some(fault.help);
                Some(diagnostic)
            })
            .collect();
        let allowed = judged.allowed.iter().map(Option::is_some).collect();
        (allowed, faults)
    }
}

/// The allow comments of `text`; none for one that does not parse. A text
/// without the marker is not parsed.
// unproved(library): `opentide_schema::node::load` reads the text
fn comments(text: &str) -> Vec<Allow> {
    if !text.contains(MARKER) {
        return Vec::new();
    }
    opentide_schema::node::load(text)
        .map(|document| read(&document))
        .unwrap_or_default()
}

/// The severity a finding of `level` is shown at; `None` for one that is off.
#[must_use]
// unproved(pending #5360)
pub const fn severity_of(level: opentide_schema::configuration::level::Level) -> Option<Severity> {
    use opentide_schema::configuration::level::Level;
    match level {
        Level::Error => Some(Severity::Error),
        Level::Warning => Some(Severity::Warning),
        Level::Advisory => Some(Severity::Advisory),
        Level::Info => Some(Severity::Info),
        Level::Off => None,
    }
}
