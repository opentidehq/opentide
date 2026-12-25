//! The level of a finding: what `lint.toml`'s `conditions` read of an object
//! ([`object_facts`]), and the one call every host makes with it
//! ([`level_of`]): `opentide lint`, the language server and the MCP server.
//!
//! The decision is [`Resolver`]'s (`opentide_schema::configuration::resolver`).

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use opentide_schema::configuration::conditions::{Block, Object, text};
use opentide_schema::configuration::lints::CATALOGUE;
use opentide_schema::configuration::resolver::{Finding, Resolution, Resolver};
use opentide_schema::objects::response::DEFAULT_ALERT_SEVERITY;
use opentide_schema::tree::{Node, Value};

use crate::Severity;
use crate::fields;
use crate::index::Index;

/// Where a rule's platform block deploys, which the host knows: the routing
/// sits above this crate.
pub trait TenantReach: Sync {
    /// The tenants of `platform` that a deploy sends the block to.
    fn tenants(&self, platform: &str, block: Node<'_>) -> Vec<String>;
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

/// The settings of a workspace and what they read of its objects: what a host
/// asks for the level of a finding it did not get from a lint run. The default
/// one, for a text of no workspace, has the catalogue's levels.
#[derive(Debug, Default)]
pub struct Levels {
    resolver: Resolver,
    /// By the resolved path of its file.
    objects: HashMap<PathBuf, Object>,
    follows_objectives: bool,
}

impl Levels {
    /// The levels of `lint.toml` alone, or the catalogue's for one that cannot
    /// be used: `lint` refuses to run on it, and `validate` reports it.
    #[must_use]
    // unproved(pending #5360)
    pub fn of_configuration(workspace: &crate::Workspace) -> Self {
        let config = workspace.configuration().resolved.lint_config();
        let config = config.unwrap_or_default();
        Self {
            resolver: Resolver::new(&config),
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
