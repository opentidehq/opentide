//! `opentide lint`: catalogue hygiene (UC-2.3, #818).
//!
//! Every rule of `LINT_CODES`: a file that does not parse (`yaml_parse`), an
//! object without a name (`name_missing`), a file name that is not the one
//! its name gives (`filename_mismatch`), one the configured pattern refuses
//! (`filename_pattern`), recommended metadata that is missing
//! (`metadata_recommended`), a field the templates ask for and validation
//! does not require (`recommended_field_missing`), a value `opentide new`
//! marked as a placeholder
//! (`placeholder`), a technique ATT&CK removed (`technique_removed`), a rule
//! that says nothing of its false alarms (`false_positives_empty`), and a YAML
//! file in a subfolder of an object folder
//! (`nested_object_file`). The queries check's findings come from the host
//! ([`LintQueryCheck`], UC-2.5). The comments that allow a finding
//! (`# opentide:allow`) take it out of the report ([`allow`]), and one that is
//! wrong or unused is a finding of the `rules` check.
//!
//! `lint.toml` ([`opentide_schema::configuration::lint`]) enables the checks,
//! sets the level of each code, for every object or for some, the recommended
//! metadata and the file name convention of each object kind. `--check` runs a check the file disables;
//! `--file` and `--changed` narrow every check to the files they select,
//! though the filenames check still reads every file of the folder, so a
//! stem another file holds is still a collision. `--fix` writes the one
//! replacement of a removed technique over it, and renames each file whose
//! name is not its object's, unless another file already holds the name.
//!
//! A finding is a [`LintFinding`]: its [`LintEntry`], the entry of
//! `lint --json`'s `findings`, and the [`Diagnostic`] its frame, SARIF and CI
//! annotations are drawn from. Lint's `info` is
//! [`Severity::Info`]: the JSON says `info`, the frame says `note`. An
//! `advisory` and a note never fail a run, `--strict` included.

pub mod allow;
pub mod copies;
mod expected;
pub mod levels;
pub mod places;
pub mod plan;
pub(crate) mod rules;
pub mod slow_query;
pub mod stems;

use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::configuration::allow::{self as comments, Allow, Found};
use opentide_schema::configuration::conditions::Object;
use opentide_schema::configuration::level::{Level, fails};
use opentide_schema::configuration::lint::{FilenameConfig, LintConfig};
use opentide_schema::configuration::lints::CATALOGUE;
use opentide_schema::configuration::pages;
use opentide_schema::configuration::resolver::Resolver;
use opentide_schema::node;
use opentide_schema::objects::checks;
use opentide_schema::tree::{Node, NodeRef, Value};
use rayon::prelude::*;
use serde::Serialize;
use serde_json::{Value as Json, json};

use crate::diagnostic::{Diagnostic, Fix, Severity};
use crate::discover;
use crate::fs::{FileSystem, WriteFs, case_only_rename};
use crate::index::posix;
use crate::validate::Selection;
use crate::validate::annotate::Sources;
use crate::validate::scope::Scope;

pub use allow::AllowedFinding;
use allow::Settled;
use expected::{Claim, Stems};
use levels::has_visibility;
pub use levels::{Levels, TenantReach};
pub use places::{Place, Subject};
pub use stems::{
    device_safe, expected_stem, is_windows_device, object_stem, slugify, split_object_name,
    with_object_stem,
};

/// The kinds of object lint reads, in its order, as `lint.toml` names them
/// (`[filenames.rules]`), each with the family `paths.toml` places its folder
/// under (`[paths.objects] rule`). The kind is the folder's name under
/// `objects/` too, where `paths.toml` moves none.
const OBJECT_KINDS: [(&str, &str); 3] = [
    ("threats", "threat"),
    ("objectives", "objective"),
    ("rules", "rule"),
];

/// A folder lint reads objects from.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ObjectFolder {
    /// The kind of its objects (`rules`).
    kind: &'static str,
    /// The folder, resolved.
    path: PathBuf,
}

/// What a run lints: a workspace's root and its object folders.
struct Tree<'a> {
    root: &'a Path,
    /// The workspace it is, whose index names the objectives of a rule.
    workspace: Option<&'a crate::Workspace>,
    folders: Vec<ObjectFolder>,
}

impl<'a> Tree<'a> {
    /// The tree at `root` with the folders under `objects/`, for a run that
    /// has no configuration to read others from.
    // unproved(pending #5360)
    fn unconfigured(fs: &dyn FileSystem, root: &'a Path) -> Self {
        let objects = fs.resolve(root).join("objects");
        Self {
            root,
            workspace: None,
            folders: OBJECT_KINDS
                .iter()
                .map(|&(kind, _)| ObjectFolder {
                    kind,
                    path: objects.join(kind),
                })
                .collect(),
        }
    }

    /// `workspace`'s root and the folders its `paths.toml` sets. A folder two
    /// kinds share is read once, as the first kind's.
    // unproved(pending #5360)
    fn of(workspace: &'a crate::Workspace) -> Self {
        let configuration = workspace.configuration();
        let mut folders: Vec<ObjectFolder> = Vec::with_capacity(OBJECT_KINDS.len());
        for (kind, family) in OBJECT_KINDS {
            if let Some(path) = configuration.folder(family)
                && !folders.iter().any(|folder| folder.path == path)
            {
                folders.push(ObjectFolder {
                    kind,
                    path: path.to_path_buf(),
                });
            }
        }
        Self {
            root: workspace.root(),
            workspace: Some(workspace),
            folders,
        }
    }
}

/// The kind of the objects of the folder called `folder` (`rule` for `rules`),
/// as `lint.toml`'s conditions name it.
// unproved(pending #5360)
fn kind_of(folder: &str) -> &'static str {
    OBJECT_KINDS
        .iter()
        .find(|(name, _)| *name == folder)
        .map_or("", |(_, kind)| kind)
}

/// The folder `file` is directly in.
fn folder_of<'f>(folders: &'f [ObjectFolder], file: &Path) -> Option<&'f ObjectFolder> {
    let parent = file.parent()?;
    folders.iter().find(|folder| folder.path == parent)
}

/// The folders as a refusal names them: `objects/threats, objects/rules`.
fn shown_folders(root: &Path, folders: &[ObjectFolder]) -> String {
    folders
        .iter()
        .map(|folder| shown_folder(root, &folder.path))
        .collect::<Vec<_>>()
        .join(", ")
}

/// One folder, `.` for the workspace itself.
fn shown_folder(root: &Path, folder: &Path) -> String {
    Some(relative(root, folder))
        .filter(|shown| !shown.is_empty())
        .unwrap_or_else(|| ".".to_owned())
}

/// `LINT_CODES`: the code of each rule.
pub mod codes {
    /// The file does not parse, or is not one mapping.
    pub const PARSE: &str = "yaml_parse";
    /// The object has no name.
    pub const NAME: &str = "name_missing";
    /// The file name is not the one the object's name gives.
    pub const FILENAME: &str = "filename_mismatch";
    /// The file name does not match `[filenames] pattern`.
    pub const FILENAME_PATTERN: &str = "filename_pattern";
    /// Recommended metadata is missing.
    pub const METADATA: &str = "metadata_recommended";
    /// `metadata.reviewed` is a day before `metadata.modified`.
    pub const REVIEWED_BEFORE_MODIFIED: &str = "reviewed_before_modified";
    /// A field the templates ask for and validation does not require is
    /// missing: the engine's code, which the editor reports too.
    pub const RECOMMENDED: &str = "recommended_field_missing";
    /// A value `opentide new` marked as a placeholder.
    pub const PLACEHOLDER: &str = "placeholder";
    /// A YAML file in a subfolder of an object folder.
    pub const NESTED: &str = "nested_object_file";
    /// A technique that ATT&CK removed.
    pub const TECHNIQUE_REMOVED: &str = opentide_core::codes::TECHNIQUE_REMOVED;
    /// A rule that says nothing of its false alarms.
    pub const FALSE_POSITIVES_EMPTY: &str = opentide_core::codes::FALSE_POSITIVES_EMPTY;
    /// Two rules that run the same query.
    pub const QUERY_COPIED: &str = opentide_core::codes::QUERY_COPIED;
    pub use opentide_schema::configuration::codes::{
        ALLOW_CODE_UNKNOWN, ALLOW_REASON_MISSING, ALLOW_UNUSED,
    };
}

/// Every code a lint rule reports (`LINT_CODES.values()`).
pub const LINT_CODES: [&str; 14] = [
    codes::PARSE,
    codes::NAME,
    codes::FILENAME,
    codes::FILENAME_PATTERN,
    codes::METADATA,
    codes::REVIEWED_BEFORE_MODIFIED,
    codes::RECOMMENDED,
    codes::PLACEHOLDER,
    codes::NESTED,
    codes::ALLOW_REASON_MISSING,
    codes::ALLOW_CODE_UNKNOWN,
    codes::ALLOW_UNUSED,
    codes::TECHNIQUE_REMOVED,
    codes::FALSE_POSITIVES_EMPTY,
];

/// The codes of [`LINT_CODES`] that the editor shows ([`lint_file`]).
pub const EDITOR_CODES: [&str; 6] = [
    codes::FILENAME,
    codes::METADATA,
    codes::REVIEWED_BEFORE_MODIFIED,
    codes::RECOMMENDED,
    codes::TECHNIQUE_REMOVED,
    codes::FALSE_POSITIVES_EMPTY,
];

/// The step a placeholder finding suggests.
pub const PLACEHOLDER_HELP: &str =
    "replace the value, then delete the '# opentide:placeholder' comment";
const NESTED_OBJECTS_ISSUE: &str = "https://github.com/opentidehq/opentide/issues/584";
/// What the host's `--changed` warning advises when the checkout has no
/// commit yet.
pub const NO_COMMITS_ADVICE: &str = "commit the files, or drop --changed to lint every object file";

/// A lint check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum LintCheck {
    /// File names, parse errors, names, nested files.
    Filenames,
    /// Recommended metadata.
    Metadata,
    /// Fields the templates ask for and validation does not require (a
    /// rule's `configurations` and `response`).
    Recommended,
    /// Values `opentide new` marked.
    Placeholders,
    /// The query engines' style findings (the host's, UC-2.5).
    Queries,
    /// What the file says outside its query: its techniques, its false alarms
    /// and its allow comments.
    Rules,
}

impl LintCheck {
    /// Every check, in the order `lint.toml` lists them.
    pub const ALL: [Self; 6] = [
        Self::Filenames,
        Self::Metadata,
        Self::Recommended,
        Self::Placeholders,
        Self::Queries,
        Self::Rules,
    ];

    /// Its name.
    // unproved(no-decision): one name for each check
    pub const fn name(self) -> &'static str {
        match self {
            Self::Filenames => "filenames",
            Self::Metadata => "metadata",
            Self::Recommended => "recommended",
            Self::Placeholders => "placeholders",
            Self::Queries => "queries",
            Self::Rules => "rules",
        }
    }

    /// The check called `name`.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|check| check.name() == name)
    }
}

/// A command `next_actions` suggests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct NextAction {
    /// The command, as a person types it (`opentide lint --fix`).
    pub command: String,
    /// Why.
    pub reason: String,
}

/// What `--changed` selected: the host reads the diff (git), lint narrows
/// to it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Changed {
    /// The changed files, absolute; `warning` when the checkout has no commit
    /// yet to diff against (the host words it, with [`NO_COMMITS_ADVICE`]).
    Files {
        /// The files.
        files: Vec<PathBuf>,
        /// Why nothing was selected, when the checkout has no commit.
        warning: Option<String>,
    },
    /// The diff could not be read: the run fails with this message and exit
    /// code (`1`, or `2` for a usage error such as a wrong `OPENTIDE_PUSH_BASE`).
    Failed {
        /// The message.
        message: String,
        /// The process exit code.
        exit_code: i32,
    },
}

/// Why the queries check cannot run: lint stops and says so.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum LintCheckError {
    /// The query engines are not available (a build without them): the text
    /// says which feature turns them on.
    #[error("{0}")]
    EngineUnavailable(String),
}

impl LintCheckError {
    /// The report's `failure.code`.
    pub fn code(&self) -> &'static str {
        match self {
            Self::EngineUnavailable(_) => "engine_unavailable",
        }
    }
}

/// The queries check, which the host runs (the query engines sit above this
/// crate: UC-2.5).
pub trait LintQueryCheck: Sync {
    /// The style findings of the object in `file` (its text is `text`, its
    /// path relative to the workspace `relative`), as lint findings of the
    /// `queries` check.
    ///
    /// # Errors
    ///
    /// The engine is not available: lint stops and says so.
    fn check(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
    ) -> Result<Vec<LintFinding>, LintCheckError>;

    /// [`check`](Self::check) on a file lint has already parsed: `document`
    /// is `text`'s parse, so a check that reads the YAML tree need not parse
    /// the file again (#1233). The default ignores it.
    ///
    /// # Errors
    ///
    /// As [`check`](Self::check).
    fn check_parsed(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
        document: &node::Document,
    ) -> Result<Vec<LintFinding>, LintCheckError> {
        let _ = document;
        self.check(file, relative, uuid, text)
    }

    /// What each enabled block of the rule in `file` finds, for the lint on two
    /// rules that run the same query; `document` is `text`'s parse. The default
    /// compares nothing.
    // unproved(no-decision): nothing is compared
    fn same_queries(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
        document: &node::Document,
    ) -> Vec<copies::SameQuery> {
        let _ = (file, relative, uuid, text, document);
        Vec::new()
    }

    /// Whether the engine finds an error in the object in `file`, whose text is
    /// `text`: `validate` reports it, and most lints do not judge a query that
    /// has one, so an allow comment there is not called unused. The default
    /// says that it finds none.
    fn rejects(&self, file: &Path, text: &str) -> bool {
        let _ = (file, text);
        false
    }

    /// The findings of a query file `--file` named ([`LintOptions::query_files`]:
    /// a `.datadog` search, #3416), its text `text`, its path as shown
    /// `relative`: the query's warnings and notes, as lint findings of the
    /// `queries` check.
    ///
    /// # Errors
    ///
    /// As [`check`](Self::check). The default refuses: a check that reads no
    /// query file stops the run rather than pass the file unread.
    fn check_query_file(
        &self,
        file: &Path,
        relative: &str,
        text: &str,
    ) -> Result<Vec<LintFinding>, LintCheckError> {
        let _ = (file, text);
        Err(LintCheckError::EngineUnavailable(format!(
            "The queries check cannot read the query file {relative}"
        )))
    }
}

/// `lint`'s options.
#[derive(Default)]
pub struct LintOptions<'a> {
    /// `--check`; empty runs the checks `lint.toml` enables.
    pub checks: Vec<LintCheck>,
    /// `--fix`: replace removed techniques, and rename files to their names.
    pub fix: bool,
    /// `--strict`: an error or a warning left fails the run; an advisory and
    /// a note never do.
    pub strict: bool,
    /// `--file`, repeatable.
    pub files: Vec<String>,
    /// `--changed`, as the host read it.
    pub changed: Option<Changed>,
    /// The working directory (`--file` resolves against it too).
    pub cwd: PathBuf,
    /// The queries check; without one it finds nothing.
    pub query_check: Option<&'a dyn LintQueryCheck>,
    /// Where each rule deploys, for the `tenants` of an `[[overrides]]` entry;
    /// without one no `tenants` condition matches.
    pub reach: Option<&'a dyn TenantReach>,
    /// The object files to report on, as the workspace names them (its
    /// index's paths): given by a host that already holds the workspace, which
    /// resolves no path against the disk to find them. A file that is not an
    /// object file of the run refuses it, as a `--file` that matches none
    /// does. Takes the place of `files`.
    pub selected: Option<Vec<PathBuf>>,
    /// The `--file` targets that are query files (a `.datadog` search,
    /// #3416), which the host knows by their extension and takes out of
    /// `files`: each is read and given to the queries check alone
    /// ([`LintQueryCheck::check_query_file`]), as the other checks read
    /// objects. A target that is no file refuses the run.
    pub query_files: Vec<String>,
}

impl std::fmt::Debug for LintOptions<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LintOptions")
            .field("checks", &self.checks)
            .field("fix", &self.fix)
            .field("strict", &self.strict)
            .field("files", &self.files)
            .field("changed", &self.changed)
            .field("cwd", &self.cwd)
            .field("query_check", &self.query_check.is_some())
            .field("reach", &self.reach.is_some())
            .field("selected", &self.selected)
            .field("query_files", &self.query_files)
            .finish()
    }
}

/// What to do about a finding of `code`, and the address of the lint's page,
/// which the `help` of the JSON finding holds (`specs/linting.md`, "Pages").
/// The text for a person shows what to do alone: `opentide explain` is a
/// command away, and an address under each finding is noise.
// unproved(no-promise): the wording of a line for a person
fn with_address(code: &str, help: Option<String>) -> Option<String> {
    let Some(address) = pages::address(code) else {
        return help;
    };
    Some(match help {
        Some(help) if help.contains(&address) => help,
        Some(help) if !help.is_empty() => format!("{help} ({address})"),
        _ => address,
    })
}

/// One finding: its JSON entry and its diagnostic.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct LintFinding {
    /// The check that found it.
    pub check: LintCheck,
    /// The entry of `findings`.
    pub entry: LintEntry,
    /// The lint's group (`performance`); empty for a code of no group.
    pub group: String,
    /// The setting that decided the level, as `lint --plan` prints it.
    pub level_from: String,
    /// What the lint took for granted, as sentences.
    pub assumes: Vec<String>,
    /// Whether an allow comment may accept it: not where `lint.toml` says
    /// `allow = false`.
    pub allow: bool,
    /// What a finding on the workspace is about: a check returns such a finding
    /// for every place, and the run makes one of them.
    pub subject: Option<Subject>,
    /// Where a finding on the workspace was found; empty for any other.
    pub places: Vec<Place>,
    /// The finding as a diagnostic: what a frame, SARIF and a CI annotation
    /// show (its message may be the parser's, where the JSON keeps lint's).
    pub diagnostic: Diagnostic,
}

/// One entry of `lint --json`'s `findings`. A field without a value is
/// `null`, except `expected`, `fixed` and `from`, which are left out: only
/// a file name finding has them, and one with a fix has `fixed`.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct LintEntry {
    /// The check that found it.
    pub check: LintCheck,
    /// `error`, `warning`, `advisory` or `info`.
    pub severity: String,
    /// The file, relative to the workspace, `/` separated.
    pub path: String,
    /// The line of the field, from 0.
    pub yaml_line: Option<usize>,
    /// The object's UUID, when the file has one.
    pub uuid: Option<String>,
    /// The file name the object's name gives (`filename_mismatch`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    /// The problem, in words.
    pub message: String,
    /// Whether `--fix` fixed it, when it tried.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fixed: Option<bool>,
    /// The file's path before `--fix` renamed it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    /// The diagnostic code.
    pub code: String,
    /// The field, key by key.
    pub field_path: Vec<String>,
    /// Where it starts, from 1.
    pub line: Option<usize>,
    /// The column it starts at, from 1.
    pub column: Option<usize>,
    /// Where it ends, from 1.
    pub end_line: Option<usize>,
    /// The column after its end, from 1.
    pub end_column: Option<usize>,
    /// What to do about it.
    pub help: Option<String>,
    /// Edits that resolve it.
    pub fix: Option<Fix>,
    /// The command that explains the code.
    pub explain: String,
}

/// Where a level comes from that no setting changed.
const DEFAULT_LEVEL: &str = "default";

/// The check of one of this module's codes.
// unproved(pending #5360)
fn check_of(code: &str) -> LintCheck {
    CATALOGUE
        .lint(code)
        .and_then(|lint| LintCheck::parse(&lint.check))
        .unwrap_or(LintCheck::Filenames)
}

// unproved(pending #5360)
fn group_of(code: &str) -> String {
    CATALOGUE
        .lint(code)
        .map(|lint| lint.group.clone())
        .unwrap_or_default()
}

impl LintFinding {
    /// A finding of the queries check, from the engine's diagnostic: the host
    /// builds it (UC-2.5); its severity says whether the engine made it a
    /// warning or a note (`info`), and the run gives it its level.
    // unproved(pending #5360)
    pub fn from_engine(relative: &str, uuid: Option<&str>, mut diagnostic: Diagnostic) -> Self {
        if diagnostic.object_uuid.is_empty()
            && let Some(uuid) = uuid
        {
            uuid.clone_into(&mut diagnostic.object_uuid);
        }
        diagnostic.help = diagnostic
            .help
            .take()
            .or_else(|| pages::address(&diagnostic.code));
        let entry = LintEntry {
            check: LintCheck::Queries,
            severity: diagnostic.severity.as_str().to_owned(),
            path: relative.to_owned(),
            // The diagnostic's own, where it has one: a block's is the line its
            // value starts on, where its line is the key's (#922).
            yaml_line: diagnostic
                .yaml_line
                .or_else(|| diagnostic.line.map(|line| line.saturating_sub(1))),
            uuid: uuid.map(str::to_owned),
            expected: None,
            message: diagnostic.message.clone(),
            fixed: None,
            from: None,
            code: diagnostic.code.clone(),
            field_path: diagnostic.field_path.clone(),
            line: diagnostic.line,
            column: diagnostic.column,
            end_line: diagnostic.end_line,
            end_column: diagnostic.end_column,
            help: with_address(&diagnostic.code, diagnostic.help.clone()),
            fix: diagnostic.fix.clone(),
            explain: diagnostic.explain(),
        };
        Self {
            check: LintCheck::Queries,
            group: group_of(&diagnostic.code),
            level_from: DEFAULT_LEVEL.to_owned(),
            assumes: Vec::new(),
            allow: true,
            subject: None,
            places: Vec::new(),
            entry,
            diagnostic,
        }
    }

    /// The finding as one place of what `subject` names.
    #[must_use]
    pub fn about(mut self, subject: Subject) -> Self {
        self.subject = Some(subject);
        self
    }

    /// Gives it the level the settings resolve to: `severity`, set by `from`.
    // unproved(pending #5360)
    fn set_level(&mut self, severity: Severity, from: String) {
        self.diagnostic.severity = severity;
        severity.as_str().clone_into(&mut self.entry.severity);
        self.level_from = from;
    }

    /// `severity` in the JSON.
    pub fn severity(&self) -> &str {
        &self.entry.severity
    }

    /// `path` in the JSON.
    pub fn path(&self) -> &str {
        &self.entry.path
    }

    /// `code`.
    pub fn code(&self) -> &str {
        &self.diagnostic.code
    }

    /// Whether `--fix` fixed it.
    pub fn is_fixed(&self) -> bool {
        self.entry.fixed == Some(true)
    }
}

impl Serialize for LintFinding {
    // unproved(library): serde writes the fields
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        /// The entry, then what the run adds to it.
        #[derive(Serialize)]
        struct Written<'a> {
            #[serde(flatten)]
            entry: &'a LintEntry,
            group: &'a str,
            level_from: &'a str,
            assumes: &'a [String],
            #[serde(skip_serializing_if = "<[Place]>::is_empty")]
            places: &'a [Place],
        }
        Written {
            entry: &self.entry,
            group: &self.group,
            level_from: &self.level_from,
            assumes: &self.assumes,
            places: &self.places,
        }
        .serialize(serializer)
    }
}

/// `lint`'s status.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum LintStatus {
    /// Nothing found.
    Completed,
    /// Findings, none failing the run.
    Issues,
    /// The run failed.
    Failed,
}

impl LintStatus {
    /// The status as `lint --json` writes it: `completed`, `issues` or
    /// `failed`.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Completed => "completed",
            Self::Issues => "issues",
            Self::Failed => "failed",
        }
    }
}

/// The counts of `summary`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct LintSummary {
    /// Files linted.
    pub files: usize,
    /// Findings `--fix` did not fix.
    pub findings: usize,
    /// Of them, errors.
    pub errors: usize,
    /// Warnings.
    pub warnings: usize,
    /// Advisories.
    pub advisories: usize,
    /// Notes (`info`).
    pub notes: usize,
    /// Findings `--fix` fixed.
    pub fixed: usize,
    /// Findings that a comment allows: none of the counts above has them.
    pub allowed: usize,
}

/// Something a run could not judge, so that silence is not taken for a pass.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Skipped {
    /// The codes that were not judged, or a code or a group that an entry
    /// sets.
    pub codes: Vec<String>,
    /// The `[[overrides]]` entry whose `uses` could not be judged.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub name: String,
    /// The platform whose blocks were not judged.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub platform: Option<&'static str>,
    /// What was missing.
    pub needs: &'static str,
    /// Why, as a sentence without its full stop.
    pub reason: String,
    /// How many blocks of `platform` that is.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blocks: Option<usize>,
}

/// What `lint` reports.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct LintReport {
    /// The workspace, resolved.
    pub path: PathBuf,
    /// The checks that ran.
    pub checks: Vec<LintCheck>,
    /// Every finding, in the order the checks found them.
    pub findings: Vec<LintFinding>,
    /// The findings that a comment allows, each with its reason.
    pub allowed: Vec<AllowedFinding>,
    /// What could not be judged.
    pub skipped: Vec<Skipped>,
    /// How many `--fix` fixed.
    pub fixed: usize,
    /// Whether the run found nothing, found findings, or failed.
    pub status: LintStatus,
    /// One sentence.
    pub message: String,
    /// The exit code: `0`, `1` (failed), `2` (usage, `lint.toml`).
    pub exit_code: i32,
    /// `failure.code` when the CLI's default (`command_failed`) is not it.
    pub failure_code: Option<&'static str>,
    /// The counts; `None` when the run was refused.
    pub summary: Option<LintSummary>,
    /// The outcome line (`3 files clean`).
    pub outcome: Option<String>,
    /// Whether the outcome line takes `✓` though findings are left (notes
    /// only).
    pub outcome_ok: bool,
    /// `changed` or `selected` when `--changed` or `--file` narrowed it.
    pub scope: Option<&'static str>,
    /// `--file` targets that selected no object file.
    pub unmatched: Vec<String>,
    /// Warnings for the envelope.
    pub warnings: Vec<String>,
    /// The next steps.
    pub next_actions: Vec<NextAction>,
}

impl LintReport {
    /// The command's own keys of `lint --json`, in order: `path`, `checks`,
    /// `findings`, `count`, `fixed`, `allowed`, `skipped`, then `unmatched` and
    /// `scope` when set.
    /// The envelope (`ok`, `status`, `message`, `summary`, ...) is the CLI's.
    // unproved(pending #5360)
    pub fn payload(&self) -> IndexMap<&'static str, Json> {
        let mut out = IndexMap::new();
        out.insert("path", json!(self.path.to_string_lossy()));
        out.insert(
            "checks",
            json!(self.checks.iter().map(|c| c.name()).collect::<Vec<_>>()),
        );
        out.insert(
            "findings",
            serde_json::to_value(&self.findings).unwrap_or(Json::Null),
        );
        out.insert("count", json!(self.findings.len()));
        out.insert("fixed", json!(self.fixed));
        out.insert("allowed", json!(self.allowed));
        out.insert("skipped", json!(self.skipped));
        if !self.unmatched.is_empty() {
            out.insert("unmatched", json!(self.unmatched));
        }
        if let Some(scope) = self.scope {
            out.insert("scope", json!(scope));
        }
        out
    }

    // unproved(pending #5360)
    fn refused(path: &Path, checks: Vec<LintCheck>, message: String, exit_code: i32) -> Self {
        Self {
            path: path.to_path_buf(),
            checks,
            findings: Vec::new(),
            allowed: Vec::new(),
            skipped: Vec::new(),
            fixed: 0,
            status: LintStatus::Failed,
            message,
            exit_code,
            failure_code: (exit_code == 2).then_some("usage_error"),
            summary: None,
            outcome: None,
            outcome_ok: false,
            scope: None,
            unmatched: Vec::new(),
            warnings: Vec::new(),
            next_actions: Vec::new(),
        }
    }
}

/// A value `opentide new` marked: zero-based line, what holds it, 1-based
/// columns, end exclusive.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Marked {
    line: usize,
    label: String,
    column: usize,
    end_column: usize,
}

/// One object file as lint reads it.
#[derive(Debug, Clone, Default)]
struct Record {
    path: PathBuf,
    relative: String,
    /// `threats`, `objectives` or `rules`: which `[filenames.<kind>]` applies.
    kind: Option<&'static str>,
    name: Option<String>,
    uuid: Option<String>,
    metadata: Option<NodeRef>,
    /// The parsed mapping, for the recommended check: taken as soon as the
    /// record is loaded. A file lint parsed itself ([`lint`]) is then
    /// freed; one read from the workspace's index stays alive in the index.
    root: Option<NodeRef>,
    schema: Option<String>,
    parse_error: Option<String>,
    parse_position: Option<(usize, usize)>,
    key_lines: IndexMap<String, usize>,
    placeholders: Vec<Marked>,
    /// Its allow comments.
    comments: Vec<Allow>,
    /// Whether it is in a subfolder of an object folder, where only
    /// [`codes::NESTED`] is looked for.
    nested: bool,
    text: Option<String>,
    /// `text`'s parse, kept until the queries check of the record's chunk
    /// has read it (#1233).
    document: Option<std::sync::Arc<node::Document>>,
    /// What the conditions of `lint.toml` read of it, for a file the run
    /// reports on.
    facts: Object,
    /// The platforms of its blocks that `query_slow_measured` is on for.
    timed: Vec<&'static str>,
}

impl Record {
    /// The line, from 0, of the top-level key `key`; without one, the file's
    /// first key's, which would hold it.
    // unproved(no-decision): one look-up, or the first line
    fn line_of(&self, key: &str) -> Option<usize> {
        let first = || self.key_lines.values().next();
        self.key_lines.get(key).or_else(first).copied()
    }
}

/// Runs `lint` on the workspace at `root` with its resolved `config`, over the
/// folders under `objects/` ([`crate::Workspace::lint`] reads the ones its
/// `paths.toml` sets).
/// Renames go through `writer` (`--fix`); without one, `--fix` renames
/// nothing.
pub fn lint(
    fs: &dyn FileSystem,
    writer: Option<&dyn WriteFs>,
    root: &Path,
    config: &LintConfig,
    options: &LintOptions<'_>,
) -> LintReport {
    let tree = Tree::unconfigured(fs, root);
    lint_with(fs, writer, &tree, config, options, Parses::new(), None)
}

/// The object files a [`crate::Workspace`] parsed. Lint reads such a file from
/// its parse, not the disk; the parse is the same (`load::parse` reads a file
/// as lint does).
#[derive(Default, Clone, Copy)]
struct Parses<'a>(Option<&'a crate::Workspace>);

impl<'a> Parses<'a> {
    /// None: every file is read from the disk.
    fn new() -> Self {
        Self::default()
    }

    /// The parse of `path`, if there is one.
    fn get(self, path: &Path) -> Option<&'a std::sync::Arc<node::Document>> {
        self.0?.document(path)
    }
}

/// What a host that runs `lint` again and again over one workspace
/// ([`crate::Workspace::editor_lint`], once per keystroke) keeps between runs:
/// the light record of each object file the run does not report on
/// (`load_record`), for the document it was read from. A file whose
/// document is the one it was is not read again.
#[derive(Default)]
pub struct RecordCache {
    records: std::sync::Mutex<
        std::collections::HashMap<PathBuf, (std::sync::Arc<node::Document>, Record)>,
    >,
    /// The object files and nested files `lint` lists, as last listed: kept
    /// until the workspace lists its folders again ([`forget_listing`](Self::forget_listing)).
    listing: std::sync::Mutex<Option<std::sync::Arc<Listing>>>,
    /// The stem each object file is expected to have, as last assigned: while
    /// no file came or went and no object's name or UUID changed, they are the
    /// ones a run would assign again ([`forget_stems`](Self::forget_stems)).
    stems: std::sync::Mutex<Option<std::sync::Arc<Stems>>>,
}

/// The object files `lint` lists, and the YAML files in their subfolders.
type Listing = (Vec<PathBuf>, Vec<PathBuf>);

impl std::fmt::Debug for RecordCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RecordCache").finish_non_exhaustive()
    }
}

impl RecordCache {
    /// The record of `path` for `document`: the kept one, or the one `load`
    /// makes, kept.
    fn record(
        &self,
        path: &Path,
        document: &std::sync::Arc<node::Document>,
        load: impl FnOnce() -> Record,
    ) -> Record {
        let kept = self.records.lock().ok().and_then(|cache| {
            cache
                .get(path)
                .filter(|(known, _)| std::sync::Arc::ptr_eq(known, document))
                .map(|(_, record)| record.clone())
        });
        if let Some(record) = kept {
            return record;
        }
        let record = load();
        if let Ok(mut cache) = self.records.lock() {
            cache.insert(
                path.to_path_buf(),
                (std::sync::Arc::clone(document), record.clone()),
            );
        }
        record
    }

    /// Forgets the files `parses` does not hold any more.
    fn retain(&self, parses: Parses<'_>) {
        if let Ok(mut cache) = self.records.lock() {
            cache.retain(|path, _| parses.get(path).is_some());
        }
    }

    /// The listing of the object folders: the kept one, or the one `list`
    /// makes, kept.
    fn listing(&self, list: impl FnOnce() -> Listing) -> std::sync::Arc<Listing> {
        if let Some(kept) = self.listing.lock().ok().and_then(|held| held.clone()) {
            return kept;
        }
        let listed = std::sync::Arc::new(list());
        if let Ok(mut held) = self.listing.lock() {
            *held = Some(std::sync::Arc::clone(&listed));
        }
        listed
    }

    /// The workspace lists its folders again: so does the next run.
    pub(crate) fn forget_listing(&self) {
        if let Ok(mut held) = self.listing.lock() {
            *held = None;
        }
        self.forget_stems();
    }

    /// An object's name or UUID is not what it was (or a file came or went):
    /// the next run assigns every file's stem again.
    pub(crate) fn forget_stems(&self) {
        if let Ok(mut held) = self.stems.lock() {
            *held = None;
        }
    }

    /// The object at `path` is called `name` now, and nothing else a stem is
    /// made of changed: the kept stems are the ones a run would assign again.
    /// Returns the files whose stem is another than it was; `None` when no
    /// stems are kept.
    fn rename(&self, path: &Path, name: Option<&str>) -> Option<Vec<PathBuf>> {
        let mut held = self.stems.lock().ok()?;
        let stems = std::sync::Arc::make_mut(held.as_mut()?);
        Some(stems.rename(path, name))
    }

    fn kept_stems(&self) -> Option<std::sync::Arc<Stems>> {
        self.stems.lock().ok().and_then(|held| held.clone())
    }

    fn keep_stems(&self, stems: std::sync::Arc<Stems>) {
        if let Ok(mut held) = self.stems.lock() {
            *held = Some(stems);
        }
    }
}

/// How many object files lint parses and checks at a time: their trees are
/// alive together.
const LOAD_CHUNK: usize = 64;

/// [`lint`], reading the files `parses` holds from there.
// unproved(pending #5360)
fn lint_with(
    fs: &dyn FileSystem,
    writer: Option<&dyn WriteFs>,
    tree: &Tree<'_>,
    config: &LintConfig,
    options: &LintOptions<'_>,
    parses: Parses<'_>,
    cache: Option<&RecordCache>,
) -> LintReport {
    let folders = tree.folders.as_slice();
    let target = fs.resolve(tree.root);
    let judge = Judge::new(fs, tree, config, options);
    let selected = selected_checks(config, options);
    let listed = listed(fs, folders, cache);
    let (object_files, nested) = (&listed.0, &listed.1);
    let candidates: Vec<&PathBuf> = object_files.iter().chain(nested).collect();
    let scope = match narrow_selected(&target, folders, &candidates, options)
        .unwrap_or_else(|| narrow(fs, &target, folders, &candidates, options))
    {
        Ok(scope) => scope,
        Err(refused) => return refused_with_warnings(*refused, selected, config),
    };
    let reported = scope.as_ref().map(|scope| &scope.files);
    let reported_paths = reported.map(crate::paths::needles);
    let in_scope = |path: &Path| {
        reported_paths
            .as_deref()
            .is_none_or(|files| crate::paths::any_is(files, path))
    };
    let nested = nested.iter().filter(|p| in_scope(p));
    let nested = nested_records(fs, &target, nested, &selected);
    let every = reported.is_none() || selected.contains(&LintCheck::Filenames);
    let recommended = selected.contains(&LintCheck::Recommended);
    let query_check = options
        .query_check
        .filter(|_| selected.contains(&LintCheck::Queries));
    let reported_files: Vec<&PathBuf> = object_files.iter().filter(|p| in_scope(p)).collect();
    let kept_stems = usable_stems(
        cache.filter(|_| reported.is_some() && selected.contains(&LintCheck::Filenames)),
        &reported_files,
    );
    let candidates = if every && kept_stems.is_none() {
        object_files.iter().collect()
    } else {
        reported_files
    };
    let loading = Loading {
        fs,
        target: &target,
        folders,
        parses,
        cache,
        query_check,
        compare: query_check.filter(|_| judge.may_report(codes::QUERY_COPIED)),
        recommended,
        rules: selected.contains(&LintCheck::Rules),
        in_scope: &in_scope,
        judge: &judge,
    };
    let (records, mut checked, mut fields) = loading.load(&candidates);
    let queried = match query_file_checks(fs, &target, options, query_check, &mut checked) {
        Ok(queried) => queried,
        Err(refused) => return refused_with_warnings(*refused, selected, config),
    };
    forget_gone(cache, parses, candidates.len() == object_files.len());
    let shown: Vec<usize> = (0..records.len())
        .filter(|&index| in_scope(&records[index].path))
        .collect();
    let objects = facts_of(&records, &shown);
    let blocks = std::mem::take(&mut fields.copies);
    let mut findings = record_findings(&selected, config, &records, &shown, fields);
    judge.drafts(&mut findings, &objects);
    let fixer = writer.filter(|_| options.fix);
    let mut engine = match engine_findings(checked, &target, &selected, config) {
        Ok(engine) => judge.engine(engine, &objects),
        Err(report) => return *report,
    };
    let (copied, elsewhere) = loading.copies(blocks, reported.map(|_| object_files), &objects);
    engine.extend(copied);
    let engine_at = findings.len();
    if selected.contains(&LintCheck::Filenames) {
        let stems = kept_stems.unwrap_or_else(|| made_stems(&records, config, cache));
        let filenames = &config.filenames;
        let naming = Naming { stems, filenames };
        let mut named = filename_findings(fs, fixer, &judge, &target, &records, &naming, reported);
        named.extend(nested.iter().map(|it| nested_finding(&target, folders, it)));
        judge.drafts(&mut named, &objects);
        findings.extend(named);
        rewrite_renamed_paths(&mut findings, &mut engine, &target);
    }
    // A run that renames files may have put one at the path of another: what
    // is there now is read.
    let held = writer.map_or(parses, |_| Parses::new());
    let all = finish_findings(fs, held, &target, findings, engine, engine_at);
    let commented: Vec<&Record> = shown
        .iter()
        .map(|&at| &records[at])
        .chain(&nested)
        .collect();
    let mut all = allow::settle(fs, &target, all, &commented, &selected, &judge, query_check);
    write_fixes(fs, fixer, &mut all.findings);
    all.findings = match loading.whole(all.findings, object_files, elsewhere, &selected, config) {
        Ok(findings) => findings,
        Err(report) => return *report,
    };
    let files = shown.len() + queried;
    let mut result = report(fs, &target, selected, all, scope, files, options);
    result.skipped = unjudged(config, &records, &shown);
    warn_first(&mut result, config);
    result
}

/// Has `cache` forget the object files that are gone, after a run that read
/// `every` one. One that read only the files it reports on keeps the others: a
/// kept record stands only for the document it was made from, so one of a file
/// gone is never used, and the next run over every file forgets it.
// unproved(no-decision): one call, for a run over every file
fn forget_gone(cache: Option<&RecordCache>, parses: Parses<'_>, every: bool) {
    if let Some(cache) = cache.filter(|_| every) {
        cache.retain(parses);
    }
}

/// The files of `paths`, each in a subfolder of an object folder, when a check
/// of `selected` looks for them.
// unproved(no-decision): each file is loaded by `load_record`
fn nested_records<'p>(
    fs: &dyn FileSystem,
    target: &Path,
    paths: impl Iterator<Item = &'p PathBuf>,
    selected: &[LintCheck],
) -> Vec<Record> {
    paths
        .filter(|_| selected.contains(&LintCheck::Filenames))
        .map(|path| Record {
            nested: true,
            ..load_record(fs, target, path, None, false)
        })
        .collect()
}

/// How the files of a run are to be named.
struct Naming<'a> {
    stems: std::sync::Arc<Stems>,
    filenames: &'a FilenameConfig,
}

/// The stems of `records`, which `cache` then keeps.
// unproved(pending #5360)
fn made_stems(
    records: &[Record],
    config: &LintConfig,
    cache: Option<&RecordCache>,
) -> std::sync::Arc<Stems> {
    let stems = std::sync::Arc::new(stems_of(records, &config.filenames));
    if let Some(cache) = cache {
        cache.keep_stems(std::sync::Arc::clone(&stems));
    }
    stems
}

/// The object files of `folders`: the listing `cache` keeps, where there is
/// one.
fn listed(
    fs: &dyn FileSystem,
    folders: &[ObjectFolder],
    cache: Option<&RecordCache>,
) -> std::sync::Arc<Listing> {
    match cache {
        Some(cache) => cache.listing(|| object_files(fs, folders)),
        None => std::sync::Arc::new(object_files(fs, folders)),
    }
}

/// Puts what `lint.toml` asks without refusing it before the scope's
/// warnings.
fn warn_first(report: &mut LintReport, config: &LintConfig) {
    report
        .warnings
        .splice(0..0, config.warnings.iter().cloned());
}

/// The checks `--check` names, or those `lint.toml` enables without one.
fn selected_checks(config: &LintConfig, options: &LintOptions<'_>) -> Vec<LintCheck> {
    if options.checks.is_empty() {
        enabled_checks(config)
    } else {
        options.checks.clone()
    }
}

/// The queries check of each query file `--file` named
/// ([`LintOptions::query_files`]), one result a file added to `checked`,
/// resolved against the working directory as `--file` is; returns how many
/// files it read. A file that cannot be read, or is not UTF-8, refuses the
/// run (exit 1), as a `--file` that matches nothing does. Without the
/// queries check every file still counts as linted: it gets no finding.
fn query_file_checks(
    fs: &dyn FileSystem,
    target: &Path,
    options: &LintOptions<'_>,
    query_check: Option<&dyn LintQueryCheck>,
    checked: &mut Vec<Result<Vec<LintFinding>, LintCheckError>>,
) -> Result<usize, Box<LintReport>> {
    let cwd = fs.resolve(&options.cwd);
    let mut unread = Vec::new();
    for raw in &options.query_files {
        let file = cwd.join(raw);
        let text = fs
            .read(&file)
            .map_err(|error| error.to_string())
            .and_then(|bytes| {
                let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
                String::from_utf8(body.to_vec()).map_err(|_| "it is not UTF-8 text".to_owned())
            });
        match text {
            Err(problem) => unread.push((raw, problem)),
            Ok(text) => {
                let shown = if file.starts_with(target) {
                    relative(target, &file)
                } else {
                    raw.replace('\\', "/")
                };
                checked.push(query_check.map_or_else(
                    || Ok(Vec::new()),
                    |check| check.check_query_file(&file, &shown, &text),
                ));
            }
        }
    }
    if unread.is_empty() {
        return Ok(options.query_files.len());
    }
    let problems: Vec<String> = unread
        .iter()
        .map(|(raw, problem)| format!("{raw}: {problem}"))
        .collect();
    let mut refused = LintReport::refused(
        target,
        Vec::new(),
        format!("Cannot read the query file {}", problems.join("; ")),
        1,
    );
    refused.unmatched = unread.into_iter().map(|(raw, _)| raw.clone()).collect();
    Err(Box::new(refused))
}

/// The metadata, recommended-field, placeholder and rule findings of the
/// records `shown` (indexes into `records`); `fields` are those the load made.
// unproved(pending #5360)
fn record_findings(
    selected: &[LintCheck],
    config: &LintConfig,
    records: &[Record],
    shown: &[usize],
    fields: FieldFindings,
) -> Vec<Draft> {
    let mut findings: Vec<Draft> = Vec::new();
    if selected.contains(&LintCheck::Metadata) {
        findings.extend(metadata_findings(
            shown.iter().map(|&i| &records[i]),
            &config.required_metadata,
        ));
        findings.extend(reviewed_findings(shown.iter().map(|&i| &records[i])));
    }
    findings.extend(fields.missing);
    if selected.contains(&LintCheck::Placeholders) {
        findings.extend(placeholder_findings(shown.iter().map(|&i| &records[i])));
    }
    findings.extend(fields.rules);
    findings
}

/// A refused report, with the checks it would have run and what `lint.toml`
/// asks without refusing it.
fn refused_with_warnings(
    mut refused: LintReport,
    selected: Vec<LintCheck>,
    config: &LintConfig,
) -> LintReport {
    refused.checks = selected;
    // What lint.toml asks without refusing it is said on a refusal too.
    warn_first(&mut refused, config);
    refused
}

/// The stems kept from the last run stand for the files this run does not
/// report on, if they hold every file it does.
fn usable_stems(
    cache: Option<&RecordCache>,
    reported_files: &[&PathBuf],
) -> Option<std::sync::Arc<Stems>> {
    cache
        .and_then(RecordCache::kept_stems)
        .filter(|stems| reported_files.iter().all(|path| stems.holds(path)))
}

/// What [`lint_with`] loads the object files with.
struct Loading<'a, 'p, F> {
    fs: &'a dyn FileSystem,
    target: &'a Path,
    folders: &'a [ObjectFolder],
    parses: Parses<'p>,
    cache: Option<&'a RecordCache>,
    query_check: Option<&'a dyn LintQueryCheck>,
    /// Says what the blocks find, where the lint on copies is on.
    compare: Option<&'a dyn LintQueryCheck>,
    recommended: bool,
    rules: bool,
    in_scope: &'a F,
    judge: &'a Judge<'a>,
}

/// The findings made while an object's tree is held.
#[derive(Default)]
struct FieldFindings {
    /// The recommended check's.
    missing: Vec<Draft>,
    /// The rules check's.
    rules: Vec<Draft>,
    /// The blocks that may have a copy.
    copies: Vec<copies::Candidate>,
}

/// What one pass over the candidate files makes.
type Loaded = (
    Vec<Record>,
    Vec<Result<Vec<LintFinding>, LintCheckError>>,
    FieldFindings,
);

impl<F: Fn(&Path) -> bool + Sync> Loading<'_, '_, F> {
    /// The findings of `blocks` that have a copy: those of the files the run
    /// reports on, and those of the other ones of `files`, without the ones that
    /// are off or, in the others, that a comment allows. The others are read
    /// where the run is narrowed (`files` is `None` for one that is not) and
    /// has a block to compare them with; their queries are not checked for it.
    // unproved(pending #5382)
    fn copies(
        &self,
        mut blocks: Vec<copies::Candidate>,
        files: Option<&Vec<PathBuf>>,
        objects: &Objects<'_>,
    ) -> (Vec<LintFinding>, Vec<LintFinding>) {
        let mut records = Vec::new();
        if let Some(files) = files.filter(|_| !blocks.is_empty()) {
            let others = files.iter().filter(|path| !(self.in_scope)(path));
            let loading = Loading {
                compare: self.compare,
                ..self.of_others()
            };
            let read = loading.load(&others.collect::<Vec<_>>());
            records = read.0;
            blocks.extend(read.2.copies.into_iter().map(copies::Candidate::elsewhere));
        }
        let (copied, elsewhere) = copies::findings(blocks);
        let copied = self.judge.engine(copied, objects);
        (copied, self.settled(&records, elsewhere))
    }

    /// What reads the files the run does not report on, for what they share
    /// with the ones it does: no check yet.
    // unproved(no-decision): the settings of the run, but the checks
    fn of_others(&self) -> Loading<'_, '_, impl Fn(&Path) -> bool + Sync + use<F>> {
        Loading {
            fs: self.fs,
            target: self.target,
            folders: self.folders,
            parses: self.parses,
            cache: None,
            query_check: None,
            compare: None,
            recommended: false,
            rules: false,
            in_scope: &|_: &Path| true,
            judge: self.judge,
        }
    }

    /// The records of `candidates`, the queries check's results in the order
    /// of the files it checked, and the findings on the objects' fields.
    // unproved(pending #5360)
    fn load(&self, candidates: &[&PathBuf]) -> Loaded {
        let (fs, target, parses, cache, query_check, recommended, in_scope) = (
            self.fs,
            self.target,
            self.parses,
            self.cache,
            self.query_check,
            self.recommended,
            self.in_scope,
        );
        let mut recommended_fields = RecommendedFields::default();
        let mut fields = FieldFindings::default();
        let mut records: Vec<Record> = Vec::with_capacity(candidates.len());
        // The queries check's results, in the order of the files it checked.
        let mut checked: Vec<Result<Vec<LintFinding>, LintCheckError>> = Vec::new();
        // A chunk of files is parsed on every core, read in order, and checked
        // on every core; then its trees are freed (#1233). The queries check
        // reads the tree lint parsed instead of parsing the file again, and only
        // one chunk's trees are alive at a time, as before only one file's was.
        for chunk in candidates.chunks(LOAD_CHUNK) {
            let loaded: Vec<Record> = chunk
                .par_iter()
                .map(|path| {
                    let light = !in_scope(path);
                    let mut record = match (cache.filter(|_| light), parses.get(path)) {
                        (Some(cache), Some(document)) => cache.record(path, document, || {
                            load_record(fs, target, path, Some(document), true)
                        }),
                        (_, tree) => load_record(fs, target, path, tree, light),
                    };
                    // Not kept with the record: `paths.toml` may give the
                    // folder to another kind while the file stays the same.
                    record.kind = folder_of(self.folders, path).map(|folder| folder.kind);
                    if in_scope(path) {
                        record.facts = self.judge.facts(&record);
                        record.timed = match &record.root {
                            Some(root) if self.query_check.is_some() => {
                                slow_query::blocks(root.node(), &self.judge.resolver, &record.facts)
                            }
                            _ => Vec::new(),
                        };
                    }
                    record
                })
                .collect();
            let first = records.len();
            for mut record in loaded {
                let root = record.root.take();
                if (recommended || self.rules) && in_scope(&record.path) {
                    if let (true, Some(root)) = (recommended, root) {
                        let found = recommended_fields.findings(&record, root.node());
                        fields.missing.extend(found);
                    }
                    if let (true, Some(document)) = (self.rules, &record.document) {
                        fields.rules.extend(rules::findings(&record, document));
                    }
                }
                records.push(record);
            }
            if let Some(check) = query_check {
                checked.par_extend(records[first..].par_iter().filter_map(|record| {
                    let (true, None, Some(text)) =
                        (in_scope(&record.path), &record.parse_error, &record.text)
                    else {
                        return None;
                    };
                    let uuid = record.uuid.as_deref();
                    Some(match &record.document {
                        Some(document) => {
                            check.check_parsed(&record.path, &record.relative, uuid, text, document)
                        }
                        None => check.check(&record.path, &record.relative, uuid, text),
                    })
                }));
            }
            if let Some(check) = self.compare {
                let reach = self.judge.reading.reach;
                let read = records[first..].par_iter().flat_map_iter(|record| {
                    let selected = in_scope(&record.path);
                    copies::candidates(check, record, reach, selected)
                });
                fields.copies.par_extend(read);
            }
            // A tree lint parsed itself is freed here (one from the workspace's
            // index is the index's to free).
            for record in &mut records[first..] {
                record.document = None;
            }
        }
        (records, checked, fields)
    }

    /// `findings` with one for each thing the workspace shares. What a file
    /// the run reports on shares is judged at every place: the other ones of
    /// `files` are read for it, and only then. `copied` are the copies in them,
    /// which [`copies`](Self::copies) has found.
    // unproved(pending #5360)
    fn whole(
        &self,
        findings: Vec<LintFinding>,
        files: &[PathBuf],
        copied: Vec<LintFinding>,
        selected: &[LintCheck],
        config: &LintConfig,
    ) -> Result<Vec<LintFinding>, Box<LintReport>> {
        let shares = findings
            .iter()
            .any(|finding| finding.subject.is_some() && finding.code() != codes::QUERY_COPIED);
        let others = files.iter().filter(|path| shares && !(self.in_scope)(path));
        let mut elsewhere = self.elsewhere(&others.collect::<Vec<_>>(), selected, config)?;
        elsewhere.extend(copied);
        Ok(places::fold(findings, elsewhere))
    }

    /// The findings on the workspace in `others`, the files the run does not
    /// report on, without those that are off or that a comment allows.
    // unproved(pending #5360)
    fn elsewhere(
        &self,
        others: &[&PathBuf],
        selected: &[LintCheck],
        config: &LintConfig,
    ) -> Result<Vec<LintFinding>, Box<LintReport>> {
        let loading = Loading {
            query_check: self.query_check,
            ..self.of_others()
        };
        let (records, checked, _) = loading.load(others);
        let mut found = engine_findings(checked, self.target, selected, config)?;
        found.retain(|finding| finding.subject.is_some());
        Ok(self.settled(&records, found))
    }

    /// `found` in `records`, files the run does not report on, without what is
    /// off or what a comment allows.
    // unproved(pending #5382)
    fn settled(&self, records: &[Record], found: Vec<LintFinding>) -> Vec<LintFinding> {
        let every: Vec<usize> = (0..records.len()).collect();
        let found = self.judge.engine(found, &facts_of(records, &every));
        let commented: Vec<&Record> = records.iter().collect();
        // No check: what is wrong with a comment there is not this run's to say.
        allow::settle(
            self.fs,
            self.target,
            found,
            &commented,
            &[],
            self.judge,
            None,
        )
        .findings
    }
}

/// The findings of the queries check, in file order; the first file the
/// engine refuses decides the report.
fn engine_findings(
    checked: Vec<Result<Vec<LintFinding>, LintCheckError>>,
    target: &Path,
    selected: &[LintCheck],
    config: &LintConfig,
) -> Result<Vec<LintFinding>, Box<LintReport>> {
    let mut engine: Vec<LintFinding> = Vec::new();
    for one in checked {
        match one {
            Ok(found) => engine.extend(found),
            Err(error) => {
                let mut report =
                    LintReport::refused(target, selected.to_vec(), error.to_string(), 2);
                report.failure_code = Some(error.code());
                report
                    .warnings
                    .splice(0..0, config.warnings.iter().cloned());
                return Err(Box::new(report));
            }
        }
    }
    Ok(engine)
}

/// The facts of each object the run reports on, by its path from the root.
type Objects<'r> = std::collections::HashMap<&'r str, &'r Object>;

/// The facts of the records at `shown`.
// unproved(pending #5360)
fn facts_of<'r>(records: &'r [Record], shown: &[usize]) -> Objects<'r> {
    shown
        .iter()
        .map(|&at| (records[at].relative.as_str(), &records[at].facts))
        .collect()
}

/// Gives each finding of a run its level.
struct Judge<'a> {
    resolver: Resolver,
    reading: levels::Reading<'a>,
}

impl<'a> Judge<'a> {
    /// The levels of `config` on the objects of `tree`.
    // unproved(pending #5360)
    fn new(
        fs: &dyn FileSystem,
        tree: &Tree<'a>,
        config: &LintConfig,
        options: &LintOptions<'a>,
    ) -> Self {
        Self {
            resolver: Resolver::new(config).with_visibility(has_visibility(fs, tree.root)),
            reading: levels::Reading {
                index: tree.workspace.map(|workspace| workspace.index().as_ref()),
                reach: options.reach,
            },
        }
    }

    /// Whether a finding of `code` may be on in this run: a setting that reads
    /// the objects may turn it on for some.
    // unproved(pending #5382)
    fn may_report(&self, code: &str) -> bool {
        self.resolver.reads_objects()
            || self.level(code, None, false, &Object::default()) != Some(Level::Off)
    }

    /// What the settings read of `record`; nothing where no setting reads an
    /// object. A file that does not parse has its path and its kind alone.
    // unproved(pending #5360)
    fn facts(&self, record: &Record) -> Object {
        if !self.resolver.reads_objects() {
            return Object::default();
        }
        let kind = record.kind.map_or("", kind_of);
        let root = record.root.as_ref().map(NodeRef::node);
        levels::object_facts(kind, &record.relative, root, self.reading)
    }

    /// The level of each draft from `lint.toml`, the ones that are off
    /// dropped.
    // unproved(pending #5360)
    fn drafts(&self, findings: &mut Vec<Draft>, objects: &Objects<'_>) {
        let nowhere = Object::default();
        findings.retain_mut(|draft| {
            // A file `--fix` renamed is judged by the path it had.
            let path = draft.from.as_deref().unwrap_or(&draft.path);
            let object = objects.get(path).copied().unwrap_or(&nowhere);
            self.draft(draft, object)
        });
    }

    /// Sets the level of `draft`; whether it is on.
    // unproved(pending #5360)
    fn draft(&self, draft: &mut Draft, object: &Object) -> bool {
        let found = levels::level_of(
            &self.resolver,
            draft.code,
            false,
            &draft.field_path,
            None,
            object,
        );
        if let Some(found) = found {
            draft.level = found.level;
            draft.level_from = found.from;
            draft.allow = found.allow;
        }
        draft.level != Level::Off
    }

    /// Whether a file's name is checked at all: a mismatch that is off, or that
    /// a comment allows, is not renamed either.
    // unproved(library): the level is the proved resolver's and the comment's effect the proved `split`'s
    fn renames(&self, record: &Record) -> bool {
        let line = record.line_of("name");
        let mut draft = Draft::new(record, String::new(), codes::FILENAME, None, line);
        let on = self.draft(&mut draft, &record.facts);
        let found = Found {
            code: codes::FILENAME,
            line: line.map(|line| line + 1),
            allow: draft.allow,
        };
        on && comments::judge(&record.comments, &[found], |_, _| false).allowed == [None]
    }

    /// The level of a finding of `code` on the block of `platform`, or on the
    /// whole object; `note` for one the engine reports as a note.
    // unproved(no-decision): the proved resolver's answer, passed on
    fn level(
        &self,
        code: &str,
        platform: Option<&str>,
        note: bool,
        object: &Object,
    ) -> Option<Level> {
        let path = levels::block_path(platform);
        levels::level_of(&self.resolver, code, note, &path, None, object).map(|found| found.level)
    }

    /// The level of each finding of the queries check, the ones that are off
    /// dropped. The severity it comes with says whether it is a note.
    // unproved(pending #5360)
    fn engine(&self, mut findings: Vec<LintFinding>, objects: &Objects<'_>) -> Vec<LintFinding> {
        let nowhere = Object::default();
        findings.retain_mut(|finding| {
            let object = objects
                .get(finding.entry.path.as_str())
                .copied()
                .unwrap_or(&nowhere);
            let Some(found) = levels::level_of(
                &self.resolver,
                &finding.entry.code,
                finding.diagnostic.severity == Severity::Info,
                &finding.entry.field_path,
                None,
                object,
            ) else {
                return true;
            };
            let Some(severity) = levels::severity_of(found.level) else {
                return false;
            };
            finding.set_level(severity, found.from);
            finding.allow = found.allow;
            true
        });
        findings
    }
}

/// What the run could not judge of the records at `shown`. The `[[overrides]]`
/// entries whose `uses` this version cannot read apply to nothing, and a lint
/// that needs a tenant has none here.
// unproved(pending #5360)
fn unjudged(config: &LintConfig, records: &[Record], shown: &[usize]) -> Vec<Skipped> {
    let timed: Vec<&str> = shown
        .iter()
        .flat_map(|&at| &records[at].timed)
        .copied()
        .collect();
    let overrides = config
        .overrides
        .iter()
        .filter(|entry| entry.conditions.uses.is_some())
        .map(|entry| Skipped {
            codes: entry.codes.iter().map(|(name, _)| name.clone()).collect(),
            name: entry.name.clone(),
            platform: None,
            needs: "mir",
            reason: "what a query does is not read yet, so its `uses` matches nothing".to_owned(),
            blocks: None,
        });
    overrides
        .chain(slow_query::skipped(config, &timed))
        .collect()
}

/// The drafts made into findings, the engine's after the first `engine_at`.
///
/// A finding is placed in the text lint read: the one `parses` holds, else the
/// file's.
fn finish_findings(
    fs: &dyn FileSystem,
    parses: Parses<'_>,
    target: &Path,
    findings: Vec<Draft>,
    engine: Vec<LintFinding>,
    engine_at: usize,
) -> Vec<LintFinding> {
    let held = |path: &Path| parses.get(path).map(std::sync::Arc::as_ref);
    let mut sources = Sources::files(fs).held_by(&held);
    let mut all: Vec<LintFinding> = Vec::with_capacity(findings.len() + engine.len());
    let mut drafts = findings.into_iter();
    for draft in drafts.by_ref().take(engine_at) {
        all.push(draft.finish(target, &mut sources));
    }
    all.extend(engine);
    for draft in drafts {
        all.push(draft.finish(target, &mut sources));
    }
    all
}

/// Lint's file name, metadata, recommended and rule findings on one object file:
/// what the language server reports for an open file (KG-03 and KG-05,
/// approved on #893; UC-2.6 wires it), `filename_mismatch` and
/// `metadata_recommended` in place of the editor's `filename_slug`,
/// `missing_author` and `missing_organisation`, and
/// `recommended_field_missing` as `opentide lint` reports it (a note, unless
/// `[recommended]` raises it: language-server #250, opentide 0.28.1). The checks are
/// the ones `lint.toml` enables, at its severities; the other files of the
/// folder are read for the stems they hold, so a name another object has is
/// expected with its UUID's prefix, as `lint` expects it. A file that is not
/// directly in an object folder has none.
pub fn lint_file(
    fs: &dyn FileSystem,
    root: &Path,
    config: &LintConfig,
    file: &Path,
) -> Vec<LintFinding> {
    editor_findings(
        fs,
        &Tree::unconfigured(fs, root),
        config,
        Asked {
            files: Some(vec![file.to_path_buf()]),
            ..Asked::default()
        },
        Parses::new(),
        None,
    )
}

/// What the editor's lint is run on.
#[derive(Default)]
struct Asked<'a> {
    /// The object files; `None` for every one.
    files: Option<Vec<PathBuf>>,
    /// Whether `files` are the workspace's own names for them
    /// ([`LintOptions::selected`]), not paths to resolve.
    named: bool,
    /// Where a rule deploys ([`LintOptions::reach`]).
    reach: Option<&'a dyn TenantReach>,
}

/// [`lint_file`] on the files `asked` for, in one run, reading the files
/// `parses` holds from there.
// unproved(pending #5360)
fn editor_findings(
    fs: &dyn FileSystem,
    tree: &Tree<'_>,
    config: &LintConfig,
    asked: Asked<'_>,
    parses: Parses<'_>,
    cache: Option<&RecordCache>,
) -> Vec<LintFinding> {
    let Asked {
        files,
        named,
        reach,
    } = asked;
    let checks: Vec<LintCheck> = enabled_checks(config)
        .into_iter()
        .filter(|check| {
            matches!(
                check,
                LintCheck::Filenames
                    | LintCheck::Metadata
                    | LintCheck::Recommended
                    | LintCheck::Rules
            )
        })
        .collect();
    if checks.is_empty() || files.as_ref().is_some_and(Vec::is_empty) {
        return Vec::new();
    }
    let options = LintOptions {
        checks,
        files: files
            .iter()
            .flatten()
            .filter(|_| !named)
            .map(|file| file.to_string_lossy().into_owned())
            .collect(),
        selected: files.filter(|_| named),
        cwd: tree.root.to_path_buf(),
        reach,
        ..LintOptions::default()
    };
    let report = lint_with(fs, None, tree, config, &options, parses, cache);
    // What a comment allows is decided over every finding the editor shows,
    // the queries' included ([`Levels::settle`]).
    let allowed = report.allowed.into_iter().map(|allowed| allowed.finding);
    report
        .findings
        .into_iter()
        .chain(allowed)
        .filter(|finding| EDITOR_CODES.contains(&finding.code()))
        .collect()
}

/// The checks `lint.toml` enables, in their order.
pub fn enabled_checks(config: &LintConfig) -> Vec<LintCheck> {
    LintCheck::ALL
        .into_iter()
        .filter(|check| {
            config
                .checks
                .iter()
                .find(|(name, _)| name == check.name())
                .is_none_or(|(_, own)| own.enabled)
        })
        .collect()
}

/// The object files of each of `folders` (debug output included, which the
/// filenames check names), and the YAML files in their subfolders. A file of a
/// folder that lies in another (`paths.toml` may put `rule` under `threat`) is
/// an object of its own folder, not a nested file of the outer one.
fn object_files(fs: &dyn FileSystem, folders: &[ObjectFolder]) -> Listing {
    let mut files = Vec::new();
    let mut nested: indexmap::IndexSet<PathBuf> = indexmap::IndexSet::new();
    for folder in folders {
        if let Ok(scan) = discover::scan_including_debug(fs, &folder.path) {
            files.extend(scan.files);
            nested.extend(
                scan.nested
                    .into_iter()
                    .filter(|path| folder_of(folders, path).is_none()),
            );
        }
    }
    (files, nested.into_iter().collect())
}

/// The files a narrowed run reports on.
#[derive(Debug, Clone)]
struct Narrowed {
    label: &'static str,
    files: Vec<PathBuf>,
    flags: Vec<String>,
    warning: Option<String>,
}

/// [`narrow`] for a run whose files the host named already
/// ([`LintOptions::selected`]): nothing is resolved against the disk. `None`
/// when the host named none.
fn narrow_selected(
    target: &Path,
    folders: &[ObjectFolder],
    candidates: &[&PathBuf],
    options: &LintOptions<'_>,
) -> Option<Result<Option<Narrowed>, Box<LintReport>>> {
    let selected = options.selected.as_ref()?;
    // An editor selects the file it edits: a few files are looked for in the
    // listing one by one, not by hashing every file it lists (#2122).
    let known: Option<std::collections::HashSet<&PathBuf>> =
        (selected.len() > 16).then(|| candidates.iter().copied().collect());
    let listed = |path: &PathBuf| match &known {
        Some(known) => known.contains(path),
        None => {
            let wanted = crate::paths::Needle::new(path);
            candidates.iter().any(|candidate| wanted.is(candidate))
        }
    };
    let unmatched: Vec<String> = selected
        .iter()
        .filter(|path| !listed(path))
        .map(|path| relative(target, path))
        .collect();
    if !unmatched.is_empty() {
        let folders = shown_folders(target, folders);
        let mut refused = LintReport::refused(
            target,
            Vec::new(),
            format!(
                "No object file directly in {folders} matched: {}",
                unmatched.join(", ")
            ),
            1,
        );
        refused.unmatched = unmatched;
        return Some(Err(Box::new(refused)));
    }
    Some(Ok(Some(Narrowed {
        label: "selected",
        files: selected.clone(),
        flags: Vec::new(),
        warning: None,
    })))
}

fn narrow(
    fs: &dyn FileSystem,
    target: &Path,
    folders: &[ObjectFolder],
    candidates: &[&PathBuf],
    options: &LintOptions<'_>,
) -> Result<Option<Narrowed>, Box<LintReport>> {
    let named = !options.files.is_empty() || !options.query_files.is_empty();
    if options.changed.is_some() && named {
        return Err(Box::new(LintReport::refused(
            target,
            Vec::new(),
            "--changed cannot be combined with --file".to_owned(),
            2,
        )));
    }
    let flags = || {
        options
            .files
            .iter()
            .chain(&options.query_files)
            .flat_map(|raw| ["--file".to_owned(), raw.clone()])
            .collect()
    };
    if options.files.is_empty() && named {
        // Query files alone: no object file is read.
        return Ok(Some(Narrowed {
            label: "selected",
            files: Vec::new(),
            flags: flags(),
            warning: None,
        }));
    }
    if !options.files.is_empty() {
        let cwd = fs.resolve(&options.cwd);
        let mut roots = vec![target.to_path_buf()];
        if cwd != target {
            roots.push(cwd);
        }
        let selection = Selection {
            files: options.files.clone(),
            ..Selection::default()
        };
        let scope = Scope::narrow(fs, &selection, &roots);
        let objects: Vec<&Path> = candidates
            .iter()
            .filter(|path| folder_of(folders, path).is_some())
            .map(|path| path.as_path())
            .collect();
        let unmatched = scope.unmatched_file_targets(fs, &objects);
        if !unmatched.is_empty() {
            let folders = shown_folders(target, folders);
            let mut refused = LintReport::refused(
                target,
                Vec::new(),
                format!(
                    "No object file directly in {folders} matched: {}",
                    unmatched.join(", ")
                ),
                1,
            );
            refused.unmatched = unmatched;
            return Err(Box::new(refused));
        }
        let files = candidates
            .iter()
            .filter(|path| scope.matches_file(fs, path))
            .map(|path| (*path).clone())
            .collect();
        return Ok(Some(Narrowed {
            label: "selected",
            files,
            flags: flags(),
            warning: None,
        }));
    }
    match &options.changed {
        None => Ok(None),
        Some(Changed::Failed { message, exit_code }) => Err(Box::new(LintReport::refused(
            target,
            Vec::new(),
            message.clone(),
            *exit_code,
        ))),
        Some(Changed::Files { files, warning }) => Ok(Some(Narrowed {
            label: "changed",
            files: candidates
                .iter()
                .filter(|path| files.contains(**path))
                .map(|path| (*path).clone())
                .collect(),
            flags: vec!["--changed".to_owned()],
            warning: warning.clone(),
        })),
    }
}

/// `text` split where YAML breaks lines, without the breaks.
fn lines(text: &str) -> Vec<&str> {
    crate::fix::split_keeping_breaks(text)
        .into_iter()
        .map(|line| line.trim_end_matches(['\r', '\n']))
        .collect()
}

/// A trimmed string with something in it.
/// The text of an object's `name` that its file's expected name is made of:
/// `None` for a name that is no text (a number), and for a blank one.
pub(crate) fn filed_name(name: Option<Node<'_>>) -> Option<String> {
    as_str(name)
}

fn as_str(node: Option<Node<'_>>) -> Option<String> {
    node.and_then(Node::as_str)
        .map(str::trim)
        .filter(|text| !text.is_empty())
        .map(str::to_owned)
}

/// `light`: the record is for a file the run does not report on, read only
/// for what the other files' expected stems depend on (its name, UUID and
/// kind), not for what a finding about it would show (its text, its key lines
/// and its placeholders): on a narrowed run, as the editor makes for each
/// keystroke, those are most of what loading every object file cost.
fn load_record(
    fs: &dyn FileSystem,
    root: &Path,
    path: &Path,
    parsed: Option<&std::sync::Arc<node::Document>>,
    light: bool,
) -> Record {
    let relative = path.strip_prefix(root).map_or_else(|_| posix(path), posix);
    let mut record = Record {
        path: path.to_path_buf(),
        relative,
        ..Record::default()
    };
    if let Some(document) = parsed {
        if light {
            return read_parsed(record, document);
        }
        return read_document(record, document.source().to_owned(), document);
    }
    let bytes = match fs.read(path) {
        Ok(bytes) => bytes,
        Err(error) => {
            record.parse_error = Some(error.to_string());
            return record;
        }
    };
    let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
    let text = match std::str::from_utf8(body) {
        Ok(text) => text.to_owned(),
        Err(error) => {
            record.parse_error = Some(crate::load::not_utf8_problem(body, error.valid_up_to()));
            return record;
        }
    };
    let document = match node::load(&text) {
        Ok(document) => std::sync::Arc::new(document),
        Err(error) => {
            let mut problem = error.problem.clone();
            if let Some(mark) = error.mark {
                problem.push_str(&format!(
                    " at line {}, column {}",
                    mark.line(),
                    mark.column()
                ));
                record.parse_position = Some((mark.line(), mark.column()));
            }
            record.parse_error = Some(problem);
            return record;
        }
    };
    read_document(record, text, &document)
}

/// The record of a file whose `text` parsed to `document`.
// unproved(library): saphyr-parser's document, each part read by its own function
fn read_document(
    mut record: Record,
    text: String,
    document: &std::sync::Arc<node::Document>,
) -> Record {
    record.key_lines = top_level_key_lines(&text);
    record.placeholders = placeholder_lines(&text);
    record.comments = comments::read(document);
    record.text = Some(text);
    read_parsed(record, document)
}

/// What a parsed document says of its record: the problem with its root, or
/// its name, UUID, schema and metadata ([`load_record`]'s `light` stops here).
fn read_parsed(mut record: Record, document: &std::sync::Arc<node::Document>) -> Record {
    if let Some(problem) = crate::load::root_mapping_problem(document) {
        record.parse_error = Some(problem);
        return record;
    }
    record.document = Some(std::sync::Arc::clone(document));
    let Some(root_node) = document.root_node() else {
        return record;
    };
    record.root = Some(root_node.to_ref());
    record.name = filed_name(root_node.get("name"));
    if let Some(metadata) = root_node.get("metadata")
        && matches!(metadata.value(), Value::Map(_))
    {
        record.uuid = as_str(metadata.get("uuid"));
        record.schema = as_str(metadata.get("schema"));
        // A copy of its own: the record outlives the document, which `root` and
        // `document` drop once read, and a handle into it would keep it all.
        record.metadata = Some(metadata.detach());
    }
    record
}

/// A top-level key: at column 0, optionally quoted, then a colon.
fn top_level_key() -> &'static regex::Regex {
    static PATTERN: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    PATTERN.get_or_init(|| {
        #[expect(clippy::expect_used, reason = "a literal pattern")]
        regex::Regex::new(r#"^(?:"([^"]+)"|'([^']+)'|([A-Za-z_][\w.-]*))\s*:(?:\s|$)"#)
            .expect("the pattern compiles")
    })
}

/// The zero-based line of each top-level key, read from the text: the first
/// time each is written.
fn top_level_key_lines(text: &str) -> IndexMap<String, usize> {
    let mut found = IndexMap::new();
    for (number, line) in lines(text).into_iter().enumerate() {
        // Most lines are indented: told by their first byte, before the pattern.
        if line.starts_with(|first: char| {
            first.is_ascii_alphabetic() || matches!(first, '_' | '"' | '\'')
        }) && let Some(captures) = top_level_key().captures(line)
            && let Some(key) = (1..=3).find_map(|group| captures.get(group))
        {
            found.entry(key.as_str().to_owned()).or_insert(number);
        }
    }
    found
}

struct Patterns {
    placeholder: regex::Regex,
    marked_key: regex::Regex,
    item: regex::Regex,
}

fn patterns() -> &'static Patterns {
    static PATTERNS: std::sync::OnceLock<Patterns> = std::sync::OnceLock::new();
    PATTERNS.get_or_init(|| {
        #[expect(clippy::expect_used, reason = "literal patterns")]
        Patterns {
            placeholder: regex::Regex::new(r"\s#\s*opentide:placeholder\s*$")
                .expect("the pattern compiles"),
            marked_key: regex::Regex::new(
                r"^(?P<lead>\s*(?:-\s+)?)(?P<key>[A-Za-z_][\w.-]*)\s*:(?:\s+|$)",
            )
            .expect("the pattern compiles"),
            item: regex::Regex::new(r"^(?P<lead>(?P<indent>\s*)-\s+)")
                .expect("the pattern compiles"),
        }
    })
}

/// Code points in `text[..byte]`; `byte` is a regex match's bound.
fn chars_before(text: &str, byte: usize) -> usize {
    crate::cut(text, 0, byte).chars().count()
}

/// `text` without leading whitespace.
fn lstrip(text: &str) -> &str {
    text.trim_start()
}

/// `surface[0]`: the key that owns the item on line `number`, and its index.
fn list_item_label(lines: &[&str], number: usize, indent: usize) -> String {
    let mut index = 0;
    for previous in (0..number).rev() {
        let text = lines[previous];
        let stripped = lstrip(text);
        if stripped.is_empty() || stripped.starts_with('#') {
            continue;
        }
        let current = text.chars().count() - stripped.chars().count();
        if current == indent && stripped.starts_with('-') {
            index += 1;
            continue;
        }
        // A compact sequence's items sit at their key's own indent.
        if current <= indent {
            if let Some(key) = patterns().marked_key.captures(text) {
                return format!("{}[{index}]", &key["key"]);
            }
            break;
        }
    }
    format!("list item {index}")
}

/// Each placeholder marker: its line, what holds it, and the columns of the
/// value. A block scalar (`description: |`) points at its key, since the
/// value starts on the next line.
fn placeholder_lines(text: &str) -> Vec<Marked> {
    // Most files mark nothing: no line of theirs is read.
    if !text.contains("opentide:placeholder") {
        return Vec::new();
    }
    let all = lines(text);
    let mut marked = Vec::new();
    for (number, line) in all.iter().enumerate() {
        let Some(comment) = patterns().placeholder.find(line) else {
            continue;
        };
        let content = crate::cut(line, 0, comment.start()).trim_end();
        let (start, end, label) = if let Some(key) = patterns().marked_key.captures(content) {
            let whole = key.get(0).map_or(0, |m| m.end());
            let name = key.name("key").map_or((0, 0), |m| (m.start(), m.end()));
            let rest = crate::cut(content, whole, content.len());
            if ["", "|", ">", "|-", ">-"].contains(&rest) {
                (
                    chars_before(content, name.0),
                    chars_before(content, name.1),
                    key["key"].to_owned(),
                )
            } else {
                (
                    chars_before(content, whole),
                    content.chars().count(),
                    key["key"].to_owned(),
                )
            }
        } else if let Some(item) = patterns().item.captures(content) {
            let lead = item.get(0).map_or(0, |m| m.end());
            let indent = item
                .name("indent")
                .map_or(0, |m| m.as_str().chars().count());
            (
                chars_before(content, lead),
                content.chars().count(),
                list_item_label(&all, number, indent),
            )
        } else {
            let total = content.chars().count();
            (
                total - lstrip(content).chars().count(),
                total,
                "value".to_owned(),
            )
        };
        marked.push(Marked {
            line: number,
            label,
            column: start + 1,
            end_column: end.max(start + 1) + 1,
        });
    }
    marked
}

/// A finding before its diagnostic: what the check found.
#[derive(Debug, Clone)]
struct Draft {
    /// Its level and the setting that decided ([`Judge`] sets both).
    level: Level,
    level_from: String,
    /// Whether a comment may allow it.
    allow: bool,
    path: String,
    yaml_line: Option<usize>,
    uuid: Option<String>,
    /// The file name the object's name gives (`filename_mismatch`).
    expected: Option<String>,
    /// What to do, when the check says.
    help: Option<String>,
    /// Where it starts, from 1, when the check knows: the parser's
    /// position of a file that does not parse, a placeholder's span.
    line: Option<usize>,
    column: Option<usize>,
    end_column: Option<usize>,
    message: String,
    /// Whether `--fix` fixed it, when it tried.
    fixed: Option<bool>,
    /// What `--fix` writes in the file.
    fix: Option<Fix>,
    /// The file's path before the rename.
    from: Option<String>,
    code: &'static str,
    field_path: Vec<String>,
}

impl Draft {
    // unproved(pending #5360)
    fn new(
        record: &Record,
        message: String,
        code: &'static str,
        field: Option<&str>,
        yaml_line: Option<usize>,
    ) -> Self {
        Self {
            uuid: record.uuid.clone(),
            yaml_line,
            field_path: field
                .map(|field| vec![field.to_owned()])
                .unwrap_or_default(),
            ..Self::bare(record.relative.clone(), message, code)
        }
    }

    /// A finding at `path` with nothing more known.
    fn bare(path: String, message: String, code: &'static str) -> Self {
        Self {
            level: Level::Warning,
            level_from: String::new(),
            allow: true,
            path,
            yaml_line: None,
            uuid: None,
            expected: None,
            help: None,
            line: None,
            column: None,
            end_column: None,
            message,
            fixed: None,
            fix: None,
            from: None,
            code,
            field_path: Vec::new(),
        }
    }

    fn fixed(&self) -> bool {
        self.fixed == Some(true)
    }

    /// The JSON entry and the diagnostic. The entry keeps lint's message and
    /// the check's own position, where the diagnostic takes the parser's.
    // unproved(pending #5360)
    fn finish(self, root: &Path, sources: &mut Sources<'_>) -> LintFinding {
        let diagnostic = self.diagnostic(root, sources);
        let check = check_of(self.code);
        // A renamed file asks for nothing more.
        let help = if self.fixed() {
            None
        } else {
            with_address(self.code, diagnostic.help.clone())
        };
        let entry = LintEntry {
            check,
            severity: diagnostic.severity.as_str().to_owned(),
            path: self.path,
            yaml_line: self.yaml_line,
            uuid: self.uuid,
            expected: self.expected,
            message: self.message,
            fixed: self.fixed,
            from: self.from,
            code: self.code.to_owned(),
            field_path: self.field_path,
            line: self.line.or(diagnostic.line),
            column: self.column.or(diagnostic.column),
            end_line: diagnostic.end_line,
            end_column: diagnostic.end_column,
            help,
            fix: diagnostic.fix.clone(),
            explain: diagnostic.explain(),
        };
        LintFinding {
            check,
            group: group_of(self.code),
            level_from: self.level_from,
            assumes: Vec::new(),
            allow: self.allow,
            subject: None,
            places: Vec::new(),
            entry,
            diagnostic,
        }
    }

    // unproved(pending #5360)
    fn diagnostic(&self, root: &Path, sources: &mut Sources<'_>) -> Diagnostic {
        let file_path = root.join(&self.path);
        let mut line = self.line;
        let mut column = self.column;
        let mut end_column = self.end_column;
        let mut end_line = None;
        if column.is_some() && end_column.is_none() {
            end_column = column.map(|column| column + 1);
        }
        if line.is_none()
            && let Some(yaml_line) = self.yaml_line
        {
            line = Some(yaml_line + 1);
            if let (Some(text), Some(key)) = (
                sources.line(&file_path, yaml_line + 1),
                self.field_path.first(),
            ) && let Some(found) = text.find(key.as_str())
            {
                let start = chars_before(&text, found) + 1;
                column = Some(start);
                end_column = Some(start + key.chars().count());
            }
        }
        let mut message = self.message.clone();
        let mut notes: Vec<(String, String)> = Vec::new();
        if self.code == codes::PARSE
            && let Some((problem, span, parse_notes)) = sources.yaml_problem(&file_path)
        {
            message = problem;
            line = Some(span.line);
            column = Some(span.column);
            end_column = Some(span.end_column);
            end_line = None;
            notes.extend(parse_notes);
        }
        let expected = self.expected.as_deref();
        let help = if self.code == codes::FILENAME && expected.is_some() && !self.fixed() {
            expected.map(|expected| format!("rename it to {expected}"))
        } else if self.code == codes::NAME {
            Some("add a name: the file name is derived from it".to_owned())
        } else if self.code == codes::METADATA {
            Some("add the missing keys under metadata".to_owned())
        } else {
            self.help.clone().filter(|help| !help.is_empty())
        };
        if self.fixed()
            && let Some(from) = &self.from
        {
            notes.push(("note".to_owned(), format!("renamed from {from}")));
        }
        let mut diagnostic = Diagnostic::new(
            self.code,
            levels::severity_of(self.level).unwrap_or(Severity::Warning),
            message,
        )
        .file(file_path)
        .at(self.field_path.iter().cloned());
        diagnostic.object_uuid = self.uuid.clone().unwrap_or_default();
        diagnostic.yaml_line = self.yaml_line;
        diagnostic.path = Some(self.path.clone());
        diagnostic.line = line;
        diagnostic.column = column;
        diagnostic.end_line = end_line.filter(|end| Some(*end) != line).or(line);
        diagnostic.end_column = end_column;
        diagnostic.help = if self.fixed() {
            help
        } else {
            help.or_else(|| pages::address(self.code))
        };
        diagnostic.notes = notes;
        diagnostic.fix.clone_from(&self.fix);
        diagnostic
    }
}

/// Writes the edit of each finding of the rules check that has one, through
/// [`crate::fix`]. A finding whose edit is in its file has none left; one whose
/// file changed since it was read, or cannot be written, keeps it. A finding
/// that a comment allows is not among them: its text stays. A finding whose
/// edit was not made says why. Without a writer nothing is written.
// unproved(pending #5382)
fn write_fixes(fs: &dyn FileSystem, writer: Option<&dyn WriteFs>, findings: &mut [LintFinding]) {
    let Some(writer) = writer else {
        return;
    };
    let asked = findings.iter().filter(|finding| has_edit(finding));
    let plan = crate::fix::plan(fs, asked.map(|finding| &finding.diagnostic));
    let (written, failed) = plan.write(writer);
    let written = written.changes;
    for finding in findings.iter_mut() {
        let asked = has_edit(finding);
        let (entry, diagnostic) = (&mut finding.entry, &mut finding.diagnostic);
        let at = |change: &&crate::fix::FixChange| {
            change.path == entry.path
                && (Some(change.line), Some(change.column)) == (entry.line, entry.column)
        };
        let change = written.iter().find(at).filter(|_| asked);
        if asked {
            entry.fixed = Some(change.is_some());
            let note = change.map_or_else(
                || not_written(&entry.path, &failed),
                |change| format!("replaced {} with {}", change.before, change.after),
            );
            diagnostic.notes.push(("note".to_owned(), note));
        }
        // The place is that of the text that is there now.
        let moved = |line, column: Option<usize>| {
            column.map(|column| moved(&written, &entry.path, line, column))
        };
        let start = moved(entry.line, entry.column);
        let end = match change {
            Some(change) => start.map(|start| start + change.after.chars().count()),
            None => moved(entry.end_line, entry.end_column),
        };
        (entry.column, diagnostic.column) = (start, start);
        (entry.end_column, diagnostic.end_column) = (end, end);
        if change.is_some() {
            (entry.fix, diagnostic.fix) = (None, None);
            (entry.help, diagnostic.help) = (None, None);
        }
    }
}

/// Where the text at `column` of the line `line` of `path` is after `written`,
/// which are edits of one line each.
// unproved(pending #5382)
fn moved(
    written: &[crate::fix::FixChange],
    path: &str,
    line: Option<usize>,
    column: usize,
) -> usize {
    let before = |change: &&crate::fix::FixChange| {
        change.path == path && Some(change.line) == line && change.column < column
    };
    written.iter().filter(before).fold(column, |at, change| {
        (at + change.after.chars().count()).saturating_sub(change.before.chars().count())
    })
}

/// Why no edit was made in `path`, of which `failed` holds the files that could
/// not be written.
// unproved(no-promise): the wording of a note
fn not_written(path: &str, failed: &[String]) -> String {
    let refused = failed
        .iter()
        .find_map(|line| line.strip_prefix(path)?.strip_prefix(": "));
    refused.map_or_else(
        || "not written: opentide cannot change this text safely, so edit it by hand".to_owned(),
        |error| format!("not written: {error}"),
    )
}

/// Whether `lint --fix` can write the finding's fix in its file.
// unproved(no-decision): one check has edits, and a finding has one or not
fn has_edit(finding: &LintFinding) -> bool {
    finding.check == LintCheck::Rules && finding.entry.fix.is_some()
}

/// Whether `metadata.<key>` holds a value an author filled in.
fn has_metadata(record: &Record, key: &str) -> bool {
    let Some(metadata) = &record.metadata else {
        return false;
    };
    let metadata = metadata.node();
    if key == "organisation" {
        let named = |node: Option<Node<'_>>| {
            node.is_some_and(|node| {
                as_str(Some(node)).is_some()
                    || matches!(node.value(), Value::Map(_)) && as_str(node.get("name")).is_some()
            })
        };
        return named(metadata.get("organisation")) || named(metadata.get("organization"));
    }
    match metadata.get(key).map(Node::value) {
        None | Some(Value::Null) => false,
        Some(Value::Str(text)) => !text.trim().is_empty(),
        Some(Value::Seq(items)) => !items.is_empty(),
        Some(Value::Map(entries)) => !entries.is_empty(),
        Some(_) => true,
    }
}

/// The YAML keys the `metadata` block of the revision `schema` accepts, or
/// `None` when opentide does not know the revision.
fn schema_metadata_keys(schema: &str) -> Option<Vec<String>> {
    let revision = crate::validate::objects::revision_schema(schema)?;
    let metadata = revision.pointer("/properties/metadata")?;
    let resolved = match metadata.get("$ref").and_then(Json::as_str) {
        Some(reference) => {
            let name = reference.rsplit('/').next()?;
            revision.get("$defs")?.get(name)?
        }
        None => metadata,
    };
    let properties = resolved.get("properties")?.as_object()?;
    Some(properties.keys().cloned().collect())
}

// unproved(pending #5360)
fn metadata_findings<'r>(
    records: impl Iterator<Item = &'r Record>,
    required: &[String],
) -> Vec<Draft> {
    if required.is_empty() {
        return Vec::new();
    }
    let mut findings = Vec::new();
    for record in records {
        if record.parse_error.is_some() || record.name.is_none() {
            continue;
        }
        let accepted = record.schema.as_deref().and_then(schema_metadata_keys);
        let missing: Vec<&str> = required
            .iter()
            .filter(|key| accepted.as_ref().is_none_or(|keys| keys.contains(key)))
            .filter(|key| !has_metadata(record, key))
            .map(String::as_str)
            .collect();
        if missing.is_empty() {
            continue;
        }
        findings.push(Draft::new(
            record,
            format!("Recommended metadata missing: {}", missing.join(", ")),
            codes::METADATA,
            Some("metadata"),
            record.line_of("metadata"),
        ));
    }
    findings
}

/// The calendar day of `metadata.<key>` when it is a valid ISO 8601 date or
/// datetime (`YYYY-MM-DD`, as written: an offset is not applied), `None` when
/// the key is missing or the value is not one: the schema check reports those.
fn metadata_day(metadata: Node<'_>, key: &str) -> Option<String> {
    let text = as_str(metadata.get(key))?;
    checks::check_instant(&format!("metadata.{key}"), &text).ok()?;
    text.get(..10).map(str::to_owned)
}

/// One warning for each rule whose `metadata.reviewed` day is before its
/// `metadata.modified` day: the rule changed after its last review. Skipped
/// when either value is missing or is not a date.
// unproved(pending #5360)
fn reviewed_findings<'r>(records: impl Iterator<Item = &'r Record>) -> Vec<Draft> {
    let mut findings = Vec::new();
    for record in records {
        let (None, Some(metadata)) = (&record.parse_error, &record.metadata) else {
            continue;
        };
        // Only a schema whose metadata has `reviewed` (rule::1.1): a threat,
        // an objective or a rule::1.0 rule has none to compare.
        let accepted = record.schema.as_deref().and_then(schema_metadata_keys);
        if accepted.is_some_and(|keys| !keys.iter().any(|key| key == "reviewed")) {
            continue;
        }
        let (Some(reviewed), Some(modified)) = (
            metadata_day(metadata.node(), "reviewed"),
            metadata_day(metadata.node(), "modified"),
        ) else {
            continue;
        };
        // ISO dates sort as text.
        if reviewed >= modified {
            continue;
        }
        let mut draft = Draft::new(
            record,
            format!("metadata.reviewed ({reviewed}) is before metadata.modified ({modified})"),
            codes::REVIEWED_BEFORE_MODIFIED,
            Some("metadata"),
            record.key_lines.get("metadata").copied(),
        );
        draft.field_path = vec!["metadata".to_owned(), "reviewed".to_owned()];
        draft.help = Some("review the rule again, then update metadata.reviewed".to_owned());
        findings.push(draft);
    }
    findings
}

/// The mapping at the dotted `path` under `root` (`""` is `root`) and the key
/// that holds it, or `root`'s first key; `None` when there is none.
// unproved(library): the keys are looked up in saphyr-parser's tree
fn mapping_at<'n>(root: Node<'n>, path: &str) -> Option<(Node<'n>, Node<'n>)> {
    let Value::Map(entries) = root.value() else {
        return None;
    };
    let mut current = (root, entries.iter().next()?.key);
    for part in path.split('.').filter(|_| !path.is_empty()) {
        let entry = current.0.entry(part)?;
        current = (entry.value, entry.key);
    }
    matches!(current.0.value(), Value::Map(_)).then_some(current)
}

/// One note per field the templates ask for and validation does not require.
/// The fields are the catalog's
/// ([`opentide_schema::generate::catalog::recommended_fields`]), so lint
/// reports what the editor reports, with no engine. A field counts as missing
/// only inside a mapping the object has; an unknown schema is validate's.
#[derive(Default)]
struct RecommendedFields {
    /// Each schema's recommended fields, read from the catalog once a run.
    by_schema: std::collections::HashMap<String, Vec<String>>,
}

impl RecommendedFields {
    /// The notes on `record`, whose parsed mapping is `root`.
    // unproved(pending #5360)
    fn findings(&mut self, record: &Record, root: Node<'_>) -> Vec<Draft> {
        let mut findings = Vec::new();
        let (None, Some(schema)) = (&record.parse_error, &record.schema) else {
            return findings;
        };
        let fields = self
            .by_schema
            .entry(schema.clone())
            .or_insert_with(|| opentide_schema::generate::catalog::recommended_fields(schema));
        for path in fields.iter() {
            let (parent_path, key) = path.rsplit_once('.').unwrap_or(("", path.as_str()));
            let Some((parent, holder)) = mapping_at(root, parent_path) else {
                continue;
            };
            if parent.get(key).is_some() {
                continue;
            }
            let place = holder.start();
            let mut draft = Draft::new(
                record,
                format!("Recommended field missing: {path}"),
                codes::RECOMMENDED,
                None,
                Some(place.line() - 1),
            );
            draft.field_path = path.split('.').map(str::to_owned).collect();
            draft.line = Some(place.line());
            draft.column = Some(place.column());
            findings.push(draft);
        }
        findings
    }
}

// unproved(pending #5360)
fn placeholder_findings<'r>(records: impl Iterator<Item = &'r Record>) -> Vec<Draft> {
    let mut findings = Vec::new();
    for record in records {
        if record.parse_error.is_some() {
            continue;
        }
        for marked in &record.placeholders {
            let mut draft = Draft::new(
                record,
                format!(
                    "{} holds a placeholder value written by opentide new",
                    marked.label
                ),
                codes::PLACEHOLDER,
                None,
                Some(marked.line),
            );
            draft.help = Some(PLACEHOLDER_HELP.to_owned());
            draft.line = Some(marked.line + 1);
            draft.column = Some(marked.column);
            draft.end_column = Some(marked.end_column);
            findings.push(draft);
        }
    }
    findings
}

/// The stems of `records`' files. One that did not parse claims none, but is
/// one of the files they are made for.
fn stems_of(records: &[Record], filenames: &FilenameConfig) -> Stems {
    Stems::new(records.iter().map(|record| {
        let name = record.name.as_deref();
        Claim::new(
            &record.path,
            record.kind,
            name,
            record.uuid.as_deref(),
            filenames,
        )
    }))
}

fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root).map_or_else(|_| posix(path), posix)
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

// unproved(pending #5360)
fn filename_findings(
    fs: &dyn FileSystem,
    writer: Option<&dyn WriteFs>,
    judge: &Judge<'_>,
    root: &Path,
    records: &[Record],
    naming: &Naming<'_>,
    reported: Option<&Vec<PathBuf>>,
) -> Vec<Draft> {
    let (stems, filenames) = (naming.stems.as_ref(), naming.filenames);
    let mut findings = Vec::new();
    let reported_paths = reported.map(crate::paths::needles);
    for record in records {
        if reported_paths
            .as_deref()
            .is_some_and(|files| !crate::paths::any_is(files, &record.path))
        {
            continue;
        }
        let config = stems::for_kind(filenames, record.kind);
        if let Some(error) = &record.parse_error {
            findings.push(parse_error_draft(record, error));
            continue;
        }
        let mut current = record.path.clone();
        if record.name.is_none() {
            let what = if config.style == "slug" { " slug" } else { "" };
            findings.push(Draft::new(
                record,
                format!("Object has no name; cannot check filename{what}"),
                codes::NAME,
                Some("name"),
                record.line_of("name"),
            ));
        } else if let Some(expected) = stems.expected(&record.path)
            && expected != object_stem(&record.path)
        {
            let writer = writer.filter(|_| judge.renames(record));
            let (draft, renamed) = mismatch_draft(fs, writer, root, record, config, expected);
            if let Some(renamed) = renamed {
                current = renamed;
            }
            findings.push(draft);
        }
        if let Some(draft) = pattern_draft(record, config, &current) {
            findings.push(draft);
        }
    }
    findings
}

/// The finding for an object file that did not parse.
// unproved(pending #5360)
fn parse_error_draft(record: &Record, error: &str) -> Draft {
    let mut draft = Draft::new(
        record,
        format!("Could not parse object YAML: {error}"),
        codes::PARSE,
        None,
        None,
    );
    if let Some((line, column)) = record.parse_position {
        draft.line = Some(line);
        draft.column = Some(column);
    }
    draft
}

/// The finding for a file whose name is not the one expected (`expected`),
/// and the path `--fix` renamed it to, when it did.
// unproved(pending #5360)
fn mismatch_draft(
    fs: &dyn FileSystem,
    writer: Option<&dyn WriteFs>,
    root: &Path,
    record: &Record,
    config: &FilenameConfig,
    expected: &str,
) -> (Draft, Option<PathBuf>) {
    use opentide_schema::vocab::quote;
    // The suffix stays whole: `x.debug.yaml` becomes `B.debug.yaml`.
    let dest = with_object_stem(&record.path, expected);
    let message = if config.style == "slug" {
        format!(
            "Filename {} does not match slugify(name)={}",
            quote(&file_name(&record.path)),
            quote(expected)
        )
    } else {
        format!(
            "Filename {} does not match name: expected {}",
            quote(&file_name(&record.path)),
            quote(expected)
        )
    };
    let dest_relative = relative(root, &dest);
    let mut draft = Draft::new(
        record,
        message,
        codes::FILENAME,
        None,
        record.line_of("name"),
    );
    let mut renamed = None;
    if let Some(writer) = writer {
        if fs.kind(&dest).is_ok() && !case_only_rename(writer, &record.path, &dest) {
            draft.fixed = Some(false);
            draft.message = format!(
                "{}; --fix skipped because {dest_relative} exists",
                draft.message
            );
        } else if writer.rename_file(&record.path, &dest).is_ok() {
            draft.fixed = Some(true);
            draft.from = Some(record.relative.clone());
            draft.path.clone_from(&dest_relative);
            renamed = Some(dest);
        } else {
            draft.fixed = Some(false);
        }
    }
    draft.expected = Some(dest_relative);
    (draft, renamed)
}

/// The finding for a file name (`current`) that the configured pattern does
/// not match.
// unproved(pending #5360)
fn pattern_draft(record: &Record, config: &FilenameConfig, current: &Path) -> Option<Draft> {
    use opentide_schema::vocab::quote;
    let pattern = config.regex.as_ref()?;
    if pattern.is_match(&object_stem(current)) {
        return None;
    }
    let mut draft = Draft::new(
        record,
        format!(
            "Filename {} does not match the configured filename pattern",
            quote(&file_name(current))
        ),
        codes::FILENAME_PATTERN,
        None,
        record.line_of("name"),
    );
    draft.help = Some(format!(
        "rename the file so its name matches the pattern {}",
        config.pattern.as_deref().unwrap_or_default()
    ));
    Some(draft)
}

/// Points earlier findings at the path `--fix` just renamed their file to.
// unproved(pending #5360)
fn rewrite_renamed_paths(findings: &mut [Draft], engine: &mut [LintFinding], root: &Path) {
    let renamed: Vec<(String, String)> = findings
        .iter()
        .filter(|draft| draft.fixed())
        .filter_map(|draft| Some((draft.from.clone()?, draft.path.clone())))
        .collect();
    let now = |path: &str| renamed.iter().find(|(from, _)| from == path);
    for draft in findings {
        if let Some((_, to)) = now(&draft.path) {
            draft.path.clone_from(to);
        }
    }
    for finding in engine {
        if let Some((_, to)) = now(&finding.entry.path) {
            finding.entry.path.clone_from(to);
            finding.diagnostic.path = Some(to.clone());
            finding.diagnostic.file_path = Some(root.join(to));
        }
    }
}

/// One YAML file in a subfolder of an object folder.
// unproved(pending #5360)
fn nested_finding(root: &Path, folders: &[ObjectFolder], record: &Record) -> Draft {
    // The innermost, where one object folder lies in another.
    let folder = folders
        .iter()
        .map(|folder| folder.path.as_path())
        .filter(|folder| record.path.starts_with(folder))
        .max_by_key(|folder| folder.components().count())
        .map(|folder| shown_folder(root, folder))
        .unwrap_or_default();
    let relative = &record.relative;
    let message = format!(
        "{relative} is in a subfolder of {folder} and is not an object instance: it is not \
         indexed, validated, shared, documented or deployed (opentide reads only files \
         directly in {folder}; see {NESTED_OBJECTS_ISSUE})"
    );
    let line = record.key_lines.values().next().copied();
    Draft {
        uuid: None,
        ..Draft::new(record, message, codes::NESTED, None, line)
    }
}

fn plural(count: usize, noun: &str) -> String {
    crate::fix::plural(count, noun)
}

/// `root` as `validate` shows it: `./` or `./sub` from inside, `..` above,
/// absolute elsewhere.
fn shown(root: &Path, cwd: &Path) -> String {
    if root == cwd {
        return "./".to_owned();
    }
    if let Ok(rest) = root.strip_prefix(cwd) {
        return format!("./{}", posix(rest));
    }
    if let Ok(rest) = cwd.strip_prefix(root) {
        let up = rest.components().count();
        return format!("{}/", vec![".."; up].join("/"));
    }
    posix(root)
}

/// `3 files clean` or `3 findings in 2 files · 1 warning, 2 notes · 1 fixed`.
// unproved(pending #5360)
fn outcome_line(
    left: &[&LintFinding],
    files: usize,
    (fixed, allowed): (usize, usize),
    root: &Path,
    cwd: &Path,
) -> String {
    let sep = " · ";
    let mut done = String::new();
    for (count, what) in [(fixed, "fixed"), (allowed, "allowed")] {
        if count > 0 {
            done.push_str(&format!("{sep}{count} {what}"));
        }
    }
    if left.is_empty() {
        if files == 0 {
            return format!(
                "Catalogue lint passed, but found no object files under {}",
                shown(root, cwd)
            );
        }
        return format!("{} clean{done}", plural(files, "file"));
    }
    let touched: std::collections::BTreeSet<&str> = left.iter().map(|f| f.path()).collect();
    let noun = if left.iter().all(|f| f.severity() == "info") {
        "note"
    } else {
        "finding"
    };
    let mut line = format!(
        "{} in {}",
        plural(left.len(), noun),
        plural(touched.len(), "file")
    );
    let kinds: Vec<String> = [
        ("error", "error"),
        ("warning", "warning"),
        ("advisory", "advisory"),
        ("info", "note"),
    ]
    .iter()
    .filter_map(|(severity, noun)| {
        let count = left.iter().filter(|f| f.severity() == *severity).count();
        (count > 0).then(|| match *severity {
            "advisory" if count > 1 => format!("{count} advisories"),
            _ => plural(count, noun),
        })
    })
    .collect();
    if kinds.len() > 1 {
        line.push_str(sep);
        line.push_str(&kinds.join(", "));
    }
    line + &done
}

/// What `--fix` would do: rename files, replace techniques, or both.
// unproved(no-promise): the wording of a next step
fn fixes_text(renamable: usize, replaceable: usize) -> String {
    let mut parts = Vec::new();
    if renamable > 0 {
        parts.push(format!(
            "rename {} to match their names",
            plural(renamable, "file")
        ));
    }
    if replaceable > 0 {
        parts.push(format!(
            "replace {}",
            plural(replaceable, "removed technique")
        ));
    }
    parts.join(", ")
}

// unproved(pending #5360)
fn report(
    fs: &dyn FileSystem,
    target: &Path,
    checks: Vec<LintCheck>,
    Settled { findings, allowed }: Settled,
    scope: Option<Narrowed>,
    linted: usize,
    options: &LintOptions<'_>,
) -> LintReport {
    let left: Vec<&LintFinding> = findings.iter().filter(|f| !f.is_fixed()).collect();
    // An advisory and a note never fail a run, `--strict` or not ([`fails`]).
    let levels: Vec<Level> = left
        .iter()
        .filter_map(|f| Level::parse(f.severity()))
        .collect();
    let status = if fails(&levels, options.strict) {
        LintStatus::Failed
    } else if !left.is_empty() {
        LintStatus::Issues
    } else {
        LintStatus::Completed
    };
    // One `--fix` has just failed on is not offered again.
    let replaceable = findings
        .iter()
        .filter(|f| has_edit(f) && f.entry.fixed.is_none())
        .count();
    let renamable = findings
        .iter()
        .filter(|f| f.entry.expected.as_deref().is_some_and(|e| !e.is_empty()) && !f.is_fixed())
        .count();
    let fixed = findings.iter().filter(|f| f.is_fixed()).count();
    let count = |severity: &str| left.iter().filter(|f| f.severity() == severity).count();
    let summary = LintSummary {
        files: linted,
        findings: left.len(),
        errors: count("error"),
        warnings: count("warning"),
        advisories: count("advisory"),
        notes: count("info"),
        fixed,
        allowed: allowed.len(),
    };
    let cwd = fs.resolve(&options.cwd);
    let mut outcome = outcome_line(&left, linted, (fixed, allowed.len()), target, &cwd);
    let mut warnings = Vec::new();
    let mut scope_label = None;
    let mut flags = Vec::new();
    if let Some(scope) = &scope {
        scope_label = Some(scope.label);
        flags.clone_from(&scope.flags);
        warnings.extend(scope.warning.clone());
        if linted == 0 && left.is_empty() {
            outcome = if scope.label == "changed" {
                "No changed object file to lint".to_owned()
            } else {
                "No object file to lint".to_owned()
            };
        }
    }
    let outcome_ok = status != LintStatus::Failed
        && !left.is_empty()
        && left.iter().all(|f| f.severity() == "info");
    let mut next_actions = Vec::new();
    if linted == 0 && scope.is_none() && !crate::root::is_workspace_root(fs, target) {
        next_actions = vec![NextAction {
            command: "opentide setup".to_owned(),
            reason: "no workspace here: create one".to_owned(),
        }];
    }
    if renamable + replaceable > 0 {
        let narrowed = if flags.is_empty() {
            String::new()
        } else {
            format!(
                " {}",
                opentide_core::text::shell_line(flags.iter().map(String::as_str))
            )
        };
        next_actions = vec![NextAction {
            command: format!("opentide lint --fix{narrowed}"),
            reason: fixes_text(renamable, replaceable),
        }];
    }
    LintReport {
        path: target.to_path_buf(),
        checks,
        message: if findings.is_empty() {
            "Catalogue lint passed".to_owned()
        } else {
            "Catalogue lint found issues".to_owned()
        },
        findings,
        allowed,
        skipped: Vec::new(),
        fixed,
        status,
        exit_code: i32::from(status == LintStatus::Failed),
        failure_code: (status == LintStatus::Failed).then_some("issues_found"),
        summary: Some(summary),
        outcome: Some(outcome),
        outcome_ok,
        scope: scope_label,
        unmatched: Vec::new(),
        warnings,
        next_actions,
    }
}

impl crate::Workspace {
    /// The object in the file at `path`, whose parse the index holds, has
    /// another name and is otherwise the object it was: returns the files
    /// whose expected stem that changes, which `filename_mismatch` reads.
    /// `None` when that cannot be told: no run assigned the stems since they
    /// were forgotten.
    pub(crate) fn restemmed(&self, path: &Path, name: Option<Node<'_>>) -> Option<Vec<PathBuf>> {
        self.lint_records
            .rename(path, filed_name(name).as_deref())
            .or_else(|| (!self.checks_filenames()).then(Vec::new))
    }

    /// Whether `lint.toml` has the editor check file names.
    // unproved(pending #5360)
    fn checks_filenames(&self) -> bool {
        let config = self.configuration().resolved.lint_config();
        config.is_ok_and(|config| enabled_checks(&config).contains(&LintCheck::Filenames))
    }

    /// [`lint_file`] on each of `files`, or on every object file for
    /// `None`, with this workspace's resolved `lint.toml`, in one run that
    /// reads the object files from this workspace's parse: what the language
    /// server reports for its open documents, and for every file when a
    /// client pulls the workspace's diagnostics. A `lint.toml` opentide
    /// cannot use gives none (`lint` refuses to run).
    ///
    /// `reach` says where a rule deploys, as [`LintOptions::reach`] does.
    // unproved(pending #5360)
    pub fn editor_lint(
        &self,
        files: Option<&[PathBuf]>,
        reach: Option<&dyn TenantReach>,
    ) -> Vec<LintFinding> {
        let Ok(config) = self.configuration().resolved.lint_config() else {
            return Vec::new();
        };
        // The files as the index names them: a symbolic link is named by its
        // link, and a file asked for by what it resolves to.
        let selected = files.map(|files| {
            let mut named: Vec<PathBuf> = Vec::with_capacity(files.len());
            for file in files {
                // The file's own name before a link's: the findings are the
                // file's once (#2315).
                let found = self.parse_of(file).map(|(name, _)| name).or_else(|| {
                    // No link, no file named by one.
                    if self.links().is_empty() {
                        return None;
                    }
                    let sources = self.index().sources.iter();
                    sources
                        .map(|source| &source.path)
                        .find(|path| self.links().get(*path) == Some(file))
                });
                // A file the workspace holds no object of (an unsaved buffer)
                // is left as asked: the run refuses it, as before.
                named.push(found.unwrap_or(file).clone());
            }
            named
        });
        // The files this run lints: those asked for, else every one.
        let linted: std::collections::HashSet<&PathBuf> = match &selected {
            Some(named) => named.iter().collect(),
            None => self
                .index()
                .sources
                .iter()
                .map(|source| &source.path)
                .collect(),
        };
        let mut findings = editor_findings(
            self.fs().as_ref(),
            &Tree::of(self),
            &config,
            Asked {
                files: selected.clone(),
                named: true,
                reach,
            },
            Parses(Some(self)),
            Some(&self.lint_records),
        );
        // A link and the file it names are one file: when the run lints the
        // file under its own name, the findings of the link are not its
        // own (#2315). A link that leads to itself (to nothing, or in a
        // loop) names no other file, and its findings are its own.
        findings.retain(|finding| {
            let Some(path) = finding.diagnostic.file_path.as_ref() else {
                return true;
            };
            self.links()
                .get(path)
                .is_none_or(|target| target == path || !linted.contains(target))
        });
        findings
    }

    /// [`lint_file`] with this workspace's `lint.toml` and object folders,
    /// each file read from the disk and not from this workspace's parse: what
    /// [`Self::editor_lint`] is held to.
    pub fn lint_file(
        &self,
        config: &LintConfig,
        file: &Path,
        reach: Option<&dyn TenantReach>,
    ) -> Vec<LintFinding> {
        editor_findings(
            self.fs().as_ref(),
            &Tree::of(self),
            config,
            Asked {
                files: Some(vec![file.to_path_buf()]),
                named: false,
                reach,
            },
            Parses::new(),
            None,
        )
    }

    /// Whether `file` is one `lint` reads: a file directly in one of the
    /// object folders `paths.toml` sets.
    pub fn is_lint_candidate(&self, file: &Path) -> bool {
        folder_of(&Tree::of(self).folders, file).is_some()
    }

    /// `lint` on this workspace, with its resolved `lint.toml`, reading every
    /// file as it is on the disk now. A `lint.toml` opentide cannot use
    /// refuses the run (exit 2) with the key it names.
    pub fn lint(&self, writer: Option<&dyn WriteFs>, options: &LintOptions<'_>) -> LintReport {
        self.lint_reading(writer, options, Parses::new())
    }

    /// [`Workspace::lint`](Self::lint) for a caller that has just opened this
    /// workspace: a file its index parsed is not read and parsed again.
    pub fn lint_just_opened(
        &self,
        writer: Option<&dyn WriteFs>,
        options: &LintOptions<'_>,
    ) -> LintReport {
        self.lint_reading(writer, options, Parses(Some(self)))
    }

    // unproved(pending #5360)
    fn lint_reading(
        &self,
        writer: Option<&dyn WriteFs>,
        options: &LintOptions<'_>,
        parses: Parses<'_>,
    ) -> LintReport {
        let root = self.root().to_path_buf();
        match self.configuration().resolved.lint_config() {
            Ok(config) => lint_with(
                self.fs().as_ref(),
                writer,
                &Tree::of(self),
                &config,
                options,
                parses,
                None,
            ),
            Err(error) => {
                let mut report = LintReport::refused(
                    &self.fs().resolve(&root),
                    options.checks.clone(),
                    error.to_string(),
                    2,
                );
                report.failure_code = Some(error.code);
                report
            }
        }
    }
}

#[cfg(test)]
mod multi_byte_tests {
    use super::*;

    /// The marked values' columns (from 1) count code points of multi-byte
    /// text.
    #[test]
    fn placeholder_columns_count_code_points() {
        let text = "é😀: x # opentide:placeholder\nname: é😀 # opentide:placeholder\ndescription: | # opentide:placeholder\n  é\nlist:\n  - 😀é # opentide:placeholder\n é😀 # opentide:placeholder\n";
        let marked: Vec<(usize, String, usize, usize)> = placeholder_lines(text)
            .into_iter()
            .map(|m| (m.line, m.label, m.column, m.end_column))
            .collect();
        assert_eq!(
            marked,
            [
                (0, "value".to_owned(), 1, 6),
                (1, "name".to_owned(), 7, 9),
                (2, "description".to_owned(), 1, 12),
                (5, "list[0]".to_owned(), 5, 7),
                (6, "value".to_owned(), 2, 4),
            ]
        );
    }

    #[test]
    fn a_list_item_is_counted_among_its_own_lists_items_only() {
        let text = "surface:\n  - a\n  - - b\n    - c\n\n  # note\n  - d  # opentide:placeholder\ndescription: |\n  some text  # opentide:placeholder\n  # opentide:placeholder\n";
        let marked: Vec<(usize, String, usize, usize)> = placeholder_lines(text)
            .into_iter()
            .map(|m| (m.line, m.label, m.column, m.end_column))
            .collect();
        // #1614: a blank line and a comment are passed over, and a nested
        // list's items are not the outer list's; a line of text is marked
        // from its first character, and a marker alone on its line marks one
        // column.
        assert_eq!(
            marked,
            [
                (6, "surface[2]".to_owned(), 5, 6),
                (8, "value".to_owned(), 3, 12),
                (9, "value".to_owned(), 1, 2),
            ]
        );
    }
}

#[cfg(test)]
mod address_tests {
    use super::*;

    #[test]
    fn help_holds_the_address_of_the_lints_page_once() {
        let address = "https://opentide.org/docs/cli/lint-rules/filename_mismatch/";
        let of = |help: Option<&str>| with_address("filename_mismatch", help.map(str::to_owned));
        assert_eq!(of(None).as_deref(), Some(address));
        assert_eq!(of(Some("")).as_deref(), Some(address));
        assert_eq!(of(Some(address)).as_deref(), Some(address));
        assert_eq!(
            of(Some("rename it")),
            Some(format!("rename it ({address})"))
        );
        // A code without a page of its own keeps the help it had.
        assert_eq!(with_address("vocab_unknown", None), None);
        assert_eq!(
            with_address("vocab_unknown", Some("fix it".to_owned())).as_deref(),
            Some("fix it")
        );
    }
}

#[cfg(test)]
mod shown_tests {
    use super::*;

    #[test]
    fn the_root_is_shown_from_the_working_directory() {
        // #1614: the same folder, one below, two above, and elsewhere.
        for (root, cwd, expected) in [
            ("/ws", "/ws", "./"),
            ("/ws/sub", "/ws", "./sub"),
            ("/ws", "/ws/a/b", "../../"),
            ("/ws", "/other", "/ws"),
        ] {
            assert_eq!(
                shown(Path::new(root), Path::new(cwd)),
                expected,
                "{root} {cwd}"
            );
        }
    }
}

#[cfg(test)]
mod retention_tests {
    use super::*;

    /// A record outlives its document (#1595): its metadata is a copy of
    /// its own, not a handle that would keep the whole parse alive after
    /// `root` and `document` are dropped.
    #[test]
    fn a_records_metadata_does_not_hold_its_document() {
        let text = "name: Rule\nmetadata:\n  uuid: x\n  reviewed: 2026-01-02\nbody: [1, 2, 3]\n";
        let document = std::sync::Arc::new(node::load(text).unwrap());
        let record = read_parsed(Record::default(), &document);
        let kept = record.metadata.as_ref().unwrap().node();
        let read = document.root_node().unwrap().get("metadata").unwrap();
        assert_eq!(kept, read);
        assert!(!kept.is_same(read));
    }
}
