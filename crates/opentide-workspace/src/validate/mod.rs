//! `validate` (UC-2.2, #817): every check over a loaded [`Workspace`],
//! reported as [`Diagnostic`]s, the one finding type the CLI, the SDK, MCP
//! and the language server share.
//!
//! | Check | Codes |
//! | --- | --- |
//! | `id-uniqueness` | `duplicate_id` |
//! | `uuid-format` | `invalid_uuid` |
//! | `schema` | `schema_validation`, `schema_missing`, `yaml_parse`, `missing_uuid`, `invalid_ref`, `vocab_unknown`, `config_enum_unknown`, `chaining_relation_unknown`, `external_id_in_rule`, `carbon_black_report_removed`, `carbon_black_report_collision`, `carbon_black_tenant_watchlist_shared`, `bitdefender_name_duplicate`, `exabeam_name_duplicate`, `google_secops_name_duplicate`, `deployment_state_*`, `modifier_invalid_block`, the `exclusion_*` errors (warnings `exclusion_field_unknown`, `exclusion_expiring`, `exclusion_expired`, `exclusion_unused`), every platform model's constraint code (`opentide_schema::objects::platform::constraint_codes`), and the compile check's codes below; warnings `deprecated_field`, `chaining_relation_deprecated`, `platform_not_enabled` |
//! | `configuration` | `missing_field`, `unknown_key`, `schema_validation`, `promotion_target_unknown`, `tenant_duplicate_name`, `tenant_name_padded`, `exclusions.toml`'s `exclusion_invalid`, `exclusion_targets`, `exclusion_duplicate`, `exclusion_missing_expiry`, `exclusion_field`, `modifier_legacy_syntax`, `modifier_invalid`, `backtest.toml`'s `backtest_unknown_key`, `backtest_invalid_value`, `backtest_missing_key`, `backtest_empty_conditions`, `backtest_duplicate_name`, `backtest_exception_incomplete`, `backtest_exception_too_long`, and, from the host's [`CompileCheck::backtest`], `backtest_unknown_selector`, `backtest_peak_below_mean`, `backtest_exception_overlap`; `lint.toml`'s `lint_unknown_key`, `lint_invalid_value`, `lint_unknown_code`, `lint_unknown_selector`, `lint_missing_key`, `lint_empty_conditions`, `lint_duplicate_name`, `lint_code_twice`; warnings `lint_code_without_effect`, `asset_unknown`, `backtest_exception_expired`, `backtest_exception_stale` |
//! | `sharing-config` | `sharing.toml`'s codes |
//! | `queries` | the query engines' codes, from the host's [`QueryCheck`] (UC-2.5, #820) |
//! | `schema`, once nothing else failed (the codes are the check's own) | `compile_missing_field`, `compile_invalid_value`, `compile_empty_block`, `compile_invalid_rule`, `compile_failed`, from the host's [`CompileCheck`] |
//! | every run | `nested_object_file` (warning), `scope_no_match`, `file_not_found` |
//!
//! The online part of `cve` asks the host's [`CveCheck`] (UC-4.4, #834);
//! without one it reports nothing. The compile check (#660; UC-2.2, #817)
//! compiles each rule a deploy would compile with the platforms' offline
//! compilers, which sit above this crate (`opentide-compile`'s
//! `validate::Compilers`): the host passes them as [`Options::compile_check`];
//! without them it reports nothing.

pub mod annotate;
pub mod backtest;
pub mod exclusions;
pub mod lifetime;
pub mod modified;
pub(crate) mod names;
pub mod objects;
pub mod scope;
pub mod states;
mod table;
mod verdict;

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_schema::configuration::{self, Finding};
use opentide_schema::node::Document;
use opentide_schema::tree::{Node, Value};
use rayon::prelude::*;
use serde::Serialize;

use crate::diagnostic::{ContextValue, Diagnostic, Severity};
use crate::fs::FileSystem;
use crate::index::Index;
use crate::workspace::Workspace;
pub use lifetime::{BaseRevision, Committed, ReadBase};
use names::NameGroups;
use objects::{Graph, ObjectChecks, Subject};
pub use scope::{Scope, Selection};
use vstd::prelude::*;

/// One check `validate` can run (`ValidateCheck`).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Check {
    /// `id-uniqueness`.
    IdUniqueness,
    /// `uuid-format`.
    UuidFormat,
    /// `schema`.
    Schema,
    /// `cve`.
    Cve,
    /// `sharing-config`.
    SharingConfig,
    /// `configuration`.
    Configuration,
    /// `queries`.
    Queries,
}

impl Check {
    /// Every check, in the order `--check` lists them.
    pub const ALL: [Self; 7] = [
        Self::IdUniqueness,
        Self::UuidFormat,
        Self::Schema,
        Self::Cve,
        Self::SharingConfig,
        Self::Configuration,
        Self::Queries,
    ];

    /// The default checks, in the order `checks` lists them.
    pub const DEFAULT: [Self; 5] = [
        Self::IdUniqueness,
        Self::UuidFormat,
        Self::Schema,
        Self::Configuration,
        Self::Queries,
    ];

    /// The name `--check` takes.
    pub const fn name(self) -> &'static str {
        match self {
            Self::IdUniqueness => "id-uniqueness",
            Self::UuidFormat => "uuid-format",
            Self::Schema => "schema",
            Self::Cve => "cve",
            Self::SharingConfig => "sharing-config",
            Self::Configuration => "configuration",
            Self::Queries => "queries",
        }
    }

    /// The check `name` names.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|check| check.name() == name)
    }

    /// The codes of the findings that fail this check's status.
    fn issue_codes(self) -> &'static [&'static str] {
        match self {
            Self::IdUniqueness => &["duplicate_id"],
            Self::UuidFormat => &["invalid_uuid"],
            Self::Schema => &[
                "schema_validation",
                "schema_missing",
                "yaml_parse",
                "missing_uuid",
                "yara_signature_alias",
                "yaral_section_alias",
                "invalid_ref",
                "vocab_unknown",
                "config_enum_unknown",
                "chaining_relation_unknown",
                "external_id_in_rule",
                "external_id_shape",
                codes::EXCLUSION_INVALID,
                codes::EXCLUSION_DUPLICATE,
                codes::EXCLUSION_UNKNOWN_TENANT,
                codes::EXCLUSION_UNSUPPORTED,
                codes::EXCLUSION_NOT_A_FILTER,
                codes::EXCLUSION_OPERATOR_UNSUPPORTED,
                codes::EXCLUSION_LET,
                codes::EXCLUSION_QUERY,
                codes::EXCLUSION_MISSING_EXPIRY,
                codes::EXCLUSION_LIFETIME,
                "binding_requires_1_1",
                "search_language",
                "self_signal",
                "duplicate_signal",
                "signal_tlp",
                opentide_schema::objects::platform::carbon_black::REPORT_REMOVED,
                opentide_schema::objects::platform::carbon_black::REPORT_COLLISION,
                opentide_schema::objects::platform::carbon_black::TENANT_WATCHLIST_SHARED,
                opentide_schema::objects::platform::bitdefender::names::NAME_DUPLICATE,
                "exabeam_name_duplicate",
                "google_secops_name_duplicate",
                "deployment_state_uuid_mismatch",
                "deployment_state_platform",
                "deployment_state_shape",
                modified::CODE,
                // The compile check's, which the `schema` check runs once
                // nothing else failed (#1909).
                "compile_missing_field",
                "compile_invalid_value",
                "compile_empty_block",
                "compile_invalid_rule",
                "compile_failed",
            ],
            Self::Cve => &["invalid_cve"],
            Self::Queries => &[
                "engine_unavailable",
                // A file that does not load: its queries are not checked.
                "yaml_parse",
                "missing_uuid",
                "scope_no_match",
                "file_not_found",
            ],
            Self::SharingConfig => &[
                "missing_field",
                "duplicate_name",
                "name_invalid",
                "unknown_key",
                "max_tlp_unknown",
                "organisation_uuid_invalid",
                "object_type_unknown",
                "sharing_directory",
                "config_parse",
                "url_invalid",
                "invalid_value",
                "rule_status_unknown",
            ],
            Self::Configuration => &[
                "missing_field",
                "unknown_key",
                "schema_validation",
                "promotion_target_unknown",
                // What `exclusions.toml` gets wrong on its own.
                codes::EXCLUSION_INVALID,
                codes::EXCLUSION_TARGETS,
                codes::EXCLUSION_DUPLICATE,
                codes::EXCLUSION_MISSING_EXPIRY,
                codes::EXCLUSION_FIELD,
                "modifier_legacy_syntax",
                "modifier_invalid",
                // A `[[modifiers]]` entry of `platforms/carbon_black_cloud.toml`
                // that writes the block's removed `report` (#3619).
                opentide_schema::objects::platform::carbon_black::REPORT_REMOVED,
                "config_parse",
                "retired_configuration_file",
                // The `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`,
                // read by `sysdig_falco::read`, and 1.3.0's file of them.
                "sysdig_falco_config",
                "sysdig_falco_tenant",
                "sysdig_falco_duplicate",
                "falco_definition_name",
                "falco_append_condition",
                "falco_definition_cycle",
                "sysdig_falco_file_moved",
                // The `[[macros]]` of `platforms/splunk.toml`, read by
                // `splunk_macros::read`.
                "splunk_macro_config",
                "splunk_macro_tenant",
                "splunk_macro_name",
                "splunk_macro_args",
                "splunk_macro_duplicate",
                "splunk_macro_cycle",
                // `drift.toml`, read by the host's [`DriftPolicyCheck`].
                DRIFT_POLICY_INVALID,
            ],
        }
    }
}

/// Every code a `validate` finding can carry (`VALIDATION_CODES`): each
/// check's issue and warning codes, `scope_no_match`, `file_not_found`,
/// `nested_object_file` and the [`STRICT_EXEMPT_WARNINGS`], sorted. The
/// engine's own query codes are not here.
pub const VALIDATION_CODES: &[&str] = &[
    "api_key_literal",
    "asset_unknown",
    "binding_requires_1_1",
    "bitdefender_name_duplicate",
    "carbon_black_report_collision",
    "carbon_black_report_removed",
    "carbon_black_tenant_watchlist_shared",
    "chaining_relation_deprecated",
    "chaining_relation_unknown",
    "compile_empty_block",
    "compile_failed",
    "compile_invalid_rule",
    "compile_invalid_value",
    "compile_missing_field",
    "config_enum_unknown",
    "config_parse",
    "cve_lookup_unavailable",
    "deployment_state_platform",
    "deployment_state_shape",
    "deployment_state_uuid_mismatch",
    "deprecated_field",
    "drift_policy_invalid",
    "duplicate_id",
    "duplicate_name",
    "duplicate_signal",
    "engine_unavailable",
    "exabeam_name_duplicate",
    "exclusion_duplicate",
    "exclusion_expired",
    "exclusion_expiring",
    "exclusion_field",
    "exclusion_field_unknown",
    "exclusion_invalid",
    "exclusion_let",
    "exclusion_lifetime",
    "exclusion_missing_expiry",
    "exclusion_not_a_filter",
    "exclusion_operator_unsupported",
    "exclusion_query",
    "exclusion_targets",
    "exclusion_unknown_tenant",
    "exclusion_unsupported",
    "exclusion_unused",
    "external_id_in_rule",
    "external_id_shape",
    "falco_append_condition",
    "falco_definition_cycle",
    "falco_definition_name",
    "file_not_found",
    "google_secops_name_duplicate",
    "invalid_cve",
    "invalid_ref",
    "invalid_uuid",
    "invalid_value",
    "lint_code_twice",
    "lint_code_without_effect",
    "lint_duplicate_name",
    "lint_empty_conditions",
    "lint_invalid_value",
    "lint_missing_key",
    "lint_unknown_code",
    "lint_unknown_key",
    "lint_unknown_selector",
    "max_tlp_unknown",
    "microsoft_defender_impacted_asset_identifier",
    "missing_field",
    "missing_uuid",
    "modifier_invalid",
    "modifier_invalid_block",
    "modifier_legacy_syntax",
    "name_invalid",
    "nested_object_file",
    "not_a_configuration_file",
    "object_type_unknown",
    "organisation_uuid_invalid",
    "platform_not_enabled",
    "promotion_target_unknown",
    "retired_configuration_file",
    "rule_status_unknown",
    "schema_missing",
    "schema_validation",
    "scope_no_match",
    "search_language",
    "self_signal",
    "sharing_directory",
    "signal_entry_mixed",
    "signal_tlp",
    "splunk_macro_args",
    "splunk_macro_config",
    "splunk_macro_cycle",
    "splunk_macro_duplicate",
    "splunk_macro_name",
    "splunk_macro_tenant",
    "sysdig_falco_config",
    "sysdig_falco_duplicate",
    "sysdig_falco_file_moved",
    "sysdig_falco_tenant",
    "unknown_connector",
    "unknown_key",
    "url_invalid",
    "vocab_unknown",
    "yaml_parse",
    "yara_signature_alias",
    "yaral_section_alias",
];

/// `--queries`: how the queries check reports a query the engine rejects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[non_exhaustive]
pub enum QueriesMode {
    /// As an error (the default).
    #[default]
    Error,
    /// As a warning: the run passes unless `--strict`.
    Warn,
    /// Not checked.
    Off,
}

impl QueriesMode {
    /// The mode as `--queries` takes it: `error`, `warn` or `off`.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warn => "warn",
            Self::Off => "off",
        }
    }
}

/// An object whose queries the queries check reads.
#[derive(Debug, Clone)]
pub struct QueryObject {
    /// Its file.
    pub path: PathBuf,
    /// Its UUID.
    pub uuid: String,
    /// Its family.
    pub family: String,
    /// Its document, as the index read it: the queries check reads the tree
    /// the object's other checks read, not its text again (#4806).
    pub document: Arc<Document>,
}

/// What the queries check found.
#[derive(Debug, Clone, Default)]
pub struct QueryFindings {
    /// Errors (warnings under `--queries warn`), each placed by the engine
    /// (`line` set) and with `context.source` `engine`.
    pub errors: Vec<Diagnostic>,
    /// Warnings.
    pub warnings: Vec<Diagnostic>,
    /// How many queries were checked.
    pub queries: usize,
}

/// The offline query analysis, which the host supplies: the query engines
/// sit above this crate (`opentide-cli`'s `queries::EngineQueries`, UC-2.5,
/// #820).
pub trait QueryCheck: Sync {
    /// The findings of every query `objects` carry, in `ws` (its root, its
    /// configuration files): errors placed by the engine (`line` set), as
    /// warnings when `as_warnings`. The objects are the check's own: one
    /// that drops each when it has read it frees a releasing run's trees
    /// ([`Workspace::validate_releasing`]) as it goes.
    fn check(&self, ws: &Workspace, objects: Vec<QueryObject>, as_warnings: bool) -> QueryFindings;
}

/// What Vulnerability-Lookup answered for one identifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CveLookup {
    /// It knows the identifier.
    Found,
    /// It does not.
    NotFound,
    /// It could not be asked: why.
    Unavailable(String),
}

/// The online CVE lookup, which the host supplies: the HTTP client sits
/// above this crate (`opentide-connectors`' `vulnerability`, UC-4.4, #834).
pub trait CveCheck: Sync {
    /// `text` as a canonical identifier (`CVE-2024-3094`), empty when blank.
    fn canonical(&self, text: &str) -> String;

    /// Whether Vulnerability-Lookup knows `id`, which threat `threat` names.
    fn lookup(&self, threat: &str, id: &str) -> CveLookup;
}

/// A rule the compile check reads.
#[derive(Debug, Clone, Copy)]
pub struct CompileRule<'a> {
    /// Its file.
    pub path: &'a Path,
    /// Its document's root mapping.
    pub root: Node<'a>,
}

/// A rule a platform's offline compiler refuses: the
/// compiler's code, reason and hint, and the key at fault.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileFailure {
    /// The platform (`sentinel`).
    pub platform: String,
    /// `compile_missing_field`, `compile_invalid_value`, `compile_empty_block`,
    /// `compile_invalid_rule` or `compile_failed`.
    pub code: String,
    /// The reason, in the reader's words.
    pub message: String,
    /// What to do, when known.
    pub hint: Option<String>,
    /// The key at fault, from the rule's root; empty when the compiler names
    /// none (the finding is then the platform's block).
    pub field_path: Vec<String>,
}

/// The compile check (#660), which the host supplies: the platform compilers
/// sit above this crate (`opentide-compile`'s `validate::Compilers`, UC-2.2,
/// #817). What a deploy would compile must compile.
pub trait CompileCheck: Sync {
    /// For each of `rules`, in order, every platform of `enabled` with an
    /// offline compiler whose block's status deploys and whose compiler
    /// refuses the rule, by platform name.
    fn check(
        &self,
        ws: &Workspace,
        rules: &[CompileRule<'_>],
        enabled: &BTreeSet<String>,
    ) -> Vec<Vec<CompileFailure>>;

    /// The host's reader of the merge base with the default branch, which
    /// an exclusion's longest lifetime is judged against; `None` for a host
    /// that reads no repository.
    fn read_base(&self) -> Option<ReadBase> {
        None
    }

    /// The findings of `backtest.toml` that need the catalogue
    /// (`backtest_unknown_selector`, `backtest_peak_below_mean`,
    /// `backtest_exception_overlap`, `backtest_exception_stale`): `config` is
    /// the folded file, which holds no error. Only a host that passes a
    /// `CompileCheck` to `validate` runs it: the command line's `validate`
    /// (`opentide_compile::validate::Compilers`) does, the language server
    /// does not (it calls `validate` without one), so the editor does not show
    /// these codes. A host that resolves no budget reports none.
    fn backtest(
        &self,
        ws: &Workspace,
        config: &opentide_schema::configuration::backtest::BacktestConfig,
        today: jiff::civil::Date,
    ) -> Vec<backtest::BacktestFinding> {
        let _ = (ws, config, today);
        Vec::new()
    }
}

/// The drift policy check, which the host supplies: the policy is read with
/// the connectors' path patterns (`opentide-connectors`' `drift::policy`),
/// which sit above this crate.
pub trait DriftPolicyCheck: Sync {
    /// The faults of the `drift.toml` of the configuration `folders` (the
    /// workspace's, then its parent instance's, which wins), layered as the configuration
    /// is, against the built-in platforms and the `plugins` (`drift_policy_invalid`):
    /// none when it is valid or does not exist.
    fn check(
        &self,
        fs: &dyn FileSystem,
        folders: &[PathBuf],
        plugins: &[String],
    ) -> Vec<DriftPolicyFault>;

    /// The faults of one `drift.toml` as `text` (an editor's buffer), alone:
    /// not layered with another file, so each fault is in that text.
    fn check_text(&self, text: &str, plugins: &[String]) -> Vec<DriftPolicyFault>;
}

/// One fault of the drift policy ([`DriftPolicyCheck`]).
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct DriftPolicyFault {
    /// What is wrong, one sentence.
    pub message: String,
    /// The bytes of the file the fault points at, when it has a position.
    pub span: Option<std::ops::Range<usize>>,
    /// The file it is in; `None` is the workspace's own.
    pub file: Option<PathBuf>,
}

impl DriftPolicyFault {
    /// A fault with no position in the file.
    #[must_use]
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            span: None,
            file: None,
        }
    }

    /// The fault at `span`, bytes of the file.
    #[must_use]
    pub fn at(mut self, span: std::ops::Range<usize>) -> Self {
        self.span = Some(span);
        self
    }

    /// The fault in `file`.
    #[must_use]
    pub fn in_file(mut self, file: PathBuf) -> Self {
        self.file = Some(file);
        self
    }
}

/// The drift policy's file, relative to the workspace.
const DRIFT_POLICY_FILE: &str = ".opentide/configurations/drift.toml";

/// The code of a fault of the drift policy.
pub const DRIFT_POLICY_INVALID: &str = "drift_policy_invalid";

/// One finding of a plugin platform's own check of a rule's block
/// ([`PlatformConfigurations`]).
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct PlatformFinding {
    /// Where, inside the block: keys and list indexes as strings.
    pub field_path: Vec<String>,
    /// One sentence.
    pub message: String,
    /// A warning rather than an error.
    pub warning: bool,
}

impl PlatformFinding {
    /// A finding at `field_path` inside the block: an error, or a warning
    /// when `warning` is set.
    pub fn new(field_path: Vec<String>, message: impl Into<String>, warning: bool) -> Self {
        Self {
            field_path,
            message: message.into(),
            warning,
        }
    }
}

/// The configuration blocks of platform plugins (UC-4.5, #835), which the
/// host checks with each plugin's own model: the plugins sit above this
/// crate (`opentide-connectors`, called through the Python binding).
///
/// A rule's `configurations.<platform>` block for a platform [`platforms`]
/// names is not an extra key: its findings are [`check`]'s, as
/// `schema_validation` findings at `configurations.<platform>.<path>`.
///
/// [`platforms`]: PlatformConfigurations::platforms
/// [`check`]: PlatformConfigurations::check
pub trait PlatformConfigurations: Sync {
    /// The plugin platforms whose blocks this check owns.
    fn platforms(&self) -> Vec<String>;
    /// The findings of *block*, the rule's block for *platform*, as JSON.
    fn check(&self, platform: &str, block: &serde_json::Value) -> Vec<PlatformFinding>;
}

/// What a `validate` run does.
#[derive(Clone, Copy, Default)]
pub struct Options<'a> {
    /// `--check`: one check, else the defaults.
    pub check: Option<Check>,
    /// `--file`, `--uuid`, `--type`.
    pub selection: Option<&'a Selection>,
    /// `--strict`.
    pub strict: bool,
    /// `--queries`.
    pub queries: QueriesMode,
    /// The query analysis; without one the queries check reports nothing.
    pub query_check: Option<&'a dyn QueryCheck>,
    /// The CVE lookup; without one the cve check reports nothing.
    pub cve_check: Option<&'a dyn CveCheck>,
    /// The plugin platforms' block checks; without one a block of a
    /// platform that is not built in is an extra key.
    pub platform_configurations: Option<&'a dyn PlatformConfigurations>,
    /// The platform compilers (the compile check); without them nothing is
    /// compiled.
    pub compile_check: Option<&'a dyn CompileCheck>,
    /// The drift policy check (`.opentide/configurations/drift.toml`); without
    /// it the file is not checked.
    pub drift_policy: Option<&'a dyn DriftPolicyCheck>,
    /// Where a run that may stop keeps what it checked, so that the next
    /// run goes on from there (see [`Options::stop`]).
    pub memo: Option<&'a ObjectMemo>,
    /// Asked between batches of objects: when it returns `true` the run
    /// stops and [`validate_resumable`] returns `None`. What it checked is kept in `memo`; a run given
    /// the same memo, over the same workspace, then reports exactly what an
    /// uninterrupted run would. Without a `memo` it is not asked. The command
    /// line passes neither: its run never stops.
    pub stop: Option<&'a dyn Fn() -> bool>,
    /// Today (UTC) for `backtest.toml`'s date checks
    /// (`backtest_exception_too_long`, `backtest_exception_expired`). `None`
    /// reads the clock once, here at the edge; a test pins the day.
    pub today: Option<jiff::civil::Date>,
}

/// What a run that stopped ([`Options::stop`]) had checked: each object's
/// findings, by the object's file and UUID. It holds findings of one
/// workspace as it was: drop it when anything the checks read changed.
#[derive(Debug, Default)]
pub struct ObjectMemo {
    /// By file, then UUID: a lookup borrows the subject's path and UUID
    /// instead of allocating a key, and a hit clones an `Arc` under the lock,
    /// not the findings (#1945).
    found: std::sync::Mutex<MemoMap>,
}

/// [`ObjectMemo`]'s findings, by file and UUID.
type MemoMap = HashMap<PathBuf, HashMap<String, std::sync::Arc<objects::Found>>>;

impl ObjectMemo {
    /// How many objects it holds.
    #[must_use]
    pub fn len(&self) -> usize {
        self.found
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .values()
            .map(HashMap::len)
            .sum()
    }

    /// Whether it holds none.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl std::fmt::Debug for Options<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Options")
            .field("check", &self.check)
            .field("selection", &self.selection)
            .field("strict", &self.strict)
            .field("queries", &self.queries)
            .field("query_check", &self.query_check.is_some())
            .field("cve_check", &self.cve_check.is_some())
            .field(
                "platform_configurations",
                &self.platform_configurations.is_some(),
            )
            .field("compile_check", &self.compile_check.is_some())
            .field("drift_policy", &self.drift_policy.is_some())
            .field("memo", &self.memo.is_some())
            .field("stop", &self.stop.is_some())
            .finish()
    }
}

/// The report's `stats`.
#[derive(Debug, Clone, PartialEq, Serialize)]
#[non_exhaustive]
pub struct Stats {
    /// Objects the object checks read.
    pub objects_checked: usize,
    /// Whether the objects were checked on several threads.
    pub parallel: bool,
    /// The most threads either phase used.
    pub workers: usize,
    /// Threads of the object checks (0: one thread).
    pub object_workers: usize,
    /// Threads of the UUID scan.
    pub id_workers: usize,
    /// Queries the queries check read, when it ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub queries_checked: Option<usize>,
    /// Wall time, in milliseconds.
    pub wall_ms: f64,
}

/// The report: `validate --json`'s `report`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Serialize)]
#[non_exhaustive]
pub struct Report {
    /// No error.
    pub ok: bool,
    /// The errors, sorted by file, line, field, object, code and message.
    pub issues: Vec<Diagnostic>,
    /// The warnings, in the order the checks found them.
    pub warnings: Vec<Diagnostic>,
    /// What the run did.
    pub stats: Stats,
}

/// The counts behind the outcome line (`summary`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Summary {
    /// Objects checked.
    pub objects: usize,
    /// Errors.
    pub errors: usize,
    /// Warnings.
    pub warnings: usize,
    /// Files with an error.
    pub files: usize,
    /// Files with a warning.
    pub warning_files: usize,
    /// Queries checked, when the queries check ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub queries: Option<usize>,
    /// Findings `validate --fix` would fix (safe fixes).
    pub fixable: usize,
}

/// Warning codes `--strict` reports without failing: `platform_not_enabled`,
/// `exclusion_expiring` and `exclusion_expired`.
/// Microsoft Defender's advisories (`microsoft_defender_no_entities`,
/// `microsoft_defender_impacted_asset_identifier`) fail it as any warning
/// does (microsoft-defender-1.0, Advisories, 1.6; #3500).
///
/// A slice, not an array, so a code made exempt does not change its type.
pub const STRICT_EXEMPT_WARNINGS: &[&str] = &[
    "platform_not_enabled",
    // A date passing never fails a run (RFC 0025, "Dates").
    codes::EXCLUSION_EXPIRING,
    codes::EXCLUSION_EXPIRED,
];

/// The object families `validate --type` takes.
pub const OBJECT_TYPES: [&str; 3] = ["rule", "threat", "objective"];

/// An option `validate` refuses before it runs, as the command line refuses
/// it: the usage failure's code, the option, the first value refused, and
/// the message.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Refusal {
    /// The usage failure's code (`usage_invalid_choice`).
    pub code: &'static str,
    /// The option (`--type`).
    pub argument: &'static str,
    /// The first value refused.
    pub value: String,
    /// What is wrong and what to pass instead.
    pub message: String,
}

/// The `--type` values that name no object family, refused; `None` when
/// every value is one of [`OBJECT_TYPES`].
pub fn unknown_types(types: &[String]) -> Option<Refusal> {
    let mut unknown: Vec<&str> = types
        .iter()
        .map(String::as_str)
        .filter(|family| !OBJECT_TYPES.contains(family))
        .collect();
    unknown.sort_unstable();
    unknown.dedup();
    let first = (*unknown.first()?).to_owned();
    Some(Refusal {
        code: "usage_invalid_choice",
        argument: "--type",
        value: first,
        message: format!(
            "Unknown object type(s): {}. Choose rule, threat, or objective.",
            unknown.join(", ")
        ),
    })
}

/// A `validate` run's result. Read its fields; it gains fields in minor
/// releases (`refused`), so code outside this crate does not build one.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct Validation {
    /// Each check run, with `passed` or `failed`, in the order `checks`
    /// lists them.
    pub checks: Vec<(Check, &'static str)>,
    /// The errors and warnings found, and what the run did:
    /// `validate --json`'s `report`.
    pub report: Report,
    /// The counts.
    pub summary: Summary,
    /// Whether the run fails: an error, or a warning that is not exempt
    /// under `--strict`.
    pub failed: bool,
    /// Whether a warning that `--strict` would count was reported.
    pub warned: bool,
    /// The option the run refused before checking anything (an unknown
    /// `--type`), as the command line refuses it; `None` when it ran.
    pub refused: Option<Refusal>,
}

impl Validation {
    /// The process exit code: 1 when the run fails, 2 when it refused an
    /// option, as the command line's usage error.
    pub fn exit_code(&self) -> i32 {
        verdict::exit_code(self.refused.as_ref(), self.failed)
    }

    /// A run that checked nothing: `refusal` says why.
    fn refusing(refusal: Refusal) -> Self {
        Self::empty(Some(refusal))
    }

    fn empty(refused: Option<Refusal>) -> Self {
        Self {
            checks: Vec::new(),
            report: Report {
                ok: false,
                issues: Vec::new(),
                warnings: Vec::new(),
                stats: Stats {
                    objects_checked: 0,
                    parallel: false,
                    workers: 0,
                    object_workers: 0,
                    id_workers: 0,
                    queries_checked: None,
                    wall_ms: 0.0,
                },
            },
            summary: Summary {
                objects: 0,
                errors: 0,
                warnings: 0,
                files: 0,
                warning_files: 0,
                queries: None,
                fixable: 0,
            },
            failed: true,
            warned: false,
            refused,
        }
    }

    /// `checks`, as `validate --json` writes it.
    pub fn checks_json(&self) -> serde_json::Value {
        let mut map = serde_json::Map::new();
        for (check, status) in &self.checks {
            map.insert(
                check.name().to_owned(),
                serde_json::json!({"check": check.name(), "status": status}),
            );
        }
        serde_json::Value::Object(map)
    }
}

/// The threads a phase over `items` runs on: one per available core, no
/// more than there are items; `0` when it runs on one thread (one core, or
/// at most one item).
fn workers(items: usize) -> usize {
    workers_on(
        std::thread::available_parallelism().map_or(1, std::num::NonZero::get),
        items,
    )
}

/// [`workers`] on a machine with `cores` cores.
fn workers_on(cores: usize, items: usize) -> usize {
    if cores < 2 || items < 2 {
        0
    } else {
        items.min(cores)
    }
}

/// One UUID written in an object file (`_IdScanRow`). It borrows what it
/// reads: its name and field path are made only for a row `id_uniqueness`
/// reports, a UUID written again, so that a run over a workspace with none
/// makes nothing per file (a keystroke's narrowed run made a name, a UUID
/// and a field path for each of 5,000 files, #2122).
struct IdRow<'a> {
    path: &'a Path,
    family: &'a str,
    uuid: std::borrow::Cow<'a, str>,
    /// What holds the row's `name`: the object's root, or its signal.
    named: Node<'a>,
    /// Where a signal's UUID is in its objective's `signals`; `None` for
    /// the object's own.
    signal: Option<usize>,
}

impl IdRow<'_> {
    fn name(&self) -> String {
        id_rows_named(1);
        self.named
            .get("name")
            .map_or_else(String::new, |n| n.to_string())
    }

    fn field_path(&self) -> Vec<String> {
        match self.signal {
            None => vec!["metadata".to_owned(), "uuid".to_owned()],
            Some(position) => vec![
                "objective".to_owned(),
                "signals".to_owned(),
                position.to_string(),
                "uuid".to_owned(),
            ],
        }
    }
}

thread_local! {
    /// [`id_rows_named`].
    static ID_ROWS_NAMED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts the names of `id_uniqueness`'s rows made on this thread: for the
/// test that holds a run with no UUID written twice to none (a work count).
fn id_rows_named(n: usize) {
    ID_ROWS_NAMED.set(ID_ROWS_NAMED.get() + n);
}

/// The UUID text `id_rows` lists for a document's own row, if any: what an
/// edit that leaves the object's identity alone can still change of the rows.
pub(crate) fn metadata_uuid_text(parsed: &crate::load::Parsed) -> Option<String> {
    let crate::load::Parsed::Document(document) = parsed else {
        return None;
    };
    let uuid = crate::index::metadata_uuid_node(document.root_node()?)?;
    Some(crate::index::scalar_text(uuid).into_owned())
}

/// The rows of `id_uniqueness`: every identifier of the object files in index order
/// ([`crate::index::claims`]), the walk the signal library is the first occurrences of.
fn id_rows(index: &Index) -> Vec<IdRow<'_>> {
    crate::index::claims(&index.sources)
        .map(|claim| IdRow {
            path: &claim.source.path,
            family: if claim.signal.is_some() {
                "signal"
            } else {
                &claim.source.family
            },
            uuid: crate::index::scalar_text(claim.uuid),
            named: claim.holder,
            signal: claim.signal,
        })
        .collect()
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// `graylog_title_duplicate`: each rule in scope whose enabled Graylog block
/// resolves to the event definition title of another rule's:
/// Graylog's alert list cannot tell them apart.
///
/// The titles are grouped once (`graylog::Titles`, kept in `groups`) and each
/// rule found by its UUID: a scan of every rule per rule was quadratic
/// (#1945).
fn title_duplicates(index: &Index, groups: &NameGroups, work: &[Subject<'_>]) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::graylog::{definition_title, title_duplicate_message};
    let Some(rules) = index.objects.get("rule") else {
        return Vec::new();
    };
    work.iter()
        .filter(|subject| subject.family == "rule")
        .filter_map(|subject| {
            cross_rule_steps(1);
            let root = rules.get(subject.uuid)?.root()?;
            let title = definition_title(root)?;
            let others = groups.titles.duplicates(subject.uuid, title);
            if others.is_empty() {
                return None;
            }
            let (message, suggestion) = title_duplicate_message(title, &others);
            let mut diagnostic = Diagnostic::warning("graylog_title_duplicate", message)
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(["configurations".to_owned(), "graylog".to_owned()])
                .suggest(Some(suggestion))
                .with("value", title);
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            Some(diagnostic)
        })
        .collect()
}

/// `harfanglab_rule_name_duplicate`: each rule in scope whose HarfangLab
/// block is of the kind and its `name` that of an earlier rule's
/// (`harfanglab::NameTable`, kept in `groups`), naming the earlier rule's file
/// relative to the workspace `root`.
/// The earlier rule may lie outside the scope.
fn harfanglab_name_duplicates(
    index: &Index,
    groups: &NameGroups,
    work: &[Subject<'_>],
    (fs, root): (&dyn FileSystem, &Path),
) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::harfanglab::{NAME_DUPLICATE, NameDuplicate};
    let Some(rules) = index.objects.get("rule") else {
        return Vec::new();
    };
    work.iter()
        .filter(|subject| subject.family == "rule")
        .filter_map(|subject| {
            cross_rule_steps(1);
            let duplicate = groups.harfanglab.duplicate(subject.uuid)?;
            let earlier = rules.get(duplicate.earlier.as_str()).map_or_else(
                || duplicate.earlier.clone(),
                |object| annotate::relative_path(fs, &object.path, root),
            );
            let mut diagnostic = Diagnostic::warning(NAME_DUPLICATE, duplicate.message(&earlier))
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(["name".to_owned()])
                .suggest(Some(NameDuplicate::SUGGESTION.to_owned()))
                .with("value", duplicate.name.as_str())
                .with("earlier", earlier.as_str());
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            Some(diagnostic)
        })
        .collect()
}

/// `carbon_black_report_collision`: each rule in `work` whose Carbon Black
/// Cloud report another rule deploys onto too (the same title, the same
/// watchlist on a tenant both reach, `tenants` the configured ones, after the
/// platform's `modifiers`), on its
/// block. Each rule is its own report, found by its title, so two such rules
/// would overwrite each other (#3619).
fn report_collisions(
    index: &Index,
    groups: &NameGroups,
    work: &[Subject<'_>],
    tenants: &[opentide_schema::objects::platform::carbon_black::ConfiguredTenant],
    modifiers: &[opentide_schema::configuration::modifiers::Modifier],
) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::carbon_black::{collision_message, report_target};
    let Some(rules) = index.objects.get("rule") else {
        return Vec::new();
    };
    work.iter()
        .filter(|subject| subject.family == "rule")
        .filter_map(|subject| {
            cross_rule_steps(1);
            let target = report_target(rules.get(subject.uuid)?.root()?)?;
            let collisions =
                groups
                    .carbon_black
                    .collisions(subject.uuid, &target, tenants, modifiers);
            if collisions.is_empty() {
                return None;
            }
            let (message, suggestion) = collision_message(&target.title, &collisions);
            let mut diagnostic = Diagnostic::error(
                opentide_schema::objects::platform::carbon_black::REPORT_COLLISION,
                message,
            )
            .object(subject.uuid, "rule")
            .file(subject.path)
            .at(["configurations".to_owned(), "carbon_black_cloud".to_owned()])
            .suggest(Some(suggestion))
            .with("value", target.title.as_str());
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            Some(diagnostic)
        })
        .collect()
}

/// `carbon_black_tenant_watchlist_shared`: each rule in `work` whose Carbon
/// Black Cloud block resolves to one watchlist on two of the `tenants` that
/// are one of the `organizations` (the same console `url` and `org_key`), on
/// its block: both would write one report. One finding per rule, naming the
/// first such pair. A tenant without both as text is not counted; deploy
/// decides with the resolved values.
fn shared_watchlists(
    index: &Index,
    work: &[Subject<'_>],
    tenants: &[opentide_schema::objects::platform::carbon_black::ConfiguredTenant],
    modifiers: &[opentide_schema::configuration::modifiers::Modifier],
    organizations: &HashMap<String, opentide_schema::objects::platform::carbon_black::Organization>,
) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::carbon_black::{
        TENANT_WATCHLIST_SHARED, report_target, shared_watchlist_message,
    };
    let Some(rules) = index.objects.get("rule") else {
        return Vec::new();
    };
    let one_org = |tenant: &str, other: &str| {
        organizations
            .get(tenant)
            .zip(organizations.get(other))
            .is_some_and(|(mine, theirs)| mine.same(theirs))
    };
    work.iter()
        .filter(|subject| subject.family == "rule")
        .filter_map(|subject| {
            let target = report_target(rules.get(subject.uuid)?.root()?)?;
            let shared = target.shared_watchlists(tenants, modifiers, one_org);
            let first = shared.first()?;
            let (message, suggestion) = shared_watchlist_message(first);
            let mut diagnostic = Diagnostic::error(TENANT_WATCHLIST_SHARED, message)
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(["configurations".to_owned(), "carbon_black_cloud".to_owned()])
                .suggest(Some(suggestion))
                .with("value", first.watchlist.as_str());
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            Some(diagnostic)
        })
        .collect()
}

thread_local! {
    /// [`cross_rule_steps`].
    static CROSS_RULE_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts `n` rules the cross-rule checks (`graylog_title_duplicate`,
/// `exabeam_name_duplicate`, `google_secops_name_duplicate`) looked at on this thread, each rule indexed and
/// each UUID looked up counting one: for the test that holds them to linear
/// (a work count, not a wall clock).
fn cross_rule_steps(n: usize) {
    CROSS_RULE_STEPS.set(CROSS_RULE_STEPS.get() + n);
}

/// `exabeam_name_duplicate` and `exabeam_name_length`: the cross-rule check of
/// Exabeam rule names (`exabeam::NameTable`, kept in `groups`), over every
/// rule file in the workspace, reported on the rules this run validates
/// (`work`). Two enabled Exabeam blocks that resolve to one name (under full
/// case folding) are a duplicate; a block with no `name` whose rule name is
/// over the limit is too long.
fn exabeam_names(
    index: &Index,
    groups: &NameGroups,
    work: &[Subject<'_>],
    displaced: &[&std::sync::Arc<opentide_schema::node::Document>],
) -> Vec<Diagnostic> {
    // The rules this run validates: the subjects already in scope, and the
    // files in scope that a later file with their UUID displaced (`displaced`:
    // the finding is the UUID's, filed on its first file, which may be the
    // one in scope, #2317), each read from the first file of its key, as a
    // scan of the files finds it, and each finding filed there (#1945). The
    // table's key is a file's `metadata.uuid`, which is not the UUID the index
    // keys the object by when the file has a top-level `uuid`: a subject is
    // looked up by its own document's key, or a run narrowed to another file
    // would file (and a kept answer keep) a finding on a file it is not (#2458).
    let mut seen = HashSet::new();
    let keys: Vec<String> = work
        .iter()
        .filter(|subject| subject.family == "rule")
        .map(|subject| subject.document)
        .chain(displaced.iter().copied())
        .filter_map(|document| names::exabeam_key(document))
        .filter(|key| seen.insert(key.clone()))
        .collect();
    let in_scope = keys.iter().filter_map(|key| {
        cross_rule_steps(1);
        let source = groups.exabeam_source(index, key)?;
        Some((key.as_str(), source.document.root_node()?))
    });
    let mut out = Vec::new();
    for finding in groups.exabeam.findings(in_scope) {
        cross_rule_steps(1);
        let Some(source) = groups.exabeam_source(index, &finding.uuid) else {
            continue;
        };
        let mut diagnostic = Diagnostic::error(finding.code, finding.message)
            .object(finding.uuid.clone(), "rule")
            .file(&source.path)
            .at([
                "configurations".to_owned(),
                "exabeam".to_owned(),
                "name".to_owned(),
            ])
            .suggest(Some(finding.suggestion.to_owned()));
        if let Some(value) = finding.value {
            diagnostic = diagnostic.with("value", value);
        }
        out.push(diagnostic);
    }
    out
}

/// `datadog_rule_reference`: each rule in scope whose Datadog block's
/// `from: signals` query names, under `rules`, a UUID that is no rule of the
/// workspace, a rule with no `datadog` block, or the rule itself.
fn datadog_rule_references(index: &Index, work: &[Subject<'_>]) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::datadog::{RULE_REFERENCE, has_block, rule_references};
    let mut out = Vec::new();
    for subject in work.iter().filter(|subject| subject.family == "rule") {
        let Some(root) = subject.document.root_node() else {
            continue;
        };
        for (query, item, uuid) in rule_references(root) {
            let problem = if uuid.eq_ignore_ascii_case(subject.uuid) {
                format!("{uuid} is this rule: a rule counts the signals of others")
            } else {
                match index.get("rule", &uuid) {
                    None => format!("{uuid} names no rule of the workspace"),
                    Some(named) => {
                        if named.root().is_some_and(has_block) {
                            continue;
                        }
                        format!(
                            "rule {uuid} has no datadog block: it raises no Datadog signals to count"
                        )
                    }
                }
            };
            let mut diagnostic = Diagnostic::error(RULE_REFERENCE, problem)
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at([
                    "configurations".to_owned(),
                    "datadog".to_owned(),
                    "queries".to_owned(),
                    query.to_string(),
                    "rules".to_owned(),
                    item.to_string(),
                ])
                .suggest(Some(
                    "Name the UUID of another rule of the workspace that has a datadog block"
                        .to_owned(),
                ));
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            out.push(diagnostic);
        }
    }
    out
}

/// `google_secops_name_duplicate`: each rule in scope whose enabled Google
/// SecOps block resolves to the YARA-L rule name of another rule's, compared
/// case-insensitively (`advisories::NameTable`, kept in `groups`).
fn name_duplicates(index: &Index, groups: &NameGroups, work: &[Subject<'_>]) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::google_secops::advisories::{
        NAME_DUPLICATE, NameDuplicate,
    };
    if !index.objects.contains_key("rule") {
        return Vec::new();
    }
    // The first rule in `work` with each UUID, as a scan of `work` per
    // finding would find it, looked up once per finding (#1945).
    let mut subjects: HashMap<&str, &Subject<'_>> = HashMap::new();
    for subject in work.iter().filter(|subject| subject.family == "rule") {
        cross_rule_steps(1);
        subjects.entry(subject.uuid).or_insert(subject);
    }
    let in_scope = work
        .iter()
        .filter(|subject| subject.family == "rule")
        .map(|subject| subject.uuid);
    groups
        .google
        .duplicates(in_scope)
        .into_iter()
        .map(|duplicate| {
            cross_rule_steps(1);
            let subject = subjects.get(duplicate.uuid.as_str());
            let mut diagnostic = Diagnostic::error(NAME_DUPLICATE, duplicate.message())
                .object(duplicate.uuid.as_str(), "rule")
                .at(NameDuplicate::field_path())
                .suggest(Some(NameDuplicate::SUGGESTION.to_owned()))
                .with("value", duplicate.name.as_str());
            if let Some(subject) = subject {
                diagnostic = diagnostic.file(subject.path);
                diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            }
            diagnostic
        })
        .collect()
}

/// `bitdefender_name_duplicate`: each rule in scope whose enabled Bitdefender
/// block resolves to the GravityZone name of another rule's
/// (`bitdefender::names::NameTable`, kept in `groups`), on the block's `name`,
/// or on the block when the name is the rule's.
fn gravityzone_name_duplicates(
    index: &Index,
    groups: &NameGroups,
    work: &[Subject<'_>],
) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::bitdefender::names::{NAME_DUPLICATE, NameDuplicate};
    if !index.objects.contains_key("rule") {
        return Vec::new();
    }
    let mut seen = HashSet::new();
    work.iter()
        .filter(|subject| subject.family == "rule" && seen.insert(subject.uuid))
        .filter_map(|subject| {
            cross_rule_steps(1);
            let duplicate = groups.bitdefender.duplicate(subject.uuid)?;
            let mut diagnostic = Diagnostic::error(NAME_DUPLICATE, duplicate.message())
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(duplicate.field_path())
                .suggest(Some(NameDuplicate::SUGGESTION.to_owned()))
                .with("value", duplicate.name.as_str());
            diagnostic.yaml_line = subject.document.locator().yaml_line(&diagnostic.field_path);
            Some(diagnostic)
        })
        .collect()
}

/// A UUID as it is compared: without regard to case.
fn folded(uuid: &str) -> std::borrow::Cow<'_, str> {
    if uuid.bytes().any(|byte| byte.is_ascii_uppercase()) {
        std::borrow::Cow::Owned(uuid.to_ascii_lowercase())
    } else {
        std::borrow::Cow::Borrowed(uuid)
    }
}

/// Whether a UUID one of `files` writes, an object's or a signal's, is written
/// twice, there or in another file.
pub(crate) fn share_an_id(index: &Index, files: &HashSet<PathBuf>) -> bool {
    let rows = id_rows(index);
    let files = crate::paths::needles(files);
    let mut theirs: HashSet<std::borrow::Cow<'_, str>> = HashSet::new();
    let (own, others): (Vec<_>, Vec<_>) = rows
        .iter()
        .partition(|row| crate::paths::any_is(&files, row.path));
    own.iter()
        .any(|row| !theirs.insert(folded(row.uuid.as_ref())))
        || others
            .iter()
            .any(|row| theirs.contains(&folded(row.uuid.as_ref())))
}

/// Whether any UUID is written twice, in any case: some row of [`id_rows`] has the UUID of
/// an earlier one, which is when [`id_uniqueness`] reports a `duplicate_id`.
pub(crate) fn has_duplicate_ids(index: &Index) -> bool {
    let rows = id_rows(index);
    let mut seen: HashSet<std::borrow::Cow<'_, str>> = HashSet::with_capacity(rows.len());
    rows.iter()
        .any(|row| !seen.insert(folded(row.uuid.as_ref())))
}

/// `duplicate_id`: one per UUID written again, on the later file, naming
/// the first (`_merge_id_duplicates`).
fn id_uniqueness(index: &Index, scope: &Scope, ws: &Workspace) -> Vec<Diagnostic> {
    // Nothing is reported when no UUID is written twice, as the workspace
    // knows from the last run that listed them.
    if !ws.has_duplicate_ids() {
        return Vec::new();
    }
    let fs = ws.fs().as_ref();
    let rows = id_rows(index);
    let mut first: IndexMap<std::borrow::Cow<'_, str>, &IdRow<'_>> = IndexMap::new();
    let mut out = Vec::new();
    for row in &rows {
        let Some(original) = first.get(&folded(row.uuid.as_ref())).copied() else {
            first.insert(folded(row.uuid.as_ref()), row);
            continue;
        };
        let in_scope = scope.is_full()
            || !scope.has_targets()
            // The two UUIDs fold to one: a target that names one names the other.
            || scope
                .targets()
                .iter()
                .any(|t| t.eq_ignore_ascii_case(&row.uuid))
            || [row.path, original.path]
                .iter()
                .any(|path| scope.matches_file(fs, path));
        if !in_scope {
            continue;
        }
        let (name, original_name) = (row.name(), original.name());
        let mut origin = IndexMap::new();
        origin.insert(
            "name".to_owned(),
            ContextValue::from(original_name.as_str()),
        );
        origin.insert(
            "file_name".to_owned(),
            ContextValue::from(file_name(original.path)),
        );
        origin.insert(
            "file_path".to_owned(),
            ContextValue::from(original.path.to_string_lossy().into_owned()),
        );
        origin.insert(
            "field_path".to_owned(),
            ContextValue::from(original.field_path()),
        );
        out.push(
            Diagnostic::error(
                "duplicate_id",
                format!(
                    "Duplicated ID {} on {} @ {}; already used by {} @ {}",
                    row.uuid,
                    opentide_schema::vocab::quote(&name),
                    file_name(row.path),
                    opentide_schema::vocab::quote(&original_name),
                    file_name(original.path)
                ),
            )
            .object(row.uuid.as_ref(), row.family)
            .file(row.path)
            .at(row.field_path())
            .with("value", row.uuid.as_ref())
            .with("original", ContextValue::Map(origin)),
        );
    }
    out
}

/// `names`, quoted and joined, the first five and then how many more.
fn named(names: &[String]) -> String {
    let mut shown: Vec<String> = names
        .iter()
        .take(5)
        .map(|name| format!("`{name}`"))
        .collect();
    if names.len() > 5 {
        shown.push(format!("and {} more", names.len() - 5));
    }
    shown.join(", ")
}

/// A configuration finding as a diagnostic (`object_type` `configuration`).
fn configuration_diagnostic(finding: Finding) -> Diagnostic {
    let severity = if finding.severity == configuration::Severity::Warning {
        Severity::Warning
    } else {
        Severity::Error
    };
    let mut diagnostic = Diagnostic::new(finding.code, severity, finding.message)
        .object("", "configuration")
        .at(finding.field_path);
    diagnostic.file_path = finding.file_path.map(PathBuf::from);
    for (key, value) in finding.context {
        diagnostic.context.insert(key, ContextValue::from(value));
    }
    diagnostic
}

/// The 1-based line and column (in code points) of byte `offset` in `text`;
/// an offset past the end, or inside a character, is the nearest before it.
pub fn line_and_column(text: &str, offset: usize) -> (usize, usize) {
    let mut line = 1;
    let mut column = 1;
    for (at, ch) in text.char_indices() {
        if at >= offset {
            break;
        }
        if ch == '\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    (line, column)
}

/// The platforms deploy sends to, and the keys that misspell `enabled`.
fn enabled_platforms(
    platforms: Option<Node<'_>>,
) -> (BTreeSet<String>, std::collections::HashMap<String, String>) {
    let mut enabled = BTreeSet::new();
    let mut misspelled = std::collections::HashMap::new();
    for platform in objects::PLATFORMS {
        let Some(block) = platforms
            .and_then(|p| p.get(platform))
            .and_then(|config| config.get("platform"))
        else {
            continue;
        };
        if opentide_schema::configuration::resolve::platform_enabled(platforms, platform) {
            enabled.insert(platform.to_owned());
        }
        if let Value::Map(entries) = block.value() {
            for entry in entries {
                let key = entry.key.to_string();
                if key != "enabled"
                    && (key.to_lowercase() == "enabled"
                        || opentide_core::suggest::closest(&key.to_lowercase(), ["enabled"])
                            .is_some())
                {
                    misspelled.insert(platform.to_owned(), key);
                    break;
                }
            }
        }
    }
    (enabled, misspelled)
}

/// The plugin platforms' blocks of each rule in *work*: the extra-key error
/// the schema reports for such a block makes way for the plugin's own
/// findings, placed inside the block.
fn plugin_blocks(
    plugins: &dyn PlatformConfigurations,
    work: &[Subject<'_>],
    issues: &mut Vec<Diagnostic>,
    warnings: &mut Vec<Diagnostic>,
) {
    let owned = plugins.platforms();
    if owned.is_empty() {
        return;
    }
    for subject in work.iter().filter(|subject| subject.family == "rule") {
        let Some(Value::Map(blocks)) = subject
            .document
            .root_node()
            .and_then(|root| root.get("configurations"))
            .map(Node::value)
        else {
            continue;
        };
        for block in blocks {
            let platform = block.key.to_string();
            if !owned.contains(&platform) || objects::PLATFORMS.contains(&platform.as_str()) {
                continue;
            }
            let place = ["configurations".to_owned(), platform.clone()];
            issues.retain(|issue| {
                !(issue.code == "schema_validation"
                    && issue.file_path.as_deref() == Some(subject.path)
                    && issue.field_path == place)
            });
            let json = opentide_schema::configuration::merge::to_json(block.value);
            for finding in plugins.check(&platform, &json) {
                let mut field_path = place.to_vec();
                field_path.extend(finding.field_path);
                let message = format!("{platform}: {}", finding.message);
                let diagnostic = if finding.warning {
                    Diagnostic::warning("schema_validation", message)
                } else {
                    Diagnostic::error("schema_validation", message)
                }
                .object(subject.uuid, subject.family)
                .file(subject.path)
                .at(field_path);
                if finding.warning {
                    warnings.push(diagnostic);
                } else {
                    issues.push(diagnostic);
                }
            }
        }
    }
}

/// What only the compiled queries of the rules in `work` show of their
/// exclusions ([`exclusions::compiled_issues`]).
fn exclusion_findings(work: &[Subject<'_>], context: &exclusions::Context) -> Vec<Diagnostic> {
    let mut findings = Vec::new();
    for subject in work.iter().filter(|subject| subject.family == "rule") {
        let Some(root) = subject.document.root_node() else {
            continue;
        };
        for mut diagnostic in exclusions::compiled_issues(subject, root, context) {
            diagnostic.yaml_line = nearest_key_line(Some(root), &diagnostic.field_path);
            findings.push(diagnostic);
        }
    }
    findings
}

/// The compile check's findings (`_compile_issues`, `compile_issues`): one
/// error per rule and platform whose compiler refuses it, at the key at
/// fault, else the platform's block, its line the deepest key of that path
/// the file has.
fn compile_findings(
    ws: &Workspace,
    compile: &dyn CompileCheck,
    work: &[Subject<'_>],
    enabled: &BTreeSet<String>,
) -> Vec<Diagnostic> {
    let rules: Vec<(&Subject<'_>, CompileRule<'_>)> = work
        .iter()
        .filter(|subject| subject.family == "rule")
        .filter_map(|subject| {
            let root = subject.document.root_node()?;
            Some((
                subject,
                CompileRule {
                    path: subject.path,
                    root,
                },
            ))
        })
        .collect();
    let inputs: Vec<CompileRule<'_>> = rules.iter().map(|(_, rule)| *rule).collect();
    let found = compile.check(ws, &inputs, enabled);
    let mut findings = Vec::new();
    for ((subject, _), failures) in rules.iter().zip(found) {
        for failure in failures {
            let field_path = if failure.field_path.is_empty() {
                vec!["configurations".to_owned(), failure.platform.clone()]
            } else {
                failure.field_path
            };
            let mut diagnostic = Diagnostic::error(failure.code, failure.message)
                .object(subject.uuid, "rule")
                .file(subject.path)
                .at(field_path)
                .suggest(failure.hint)
                .with("platform", failure.platform);
            diagnostic.yaml_line = nearest_key_line(root_of(subject), &diagnostic.field_path);
            findings.push(diagnostic);
        }
    }
    findings
}

fn root_of<'d>(subject: &Subject<'d>) -> Option<Node<'d>> {
    subject.document.root_node()
}

/// The line, from 0, of the deepest key of `field_path` the document has:
/// the key at fault, or the block that should hold it (`_nearest_line`).
fn nearest_key_line(root: Option<Node<'_>>, field_path: &[String]) -> Option<usize> {
    let mut node = root?;
    let mut line = None;
    for part in field_path {
        let Value::Map(entries) = node.value() else {
            break;
        };
        let Some(entry) = entries
            .iter()
            .find(|entry| entry.key.as_str() == Some(part.as_str()))
        else {
            break;
        };
        line = entry.key.start().line().checked_sub(1);
        node = entry.value;
    }
    line
}

/// Puts `issues` in the order a run reports its errors in
/// ([`Report::issues`]): by file, line (none first), field path, object, code
/// and message. A host that merges errors of two runs into one list (an
/// editor's kept findings and a rule's shard finding) sorts them with it.
pub fn sort_errors(issues: &mut [Diagnostic]) {
    issues.sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
}

/// The sort key of an error: its file, its line (none
/// first), its field path, object, code and message.
fn sort_key(issue: &Diagnostic) -> (String, i64, &[String], &str, &str, &str) {
    (
        issue
            .file_path
            .as_ref()
            .map(|path| path.to_string_lossy().into_owned())
            .unwrap_or_default(),
        issue
            .yaml_line
            .map_or(-1, |line| i64::try_from(line).unwrap_or(i64::MAX)),
        &issue.field_path,
        &issue.object_uuid,
        &issue.code,
        &issue.message,
    )
}

/// The message of a nested object file's warning.
fn nested_message(path: &str, folder: &str) -> String {
    format!(
        "{path} is in a subfolder of {folder} and is not an object instance: it is not indexed, \
         validated, shared, documented or deployed (opentide reads only files directly in \
         {folder}; see https://github.com/opentidehq/opentide/issues/584)"
    )
}

/// `elapsed` in milliseconds, to the hundredth: a run's `wall_ms`.
fn milliseconds(elapsed: std::time::Duration) -> f64 {
    (elapsed.as_secs_f64() * 100_000.0).round() / 100.0
}

/// When the run started, where the target has a clock.
///
/// The browser build (wasm32-unknown-unknown, which the language server's
/// `opentide/analyze` reaches through [`validate`]) has none: std's
/// `Instant::now` panics there ("time not implemented"), which traps the
/// whole WebAssembly worker. Its runs report a `wall_ms` of 0.
#[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
fn clock_start() -> Option<Instant> {
    Some(Instant::now())
}

/// The browser build has no clock: see the native [`clock_start`].
#[cfg(all(target_family = "wasm", target_os = "unknown"))]
fn clock_start() -> Option<Instant> {
    None
}

/// The entries of a `cve` field: the field's items, or the field itself
/// when it is one value; none when it is absent or null.
fn cve_entries(field: Option<Node<'_>>) -> Vec<Node<'_>> {
    match field.map(|field| (field, field.value())) {
        None | Some((_, Value::Null)) => Vec::new(),
        Some((_, Value::Seq(items))) => items.iter().collect(),
        Some((field, _)) => vec![field],
    }
}

/// The identifiers of a `cve` field, canonical, each once.
/// An entry that is not a string is no
/// identifier: [`cve_non_strings`] names it.
pub fn cve_identifiers(field: Option<Node<'_>>, canonical: &dyn Fn(&str) -> String) -> Vec<String> {
    let mut ids: Vec<String> = Vec::new();
    for entry in cve_entries(field) {
        let Value::Str(text) = entry.value() else {
            continue;
        };
        let id = canonical(text);
        if !id.is_empty() && !ids.contains(&id) {
            ids.push(id);
        }
    }
    ids
}

/// The entries of a `cve` field that are not strings, each as YAML writes
/// it and with its type (`5 (integer, not a string)`), each once.
pub fn cve_non_strings(field: Option<Node<'_>>) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for entry in cve_entries(field) {
        if matches!(entry.value(), Value::Str(_)) {
            continue;
        }
        let shown = format!("{} ({}, not a string)", entry, entry.type_name());
        if !found.contains(&shown) {
            found.push(shown);
        }
    }
    found
}

/// The findings of one threat's CVE references: an
/// error naming those Vulnerability-Lookup does not know, a warning naming
/// those it could not be asked about.
fn cve_findings(threat: &crate::index::Object, lookup: &dyn CveCheck) -> Vec<Diagnostic> {
    let field = threat
        .root()
        .and_then(|root| root.get("threat"))
        .filter(|block| matches!(block.value(), Value::Map(_)))
        .and_then(|block| block.get("cve"));
    let ids = cve_identifiers(field, &|text| lookup.canonical(text));
    let mut broken: Vec<String> = cve_non_strings(field);
    let mut unchecked: Vec<String> = Vec::new();
    let mut error = String::new();
    for id in ids {
        match lookup.lookup(&threat.uuid, &id) {
            CveLookup::Found => {}
            CveLookup::NotFound => broken.push(id),
            CveLookup::Unavailable(why) => {
                unchecked.push(id);
                error = why;
            }
        }
    }
    let mut found = Vec::new();
    if !broken.is_empty() {
        found.push(
            Diagnostic::error(
                "invalid_cve",
                format!("Invalid CVE references: {}", broken.join(", ")),
            )
            .object(threat.uuid.as_str(), "threat")
            .file(&threat.path)
            .at(["threat", "cve"])
            .suggest(Some(
                "Confirm each identifier on Vulnerability-Lookup (https://vulnerability.circl.lu)."
                    .to_owned(),
            ))
            .with("threat_id", threat.uuid.as_str())
            .with("broken_cve", broken),
        );
    }
    if !unchecked.is_empty() {
        found.push(
            Diagnostic::warning(
                "cve_lookup_unavailable",
                format!(
                    "Could not check CVE references on Vulnerability-Lookup: {} ({error})",
                    unchecked.join(", ")
                ),
            )
            .object(threat.uuid.as_str(), "threat")
            .file(&threat.path)
            .at(["threat", "cve"])
            .suggest(Some(
                "Run `opentide validate --check cve` again once it is reachable.".to_owned(),
            ))
            .with("threat_id", threat.uuid.as_str())
            .with("unchecked_cve", unchecked),
        );
    }
    found
}

/// Runs `validate` over `ws`.
pub fn validate(ws: &Workspace, options: &Options<'_>) -> Validation {
    let never = Options {
        memo: None,
        stop: None,
        ..*options
    };
    // Only a stop hook makes a run return `None`, and `never` has none: the
    // empty report is not reachable.
    validate_resumable(ws, &never).unwrap_or_else(|| Validation::empty(None))
}

/// [`validate`], which may stop ([`Options::stop`]) and go on later
/// ([`Options::memo`]): `None` when it stopped, the same report an
/// uninterrupted run makes otherwise.
pub fn validate_resumable(ws: &Workspace, options: &Options<'_>) -> Option<Validation> {
    if let Some(refusal) = refusal(options) {
        return Some(refusal);
    }
    prepare(ws, options, false).map(|prepared| finish(ws, options, prepared))
}

/// The refusal of a run whose selection names an unknown type.
fn refusal(options: &Options<'_>) -> Option<Validation> {
    options
        .selection
        .and_then(|selection| unknown_types(&selection.types))
        .map(Validation::refusing)
}

/// What [`prepare`] found: every check but the queries, which [`finish`]
/// runs. It borrows nothing from the workspace; when it was prepared to
/// release the index, it holds of the index's documents only those of the
/// files its findings name (annotation reads them) and those of the objects
/// the queries check reads.
struct Prepared {
    started: Option<Instant>,
    checks: BTreeSet<Check>,
    scope_full: bool,
    issues: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    stats: Stats,
    queries: Vec<QueryObject>,
    /// The documents annotation reads, when the index is to be released;
    /// `None`: annotation reads the index.
    documents: Option<HashMap<PathBuf, Option<Arc<Document>>>>,
}

/// The checks of `validate` before the queries check, in the order they
/// run; `None` when [`Options::stop`] said to stop. `release`: the index
/// is released before [`finish`], so nothing prepared may need it.
fn prepare(ws: &Workspace, options: &Options<'_>, release: bool) -> Option<Prepared> {
    let started = clock_start();
    let fs = ws.fs().as_ref();
    let index = ws.index();
    let root = ws.root();
    let default_selection = Selection::default();
    let selection = options.selection.unwrap_or(&default_selection);
    let scope = Scope::narrow(fs, selection, &[root.to_path_buf(), ws.cwd().to_path_buf()]);
    let checks: BTreeSet<Check> = match options.check {
        Some(check) => BTreeSet::from([check]),
        None => Check::DEFAULT
            .into_iter()
            .filter(|check| *check != Check::Queries || options.queries != QueriesMode::Off)
            .collect(),
    };
    let run = Run {
        ws,
        options,
        fs,
        index,
        root,
        scope,
        listed: ListedPaths::new(fs, ws.links()),
        checks,
    };
    let resolved = &ws.configuration().resolved;

    let mut graph = Graph::with_objects(
        index,
        ws.validate_vocabularies(),
        resolved.get("deployment"),
    );
    graph.graylog_tenants =
        opentide_schema::objects::platform::graylog::configured_tenants(resolved.get("platforms"));
    if let Some(today) = options.today {
        graph.exclusions.today = today;
    }
    graph.exclusions.file = std::sync::Arc::clone(&resolved.exclusions);
    graph.exclusions.sysdig_rule_sources = std::sync::Arc::clone(&resolved.sysdig_rule_sources);
    graph.exclusions.base = std::sync::Arc::new(
        ws.lifetime_base(options.compile_check.and_then(CompileCheck::read_base)),
    );
    graph.exclusions.declared = exclusions::declared_datasets(resolved.get("visibility"));
    let work = run.work();
    let object_workers = workers(work.len());
    let id_workers = if run.has(Check::IdUniqueness) {
        workers(index.sources.len() + index.load_errors.len())
    } else {
        0
    };

    let mut issues: Vec<Diagnostic> = Vec::new();
    let mut warnings: Vec<Diagnostic> = Vec::new();

    let parse_issues = run.parse_issues();
    issues.extend(parse_issues.iter().cloned());

    let object_checks = run.has(Check::UuidFormat) || run.has(Check::Schema);
    run.scope_issues(&work, &parse_issues, &mut issues);

    if run.has(Check::IdUniqueness) {
        issues.extend(id_uniqueness(index, &run.scope, ws));
    }
    run.cve_findings(&mut issues, &mut warnings);
    run.nested_warnings(&mut warnings);
    run.sharing_findings(&mut issues, &mut warnings);
    run.configuration_findings(&mut issues, &mut warnings);

    if object_checks {
        run.object_findings(&work, &mut graph, &mut issues, &mut warnings)?;
    }
    let stats = Stats {
        objects_checked: if object_checks || run.has(Check::Queries) {
            work.len()
        } else {
            0
        },
        parallel: object_workers > 0 || id_workers > 0,
        workers: object_workers.max(id_workers),
        object_workers,
        id_workers,
        queries_checked: None,
        wall_ms: 0.0,
    };
    let documents = release.then(|| released_documents(index, &issues, &warnings));
    let queries = if run.has(Check::Queries) && options.query_check.is_some() {
        query_jobs(&work)
    } else {
        Vec::new()
    };
    Some(Prepared {
        started,
        scope_full: run.scope.is_full(),
        checks: run.checks,
        issues,
        warnings,
        stats,
        queries,
        documents,
    })
}

/// The documents annotation reads once the index is released: those of the
/// files with a finding so far. The queries check adds only findings the
/// engine placed, which annotation leaves as they are, and the state scan
/// files no object.
fn released_documents(
    index: &Index,
    issues: &[Diagnostic],
    warnings: &[Diagnostic],
) -> HashMap<PathBuf, Option<Arc<Document>>> {
    let named: BTreeSet<&Path> = issues
        .iter()
        .chain(warnings)
        .filter_map(|issue| issue.file_path.as_deref())
        .collect();
    annotate::documents(index, &|path| named.contains(path))
}

/// What the queries check reads of each of `work`'s objects: its document is
/// shared with the index, and outlives one that is released.
fn query_jobs(work: &[Subject<'_>]) -> Vec<QueryObject> {
    work.iter()
        .map(|subject| QueryObject {
            path: subject.path.to_path_buf(),
            uuid: subject.uuid.to_owned(),
            family: subject.family.to_owned(),
            document: Arc::clone(subject.document),
        })
        .collect()
}

/// The queries check over `queries`, by the engine the host brings: its
/// findings join `issues` and `warnings`, as `validate` reports them; how
/// many queries it checked.
fn check_queries(
    ws: &Workspace,
    options: &Options<'_>,
    queries: Vec<QueryObject>,
    issues: &mut Vec<Diagnostic>,
    warnings: &mut Vec<Diagnostic>,
) -> Option<usize> {
    let query_check = options.query_check?;
    let found = query_check.check(ws, queries, options.queries == QueriesMode::Warn);
    // A query the schema check rejects (an empty one) is its finding, once.
    let rejected: BTreeSet<(Option<PathBuf>, Vec<String>)> = issues
        .iter()
        .filter(|issue| issue.field_path.last().is_some_and(|last| last == "query"))
        .map(query_place)
        .collect();
    // A YARA code the model and the engine both find is shown once. Only
    // an engine *error* replaces the model's: with --queries warn the
    // model's error stays, so validate fails the rule as deploy would,
    // and the engine's warning for the same code is dropped instead.
    let reported = found.errors.iter().map(|error| {
        (
            error.file_path.as_deref(),
            error.field_path.as_slice(),
            error.code.as_str(),
        )
    });
    *issues = without_engine_reported_yara(std::mem::take(issues), reported);
    let modelled = model_yara_codes(issues);
    issues.extend(
        found
            .errors
            .into_iter()
            .filter(|issue| !rejected.contains(&query_place(issue))),
    );
    warnings.extend(found.warnings.into_iter().filter(|issue| {
        !rejected.contains(&query_place(issue))
            && !modelled.contains(&model_place(issue, &issue.code))
    }));
    Some(found.queries)
}

/// The queries check, then the state scan, annotation and the summary.
fn finish(ws: &Workspace, options: &Options<'_>, prepared: Prepared) -> Validation {
    let Prepared {
        started,
        checks,
        scope_full,
        mut issues,
        mut warnings,
        mut stats,
        queries,
        documents,
    } = prepared;
    let fs = ws.fs().as_ref();
    let root = ws.root();
    if checks.contains(&Check::Queries) {
        stats.queries_checked = check_queries(ws, options, queries, &mut issues, &mut warnings);
    }

    if checks.contains(&Check::Schema) && scope_full {
        issues.extend(state_issues(fs, root));
    }

    issues.sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
    let mut sources = match documents {
        Some(documents) => annotate::Sources::with_documents(fs, documents),
        None => annotate::Sources::new(ws),
    };
    annotate::annotate(&mut issues, &mut sources, root);
    annotate::annotate(&mut warnings, &mut sources, root);
    stats.wall_ms = started.map_or(0.0, |started| milliseconds(started.elapsed()));
    validation(
        options,
        &checks,
        fs,
        Report {
            ok: issues.is_empty(),
            issues,
            warnings,
            stats,
        },
    )
}

/// What one [`validate_resumable`] run reads from.
struct Run<'a> {
    ws: &'a Workspace,
    options: &'a Options<'a>,
    fs: &'a dyn FileSystem,
    index: &'a Index,
    root: &'a Path,
    scope: Scope,
    listed: ListedPaths<'a>,
    checks: BTreeSet<Check>,
}

impl<'a> Run<'a> {
    fn has(&self, check: Check) -> bool {
        self.checks.contains(&check)
    }

    /// The objects the scope selects.
    fn work(&self) -> Vec<Subject<'a>> {
        let (index, listed, scope) = (self.index, &self.listed, &self.scope);
        index
            .objects
            .iter()
            .filter(|(family, _)| opentide_schema::vocab::OBJECT_TYPES.contains(&family.as_str()))
            .flat_map(|(_, objects)| objects.values())
            .filter(|object| {
                let resolve = || listed.resolve(&object.path);
                if listed.keeps_name(&object.path) {
                    scope.includes_listed_object_with(
                        &object.uuid,
                        &object.family,
                        &object.path,
                        resolve,
                    )
                } else {
                    scope.includes_object_with(&object.uuid, &object.family, &object.path, resolve)
                }
            })
            .map(|object| Subject {
                uuid: &object.uuid,
                family: &object.family,
                path: &object.path,
                document: &object.document,
            })
            .collect()
    }

    /// The files that did not load, in scope, as findings.
    fn parse_issues(&self) -> Vec<Diagnostic> {
        let (index, listed, scope) = (self.index, &self.listed, &self.scope);
        let reads_files = self.has(Check::Schema) || self.has(Check::Queries);
        if !reads_files {
            return Vec::new();
        }
        index
            .load_errors
            .iter()
            .filter(|error| {
                scope.is_full()
                    || (!scope.excludes_type(&error.family)
                        && (!scope.has_targets()
                            || scope
                                .matches_file_with(&error.path, || listed.resolve(&error.path))))
            })
            .map(|error| {
                Diagnostic::error(error.code, error.message())
                    .object("", error.family.as_str())
                    .file(&error.path)
            })
            .collect()
    }

    /// The findings of a scope that selects nothing, or a `--file` that
    /// matched no object.
    fn scope_issues(
        &self,
        work: &[Subject<'_>],
        parse_issues: &[Diagnostic],
        issues: &mut Vec<Diagnostic>,
    ) {
        let (fs, scope) = (self.fs, &self.scope);
        let object_checks = self.has(Check::UuidFormat) || self.has(Check::Schema);
        let scoped_checks = object_checks || self.has(Check::Queries);
        let missing = if scoped_checks {
            scope.missing_file_targets(fs)
        } else {
            Vec::new()
        };
        if scope.has_filter() && scoped_checks && work.is_empty() && parse_issues.is_empty() {
            issues.extend(missing.iter().map(|target| file_not_found(target)));
            if scope.selects_beyond(&missing) {
                issues.push(
                    Diagnostic::error(
                        "scope_no_match",
                        "No objects matched the validation scope (check --file, --uuid, --type)",
                    )
                    .with("targets", scope.targets())
                    .with("object_types", scope.object_types()),
                );
            }
        } else if scoped_checks && scope.has_file_targets() {
            let selected: Vec<&Path> = work
                .iter()
                .map(|subject| subject.path)
                .chain(
                    parse_issues
                        .iter()
                        .filter_map(|issue| issue.file_path.as_deref()),
                )
                .collect();
            for target in scope.unmatched_file_targets(fs, &selected) {
                if missing.contains(&target) {
                    issues.push(file_not_found(&target));
                    continue;
                }
                issues.push(
                    Diagnostic::error(
                        "scope_no_match",
                        format!(
                            "--file {} matched no object, so it was not validated",
                            opentide_schema::vocab::quote(&target)
                        ),
                    )
                    .with("targets", vec![target])
                    .with("object_types", Vec::<String>::new()),
                );
            }
        }
    }

    /// The `cve` check: the CVE ids of the threats in scope.
    fn cve_findings(&self, issues: &mut Vec<Diagnostic>, warnings: &mut Vec<Diagnostic>) {
        if !self.has(Check::Cve) {
            return;
        }
        let Some(lookup) = self.options.cve_check else {
            return;
        };
        for threat in self.index.family("threat") {
            if !self
                .scope
                .includes_object_with(&threat.uuid, &threat.family, &threat.path, || {
                    self.listed.resolve(&threat.path)
                })
            {
                continue;
            }
            for diagnostic in cve_findings(threat, lookup) {
                if diagnostic.is_error() {
                    issues.push(diagnostic);
                } else {
                    warnings.push(diagnostic);
                }
            }
        }
    }

    /// A warning for each YAML file in a subfolder of an object folder.
    fn nested_warnings(&self, warnings: &mut Vec<Diagnostic>) {
        let (fs, scope) = (self.fs, &self.scope);
        for nested in &self.index.nested {
            if !scope.is_full() {
                if scope.excludes_type(&nested.family) {
                    continue;
                }
                if scope.has_file_targets() && !scope.matches_file(fs, &nested.path) {
                    continue;
                }
                if !scope.has_file_targets() && scope.object_types().is_empty() {
                    continue;
                }
            }
            let shown = annotate::relative_path(fs, &nested.path, self.root);
            let folder = annotate::relative_path(fs, &nested.folder, self.root);
            warnings.push(
                Diagnostic::warning("nested_object_file", nested_message(&shown, &folder))
                    .object("", nested.family.as_str())
                    .file(&nested.path),
            );
        }
    }

    /// The `sharing-config` check.
    fn sharing_findings(&self, issues: &mut Vec<Diagnostic>, warnings: &mut Vec<Diagnostic>) {
        if !self.has(Check::SharingConfig) {
            return;
        }
        for finding in sharing_findings(self.ws) {
            // `_sharing_config_issues`: no object type.
            let diagnostic = configuration_diagnostic(finding).object("", "");
            if diagnostic.is_error() {
                issues.push(diagnostic);
            } else {
                warnings.push(diagnostic);
            }
        }
    }

    /// The search macros of the Splunk tenants (the `[[macros]]` of
    /// `platforms/splunk.toml`, splunk-macros-1.0): what their one reader
    /// finds wrong, against the Splunk tenants of the same file.
    fn splunk_macro_findings(&self) -> Vec<Diagnostic> {
        let (fs, root) = (self.fs, self.root);
        let mut out = Vec::new();
        let splunk_tenants =
            crate::splunk_macros::configured_tenants(self.ws.configuration().resolved.tree.node());
        let splunk_text = fs
            .read(&root.join(crate::splunk_macros::FILE))
            .ok()
            .and_then(|bytes| String::from_utf8(bytes).ok())
            .unwrap_or_default();
        for issue in crate::splunk_macros::read(fs, root, &splunk_tenants).issues {
            let file = crate::splunk_macros::FILE;
            let finding = opentide_schema::configuration::Finding::new(
                issue.code,
                opentide_schema::configuration::Severity::Error,
                Vec::new(),
                issue.message,
                Some(file),
            )
            .with(
                "file",
                file.strip_prefix(".opentide/configurations/")
                    .unwrap_or(file),
            );
            let mut diagnostic = configuration_diagnostic(finding);
            diagnostic.file_path = Some(root.join(file));
            diagnostic.path = Some(file.to_owned());
            let (line, column) = line_and_column(&splunk_text, issue.span.start);
            let (end_line, end_column) = line_and_column(&splunk_text, issue.span.end);
            diagnostic.line = Some(line);
            diagnostic.column = Some(column);
            diagnostic.end_line = Some(end_line);
            diagnostic.end_column = Some(end_column);
            out.push(diagnostic);
        }
        out
    }

    /// The `configuration` check.
    // unproved(pending #5282)
    fn configuration_findings(&self, issues: &mut Vec<Diagnostic>, warnings: &mut Vec<Diagnostic>) {
        // The drift policy is checked in either scope (validation 1.30): a
        // narrowed run (`--file`, `--uuid`) still reads `drift.toml`.
        if self.has(Check::Configuration) {
            issues.extend(self.drift_policy_faults());
        }
        if !(self.has(Check::Configuration) && (self.scope.is_full() || self.checks.len() == 1)) {
            return;
        }
        let (fs, root) = (self.fs, self.root);
        for finding in self.ws.configuration().resolved.issues() {
            let mut diagnostic = configuration_diagnostic(finding);
            // A finding names its file by key (`deployment.toml`): point it at
            // the workspace's own file, when there is one, so it has a path
            // and, from the key's position in it, a line and column (#1659).
            if diagnostic.file_path.is_none()
                && let Some(key) = diagnostic
                    .context
                    .get("file")
                    .and_then(ContextValue::as_str)
            {
                let file = root.join(".opentide/configurations").join(key);
                if fs.is_file(&file) {
                    diagnostic.file_path = Some(file);
                }
            }
            if diagnostic.is_error() {
                issues.push(diagnostic);
            } else {
                warnings.push(diagnostic);
            }
        }
        // `backtest.toml`, layered by name (bundled, then each folder's), whole
        // entries replacing earlier ones: every finding the files decide on
        // their own, in the file of the layer it is in. Then `lint.toml`'s,
        // each folder's checked alone.
        let today = self
            .options
            .today
            .unwrap_or_else(configuration::backtest::today_utc);
        let backtest = backtest_findings(self.ws, today, self.options.compile_check);
        for finding in backtest.into_iter().chain(lint_findings(self.ws)) {
            let diagnostic = configuration_diagnostic(finding);
            if diagnostic.is_error() {
                issues.push(diagnostic);
            } else {
                warnings.push(diagnostic);
            }
        }
        // What `exclusions.toml` gets wrong on its own (exclusions 1.0), in
        // the file of the layer it is in.
        let exclusions = &self.ws.configuration().resolved.exclusions;
        for issue in &exclusions.issues {
            let finding = Finding::new(
                issue.code,
                configuration::Severity::Error,
                issue.path.clone(),
                issue.message.clone(),
                exclusions.files.get(issue.layer).map(String::as_str),
            )
            .with("file", opentide_schema::configuration::exclusions::FILE);
            issues.push(configuration_diagnostic(finding));
        }
        // The Falco macros and lists of the Sysdig tenants (the `[[macros]]`
        // and `[[lists]]` of `platforms/sysdig.toml`, sysdig-falco-1.0): what
        // the one reader of them finds wrong, against the Sysdig tenants of
        // the same file, and 1.3.0's `platforms/sysdig-falco.toml`, which is
        // refused at its start and never read (#3560).
        let tenants = opentide_schema::configuration::checks::configured_sysdig_tenants(
            self.ws.configuration().resolved.tree.node(),
        );
        let falco_text = fs
            .read(&root.join(crate::sysdig_falco::FILE))
            .ok()
            .and_then(|bytes| String::from_utf8(bytes).ok())
            .unwrap_or_default();
        for issue in crate::sysdig_falco::read(fs, root, &tenants).issues {
            let file = issue.file();
            let finding = opentide_schema::configuration::Finding::new(
                issue.code,
                opentide_schema::configuration::Severity::Error,
                Vec::new(),
                issue.message,
                Some(file),
            )
            .with(
                "file",
                file.strip_prefix(".opentide/configurations/")
                    .unwrap_or(file),
            );
            let mut diagnostic = configuration_diagnostic(finding);
            diagnostic.file_path = Some(root.join(file));
            diagnostic.path = Some(file.to_owned());
            // Where the issue points: 1-based, in code points. The moved
            // file's issue is at its start, which needs no text.
            let text = if file == crate::sysdig_falco::FILE {
                falco_text.as_str()
            } else {
                ""
            };
            let (line, column) = line_and_column(text, issue.span.start);
            let (end_line, end_column) = line_and_column(text, issue.span.end);
            diagnostic.line = Some(line);
            diagnostic.column = Some(column);
            diagnostic.end_line = Some(end_line);
            diagnostic.end_column = Some(end_column);
            issues.push(diagnostic);
        }
        issues.extend(self.splunk_macro_findings());
        issues.extend(self.harfanglab_kind_sources());
        for diagnostic in self.sysdig_tenant_policies() {
            if diagnostic.is_error() {
                issues.push(diagnostic);
            } else {
                warnings.push(diagnostic);
            }
        }
    }

    /// The drift policy (`drift.toml`, `drift.policy::1.0`): what the host's
    /// check finds wrong in it, each as `drift_policy_invalid` at the file it
    /// is in (the workspace's, or its parent instance's), at its line and
    /// column.
    fn drift_policy_faults(&self) -> Vec<Diagnostic> {
        let Some(check) = self.options.drift_policy else {
            return Vec::new();
        };
        let folders = &self.ws.configuration().folders;
        let plugins = self
            .options
            .platform_configurations
            .map(PlatformConfigurations::platforms)
            .unwrap_or_default();
        let own = self.root.join(DRIFT_POLICY_FILE);
        check
            .check(self.fs, folders, &plugins)
            .into_iter()
            .map(|fault| {
                let file = fault.file.unwrap_or_else(|| own.clone());
                let text = self
                    .fs
                    .read(&file)
                    .ok()
                    .and_then(|bytes| String::from_utf8(bytes).ok())
                    .unwrap_or_default();
                let shown = file.strip_prefix(self.root).map_or_else(
                    |_| file.display().to_string(),
                    |relative| relative.to_string_lossy().replace('\\', "/"),
                );
                let mut diagnostic = Diagnostic::error(
                    DRIFT_POLICY_INVALID,
                    format!("drift.toml: {}", fault.message),
                )
                .object("", "")
                .with("file", "drift.toml");
                diagnostic.file_path = Some(file);
                diagnostic.path = Some(shown);
                // A fault with a position points there; one about the file as
                // a whole points at its start.
                let span = fault.span.unwrap_or(0..0);
                let (line, column) = line_and_column(&text, span.start);
                let (end_line, end_column) = line_and_column(&text, span.end);
                diagnostic.line = Some(line);
                diagnostic.column = Some(column);
                diagnostic.end_line = Some(end_line);
                diagnostic.end_column = Some(end_column);
                diagnostic
            })
            .collect()
    }

    /// The names of the rules that deploy a HarfangLab body of each kind (Sigma, then YARA), in
    /// index order: a status `deployment.toml` maps to `DELETION` or `INERT` sends none.
    fn harfanglab_deploying(&self) -> [Vec<String>; 2] {
        let resolved = &self.ws.configuration().resolved;
        // The statuses `deployment.toml` maps to `DELETION` or `INERT`: a rule being deleted
        // sends no body, and one that is inert is never deployed.
        let bodiless: Vec<&str> = match resolved
            .get("deployment")
            .and_then(|deployment| deployment.get("statuses"))
            .map(Node::value)
        {
            Some(Value::Seq(entries)) => entries
                .iter()
                .filter(|entry| {
                    matches!(
                        entry.get("strategy").and_then(Node::as_str),
                        Some("DELETION" | "INERT")
                    )
                })
                .filter_map(|entry| entry.get("name").and_then(Node::as_str))
                .collect(),
            _ => Vec::new(),
        };
        let mut deploying: [Vec<String>; 2] = [Vec::new(), Vec::new()];
        for (_, object) in self.ws.index().objects.get("rule").into_iter().flatten() {
            let Some(root) = object.root() else {
                continue;
            };
            let Some(block) = root
                .get("configurations")
                .and_then(|configurations| configurations.get("harfanglab"))
            else {
                continue;
            };
            if block
                .get("status")
                .and_then(Node::as_str)
                .is_some_and(|status| bodiless.contains(&status))
            {
                continue;
            }
            // A kind's key counts only with a value, as compile's `Kind::of` reads it: a null
            // `sigma` beside a `yara` sends a YARA file.
            let filled = |key: &str| {
                block
                    .get(key)
                    .is_some_and(|value| !matches!(value.value(), Value::Null))
            };
            let kind = if filled("sigma") {
                0
            } else if filled("yara") {
                1
            } else {
                continue;
            };
            let name = root.get("name").and_then(Node::as_str).unwrap_or_default();
            deploying[kind].push(name.to_owned());
        }
        deploying
    }

    /// harfanglab-1.0 1.22, Tenant setup: a HarfangLab tenant with a source of one kind only,
    /// while a rule of the workspace deploys a body of the other kind (its status not mapped to
    /// `DELETION` or `INERT`), is `missing_field` at the missing key, once per tenant and kind, naming the
    /// rules (#4371): the deploy's compile would fail each with `compile_missing_field`. Every
    /// tenant counts, whatever its strategies. A tenant with no source at all is the
    /// configuration's own finding, not repeated here.
    fn harfanglab_kind_sources(&self) -> Vec<Diagnostic> {
        let resolved = &self.ws.configuration().resolved;
        let Some(tenants) = resolved
            .get("platforms")
            .and_then(|platforms| platforms.get("harfanglab"))
            .and_then(|harfanglab| harfanglab.get("tenants"))
            .and_then(Node::items)
        else {
            return Vec::new();
        };
        let deploying = self.harfanglab_deploying();
        let file = self
            .root
            .join(".opentide/configurations/platforms/harfanglab.toml");
        let file = self.fs.is_file(&file).then_some(file);
        let set = |setup: Option<Node<'_>>, key: &str| {
            setup
                .and_then(|setup| setup.get(key))
                .and_then(Node::as_str)
                .is_some_and(|value| !value.trim().is_empty())
        };
        let mut found = Vec::new();
        for (index, tenant) in tenants.iter().enumerate() {
            let name = tenant
                .get("name")
                .and_then(Node::as_str)
                .unwrap_or_default();
            let setup = tenant.get("setup");
            let shared = set(setup, "source_id");
            let own = [set(setup, "sigma_source_id"), set(setup, "yara_source_id")];
            // A tenant with no source at all is the configuration's own finding
            // (`harfanglab_cross_issues`), reported once, not again per kind.
            if shared || !(own[0] || own[1]) {
                continue;
            }
            for (kind, (key, label)) in [("sigma_source_id", "Sigma"), ("yara_source_id", "YARA")]
                .into_iter()
                .enumerate()
            {
                let rules = &deploying[kind];
                if own[kind] || rules.is_empty() {
                    continue;
                }
                let mut diagnostic = Diagnostic::new(
                    opentide_schema::configuration::codes::MISSING_FIELD,
                    Severity::Error,
                    format!(
                        "tenant `{name}` sets no {label} source, and {} to it as {label}: {}. Set \
                         `{key}` in its setup.",
                        match rules.len() {
                            1 => "1 rule deploys".to_owned(),
                            count => format!("{count} rules deploy"),
                        },
                        named(rules)
                    ),
                )
                .object("", "configuration")
                .at(vec![
                    "tenants".to_owned(),
                    index.to_string(),
                    "setup".to_owned(),
                    key.to_owned(),
                ]);
                diagnostic.file_path.clone_from(&file);
                diagnostic
                    .context
                    .insert("tenant".to_owned(), ContextValue::from(name.to_owned()));
                found.push(diagnostic);
            }
        }
        found
    }

    /// sysdig-1.1, Tenant policy checks, offline: each policy a Sysdig
    /// tenant's `[[tenants.setup.policies]]` lists, against that tenant's
    /// committed snapshot (`opentide sync sysdig`), once per tenant and
    /// policy, never per rule. One the snapshot lacks is a warning
    /// (`sysdig_policy_missing`: the snapshot may predate it); a
    /// Sysdig-managed one an error (`sysdig_policy_managed`); a disabled one
    /// or a `name` label that is not the tenant's name a warning. A tenant
    /// without a snapshot is not checked.
    fn sysdig_tenant_policies(&self) -> Vec<Diagnostic> {
        use opentide_core::codes;
        let Some(tenants) = self
            .ws
            .configuration()
            .resolved
            .get("platforms")
            .and_then(|platforms| platforms.get("sysdig"))
            .and_then(|sysdig| sysdig.get("tenants"))
            .and_then(Node::items)
        else {
            return Vec::new();
        };
        let file = self
            .root
            .join(".opentide/configurations/platforms/sysdig.toml");
        let file = self.fs.is_file(&file).then_some(file);
        let mut found = Vec::new();
        for (tenant_index, tenant) in tenants.iter().enumerate() {
            let Some(name) = tenant.get("name").and_then(Node::as_str) else {
                continue;
            };
            let Some(listed) = tenant
                .get("setup")
                .and_then(|setup| setup.get("policies"))
                .and_then(Node::items)
            else {
                continue;
            };
            let Ok(Some(snapshot)) = crate::catalogs::sysdig::policies(self.fs, self.root, name)
            else {
                continue;
            };
            for (index, entry) in listed.iter().enumerate() {
                let Some(Value::Int(id)) = entry.get("id").map(|id| id.value()) else {
                    continue;
                };
                let at = |key: &str| {
                    vec![
                        "tenants".to_owned(),
                        tenant_index.to_string(),
                        "setup".to_owned(),
                        "policies".to_owned(),
                        index.to_string(),
                        key.to_owned(),
                    ]
                };
                let mut push = |code: &str, severity: Severity, key: &str, message: String| {
                    let mut diagnostic = Diagnostic::new(code, severity, message)
                        .object("", "configuration")
                        .at(at(key));
                    diagnostic.file_path.clone_from(&file);
                    found.push(diagnostic);
                };
                let Some(policy) = snapshot.iter().find(|policy| policy.id == id) else {
                    push(
                        codes::SYSDIG_POLICY_MISSING,
                        Severity::Warning,
                        "id",
                        format!(
                            "tenant `{name}`: policy {id} is not in its snapshot (it may predate the policy: run `opentide sync sysdig`)"
                        ),
                    );
                    continue;
                };
                if policy.managed {
                    push(
                        codes::SYSDIG_POLICY_MANAGED,
                        Severity::Error,
                        "id",
                        format!(
                            "tenant `{name}`: policy {id} is Sysdig-managed and takes no custom rule"
                        ),
                    );
                }
                if !policy.enabled {
                    push(
                        codes::SYSDIG_POLICY_DISABLED,
                        Severity::Warning,
                        "id",
                        format!(
                            "tenant `{name}`: policy {id} is disabled: a rule joins it but raises no event there until it is enabled"
                        ),
                    );
                }
                if let Some(label) = entry.get("name").and_then(Node::as_str)
                    && label != policy.name
                {
                    push(
                        codes::SYSDIG_POLICY_RENAMED,
                        Severity::Warning,
                        "name",
                        format!(
                            "tenant `{name}`: policy {id} is named `{}` on the tenant, not `{label}`: the name is only a label",
                            policy.name
                        ),
                    );
                }
            }
        }
        found
    }

    /// The platforms the workspace enables, for the rules' checks, and the
    /// files that misspell them.
    fn enable_platforms(&self, graph: &mut Graph<'_>, work: &[Subject<'_>]) {
        if !(self.has(Check::Schema) && work.iter().any(|subject| subject.family == "rule")) {
            return;
        }
        let (fs, root) = (self.fs, self.root);
        let (enabled, misspelled) =
            enabled_platforms(self.ws.configuration().resolved.get("platforms"));
        graph.modifiers = modified::configured(
            self.ws.configuration().resolved.get("platforms"),
            &enabled,
            &graph.statuses,
        );
        graph.exclusions.tenants = exclusions::configured_tenants(
            self.ws.configuration().resolved.get("platforms"),
            &enabled,
        );
        graph.enabled = Some(enabled);
        for platform in misspelled.keys() {
            let file = root
                .join(".opentide/configurations/platforms")
                .join(format!("{platform}.toml"));
            let shown = if fs.is_file(&file) {
                annotate::relative_path(fs, &file, root)
            } else {
                format!(".opentide/configurations/platforms/{platform}.toml")
            };
            graph.platform_files.insert(platform.clone(), shown);
        }
        graph.misspelled_enabled = misspelled;
    }

    /// The `uuid-format` and `schema` checks, and what follows from them.
    /// `None` when the run was asked to stop.
    fn object_findings(
        &self,
        work: &[Subject<'_>],
        graph: &mut Graph<'_>,
        issues: &mut Vec<Diagnostic>,
        warnings: &mut Vec<Diagnostic>,
    ) -> Option<()> {
        let (options, fs, root) = (self.options, self.fs, self.root);
        self.enable_platforms(graph, work);
        let checks = ObjectChecks {
            uuid_format: self.has(Check::UuidFormat),
            schema: self.has(Check::Schema),
            check_shard: !self.scope.is_full(),
        };
        let found: Vec<objects::Found> = match (options.memo, options.stop) {
            (Some(memo), Some(stop)) => {
                check_in_batches(work, memo, stop, graph, checks, fs, root)?
            }
            _ => work
                .par_iter()
                .map(|subject| objects::check_object(subject, graph, checks, fs, root))
                .collect(),
        };
        for one in found {
            issues.extend(one.issues);
            warnings.extend(one.warnings);
        }
        if checks.schema
            && let Some(plugins) = options.platform_configurations
        {
            plugin_blocks(plugins, work, issues, warnings);
        }
        if checks.schema {
            self.name_findings(work, issues, warnings);
        }
        // Every file that writes an invalid UUID is reported, also one whose
        // object a later file with the same UUID displaced (KG-04).
        if checks.uuid_format {
            self.displaced_uuid_issues(graph, issues);
        }
        if checks.schema {
            self.exclusion_file_findings(work, graph, issues, warnings);
        }
        // What only the compiled query shows of an exclusion, whatever else
        // failed: deploy would refuse the rule's tenants for it.
        if checks.schema {
            issues.extend(exclusion_findings(work, &graph.exclusions));
        }
        // What a deploy would compile must compile (#660), checked only once
        // nothing else failed: a malformed rule, or one naming an object
        // that failed to load, is reported once, for its cause (KG-10).
        if let (Some(compile), Some(enabled)) = (options.compile_check, graph.enabled.as_ref())
            && !enabled.is_empty()
            && issues.is_empty()
        {
            issues.extend(compile_findings(self.ws, compile, work, enabled));
        }
        Some(())
    }

    /// The findings of `exclusions.toml` against the workspace's rules.
    fn exclusion_file_findings(
        &self,
        work: &[Subject<'_>],
        graph: &Graph<'_>,
        issues: &mut Vec<Diagnostic>,
        warnings: &mut Vec<Diagnostic>,
    ) {
        if graph.exclusions.file.entries.is_empty() {
            return;
        }
        let rules = self
            .ws
            .index()
            .rules()
            .filter_map(|object| Some((object.uuid.as_str(), object.root()?)));
        let rules: Vec<(&str, Node<'_>)> = rules.collect();
        let (fs, root) = (self.fs, self.root);
        let shown = |path: &str| exclusions::shown_file(path);
        let selected: Option<HashSet<&str>> =
            (!self.scope.is_full()).then(|| work.iter().map(|subject| subject.uuid).collect());
        let (errors, found) = exclusions::file_issues(
            &graph.exclusions,
            rules.iter().copied(),
            self.ws.configuration().resolved.get("platforms"),
            &shown,
            &|uuid| {
                selected
                    .as_ref()
                    .is_none_or(|selected| selected.contains(uuid))
            },
        );
        let relative = |mut diagnostic: Diagnostic| {
            if let Some(path) = diagnostic.file_path.clone() {
                diagnostic.path = Some(annotate::relative_path(fs, &path, root));
            }
            diagnostic
        };
        issues.extend(errors.into_iter().map(relative));
        warnings.extend(found.into_iter().map(relative));
    }

    /// The rules that share a name or a title.
    fn name_findings(
        &self,
        work: &[Subject<'_>],
        issues: &mut Vec<Diagnostic>,
        warnings: &mut Vec<Diagnostic>,
    ) {
        let (index, listed, scope) = (self.index, &self.listed, &self.scope);
        // The rules grouped by name are the workspace's: made on the first
        // run that checks a rule, and kept (`Workspace::name_groups`).
        // The rules in scope that a later file with their UUID displaced
        // count as checked (#2317).
        let displaced: Vec<&std::sync::Arc<opentide_schema::node::Document>> = index
            .duplicates
            .iter()
            .filter(|duplicate| {
                duplicate.family == "rule"
                    && scope.includes_object_with(
                        &duplicate.uuid,
                        &duplicate.family,
                        &duplicate.path,
                        || listed.resolve(&duplicate.path),
                    )
            })
            .map(|duplicate| &duplicate.document)
            .collect();
        if !displaced.is_empty() || work.iter().any(|subject| subject.family == "rule") {
            let groups = self.ws.name_groups();
            warnings.extend(title_duplicates(index, groups, work));
            warnings.extend(harfanglab_name_duplicates(
                index,
                groups,
                work,
                (self.fs, self.root),
            ));
            issues.extend(exabeam_names(index, groups, work, &displaced));
            issues.extend(name_duplicates(index, groups, work));
            issues.extend(gravityzone_name_duplicates(index, groups, work));
            let platforms = self.ws.configuration().resolved.get("platforms");
            let tenants =
                opentide_schema::objects::platform::carbon_black::configured_tenants(platforms);
            let modifiers = opentide_schema::objects::platform::carbon_black::configured_modifiers(
                platforms, &tenants,
            );
            issues.extend(report_collisions(index, groups, work, &tenants, &modifiers));
            let organizations =
                opentide_schema::objects::platform::carbon_black::organizations(platforms);
            issues.extend(shared_watchlists(
                index,
                work,
                &tenants,
                &modifiers,
                &organizations,
            ));
            issues.extend(datadog_rule_references(index, work));
        }
    }

    /// The UUID-format findings of the files an object with the same UUID
    /// displaced.
    fn displaced_uuid_issues(&self, graph: &Graph<'_>, issues: &mut Vec<Diagnostic>) {
        let uuid_only = ObjectChecks {
            uuid_format: true,
            schema: false,
            check_shard: false,
        };
        for duplicate in &self.index.duplicates {
            if !self.scope.includes_object_with(
                &duplicate.uuid,
                &duplicate.family,
                &duplicate.path,
                || self.listed.resolve(&duplicate.path),
            ) {
                continue;
            }
            let subject = Subject {
                uuid: &duplicate.uuid,
                family: &duplicate.family,
                path: &duplicate.path,
                document: &duplicate.document,
            };
            issues.extend(
                objects::check_object(&subject, graph, uuid_only, self.fs, self.root).issues,
            );
        }
    }
}

/// The report as the validation a run returns.
fn validation(
    options: &Options<'_>,
    checks: &BTreeSet<Check>,
    fs: &dyn FileSystem,
    report: Report,
) -> Validation {
    let run: Vec<Check> = match options.check {
        Some(check) => vec![check],
        None => Check::DEFAULT
            .into_iter()
            .filter(|check| checks.contains(check))
            .collect(),
    };
    let verdict::Verdict {
        failed,
        warned,
        checks: check_list,
    } = verdict::verdict(&report, &run, options.strict, seen, counts);
    let files_with = |severity: Severity| {
        report
            .issues
            .iter()
            .chain(&report.warnings)
            .filter(|item| item.severity == severity)
            .filter_map(|item| item.path.as_deref())
            .collect::<BTreeSet<_>>()
            .len()
    };
    let summary = Summary {
        objects: report.stats.objects_checked,
        errors: report.issues.len(),
        warnings: report.warnings.len(),
        files: files_with(Severity::Error),
        warning_files: files_with(Severity::Warning),
        queries: report.stats.queries_checked,
        // What `--fix` would apply: the safe fixes that still fit their file,
        // not every finding that offers one.
        fixable: crate::fix::plan(fs, report.issues.iter().chain(&report.warnings))
            .changes
            .len(),
    };
    Validation {
        checks: check_list,
        report,
        summary,
        failed,
        warned,
        refused: None,
    }
}

/// The objects a resumable run checks between two asks of its `stop`, on the
/// current rayon pool: 32, or 4 per thread on a pool of more than 8. What a
/// run reports does not depend on it, only how often it is asked.
#[doc(hidden)] // Tests size their workspaces with it (#3914); not the facade's API.
#[must_use]
pub fn batch_len() -> usize {
    32.max(4 * rayon::current_num_threads())
}

/// The findings of each of `work`'s objects, in order, checked in batches
/// (each on the threads the host has) with `stop` asked before each; what is
/// checked is kept in `memo`, and an object `memo` holds is not checked
/// again. `None` when `stop` said to stop, which it is never asked before the
/// first batch with an object to check: each call makes progress.
fn check_in_batches(
    work: &[Subject<'_>],
    memo: &ObjectMemo,
    stop: &dyn Fn() -> bool,
    graph: &Graph<'_>,
    checks: ObjectChecks,
    fs: &dyn FileSystem,
    root: &Path,
) -> Option<Vec<objects::Found>> {
    // Objects checked between two asks of `stop`: a few milliseconds on a
    // host with one thread; more on a host with many, so that its threads
    // are not joined every few objects.
    let batch_len = batch_len();
    let lock = || {
        memo.found
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    };
    let mut all = Vec::with_capacity(work.len());
    // A call checks one batch before it asks `stop`: a pull that input keeps
    // interrupting still goes on, a batch at a time.
    let mut checked = false;
    for batch in work.chunks(batch_len) {
        let kept: Vec<Option<std::sync::Arc<objects::Found>>> = {
            let held = lock();
            batch
                .iter()
                .map(|subject| {
                    held.get(subject.path)
                        .and_then(|by_uuid| by_uuid.get(subject.uuid))
                        .cloned()
                })
                .collect()
        };
        let fresh_work = kept.iter().any(Option::is_none);
        if fresh_work && checked && stop() {
            return None;
        }
        checked |= fresh_work;
        // Each object's findings, and those to keep when it was checked now;
        // the findings a run reports are its own, cloned here, on the
        // batch's threads and outside the lock.
        let fresh: Vec<(objects::Found, Option<std::sync::Arc<objects::Found>>)> = batch
            .par_iter()
            .zip(kept)
            .map(|(subject, kept)| match kept {
                Some(found) => ((*found).clone(), None),
                None => {
                    let found = objects::check_object(subject, graph, checks, fs, root);
                    let keep = std::sync::Arc::new(found.clone());
                    (found, Some(keep))
                }
            })
            .collect();
        let mut held = lock();
        for (subject, (found, keep)) in batch.iter().zip(fresh) {
            if let Some(keep) = keep {
                // A key is allocated only for what is kept, and the first
                // object checked under a file and UUID stays.
                if !held.contains_key(subject.path) {
                    held.insert(subject.path.to_path_buf(), HashMap::new());
                }
                if let Some(by_uuid) = held.get_mut(subject.path)
                    && !by_uuid.contains_key(subject.uuid)
                {
                    by_uuid.insert(subject.uuid.to_owned(), keep);
                }
            }
            all.push(found);
        }
    }
    Some(all)
}

/// The object files discovery listed, resolved as [`FileSystem::resolve`]
/// resolves them, without resolving each path component by component: such
/// a file is in its object folder, so it resolves to its folder resolved
/// (once per folder) and its name, or, when it is a symbolic link, to what
/// the load resolved it to. Selecting one file of a large workspace then
/// resolves a handful of folders, not every object's path.
struct ListedPaths<'a> {
    fs: &'a dyn FileSystem,
    links: &'a HashMap<PathBuf, PathBuf>,
    folders: RefCell<HashMap<PathBuf, PathBuf>>,
    /// The last folder resolved, and what it resolves to: a family's files
    /// are listed one folder after another, and comparing a folder with the
    /// last one is cheaper than hashing it for each object (#2122).
    last: RefCell<Option<(PathBuf, PathBuf)>>,
}

impl<'a> ListedPaths<'a> {
    fn new(fs: &'a dyn FileSystem, links: &'a HashMap<PathBuf, PathBuf>) -> Self {
        Self {
            fs,
            links,
            folders: RefCell::default(),
            last: RefCell::default(),
        }
    }

    /// Whether `path` (a listed object file) resolves to a path with its own
    /// file name: it is not a link to another file.
    fn keeps_name(&self, path: &Path) -> bool {
        self.links.is_empty() || !self.links.contains_key(path)
    }

    /// `path` (a listed object file) resolved.
    fn resolve(&self, path: &Path) -> PathBuf {
        if !self.links.is_empty()
            && let Some(target) = self.links.get(path)
        {
            return target.clone();
        }
        let (Some(folder), Some(name)) = (path.parent(), path.file_name()) else {
            return self.fs.resolve(path);
        };
        if folder.as_os_str().is_empty() {
            return self.fs.resolve(path);
        }
        if let Some((last, resolved)) = self.last.borrow().as_ref()
            && (last.as_os_str() == folder.as_os_str() || last == folder)
        {
            return resolved.join(name);
        }
        let resolved = self
            .folders
            .borrow_mut()
            .entry(folder.to_path_buf())
            .or_insert_with(|| self.fs.resolve(folder))
            .clone();
        let path = resolved.join(name);
        *self.last.borrow_mut() = Some((folder.to_path_buf(), resolved));
        path
    }
}

/// Which query a finding is about: a platform block, or the query's own
/// path elsewhere (a hunt).
/// Codes both a platform model and the engine's YARA language report.
const YARA_PREFIXES: [&str; 2] = ["yara_", "bitdefender_yara_"];

fn is_yara_code(code: &str) -> bool {
    YARA_PREFIXES.iter().any(|prefix| code.starts_with(prefix))
}

/// The codes a coded model validator's finding carries (`_model_codes`):
/// HarfangLab's `schema_validation` finding holds them as data
/// ([`Diagnostic::codes`], from `SchemaError::codes`); Bitdefender reports
/// each as its own finding, under its code (bitdefender-1.0).
fn model_codes(issue: &Diagnostic) -> Vec<&str> {
    if is_yara_code(&issue.code) {
        return vec![issue.code.as_str()];
    }
    if issue.code != "schema_validation" {
        return Vec::new();
    }
    issue.codes.iter().map(String::as_str).collect()
}

/// `(file, configurations block, code)`: where a YARA code is about.
fn yara_place(
    file: Option<&Path>,
    field_path: &[String],
    code: &str,
) -> (Option<PathBuf>, Vec<String>, String) {
    let block = field_path.iter().take(2).cloned().collect();
    (file.map(Path::to_path_buf), block, code.to_owned())
}

/// [`yara_place`] of a model finding's `code`.
fn model_place(issue: &Diagnostic, code: &str) -> (Option<PathBuf>, Vec<String>, String) {
    yara_place(issue.file_path.as_deref(), &issue.field_path, code)
}

/// The `yara_*` codes the model reports, each at its block (`_model_yara_codes`).
fn model_yara_codes(issues: &[Diagnostic]) -> BTreeSet<(Option<PathBuf>, Vec<String>, String)> {
    issues
        .iter()
        .flat_map(|issue| {
            model_codes(issue)
                .into_iter()
                .filter(|code| is_yara_code(code))
                .map(|code| model_place(issue, code))
        })
        .collect()
}

/// `issues`, without a model finding the engine already reported with its
/// place (`_without_engine_reported_yara`). The HarfangLab model checks the
/// YARA-language codes a scan decides (`yara_include`, ...) so deploy and the
/// paths without the engine keep them; the engine reports the same code at
/// its line and column. A finding on a `configurations` block is dropped when
/// every code it carries is a `yara_*` code the engine reported as an error
/// (`engine_errors`: each one's file, field path and code) in that block of
/// that file. A `harfanglab_*` constraint code keeps it.
///
/// The one rule for `validate` and the language server, whose engine errors
/// are its own analysis of the file (#4772).
#[must_use]
pub fn without_engine_reported_yara<'a>(
    issues: Vec<Diagnostic>,
    engine_errors: impl IntoIterator<Item = (Option<&'a Path>, &'a [String], &'a str)>,
) -> Vec<Diagnostic> {
    let reported: BTreeSet<_> = engine_errors
        .into_iter()
        .filter(|(_, _, code)| is_yara_code(code))
        .map(|(file, field_path, code)| yara_place(file, field_path, code))
        .collect();
    if reported.is_empty() {
        return issues;
    }
    issues
        .into_iter()
        .filter(|issue| {
            let codes = model_codes(issue);
            codes.is_empty()
                || !codes
                    .iter()
                    .all(|code| is_yara_code(code) && reported.contains(&model_place(issue, code)))
        })
        .collect()
}

fn query_place(issue: &Diagnostic) -> (Option<PathBuf>, Vec<String>) {
    let mut path = issue.field_path.clone();
    if path.len() == 3 && path[0] == "configurations" {
        path.truncate(2);
    }
    (issue.file_path.clone(), path)
}

/// The findings of `validate --check sharing-config`: the
/// bundled `sharing.toml`, then each configuration folder's.
fn sharing_findings(ws: &Workspace) -> Vec<Finding> {
    let fs = ws.fs().as_ref();
    let mut layers = vec![(
        "<bundled>".to_owned(),
        configuration::bundled::text("sharing.toml").map(str::to_owned),
        false,
    )];
    let mut unread = Vec::new();
    for folder in &ws.configuration().folders {
        if !fs.is_dir(folder) {
            continue;
        }
        let file = folder.join("sharing.toml");
        let text = match fs.read_if_present(&file) {
            Ok(bytes) => bytes.map(|bytes| String::from_utf8_lossy(&bytes).into_owned()),
            Err(error) => {
                unread.push(Finding::new(
                    configuration::codes::CONFIG_PARSE,
                    configuration::Severity::Error,
                    Vec::new(),
                    format!("Could not read sharing.toml: {error}"),
                    Some(&file.to_string_lossy()),
                ));
                None
            }
        };
        layers.push((
            folder.to_string_lossy().into_owned(),
            text,
            fs.is_dir(&folder.join("sharing")),
        ));
    }
    let statuses = ws
        .configuration()
        .resolved
        .get("deployment")
        .map(configuration::checks::status_names)
        .unwrap_or_else(configuration::checks::bundled_status_names);
    unread.extend(configuration::checks::sharing_config_issues(
        &layers, &statuses,
    ));
    unread
}

/// The findings of `backtest.toml` across the configuration folders (the
/// `configuration` check): the bundled file, then each folder's, as
/// [`configuration::checks::backtest_config_issues`] reads them.
fn backtest_findings(
    ws: &Workspace,
    today: jiff::civil::Date,
    host: Option<&dyn CompileCheck>,
) -> Vec<Finding> {
    let fs = ws.fs().as_ref();
    let mut layers = vec![(
        "<bundled>/backtest.toml".to_owned(),
        configuration::bundled::text("backtest.toml").map(str::to_owned),
    )];
    let mut unread = Vec::new();
    for folder in &ws.configuration().folders {
        if !fs.is_dir(folder) {
            continue;
        }
        let file = folder.join("backtest.toml");
        let text = match fs.read_if_present(&file) {
            Ok(bytes) => bytes.map(|bytes| String::from_utf8_lossy(&bytes).into_owned()),
            Err(error) => {
                unread.push(
                    Finding::new(
                        configuration::codes::BACKTEST_INVALID_VALUE,
                        configuration::Severity::Error,
                        Vec::new(),
                        format!("Could not read backtest.toml: {error}."),
                        Some(&file.to_string_lossy()),
                    )
                    .with("file", "backtest.toml"),
                );
                None
            }
        };
        layers.push((file.to_string_lossy().into_owned(), text));
    }
    let mut found = configuration::checks::backtest_config_issues(&layers, today);
    found.extend(unread);
    // The checks that need the catalogue run on a file that holds no error,
    // which is the one `opentide backtest` would read.
    let Some(host) = host else {
        return found;
    };
    if found
        .iter()
        .any(|finding| finding.severity == configuration::Severity::Error)
    {
        return found;
    }
    let documents: Vec<(&str, opentide_schema::tree::NodeRef)> = layers
        .iter()
        .filter_map(|(file, text)| {
            let text = text.as_deref()?.trim_start_matches('\u{feff}');
            Some((file.as_str(), configuration::toml::parse(text).ok()?))
        })
        .collect();
    let nodes: Vec<Node<'_>> = documents
        .iter()
        .map(|(_, document)| document.node())
        .collect();
    let Some(config) = configuration::backtest::read_layers(&nodes, today).config else {
        return found;
    };
    let placed: Vec<backtest::Layer<'_>> = documents
        .iter()
        .map(|(file, document)| backtest::Layer {
            file,
            node: document.node(),
        })
        .collect();
    found.extend(backtest::placed(host.backtest(ws, &config, today), &placed));
    found
}

/// The findings of each configuration folder's `lint.toml` (the `configuration`
/// check), a layer on its own. One that is not TOML stops the configuration
/// from loading, so none is left here.
// unproved(pending #5282)
fn lint_findings(ws: &Workspace) -> Vec<Finding> {
    let fs = ws.fs().as_ref();
    let configuration = ws.configuration();
    let names = configuration.resolved.lint_names();
    let mut found = Vec::new();
    for folder in &configuration.folders {
        let file = folder.join("lint.toml");
        let Ok(Some(bytes)) = fs.read_if_present(&file) else {
            continue;
        };
        let text = String::from_utf8_lossy(&bytes);
        if let Ok(document) = configuration::toml::parse(text.trim_start_matches('\u{feff}')) {
            found.extend(
                configuration::checks::lint_issues(
                    &file.to_string_lossy(),
                    document.node(),
                    &names,
                )
                .into_iter()
                .map(|finding| finding.with("file", "lint.toml")),
            );
        }
    }
    found
}

/// `--file` names a path where nothing exists.
fn file_not_found(target: &str) -> Diagnostic {
    Diagnostic::error(
        "file_not_found",
        format!(
            "--file {} does not exist, so it was not validated",
            opentide_schema::vocab::quote(target)
        ),
    )
    .with("targets", vec![target.to_owned()])
    .with("object_types", Vec::<String>::new())
}

/// Whether `--strict` counts *warning*.
fn counts(warning: &Diagnostic) -> bool {
    !STRICT_EXEMPT_WARNINGS.contains(&warning.code.as_str())
}

/// What the verdict reads of an error finding (`_status_for_check`), which
/// decides whose check it fails ([`verdict::verdict`]). The constraint codes
/// (`microsoft_defender_severity`, `graylog_schedule`, ...) are the platform
/// models' own ([`opentide_schema::objects::platform::constraint_codes`]):
/// the `schema` check runs the models, so it fails on one.
fn seen(issue: &Diagnostic) -> verdict::Seen {
    let code = issue.code.as_str();
    verdict::Seen {
        listed: Check::ALL.map(|check| check.issue_codes().contains(&code)),
        // The drift policy's findings name no object type.
        configuration: issue.object_type == "configuration" || code == DRIFT_POLICY_INVALID,
        engine: issue.context.get("source").and_then(ContextValue::as_str) == Some("engine"),
        constraint: opentide_schema::objects::platform::constraint_codes()
            .any(|constraint| constraint == code),
        scope: matches!(code, "scope_no_match" | "file_not_found"),
    }
}

/// The `deployment_state_*` findings on the shards under
/// `.opentide/states/deployment/` of `root`, each on its shard, before
/// [`annotate`](annotate::annotate) places them.
fn state_issues(fs: &dyn FileSystem, root: &Path) -> Vec<Diagnostic> {
    states::scan(fs, root)
        .into_iter()
        .map(|error| {
            let shard = error
                .path
                .as_ref()
                .map(|path| path.to_string_lossy().into_owned())
                .unwrap_or_default();
            let mut diagnostic = Diagnostic::error(error.code, error.message).with("shard", shard);
            diagnostic.file_path = error.path;
            diagnostic
        })
        .collect()
}

impl Workspace {
    /// What the checks of exclusions read on `today`: the configured tenants
    /// of each enabled platform and `exclusions.toml`.
    #[must_use]
    pub fn exclusion_context(&self, today: jiff::civil::Date) -> exclusions::Context {
        let resolved = &self.configuration().resolved;
        let (enabled, _) = enabled_platforms(resolved.get("platforms"));
        exclusions::Context {
            today,
            base: std::sync::Arc::new(self.lifetime_base(None)),
            tenants: exclusions::configured_tenants(resolved.get("platforms"), &enabled),
            file: std::sync::Arc::clone(&resolved.exclusions),
            sysdig_rule_sources: std::sync::Arc::clone(&resolved.sysdig_rule_sources),
            declared: exclusions::declared_datasets(resolved.get("visibility")),
            fields: std::sync::Arc::default(),
        }
    }

    /// [`crate::exclusions::offered_fields`] of the `platform` block `block`,
    /// with the datasets the workspace's `visibility.toml` declares, as
    /// `exclusion_field_unknown` reads them.
    #[must_use]
    pub fn offered_exclusion_fields(
        &self,
        platform: opentide_schema::platforms::PlatformId,
        block: &opentide_core::json::Json,
    ) -> Option<Vec<String>> {
        let visibility = self.configuration().resolved.get("visibility");
        let declared = exclusions::declared_datasets(visibility);
        let _declared = declared.map(opentide_core::datasets::scope_shared);
        crate::exclusions::offered_fields(platform, block)
    }

    /// The `platform` block of the rule in `path`, compiled for each distinct
    /// set of exclusions that apply today: what the language server shows as
    /// the deployed query. `None` for a file the workspace holds no rule of,
    /// and for a block with no query to compile.
    #[must_use]
    pub fn compiled_exclusions(
        &self,
        path: &Path,
        platform: opentide_schema::platforms::PlatformId,
        instead: exclusions::Instead<'_>,
    ) -> Option<exclusions::CompiledBlock> {
        let source = self
            .index()
            .sources
            .iter()
            .find(|source| source.path == path)?;
        let root = source.document.root_node()?;
        // As `compiled_issues` names the rule to `exclusions.toml`.
        let uuid = self
            .index()
            .rules()
            .find(|rule| rule.path == path)
            .map(|rule| rule.uuid.clone())?;
        let today = opentide_schema::configuration::backtest::today_utc();
        exclusions::compiled_block(
            &self.exclusion_context(today),
            &uuid,
            root,
            platform,
            instead,
        )
    }

    /// What in the `platform` block of rule `uuid` refuses the entry `name`
    /// (`exclusion_adds_alerts`), and the rule's file: where an editor points.
    /// `file` says the entry is one of `exclusions.toml`.
    #[must_use]
    pub fn refusing_form(
        &self,
        uuid: &str,
        platform: opentide_schema::platforms::PlatformId,
        name: &str,
        file: bool,
    ) -> Option<(std::path::PathBuf, crate::exclusions::Unsafe)> {
        let rule = self.index().rules().find(|rule| rule.uuid == uuid)?;
        let block = rule.root()?.get("configurations")?.get(platform.as_str())?;
        let today = opentide_schema::configuration::backtest::today_utc();
        let context = self.exclusion_context(today);
        exclusions::refusing_form(&context, block, platform, name, file)
            .map(|why| (rule.path.clone(), why))
    }

    /// The findings of `exclusions.toml` as an editor shows them on the file:
    /// those a full `validate` reports on it, and the queries its entries
    /// break, each on the entry; then what each entry reaches.
    #[must_use]
    pub fn exclusion_file_report(&self) -> (Vec<Diagnostic>, Vec<exclusions::Reach>) {
        let today = opentide_schema::configuration::backtest::today_utc();
        let context = self.exclusion_context(today);
        if context.file.entries.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let rules: Vec<(&str, &str, Node<'_>)> = self
            .index()
            .rules()
            .filter_map(|object| {
                let root = object.root()?;
                let name = root.get("name").and_then(Node::as_str).unwrap_or_default();
                Some((object.uuid.as_str(), name, root))
            })
            .collect();
        let pairs = || rules.iter().map(|(uuid, _, root)| (*uuid, *root));
        let (mut findings, warnings) = exclusions::file_issues(
            &context,
            pairs(),
            self.configuration().resolved.get("platforms"),
            &|path| exclusions::shown_file(path),
            &|_| true,
        );
        findings.extend(warnings);
        findings.extend(exclusions::entry_query_issues(
            &context,
            rules.iter().copied(),
        ));
        findings.extend(self.modified_file_findings(&context));
        (findings, exclusions::reach(&context, pairs()))
    }

    /// The entries of `exclusions.toml` a tenant's modifiers make unsafe, as
    /// `validate` finds them on each rule.
    fn modified_file_findings(&self, context: &exclusions::Context) -> Vec<Diagnostic> {
        let resolved = &self.configuration().resolved;
        let (enabled, _) = enabled_platforms(resolved.get("platforms"));
        let statuses = resolved
            .get("deployment")
            .map(opentide_schema::configuration::checks::status_names)
            .unwrap_or_default();
        let modifiers = modified::configured(resolved.get("platforms"), &enabled, &statuses);
        self.index()
            .rules()
            .filter_map(|object| Some((object, object.root()?)))
            .flat_map(|(object, root)| {
                let subject = objects::Subject {
                    uuid: &object.uuid,
                    family: "rule",
                    path: &object.path,
                    document: &object.document,
                };
                modified::file_adds_alerts(&subject, root, &modifiers, context)
            })
            .collect()
    }

    /// Runs `validate` ([`validate`]).
    pub fn validate(&self, options: &Options<'_>) -> Validation {
        validate(self, options)
    }

    /// [`validate`](Self::validate) that may stop and go on later
    /// ([`validate_resumable`]).
    pub fn validate_resumable(&self, options: &Options<'_>) -> Option<Validation> {
        validate_resumable(self, options)
    }

    /// Runs `validate` ([`validate`]) for a caller that reads no more of
    /// the workspace's objects afterwards (the command line): the index and
    /// the parsed files are released before the queries check, where the
    /// run's memory peaks (#1071). What is left is each object's document,
    /// which the check reads and drops: parsing its text again took a fifth
    /// of the run's instructions (#4806). The findings are the same as
    /// [`Workspace::validate`]'s; afterwards the workspace holds no objects
    /// (its configuration and file system stay), so it is reloaded before
    /// it is read again. It runs to the end: [`Options::memo`] and
    /// [`Options::stop`] are not used.
    pub fn validate_releasing(&mut self, options: &Options<'_>) -> Validation {
        let never = Options {
            memo: None,
            stop: None,
            ..*options
        };
        if let Some(refusal) = refusal(options) {
            return refusal;
        }
        let Some(prepared) = prepare(self, &never, true) else {
            // Only a stop hook makes a run stop, and `never` has none.
            return Validation::empty(None);
        };
        self.release_documents();
        finish(self, &never, prepared)
    }

    /// The `deployment_state_*` findings a full `validate` run reports on the
    /// deployment state shards, as it reports them (sorted, placed): what an
    /// editor shows again when a shard changes, without checking every object.
    pub fn deployment_state_findings(&self) -> Vec<Diagnostic> {
        let fs = self.fs().as_ref();
        let root = self.root().to_path_buf();
        let mut issues = state_issues(fs, &root);
        issues.sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
        let mut sources = annotate::Sources::new(self);
        annotate::annotate(&mut issues, &mut sources, &root);
        issues
    }

    /// The `deployment_state_*` finding a run narrowed to `files`
    /// (`validate --file`) files on each rule among them for its own shard,
    /// placed: what an editor that keeps a full run's findings (which file
    /// them on the shards) adds for the rules it has open, without checking
    /// them again. A rule is matched by its path as the index names it,
    /// against each of `files` as given and resolved: only `files` are
    /// resolved, never every rule (an editor asks on each keystroke). It
    /// assumes the default checks (`schema` on), as the editor runs them.
    pub fn rule_shard_findings(&self, files: &[PathBuf]) -> Vec<Diagnostic> {
        let fs = self.fs().as_ref();
        let root = self.root().to_path_buf();
        let wanted: BTreeSet<PathBuf> = files
            .iter()
            .flat_map(|file| [file.clone(), fs.resolve(file)])
            .collect();
        let wanted = crate::paths::needles(&wanted);
        let links = self.links();
        let mut issues: Vec<Diagnostic> = self
            .index()
            .objects
            .get("rule")
            .into_iter()
            .flat_map(|objects| objects.values())
            // A rule is the file it was read from, or the link to a file in
            // `wanted`: the rule of a UUID two paths name stands in the
            // index at the later path (#2315).
            .filter(|object| {
                crate::paths::any_is(&wanted, &object.path)
                    || (!links.is_empty()
                        && links
                            .get(&object.path)
                            .is_some_and(|target| crate::paths::any_is(&wanted, target)))
            })
            .filter_map(|object| {
                let subject = Subject {
                    uuid: &object.uuid,
                    family: &object.family,
                    path: &object.path,
                    document: &object.document,
                };
                objects::shard_issue(&subject, fs, &root)
            })
            .collect();
        issues.sort_by(|a, b| sort_key(a).cmp(&sort_key(b)));
        let mut sources = annotate::Sources::new(self);
        annotate::annotate(&mut issues, &mut sources, &root);
        issues
    }
}

#[cfg(test)]
mod tests {
    /// A byte offset is a 1-based line and a column in code points; one past
    /// the end is the end.
    #[test]
    fn a_byte_offset_is_a_line_and_a_column_in_code_points() {
        let text = "ab\n\u{e9}x\nz";
        assert_eq!(super::line_and_column(text, 0), (1, 1));
        assert_eq!(super::line_and_column(text, 2), (1, 3));
        assert_eq!(super::line_and_column(text, 3), (2, 1));
        // After the two-byte `\u{e9}`: column 2, not 3.
        assert_eq!(super::line_and_column(text, 5), (2, 2));
        assert_eq!(super::line_and_column(text, 7), (3, 1));
        assert_eq!(super::line_and_column(text, 99), (3, 2));
    }

    #[test]
    fn a_phase_runs_on_one_thread_per_core_but_never_more_than_it_has_items() {
        // (cores, items, workers): 0 means the phase runs on one thread.
        for (cores, items, expected) in [
            (1, 100, 0),
            (2, 0, 0),
            (2, 1, 0),
            (2, 2, 2),
            (2, 100, 2),
            (8, 2, 2),
            (8, 5, 5),
            (8, 8, 8),
            (8, 100, 8),
        ] {
            assert_eq!(
                workers_on(cores, items),
                expected,
                "{cores} cores, {items} items"
            );
        }
        let here = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
        assert_eq!(workers(1_000), workers_on(here, 1_000));
    }

    use super::*;

    /// #1950: `model_codes` reads a coded model's codes from the finding's
    /// data (`SchemaError::codes`), never from its message: a message that
    /// names codes gives none without them, and codes give them whatever the
    /// message says.
    #[test]
    fn model_codes_are_read_from_the_finding_not_its_message() {
        let mut issue = Diagnostic::error("schema_validation", "HarfangLabConfig failed");
        assert!(model_codes(&issue).is_empty());
        issue.codes = vec!["harfanglab_sigma_level".into(), "yara_include".into()];
        assert_eq!(
            model_codes(&issue),
            ["harfanglab_sigma_level", "yara_include"]
        );
        // Text that looks like a model's message is not read.
        let text = Diagnostic::error(
            "schema_validation",
            "HarfangLabConfig validation failed with code(s): yara_include",
        );
        assert!(model_codes(&text).is_empty());
        // Only a schema_validation finding carries a model's codes.
        let mut other = Diagnostic::error("invalid_ref", "m");
        other.codes = vec!["yara_include".into()];
        assert!(model_codes(&other).is_empty());
        // Bitdefender reports each YARA code as its own finding.
        let own = Diagnostic::error("bitdefender_yara_include", "included");
        assert_eq!(model_codes(&own), ["bitdefender_yara_include"]);
    }

    /// #1945: `graylog_title_duplicate`, `exabeam_name_duplicate` and
    /// `google_secops_name_duplicate` index the rules once and find each by its UUID, so their work grows with the
    /// rules, not with their square (a scan of every rule per rule).
    #[test]
    fn cross_rule_checks_look_at_each_rule_a_bounded_number_of_times() {
        use std::sync::Arc;

        use crate::fs::{FileSystem, MemoryFs};
        use crate::root::RootOptions;
        use crate::workspace::{Options as WorkspaceOptions, Workspace};

        let steps = |n: usize| {
            let fs = Arc::new(MemoryFs::new());
            fs.create_dir("/ws/.opentide/configurations");
            fs.create_dir("/ws/objects/rules");
            for i in 0..n {
                // Every tenth rule shares its titles with the one before it.
                let name = format!("Rule é {}", i - usize::from(i % 10 == 9));
                fs.write(
                    format!("/ws/objects/rules/r{i}.yaml"),
                    format!(
                        "name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8000-{i:012}\n  \
                         schema: rule::1.1\nconfigurations:\n  graylog:\n    enabled: true\n  \
                         exabeam:\n    enabled: true\n  google_secops:\n    enabled: true\n  \
                         carbon_black_cloud:\n    query: q\n  bitdefender:\n    enabled: true\n"
                    ),
                );
            }
            let ws = Workspace::open(
                Arc::clone(&fs) as Arc<dyn FileSystem>,
                WorkspaceOptions {
                    roots: RootOptions {
                        repo: Some(PathBuf::from("/ws")),
                        cwd: PathBuf::from("/ws"),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap();
            let before = CROSS_RULE_STEPS.get();
            let validation = validate(&ws, &Options::default());
            let found = |code: &str| {
                validation
                    .report
                    .issues
                    .iter()
                    .chain(&validation.report.warnings)
                    .filter(|d| d.code == code)
                    .count()
            };
            assert_eq!(found("graylog_title_duplicate"), n / 10 * 2);
            assert_eq!(found("exabeam_name_duplicate"), n / 10 * 2);
            assert_eq!(found("google_secops_name_duplicate"), n / 10 * 2);
            assert_eq!(found("carbon_black_report_collision"), n / 10 * 2);
            assert_eq!(found("bitdefender_name_duplicate"), n / 10 * 2);
            CROSS_RULE_STEPS.get() - before
        };
        let (small, large) = (steps(100), steps(400));
        assert!(
            large < small * 8,
            "{small} steps for 100 rules, {large} for 400"
        );
    }

    /// #2122: a run narrowed to one file after an edit that keeps every
    /// object's UUID, family and name (a keystroke) makes no object
    /// vocabulary again and no name of a UUID's row, and after each edit
    /// the kept workspace reports what a fresh one does, and holds the
    /// vocabularies a fresh one makes: a rename, an objective's UUID changed
    /// and back (the open rule's `detection_model` names no objective, then
    /// one), a UUID written twice.
    #[test]
    fn a_keystroke_s_run_makes_nothing_per_object_and_reports_what_a_fresh_run_does() {
        use std::sync::Arc;

        use crate::fs::{FileSystem, MemoryFs};
        use crate::root::RootOptions;
        use crate::workspace::{Change, Options as WorkspaceOptions, Workspace};

        const RULES: usize = 40;
        const RULE: &str = include_str!("../../../testdata/objects/rules/rule-1.0.yaml");
        const OBJECTIVE: &str = include_str!("../../../testdata/objects/objective-1.0.yaml");
        const RULE_UUID: &str = "00000000-0000-4000-8003-000000000001";
        const OBJECTIVE_UUID: &str = "00000000-0000-4000-8002-000000000001";
        let rule = |i: usize| {
            RULE.replace(RULE_UUID, &format!("00000000-0000-4000-8003-{i:012}"))
                .replace("Sentinel KQL Rule", &format!("Règle é😀 {i}"))
        };
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.write("/ws/objects/objectives/o.yaml", OBJECTIVE);
        for i in 0..RULES {
            fs.write(format!("/ws/objects/rules/r{i}.yaml"), rule(i));
        }
        let options = || WorkspaceOptions {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        };
        let mut ws = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let selection = Selection {
            files: vec!["/ws/objects/rules/r0.yaml".to_owned()],
            ..Selection::default()
        };
        let narrowed = |ws: &Workspace| {
            let run = validate(
                ws,
                &Options {
                    selection: Some(&selection),
                    ..Options::default()
                },
            );
            (run.report.issues, run.report.warnings)
        };
        // The work a narrowed run does: objects put in an object vocabulary,
        // and names of UUID rows made.
        let counted = |ws: &Workspace| {
            let before = (objects::object_vocabulary_steps(), ID_ROWS_NAMED.get());
            let found = narrowed(ws);
            let after = (objects::object_vocabulary_steps(), ID_ROWS_NAMED.get());
            (found, (after.0 - before.0, after.1 - before.1))
        };
        let fresh = || Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let (_, first) = counted(&ws);
        assert_eq!(first.0, RULES + 1, "the first run makes the vocabularies");
        let mut edit = |path: &str, text: String| {
            fs.write(path, text);
            ws.invalidate(&[Change::changed(path)]).unwrap();
            let (found, work) = counted(&ws);
            let fresh = fresh();
            assert_eq!(found, narrowed(&fresh), "after the edit of {path}");
            // What the kept vocabularies are made of is what they are made
            // of in a fresh workspace.
            assert_eq!(
                format!("{:?}", ws.validate_vocabularies()),
                format!("{:?}", fresh.validate_vocabularies()),
                "after the edit of {path}"
            );
            (found, work)
        };
        // Keystrokes in the open rule's description and in another rule's:
        // nothing per object.
        let r0 = "/ws/objects/rules/r0.yaml";
        let r1 = "/ws/objects/rules/r1.yaml";
        let (_, work) = edit(r0, rule(0).replace("Minimal valid", "Une règle é"));
        assert_eq!(work, (0, 0), "a keystroke in the open rule");
        let (_, work) = edit(r1, rule(1).replace("Minimal valid", "Une règle é"));
        assert_eq!(work, (0, 0), "a keystroke in another rule");
        // Another rule's name: the vocabularies are made again.
        let (_, work) = edit(r1, rule(1).replacen("name: Règle é😀 1", "name: Autre", 1));
        assert_eq!(work.0, RULES + 1, "a rename");
        // The objective's UUID: the open rule's `detection_model` names no
        // objective, then names it again.
        let objective = "/ws/objects/objectives/o.yaml";
        let other = "00000000-0000-4000-8002-0000000000ff";
        let (found, _) = edit(objective, OBJECTIVE.replace(OBJECTIVE_UUID, other));
        assert!(
            found.0.iter().any(|d| d.code == "invalid_ref"),
            "{found:#?}"
        );
        let (found, _) = edit(objective, OBJECTIVE.to_owned());
        assert!(found.0.is_empty(), "{found:#?}");
        // Another rule takes the open rule's UUID: a row is named for each.
        let (found, work) = edit(
            r1,
            rule(1).replace(
                "00000000-0000-4000-8003-000000000001",
                "00000000-0000-4000-8003-000000000000",
            ),
        );
        assert!(
            found.0.iter().any(|d| d.code == "duplicate_id"),
            "{found:#?}"
        );
        assert_eq!(work.1, 2, "the duplicate's name and its original's");
    }

    /// The workspace and the edits of the keystroke test below.
    mod keystroke {
        use std::sync::Arc;

        use super::*;
        use crate::fs::{FileSystem, MemoryFs};
        use crate::root::RootOptions;
        use crate::workspace::{Change, Invalidation, Options as WorkspaceOptions, Workspace};

        const KEY_RULES: usize = 40;
        const KEY_OBJECTIVE: &str = include_str!("../../../testdata/objects/objective-1.0.yaml");
        const KEY_BLOCKS: &str = "  graylog:\n    enabled: true\n  exabeam:\n    enabled: true\n  \
                                  google_secops:\n    enabled: true\n  carbon_black_cloud:\n    \
                                  query: process_name:cmd.exe\n  harfanglab:\n    sigma: {}\n  \
                                  bitdefender:\n    enabled: true\n";

        type Found = (Vec<Diagnostic>, Vec<Diagnostic>);

        fn key_rule_with(i: usize, name: &str, blocks: &str) -> String {
            format!(
                "name: {name}\nmetadata:\n  uuid: 00000000-0000-4000-8003-{i:012}\n  \
                 schema: rule::1.1\ndescription: typed\nconfigurations:\n{blocks}"
            )
        }

        fn key_rule(i: usize) -> String {
            // The open rule's Graylog title is `7`; rule 3's name is the number 7.
            let r0_blocks = KEY_BLOCKS.replace(
                "  graylog:\n    enabled: true\n",
                "  graylog:\n    enabled: true\n    name: \"7\"\n",
            );
            match i {
                0 => key_rule_with(0, "Règle é😀 0", &r0_blocks),
                3 => key_rule_with(3, "7", KEY_BLOCKS),
                _ => key_rule_with(i, &format!("Règle é😀 {i}"), KEY_BLOCKS),
            }
        }

        fn key_path(i: usize) -> String {
            format!("/ws/objects/rules/r{i}.yaml")
        }

        fn key_write(i: usize, text: String) -> (Vec<(String, Option<String>)>, Vec<Change>) {
            (
                vec![(key_path(i), Some(text))],
                vec![Change::changed(key_path(i))],
            )
        }

        fn key_codes(found: &Found) -> BTreeSet<String> {
            found
                .0
                .iter()
                .chain(&found.1)
                .map(|d| d.code.clone())
                .filter(|code| code.contains("duplicate") || code.contains("collision"))
                .collect()
        }

        fn key_set(names: &[&str]) -> BTreeSet<String> {
            names.iter().map(|name| (*name).to_owned()).collect()
        }

        fn key_options() -> WorkspaceOptions {
            WorkspaceOptions {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            }
        }

        /// A kept workspace over a file system the test edits.
        struct Keystroke {
            fs: Arc<MemoryFs>,
            ws: Workspace,
            selection: Selection,
        }

        impl Keystroke {
            fn open() -> Self {
                let fs = Arc::new(MemoryFs::new());
                fs.create_dir("/ws/.opentide/configurations");
                fs.write("/ws/objects/objectives/o.yaml", KEY_OBJECTIVE);
                for i in 0..KEY_RULES {
                    fs.write(key_path(i), key_rule(i));
                }
                let ws =
                    Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, key_options()).unwrap();
                Self {
                    fs,
                    ws,
                    selection: Selection {
                        files: vec![key_path(0)],
                        ..Selection::default()
                    },
                }
            }

            fn narrowed(&self, ws: &Workspace) -> Found {
                let run = validate(
                    ws,
                    &Options {
                        selection: Some(&self.selection),
                        ..Options::default()
                    },
                );
                (run.report.issues, run.report.warnings)
            }

            fn fresh(&self) -> Workspace {
                Workspace::open(Arc::clone(&self.fs) as Arc<dyn FileSystem>, key_options()).unwrap()
            }

            /// The rules the cross-rule checks looked at, each rule grouped and
            /// each one asked about counting one.
            fn counted(&self, ws: &Workspace) -> (Found, usize) {
                let before = CROSS_RULE_STEPS.get();
                let found = self.narrowed(ws);
                (found, CROSS_RULE_STEPS.get() - before)
            }

            /// Each edit is checked against a fresh workspace; it returns the
            /// invalidation, what the open rule reports, and the steps.
            fn edit(
                &mut self,
                what: &str,
                writes: &[(String, Option<String>)],
                changes: &[Change],
            ) -> (Invalidation, Found, usize) {
                for (path, text) in writes {
                    match text {
                        Some(text) => self.fs.write(path, text.clone()),
                        None => assert!(self.fs.remove(path), "{path}"),
                    }
                }
                let done: Invalidation = self.ws.invalidate(changes).unwrap();
                let (found, steps) = self.counted(&self.ws);
                let fresh = self.fresh();
                assert_eq!(found, self.narrowed(&fresh), "{what}");
                assert!(
                    self.ws.name_groups() == fresh.name_groups(),
                    "{what}: the groups are stale"
                );
                (done, found, steps)
            }
        }

        fn keystrokes(k: &mut Keystroke) {
            // Keystrokes in the open rule and in another: one step per check.
            let (writes, changes) = key_write(0, key_rule(0).replace("typed", "typed é"));
            let (_, found, steps) = k.edit("a keystroke in the open rule", &writes, &changes);
            assert_eq!(
                (steps, key_codes(&found)),
                (6, key_set(&[])),
                "a keystroke in the open rule"
            );
            let (writes, changes) = key_write(1, key_rule(1).replace("typed", "typed é"));
            let (done, _, steps) = k.edit("a keystroke in another rule", &writes, &changes);
            assert_eq!(steps, 6, "a keystroke in another rule");
            assert!(
                !done.identity_changed && done.crossed == crate::Crossed::Nothing,
                "{done:?}"
            );
        }

        fn renames(k: &mut Keystroke) {
            // Another rule renamed to the open rule's name: Exabeam's and Google
            // SecOps' names, which fall back on it, are the open rule's.
            let (writes, changes) = key_write(1, key_rule_with(1, "Règle é😀 0", KEY_BLOCKS));
            let (_, found, steps) = k.edit("a rename", &writes, &changes);
            assert!(steps > 2 * KEY_RULES, "a rename groups the rules again");
            assert_eq!(
                key_codes(&found),
                key_set(&[
                    "bitdefender_name_duplicate",
                    "carbon_black_report_collision",
                    "exabeam_name_duplicate",
                    "google_secops_name_duplicate"
                ])
            );
            let (writes, changes) = key_write(1, key_rule(1));
            let (_, found, _) = k.edit("the rename undone", &writes, &changes);
            assert_eq!(key_codes(&found), key_set(&[]));
        }

        fn platform_blocks(k: &mut Keystroke) {
            // A platform block: rule 2's Exabeam name, then its Google SecOps
            // name, then its Graylog block turned off and on.
            let exabeam = KEY_BLOCKS.replace(
                "  exabeam:\n    enabled: true\n",
                "  exabeam:\n    enabled: true\n    name: RÈGLE É😀 0\n",
            );
            let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 2", &exabeam));
            let (done, found, _) = k.edit("an Exabeam name", &writes, &changes);
            assert!(
                !done.identity_changed && done.crossed != crate::Crossed::Nothing,
                "{done:?}"
            );
            assert_eq!(key_codes(&found), key_set(&["exabeam_name_duplicate"]));
            let google = KEY_BLOCKS.replace(
                "  google_secops:\n    enabled: true\n",
                "  google_secops:\n    enabled: true\n    name: r_gle_0\n",
            );
            let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 2", &google));
            let (_, found, _) = k.edit("a Google SecOps name", &writes, &changes);
            assert_eq!(
                key_codes(&found),
                key_set(&["google_secops_name_duplicate"])
            );
            let bitdefender = KEY_BLOCKS.replace(
                "  bitdefender:\n    enabled: true\n",
                "  bitdefender:\n    enabled: true\n    name: Règle é😀 0\n",
            );
            let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 2", &bitdefender));
            let (_, found, _) = k.edit("a GravityZone name", &writes, &changes);
            assert_eq!(key_codes(&found), key_set(&["bitdefender_name_duplicate"]));
            // The same name, from the rule and then from its block: only
            // where the finding is changes.
            for blocks in [KEY_BLOCKS, &bitdefender, KEY_BLOCKS] {
                let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 0", blocks));
                k.edit("a GravityZone name from elsewhere", &writes, &changes);
            }
            let graylog = |enabled: bool| {
                KEY_BLOCKS.replace(
                    "  graylog:\n    enabled: true\n",
                    &format!("  graylog:\n    enabled: {enabled}\n    name: \"7\"\n"),
                )
            };
            let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 2", &graylog(true)));
            let (_, found, _) = k.edit("a Graylog title", &writes, &changes);
            assert_eq!(key_codes(&found), key_set(&["graylog_title_duplicate"]));
            let (writes, changes) = key_write(2, key_rule_with(2, "Règle é😀 2", &graylog(false)));
            let (_, found, _) = k.edit("a Graylog block turned off", &writes, &changes);
            assert_eq!(key_codes(&found), key_set(&[]));
            // A HarfangLab block: rule 1 takes the open rule's name with a
            // YARA block, then a Sigma block of the open rule's kind. The
            // finding is on rule 1, outside the run; the kind alone changing
            // is what the kept groups must see.
            let yara = KEY_BLOCKS.replace(
                "  harfanglab:\n    sigma: {}\n",
                "  harfanglab:\n    yara: {}\n",
            );
            let (writes, changes) = key_write(1, key_rule_with(1, "Règle é😀 0", &yara));
            k.edit(
                "a HarfangLab YARA rule of the open rule's name",
                &writes,
                &changes,
            );
            let (writes, changes) = key_write(1, key_rule_with(1, "Règle é😀 0", KEY_BLOCKS));
            let (done, _, _) = k.edit("a HarfangLab block of another kind", &writes, &changes);
            assert!(
                !done.identity_changed && done.crossed != crate::Crossed::Nothing,
                "{done:?}"
            );
            assert_eq!(
                k.ws.name_groups()
                    .harfanglab
                    .duplicate("00000000-0000-4000-8003-000000000001")
                    .map(|found| found.earlier.as_str()),
                Some("00000000-0000-4000-8003-000000000000")
            );
            let (writes, changes) = key_write(1, key_rule(1));
            k.edit("rule 1 renamed back", &writes, &changes);
        }

        fn text_names(k: &mut Keystroke) {
            // Rule 3's name, the number 7, becomes the text "7": it is the
            // fallback of its Graylog title, which is now the open rule's. Its
            // name is written `7` either way, and its blocks are the same; the
            // file name lint expects is made of the text alone.
            let (writes, changes) = key_write(3, key_rule_with(3, "\"7\"", KEY_BLOCKS));
            let (done, found, _) = k.edit("a name that becomes text", &writes, &changes);
            assert!(
                done.identity_changed && done.crossed != crate::Crossed::Nothing,
                "{done:?}"
            );
            assert_eq!(key_codes(&found), key_set(&["graylog_title_duplicate"]));
            let (writes, changes) = key_write(3, key_rule(3));
            k.edit("the name a number again", &writes, &changes);
        }

        fn uuids_and_yaml(k: &mut Keystroke) {
            // UUIDs: rule 1 takes another, then the open rule's, then its own.
            let uuid =
                |text: String, to: &str| text.replace("00000000-0000-4000-8003-000000000001", to);
            let (writes, changes) =
                key_write(1, uuid(key_rule(1), "00000000-0000-4000-8003-000000009999"));
            k.edit("another UUID", &writes, &changes);
            let (writes, changes) =
                key_write(1, uuid(key_rule(1), "00000000-0000-4000-8003-000000000000"));
            let (_, found, _) = k.edit("the open rule's UUID", &writes, &changes);
            assert!(key_codes(&found).contains("duplicate_id"), "{found:#?}");
            let (writes, changes) = key_write(1, key_rule(1));
            k.edit("its own UUID", &writes, &changes);

            // A file that stops parsing, then parses again.
            let (writes, changes) = key_write(1, "name: [\n".to_owned());
            k.edit("broken YAML", &writes, &changes);
            let (writes, changes) = key_write(1, key_rule(1));
            k.edit("the YAML mended", &writes, &changes);
        }

        fn files(k: &mut Keystroke) {
            // A file created with the open rule's name, renamed, deleted.
            let new = "/ws/objects/rules/new.yaml".to_owned();
            let moved = "/ws/objects/rules/moved.yaml".to_owned();
            let created = key_rule_with(KEY_RULES, "Règle é😀 0", KEY_BLOCKS);
            let (_, found, _) = k.edit(
                "a file created",
                &[(new.clone(), Some(created.clone()))],
                &[Change::created(&new)],
            );
            assert!(!key_codes(&found).is_empty(), "{found:#?}");
            k.edit(
                "a file renamed",
                &[(new.clone(), None), (moved.clone(), Some(created))],
                &Change::renamed(&new, &moved),
            );
            let (_, found, _) = k.edit(
                "a file deleted",
                &[(moved.clone(), None)],
                &[Change::deleted(&moved)],
            );
            assert_eq!(key_codes(&found), key_set(&[]));
        }

        fn configuration(k: &mut Keystroke) {
            // The configuration (a Graylog tenant), and a path outside the
            // workspace, which loads it again.
            let graylog_toml = "/ws/.opentide/configurations/platforms/graylog.toml".to_owned();
            k.edit(
                "a Graylog tenant",
                &[(
                    graylog_toml.clone(),
                    Some("[[tenants]]\nname = \"main\"\n".to_owned()),
                )],
                &[Change::created(&graylog_toml)],
            );
            k.edit(
                "a path outside",
                &[],
                &[Change::changed("/elsewhere/notes.txt")],
            );
        }

        fn objective(k: &mut Keystroke) {
            // Two edits that assemble the index again and change no name: the
            // objective's, and a keystroke while another copy holds the index.
            let objective = "/ws/objects/objectives/o.yaml".to_owned();
            let (_, _, steps) = k.edit(
                "an objective",
                &[(
                    objective.clone(),
                    Some(KEY_OBJECTIVE.replace("Detect credential", "Detect é credential")),
                )],
                &[Change::changed(&objective)],
            );
            assert_eq!(steps, 6, "an objective's edit groups no rule");
            let held = k.ws.clone();
            let (writes, changes) = key_write(5, key_rule(5).replace("typed", "typed again"));
            let (_, _, steps) = k.edit("a keystroke while the index is held", &writes, &changes);
            assert_eq!(steps, 6, "a keystroke while the index is held");
            drop(held);
        }

        pub(super) fn run() {
            let mut k = Keystroke::open();
            let (_, first) = k.counted(&k.ws);
            assert!(
                first > 2 * KEY_RULES,
                "the first run groups the rules: {first}"
            );
            let k = &mut k;
            keystrokes(k);
            renames(k);
            platform_blocks(k);
            text_names(k);
            uuids_and_yaml(k);
            files(k);
            configuration(k);
            objective(k);
        }
    }

    /// #2122: a run narrowed to one rule after an edit that changes no
    /// rule's name, UUID or compared block (a keystroke) groups no rule by
    /// name again: it asks the workspace's kept groups about the one rule.
    /// After every kind of edit that can change what the groups are made of
    /// (a rename, a platform block, a name that becomes text, a UUID, a
    /// file created, deleted or renamed, a file that stops parsing, the
    /// configuration, a path outside the workspace) and two that rebuild
    /// the index without changing them (an objective, an index another
    /// copy holds), the kept workspace reports what a fresh one does and
    /// holds the groups a fresh one makes.
    #[test]
    fn a_keystroke_s_run_groups_no_rule_and_the_kept_groups_are_a_fresh_workspace_s() {
        keystroke::run();
    }

    /// #2122: a run places its findings from the index's documents, looked
    /// up one by one for the first files and from a table of every file
    /// after (`annotate::Sources`). A run over every object (findings in
    /// more files than are looked up one by one, a UUID written twice) and
    /// runs narrowed to each file place each finding at the same line and
    /// column, the displaced duplicate's from its own text.
    #[test]
    fn findings_are_placed_alike_in_a_full_run_and_in_one_narrowed_to_a_file() {
        use std::sync::Arc;

        use crate::fs::{FileSystem, MemoryFs};
        use crate::root::RootOptions;
        use crate::workspace::{Options as WorkspaceOptions, Workspace};

        const RULES: usize = 12;
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.create_dir("/ws/objects/rules");
        for i in 0..RULES {
            // The last two rules share a UUID that is not one, so that the
            // displaced file has a finding of its own; each rule's padding
            // moves its fields to lines of its own.
            let uuid = if i < RULES - 2 {
                format!("00000000-0000-4000-8000-{i:012}")
            } else {
                "pas-un-uuid-é".to_owned()
            };
            let padding = "# é😀\n".repeat(i);
            fs.write(
                format!("/ws/objects/rules/r{i}.yaml"),
                format!(
                    "{padding}name: Règle é😀 {i}\nmetadata:\n  uuid: {uuid}\n  \
                     schema: rule::1.1\nstatus: NOPE\nconfigurations:\n  sentinel:\n    \
                     enabled: 3\n"
                ),
            );
        }
        let ws = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            WorkspaceOptions {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        type Placed = (
            Option<PathBuf>,
            String,
            Vec<String>,
            Option<usize>,
            Option<usize>,
        );
        let placed = |validation: Validation| -> BTreeSet<Placed> {
            validation
                .report
                .issues
                .into_iter()
                .chain(validation.report.warnings)
                .map(|d| (d.file_path, d.code, d.field_path, d.line, d.column))
                .collect()
        };
        let full = placed(validate(&ws, &Options::default()));
        let files: BTreeSet<&PathBuf> = full.iter().filter_map(|p| p.0.as_ref()).collect();
        assert_eq!(files.len(), RULES, "{full:#?}");
        assert!(
            full.iter()
                .all(|(file, _, _, line, _)| file.is_none() || line.is_some()),
            "{full:#?}"
        );
        assert!(
            full.iter().any(|(_, code, _, _, _)| code == "duplicate_id"),
            "{full:#?}"
        );
        for file in files {
            let selection = Selection {
                files: vec![file.display().to_string()],
                ..Selection::default()
            };
            let narrowed = placed(validate(
                &ws,
                &Options {
                    selection: Some(&selection),
                    ..Options::default()
                },
            ));
            // What has no file (`scope_no_match` for the displaced file,
            // which holds no object) is placed nowhere.
            let narrowed: Vec<&Placed> = narrowed.iter().filter(|p| p.0.is_some()).collect();
            assert!(!narrowed.is_empty(), "{}", file.display());
            for finding in narrowed {
                assert!(
                    full.contains(finding),
                    "{finding:?}, placed in a run narrowed to {}, is not in the full run's",
                    file.display()
                );
            }
        }
    }

    #[test]
    fn workers_follow_the_cores_and_never_outnumber_the_items() {
        let cores = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
        assert_eq!(workers(0), 0);
        assert_eq!(workers(1), 0, "one item runs on one thread");
        for items in [2, 3, 32, 1000] {
            let expected = if cores < 2 { 0 } else { items.min(cores) };
            assert_eq!(workers(items), expected, "{items} items on {cores} cores");
        }
    }

    /// The platform codes no `schema` finding carries under its own name,
    /// each with where it comes from ([`every_platform_code_is_placed`]).
    const ELSEWHERE: &[(&str, &str)] = &[
        // The query engines' codes: the `queries` check's (`source: engine`).
        ("elastic_dataset_not_declared", "engine"),
        // A Defender block against its query's output (#1885): the KQL
        // engine's errors and lint's advisories.
        ("microsoft_defender_column_not_in_output", "engine"),
        ("microsoft_defender_required_columns", "engine"),
        ("microsoft_defender_column_type", "engine"),
        ("microsoft_defender_unprojected_output", "engine"),
        // Microsoft's documented NRT restrictions (#1890): lint's advisory.
        ("microsoft_defender_nrt_query", "engine"),
        // A Sysdig rule's names against the workspace's `[[macros]]` and
        // `[[lists]]` of `sysdig.toml` (#3493, #3560): the Falco engine's
        // error, and the entries' own findings from the configuration check.
        ("sysdig_falco_not_deployed", "engine"),
        ("sysdig_falco_base_missing", "engine"),
        ("sysdig_falco_name_taken", "engine"),
        ("sysdig_falco_config", "configuration"),
        ("sysdig_falco_tenant", "configuration"),
        ("sysdig_falco_duplicate", "configuration"),
        ("sysdig_falco_file_moved", "configuration"),
        // A Splunk rule's macro calls against the `[[macros]]` of
        // `splunk.toml` (#3554): the queries check's; the entries' own
        // findings are the configuration check's.
        ("splunk_macro_config", "configuration"),
        ("splunk_macro_tenant", "configuration"),
        ("splunk_macro_name", "configuration"),
        ("splunk_macro_args", "configuration"),
        ("splunk_macro_duplicate", "configuration"),
        ("splunk_macro_cycle", "configuration"),
        ("splunk_macro_definition", "engine"),
        ("splunk_macro_call", "engine"),
        ("splunk_macro_unknown", "engine"),
        ("splunk_macro_arity", "engine"),
        ("splunk_macro_not_deployed", "engine"),
        ("splunk_macro_not_visible", "engine"),
        ("splunk_macro_depth", "engine"),
        ("splunk_macro_expansion", "engine"),
        ("graylog_leading_wildcard", "engine"),
        ("graylog_regex_unsupported", "engine"),
        ("graylog_regex_operator", "engine"),
        ("graylog_regex_quote", "engine"),
        ("graylog_open_range", "engine"),
        ("graylog_double_backslash", "engine"),
        ("graylog_analyzed_field", "engine"),
        ("graylog_schema_field", "engine"),
        ("bitdefender_yara_ascii", "engine"),
        ("bitdefender_yara_size", "engine"),
        ("exabeam_parse_error", "engine"),
        ("exabeam_implicit_operator", "engine"),
        ("exabeam_not_equal", "engine"),
        ("exabeam_bare_wildcard", "engine"),
        ("exabeam_leading_slash", "engine"),
        ("exabeam_free_text_special", "engine"),
        ("exabeam_unknown_function", "engine"),
        ("exabeam_function_arity", "engine"),
        ("exabeam_regex", "engine"),
        ("exabeam_range", "engine"),
        ("exabeam_ipv6_range", "engine"),
        ("exabeam_time_exact", "engine"),
        ("exabeam_context_table_or", "engine"),
        ("exabeam_context_table_limit", "engine"),
        ("exabeam_advanced_in_rule", "engine"),
        ("exabeam_keyword_case", "engine"),
        ("exabeam_clause_order", "engine"),
        ("exabeam_pipe_limit", "engine"),
        ("exabeam_rgx_extract_limit", "engine"),
        ("exabeam_reserved_alias", "engine"),
        ("exabeam_group_by_select_star", "engine"),
        ("exabeam_group_by_column", "engine"),
        ("exabeam_foreach_clause", "engine"),
        ("exabeam_foreach_reference", "engine"),
        ("exabeam_foreach_position", "engine"),
        ("exabeam_mixed_boolean", "engine"),
        ("exabeam_implicit_and", "engine"),
        ("exabeam_single_group", "engine"),
        ("exabeam_pipe_misuse", "engine"),
        ("exabeam_wildcard_in_phrase", "engine"),
        ("exabeam_unquoted_value", "engine"),
        ("exabeam_legacy_regex", "engine"),
        ("exabeam_unknown_field", "engine"),
        ("exabeam_string_field_number", "engine"),
        ("exabeam_unknown_value", "engine"),
        ("datadog_parse_error", "engine"),
        ("datadog_unescaped_special", "engine"),
        ("datadog_regex", "engine"),
        ("datadog_cidr", "engine"),
        ("datadog_range", "engine"),
        ("datadog_mixed_boolean", "engine"),
        ("datadog_lowercase_operator", "engine"),
        ("datadog_curly_quote", "engine"),
        ("datadog_wildcard_in_phrase", "engine"),
        ("datadog_unescaped_colon", "engine"),
        ("datadog_symbol_operator", "engine"),
        ("datadog_detached_operator", "engine"),
        ("datadog_full_text_in_rule", "engine"),
        ("datadog_calculated_field_in_rule", "engine"),
        ("datadog_pipelines_only", "engine"),
        ("datadog_unknown_attribute", "engine"),
        ("datadog_comparison_without_colon", "engine"),
        ("datadog_duration_in_rule", "engine"),
        ("datadog_cidr_as_value", "engine"),
        ("datadog_slash_regex", "engine"),
        ("datadog_or_free_text", "engine"),
        ("datadog_ocsf_attribute", "engine"),
        ("datadog_ocsf_value", "engine"),
        // Named checks that report their codes inside one
        // `schema_validation` finding (`<Model> validation failed with
        // code(s): ...`), which the `schema` check fails on.
        ("sysdig_rule_shape", "schema_validation"),
        ("sysdig_tuning_keys", "schema_validation"),
        ("sysdig_priority", "schema_validation"),
        ("sysdig_exception_shape", "schema_validation"),
        ("sysdig_definition_name", "schema_validation"),
        ("sysdig_definition_duplicate", "schema_validation"),
        ("sysdig_definition_order", "schema_validation"),
        ("sysdig_list_in_value", "schema_validation"),
        ("sysdig_list_self_reference", "schema_validation"),
        // The language server's checks against the tenants' snapshots
        // (#3453): no workspace check reads a snapshot.
        ("sysdig_policy_missing", "deploy and editor"),
        ("sysdig_policy_type_mismatch", "deploy and editor"),
        // Deploy's preflight and doctor --live, from the tenant's policies
        // (#3451), and the editor, from the snapshots (#3453): no workspace
        // check reads a tenant.
        ("sysdig_policy_managed", "deploy and editor"),
        ("sysdig_policy_disabled", "deploy and editor"),
        // doctor --live's reads of a HarfangLab token's access (#4217): no workspace
        // check reads a tenant.
        ("harfanglab_write_unconfirmed", "doctor"),
        ("harfanglab_yara_unreadable", "doctor"),
        ("harfanglab_source_missing", "doctor"),
        ("harfanglab_source_unchecked", "doctor"),
        ("harfanglab_rule_kind", "schema_validation"),
        ("harfanglab_yara_form", "schema_validation"),
        ("harfanglab_yara_section_header", "schema_validation"),
        ("harfanglab_yara_import", "schema_validation"),
        ("harfanglab_yara_rule_name", "schema_validation"),
        ("harfanglab_yara_os", "schema_validation"),
        ("harfanglab_yara_score", "schema_validation"),
        ("harfanglab_sigma_name", "schema_validation"),
        // A Sysdig tenant's `[[tenants.setup.policies]]`: the `configuration`
        // check's finding, and deploy's warning on a label the tenant names
        // otherwise (#3447).
        ("sysdig_tenant_policies", "configuration"),
        // And the editor's, at a label in sysdig.toml (#3453).
        ("sysdig_policy_renamed", "deploy and editor"),
    ];

    /// Every platform's code in `opentide_core::codes::ALL` (named
    /// `<platform>_...` after a platform of the registry) has its place: a
    /// finding the `schema` check fails on (a model's constraint code, or
    /// one of its own codes), a block advisory (a warning), or a code no
    /// `schema` finding carries, named below with where it comes from. A new
    /// platform code fails here until it is placed, so the `schema` check's
    /// status cannot miss it (#1893).
    #[test]
    fn every_platform_code_is_placed() {
        use opentide_schema::objects::platform as models;
        let prefixes: Vec<String> = opentide_schema::platforms::PLATFORMS
            .iter()
            .map(|platform| format!("{}_", platform.id))
            .collect();
        let schema: BTreeSet<&str> = models::constraint_codes()
            .chain(Check::Schema.issue_codes().iter().copied())
            .collect();
        let advisories: BTreeSet<&str> = models::bitdefender::advisories::ADVISORY_CODES
            .into_iter()
            .chain(models::graylog::ADVISORY_CODES)
            .chain(models::exabeam::ADVISORY_CODES)
            .chain(models::microsoft_defender::ADVISORY_CODES)
            .chain(models::google_secops::advisories::ADVISORY_CODES)
            .chain(models::datadog::ADVISORY_CODES)
            .chain(models::harfanglab::yara::ADVISORY_CODES)
            .chain(models::harfanglab::ADVISORY_CODES)
            .chain(models::splunk::ADVISORY_CODES)
            .collect();
        let elsewhere: BTreeSet<&str> = ELSEWHERE.iter().map(|(code, _)| *code).collect();
        let mut unplaced = Vec::new();
        for code in opentide_core::codes::ALL {
            if !prefixes
                .iter()
                .any(|prefix| code.starts_with(prefix.as_str()))
            {
                continue;
            }
            // A code may be both (Bitdefender's `bitdefender_criterion_field`
            // is an error on an EDR target and a warning on another), but a
            // code named below is neither.
            let checked = schema.contains(code) || advisories.contains(code);
            if elsewhere.contains(code) {
                assert!(!checked, "{code} is named below and placed too");
            } else if !checked {
                unplaced.push(*code);
            }
        }
        assert_eq!(unplaced, Vec::<&str>::new(), "platform codes with no place");
        // No stale entry: each named code still exists.
        for (code, _) in ELSEWHERE {
            assert!(opentide_core::codes::ALL.contains(code), "{code}");
        }
        // The compile check's codes (`opentide-compile`, above this crate)
        // have no entry in `codes::ALL`, but each has an `explain` page, and
        // the `schema` check runs them: a page with no place here fails.
        let pages =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../src/opentide/data/diagnostics");
        let mut compile_pages = BTreeSet::new();
        for entry in std::fs::read_dir(&pages).expect("the explain pages") {
            let name = entry
                .expect("a page")
                .file_name()
                .to_string_lossy()
                .into_owned();
            if let Some(code) = name
                .strip_suffix(".md")
                .filter(|c| c.starts_with("compile_"))
            {
                compile_pages.insert(code.to_owned());
            }
        }
        assert!(!compile_pages.is_empty(), "no compile_* pages in {pages:?}");
        let schema_compile: BTreeSet<String> = Check::Schema
            .issue_codes()
            .iter()
            .filter(|code| code.starts_with("compile_"))
            .map(|code| (*code).to_owned())
            .collect();
        assert_eq!(
            schema_compile, compile_pages,
            "the compile_* codes the schema check fails on, and the compile_* explain pages"
        );
    }

    /// A constraint code fails the `schema` check on an object's model
    /// finding only: the query engine's finding under the same code stays
    /// the `queries` check's, and a configuration file's the
    /// `configuration` check's.
    #[test]
    fn a_constraint_code_is_the_schema_checks_on_a_model_finding_only() {
        let model_constraint = |issue: &Diagnostic| verdict::model_constraint(&seen(issue));
        let model = Diagnostic::error("microsoft_defender_severity", "m").object("u", "rule");
        assert!(model_constraint(&model));
        let engine = model.clone().with("source", "engine");
        assert!(!model_constraint(&engine));
        let configuration =
            Diagnostic::error("microsoft_defender_severity", "m").object("", "configuration");
        assert!(!model_constraint(&configuration));
        assert!(!model_constraint(&Diagnostic::error(
            "kql_parse_error",
            "m"
        )));
    }

    /// The verdict reads a code at its check's place in [`Check::ALL`].
    #[test]
    fn each_check_is_at_its_place() {
        assert_eq!(
            Check::ALL.map(verdict::place),
            std::array::from_fn(|index| index)
        );
    }

    #[test]
    fn validation_codes_hold_every_checks_codes_sorted() {
        for check in Check::ALL {
            for code in check.issue_codes() {
                assert!(VALIDATION_CODES.contains(code), "{code}");
            }
        }
        for code in STRICT_EXEMPT_WARNINGS {
            assert!(VALIDATION_CODES.contains(code), "{code}");
        }
        assert!(VALIDATION_CODES.windows(2).all(|pair| pair[0] < pair[1]));
    }

    /// #1614: the YARA codes are the two prefixes', and only theirs.
    #[test]
    fn a_yara_code_starts_with_one_of_the_two_prefixes() {
        for (code, yara) in [
            ("yara_include", true),
            ("yara_", true),
            ("bitdefender_yara_include", true),
            ("harfanglab_sigma_level", false),
            ("schema_validation", false),
            ("bitdefender_include", false),
            ("not_yara_include", false),
            ("", false),
        ] {
            assert_eq!(is_yara_code(code), yara, "{code}");
        }
    }

    fn yara_finding(code: &str, file: &str, field: &[&str]) -> Diagnostic {
        Diagnostic::error(code, "m")
            .file(file)
            .at(field.iter().copied())
    }

    /// #1614: a YARA code is placed by its file, the first two parts of its
    /// field path (the `configurations` block) and the code itself.
    #[test]
    fn a_yara_code_is_placed_at_its_file_block_and_code() {
        let issue = yara_finding(
            "schema_validation",
            "/ws/objects/rules/a.yaml",
            &["configurations", "harfanglab", "yara_signature"],
        );
        assert_eq!(
            model_place(&issue, "yara_include"),
            (
                Some(PathBuf::from("/ws/objects/rules/a.yaml")),
                vec!["configurations".to_owned(), "harfanglab".to_owned()],
                "yara_include".to_owned()
            )
        );
        let unfiled = Diagnostic::error("yara_include", "m").at(["configurations"]);
        assert_eq!(
            model_place(&unfiled, "yara_x"),
            (None, vec!["configurations".to_owned()], "yara_x".to_owned())
        );
    }

    /// #1614: the model's YARA codes are those of its findings, each at its
    /// block; a constraint code and an unrelated finding's codes are not.
    #[test]
    fn the_models_yara_codes_are_its_findings_yara_codes_at_their_blocks() {
        let mut harfanglab = yara_finding(
            "schema_validation",
            "/a.yaml",
            &["configurations", "harfanglab", "yara_signature"],
        );
        harfanglab.codes = vec!["harfanglab_sigma_level".into(), "yara_include".into()];
        let bitdefender = yara_finding(
            "bitdefender_yara_import",
            "/b.yaml",
            &["configurations", "bitdefender"],
        );
        let mut other = yara_finding("invalid_ref", "/c.yaml", &["configurations", "x"]);
        other.codes = vec!["yara_include".into()];
        let block = |platform: &str| vec!["configurations".to_owned(), platform.to_owned()];
        assert_eq!(
            model_yara_codes(&[harfanglab, bitdefender, other]),
            BTreeSet::from([
                (
                    Some(PathBuf::from("/a.yaml")),
                    block("harfanglab"),
                    "yara_include".to_owned()
                ),
                (
                    Some(PathBuf::from("/b.yaml")),
                    block("bitdefender"),
                    "bitdefender_yara_import".to_owned()
                ),
            ])
        );
        assert!(model_yara_codes(&[]).is_empty());
    }

    fn keys(engine: &[Diagnostic]) -> impl Iterator<Item = (Option<&Path>, &[String], &str)> {
        engine.iter().map(|error| {
            (
                error.file_path.as_deref(),
                error.field_path.as_slice(),
                error.code.as_str(),
            )
        })
    }

    /// #1614: a model finding is dropped only when every code it carries is
    /// a YARA code the engine reported in that block of that file.
    #[test]
    fn a_model_finding_the_engine_reported_in_full_is_dropped() {
        let block = ["configurations", "harfanglab", "yara_signature"];
        let model = |codes: &[&str]| {
            let mut issue = yara_finding("schema_validation", "/a.yaml", &block);
            issue.codes = codes.iter().map(|code| (*code).to_owned()).collect();
            issue
        };
        let engine = [
            yara_finding("yara_include", "/a.yaml", &block),
            yara_finding("yara_import", "/a.yaml", &block),
            yara_finding("kql_syntax", "/a.yaml", &block),
        ];
        let kept = |issues: Vec<Diagnostic>, engine: &[Diagnostic]| -> Vec<Vec<String>> {
            without_engine_reported_yara(issues, keys(engine))
                .into_iter()
                .map(|issue| issue.codes)
                .collect()
        };
        // (codes of the model's finding, kept)
        for (codes, expected) in [
            (vec!["yara_include"], false),
            (vec!["yara_include", "yara_import"], false),
            // A code the engine did not report keeps it.
            (vec!["yara_include", "yara_hash"], true),
            // A constraint code keeps it.
            (vec!["harfanglab_sigma_level", "yara_include"], true),
            // A finding without codes is not the model's.
            (vec![], true),
        ] {
            let issue = model(&codes);
            let want: Vec<Vec<String>> = if expected {
                vec![issue.codes.clone()]
            } else {
                Vec::new()
            };
            assert_eq!(kept(vec![issue], &engine), want, "{codes:?}");
        }
        // Another file's or another block's engine finding drops nothing.
        for (file, field) in [
            ("/b.yaml", &block[..]),
            (
                "/a.yaml",
                &["configurations", "bitdefender", "yara_signature"][..],
            ),
        ] {
            let elsewhere = [yara_finding("yara_include", file, field)];
            assert_eq!(
                kept(vec![model(&["yara_include"])], &elsewhere),
                [vec!["yara_include".to_owned()]],
                "{file} {field:?}"
            );
        }
        // A model finding that is not a YARA code is kept whatever the
        // engine reported: the engine's own code is not a model code.
        let constraint = yara_finding("harfanglab_sigma_level", "/a.yaml", &block);
        assert_eq!(
            without_engine_reported_yara(vec![constraint], keys(&engine)).len(),
            1
        );
    }

    /// #1614: a query finding is placed at its platform block when it is on
    /// a block's own `query` (`configurations.<platform>.query`), else at
    /// its own path.
    #[test]
    fn a_query_finding_is_placed_at_its_block_or_its_own_path() {
        let place = |field: &[&str]| {
            let (file, path) = query_place(&yara_finding("kql_syntax", "/a.yaml", field));
            assert_eq!(file, Some(PathBuf::from("/a.yaml")));
            path
        };
        for (field, expected) in [
            (
                &["configurations", "splunk", "query"][..],
                &["configurations", "splunk"][..],
            ),
            (
                &["configurations", "splunk"][..],
                &["configurations", "splunk"][..],
            ),
            (
                &["configurations", "splunk", "x", "query"][..],
                &["configurations", "splunk", "x", "query"][..],
            ),
            (
                &["hunt", "splunk", "query"][..],
                &["hunt", "splunk", "query"][..],
            ),
            (&["query"][..], &["query"][..]),
        ] {
            assert_eq!(place(field), expected, "{field:?}");
        }
    }

    /// #1614: in one file, a finding with no line sorts before one on the
    /// first line (`yaml_line` 0), and lines sort by number.
    #[test]
    fn a_finding_without_a_line_sorts_first_in_its_file() {
        let at = |line: Option<usize>, code: &str| {
            let mut issue = Diagnostic::error(code, "m").file("/a.yaml");
            issue.yaml_line = line;
            issue
        };
        let mut issues = vec![
            at(Some(2), "b"),
            at(Some(0), "c"),
            at(None, "d"),
            at(Some(1), "a"),
        ];
        sort_errors(&mut issues);
        let order: Vec<(Option<usize>, &str)> = issues
            .iter()
            .map(|issue| (issue.yaml_line, issue.code.as_str()))
            .collect();
        assert_eq!(
            order,
            [(None, "d"), (Some(0), "c"), (Some(1), "a"), (Some(2), "b")]
        );
    }

    /// #1614: the options' debug form names each field, and whether each
    /// hook is set, not the hook.
    #[test]
    fn options_debug_names_each_field_and_whether_each_hook_is_set() {
        let shown = format!("{:?}", Options::default());
        assert!(shown.starts_with("Options { check: None, "), "{shown}");
        for field in [
            "strict: false",
            "query_check: false",
            "cve_check: false",
            "platform_configurations: false",
        ] {
            assert!(shown.contains(field), "{field} in {shown}");
        }
    }

    /// #1614: a run's `wall_ms` is its duration in milliseconds, rounded to
    /// the hundredth.
    #[test]
    fn wall_time_is_milliseconds_to_the_hundredth() {
        use std::time::Duration;
        for (elapsed, expected) in [
            (Duration::ZERO, 0.0),
            (Duration::from_micros(4), 0.0),
            (Duration::from_micros(1_234), 1.23),
            (Duration::from_micros(1_236), 1.24),
            (Duration::from_millis(250), 250.0),
            (Duration::from_secs(2), 2_000.0),
        ] {
            assert!(
                (milliseconds(elapsed) - expected).abs() < 1e-9,
                "{elapsed:?}: {} for {expected}",
                milliseconds(elapsed)
            );
        }
    }

    /// A workspace in memory with `rules` rule files and `broken` files that
    /// do not load, opened at `/ws`.
    fn rules_workspace(rules: usize, broken: usize) -> Workspace {
        use crate::fs::MemoryFs;
        use crate::root::RootOptions;
        use crate::workspace::Options as WorkspaceOptions;
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.create_dir("/ws/objects/rules");
        fs.create_dir("/ws/objects/objectives");
        for i in 0..rules {
            fs.write(
                format!("/ws/objects/rules/r{i}.yaml"),
                format!(
                    "name: Rule {i}\nmetadata:\n  uuid: 00000000-0000-4000-8000-{i:012}\n  \
                     schema: rule::1.1\n"
                ),
            );
        }
        for i in 0..broken {
            fs.write(format!("/ws/objects/rules/broken{i}.yaml"), "name: [\n");
        }
        Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            WorkspaceOptions {
                roots: RootOptions {
                    repo: Some(PathBuf::from("/ws")),
                    cwd: PathBuf::from("/ws"),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    /// #1614: the object phase runs on the threads its objects take, the
    /// UUID phase on those its files (loaded or not) take, and the run is
    /// parallel when either phase is. Each case holds whatever the cores:
    /// on one core every phase runs on one thread.
    #[test]
    fn the_phases_threads_follow_their_objects_and_files() {
        let stats = |ws: &Workspace, check: Option<Check>, selection: Option<&Selection>| {
            let stats = validate(
                ws,
                &Options {
                    check,
                    selection,
                    ..Options::default()
                },
            )
            .report
            .stats;
            (stats.object_workers, stats.id_workers, stats.parallel)
        };
        let three = rules_workspace(3, 0);
        // Both phases over three rules.
        assert_eq!(
            stats(&three, None, None),
            (workers(3), workers(3), workers(3) > 0)
        );
        // The UUID phase counts the files that did not load too.
        let four = rules_workspace(3, 1);
        assert_eq!(stats(&four, None, None).1, workers(4));
        // Only the object phase.
        assert_eq!(
            stats(&three, Some(Check::UuidFormat), None),
            (workers(3), 0, workers(3) > 0)
        );
        // Only the UUID phase: the scope selects no object.
        let objectives = Selection {
            types: vec!["objective".to_owned()],
            ..Selection::default()
        };
        assert_eq!(
            stats(&three, None, Some(&objectives)),
            (0, workers(3), workers(3) > 0)
        );
        // Neither: one rule runs on one thread.
        assert_eq!(stats(&rules_workspace(1, 0), None, None), (0, 0, false));
    }
}
