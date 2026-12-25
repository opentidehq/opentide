//! The offline query analysis (UC-2.5, #820): the query engines
//! (`opentide-analysis`) behind `opentide-workspace`'s [`QueryCheck`], for
//! the `queries` check of `validate` (and of `lint`, UC-2.3), and the pieces
//! `validate query` reads.
//!
//! Each object's queries are found and checked by the injection table of
//! `opentide-analysis`'s `tide` module (`docs/engine/ARCHITECTURE.md`, "Injection table"):
//! Sentinel and Defender KQL, Splunk SPL, the Elastic languages by `type` and
//! `language` (`threat.query` included), Carbon Black's Lucene, Sysdig's
//! Falco conditions, macros, lists, outputs and exceptions, CrowdStrike CQL
//! and response hunt queries by `system`. Each query is reported at its own
//! field path with the platform it runs on: a hunt's is its `system`, not a
//! `configurations` key (#696). The profiles are the workspace's: ES|QL is
//! checked against the lowest `setup.version` of a block's target tenants in
//! `platforms/elastic.toml` (8.19 when none says), and the datasets
//! `visibility.toml` declares are the ones the engines know.
//!
//! What counts: a query `opentide new` left as a placeholder is not checked;
//! only the engine's errors are `validate`'s (its warnings and notes are
//! `lint`'s); `--queries warn` reports them as warnings with a note.
//!
//! The datasets a workspace declares are its [`Profiles`]': each check
//! enters them on the thread that runs it, so checks of different
//! workspaces run at once, on one thread pool too, and take no lock
//! (#1142, #2199). Nothing here installs datasets for the process: a
//! language server's installation is its own.

use std::borrow::Cow;
use std::path::Path;

use crate::{LineStarts, MemoryWorkspace, Severity as EngineSeverity};
use indexmap::IndexMap;
use opentide_schema::objects::platform::graylog::{self, ConfiguredTenant};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::diagnostic::ContextValue;
use opentide_workspace::validate::annotate::relative_path;
use opentide_workspace::validate::{QueryCheck, QueryFindings, QueryObject};
use opentide_workspace::{Diagnostic, FileSystem, Severity, Workspace};
use rayon::prelude::*;

/// Graylog's `configurations` key, and the platform of its queries.
const GRAYLOG: &str = PlatformId::Graylog.as_str();

/// The engine's code for a leading `*` or `?` in a Graylog query.
const LEADING_WILDCARD: &str = "graylog_leading_wildcard";

/// `context.source` of the findings of the queries check.
pub const ENGINE_SOURCE: &str = "engine";

/// The `context` key marking an error `--queries warn` reports as a warning.
pub const REPORTED_AS_WARNING: &str = "reported_as_warning";

/// The note on a query error `--queries warn` reports as a warning.
pub const REPORTED_AS_WARNING_NOTE: &str =
    "the platform rejects this query; --queries warn reports it as a warning";

/// The workspace's log sources, which the engines read for the datasets they
/// know.
pub const VISIBILITY_CONFIGURATION: &str = ".opentide/configurations/visibility.toml";

/// Where the Elastic tenants' stack versions are read from; the engine
/// matches this path's ending, so it is passed as written here.
pub const ELASTIC_CONFIGURATION: &str = ".opentide/configurations/platforms/elastic.toml";

/// Where the Graylog tenants are read from: their `allow_leading_wildcard`
/// and `streams` decide `graylog_leading_wildcard` and `graylog_all_streams`.
pub const GRAYLOG_CONFIGURATION: &str = ".opentide/configurations/platforms/graylog.toml";

/// The engine's warnings about a dataset `visibility.toml` does not declare:
/// their help is their `opentide explain` page, not a language reference.
pub const DECLARED_DATASET_CODES: [&str; 3] = [
    "kql_table_not_declared",
    "spl_dataset_not_declared",
    "elastic_dataset_not_declared",
];

/// Code prefix, then the language and the reference a finding without a
/// suggestion points at.
pub const ENGINE_REFERENCES: [(&str, &str, &str); 17] = [
    ("kql_", "KQL", "https://learn.microsoft.com/kusto/query/"),
    (
        "spl_",
        "SPL",
        "https://docs.splunk.com/Documentation/Splunk/latest/SearchReference",
    ),
    (
        "esql_",
        "ES|QL",
        "https://www.elastic.co/docs/reference/query-languages/esql",
    ),
    (
        "eql_",
        "EQL",
        "https://www.elastic.co/docs/reference/query-languages/eql",
    ),
    (
        "kuery_",
        "Kibana KQL",
        "https://www.elastic.co/docs/reference/query-languages/kql",
    ),
    (
        "lucene_",
        "Lucene query string",
        "https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query",
    ),
    (
        "cbc_",
        "Carbon Black Cloud search fields",
        "https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/",
    ),
    (
        "ecs_",
        "ECS field",
        "https://www.elastic.co/docs/reference/ecs/ecs-field-reference",
    ),
    (
        "falco_",
        "Falco condition",
        "https://falco.org/docs/concepts/rules/conditions/",
    ),
    (
        "cql_",
        "CQL",
        "https://library.humio.com/crowdstrike-query-language/",
    ),
    ("yara_", "YARA rule", "https://virustotal.github.io/yara-x/"),
    (
        "graylog_",
        "Graylog search query",
        "https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html",
    ),
    (
        "exabeam_",
        "Exabeam Query Language",
        "https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html",
    ),
    (
        "yaral_",
        "YARA-L 2.0",
        "https://cloud.google.com/chronicle/docs/detection/yara-l-2-0-syntax",
    ),
    (
        "datadog_",
        "Datadog log search syntax",
        "https://docs.datadoghq.com/logs/explorer/search_syntax/",
    ),
    (
        "s1ql_",
        "S1QL 2.0",
        "https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md",
    ),
    (
        "sigma_",
        "Sigma specification 2.1.0",
        "https://sigmahq.io/sigma-specification/",
    ),
];

/// Whether `opentide lint` reports an engine warning of `code`: a query
/// language's (one with a reference), an Elastic advisory, Sysdig's list
/// self-reference, a continuous Defender rule's NRT finding, or an undeclared
/// dataset. 0.28.1 added Graylog's dialect:
/// before, `graylog_analyzed_field` and `graylog_regex_operator` reached the
/// editor alone.
pub fn lint_owned(code: &str) -> bool {
    opentide_schema::objects::platform::harfanglab::yara::ADVISORY_CODES.contains(&code)
        || code == opentide_core::codes::MICROSOFT_DEFENDER_NRT_QUERY
        || ENGINE_REFERENCES
            .iter()
            .any(|(prefix, _, _)| code.starts_with(prefix))
        || ELASTIC_ADVISORIES.contains(&code)
        || code == opentide_core::codes::SYSDIG_LIST_SELF_REFERENCE
        || code == opentide_core::codes::NAME_UNUSED
        || code == opentide_core::codes::QUERY_COPIED
        || DECLARED_DATASET_CODES.contains(&code)
        || DEFENDER_OUTPUT_ADVISORIES.contains(&code)
}

/// The warnings of a Microsoft Defender block checked against its query's
/// output (#1885): lint's, as its errors are `validate`'s.
const DEFENDER_OUTPUT_ADVISORIES: [&str; 2] = [
    opentide_core::codes::MICROSOFT_DEFENDER_COLUMN_TYPE,
    opentide_core::codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT,
];

/// One engine finding, in the CLI's coordinates (1-based, code points,
/// `end_column` exclusive and on `end_line`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The engine's code.
    pub code: String,
    /// The engine's severity.
    pub severity: EngineSeverity,
    /// One sentence, in opentide's words.
    pub message: String,
    /// Where it starts.
    pub line: usize,
    /// Where it starts.
    pub column: usize,
    /// The line it ends on.
    pub end_line: usize,
    /// Exclusive.
    pub end_column: usize,
    /// The field the finding is about, when the engine names one.
    pub field_path: Vec<String>,
    /// A replacement or the next step.
    pub suggestion: Option<String>,
    /// The suggestion as the engine wrote it, for a help line: in a quoted
    /// YAML query, [`Self::suggestion`] is the text written into the
    /// scalar, with its escapes (`crate::tide::shown_suggestion`, #3125).
    pub shown_suggestion: Option<String>,
    /// The dataset it says the workspace does not declare.
    pub undeclared: Option<opentide_core::datasets::UndeclaredDataset>,
}

impl Finding {
    /// Whether `validate` reports this finding as a warning of its own, where
    /// every other warning of the engine is `lint`'s (style): a Splunk search
    /// macro call that resolves nowhere or with another argument count where
    /// the tenant may still hold the macro (`splunk_macro_unknown`,
    /// `splunk_macro_arity`, which are errors once a snapshot says it does not).
    /// The file's calls are checked against what the workspace defines, so the
    /// check that reads the workspace says so; the editor reports the same.
    #[must_use]
    pub fn is_validate_warning(&self) -> bool {
        self.severity == EngineSeverity::Warning && self.code.starts_with("splunk_macro_")
    }
}

/// One query of one object file and what the engine found in it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedQuery {
    /// The platform it runs on, as a `configurations` key: a block's key, or
    /// a hunt's `system`.
    pub platform: String,
    /// `kql`, `spl`, `esql`, ...
    pub language: String,
    /// Its path in the object, list items by index.
    pub field_path: Vec<String>,
    /// Where the query starts.
    pub line: usize,
    /// Where the query starts.
    pub column: usize,
    /// The stand-in `opentide new` wrote: not checked, not counted.
    pub placeholder: bool,
    /// What the engine found.
    pub findings: Vec<Finding>,
}

impl CheckedQuery {
    /// Whether the query runs on a `configurations` block (not a hunt).
    pub fn is_rule_query(&self) -> bool {
        self.field_path.first().map(String::as_str) == Some("configurations")
    }

    /// How many of its findings are errors.
    pub fn errors(&self) -> usize {
        self.findings
            .iter()
            .filter(|finding| finding.severity == EngineSeverity::Error)
            .count()
    }
}

/// The profiles of one workspace: its Elastic tenants, read from
/// [`ELASTIC_CONFIGURATION`], and the datasets its
/// [`VISIBILITY_CONFIGURATION`] declares. Its checks use them on whatever
/// thread runs them, without installing anything for the process (#1142):
/// it needs no lock, and runs on other threads, nested thread pools
/// included, are not affected.
pub struct Profiles {
    host: MemoryWorkspace,
    /// The declared datasets every check of these profiles uses.
    datasets: crate::Datasets,
    /// Why the declared datasets could not be read, when they could not.
    pub visibility_problem: Option<String>,
    /// The workspace's Graylog tenants ([`GRAYLOG_CONFIGURATION`]); none when
    /// the file is missing or is not TOML (the configuration check reports it).
    pub graylog_tenants: Vec<ConfiguredTenant>,
    /// The workspace's snapshotted Sysdig tenants (`opentide sync sysdig`),
    /// which a Sysdig block's names resolve against (sysdig-1.1 1.7, #3493);
    /// `None` when no tenant has one.
    pub sysdig_tenants: Option<std::sync::Arc<opentide_core::sysdig::Tenants>>,
    /// The workspace's `[[macros]]` and `[[lists]]` of `sysdig.toml`, which a Sysdig block's
    /// names resolve against before the snapshot (sysdig-1.1 1.13, #3493);
    /// `None` when there are none.
    pub falco_definitions: Option<std::sync::Arc<opentide_core::sysdig::FalcoWorkspace>>,
    /// The workspace's Splunk search macros (the `[[macros]]` of
    /// `splunk.toml`, the Splunk tenants and their snapshots), which a Splunk
    /// rule's calls resolve against (splunk-macros-1.0, #3554); `None` when
    /// there is no entry and no snapshot.
    pub splunk_macros: Option<std::sync::Arc<opentide_core::splunk_macros::MacroWorkspace>>,
}

/// Why a workspace file that sets a profile could not be read
/// ([`Profiles::install`]): what `visibility_problem` says, as data.
#[derive(Debug, thiserror::Error)]
enum ProfileFileError {
    /// The file could not be read.
    #[error("{0}")]
    Read(std::io::Error),
    /// The file is not UTF-8.
    #[error("{0}")]
    Encoding(std::str::Utf8Error),
    /// The declared datasets are not a catalog.
    #[error("{0}")]
    Datasets(crate::CatalogError),
}

impl Profiles {
    /// Reads the profiles of the workspace at `root`: with its declared
    /// datasets, or the host's when there is no `visibility.toml`; none when
    /// it cannot be read or is not TOML (the configuration check reports
    /// that). Nothing is installed: the name says what it replaced.
    pub fn install(fs: &dyn FileSystem, root: Option<&Path>) -> Self {
        let read = |relative: &str| -> Result<Option<String>, ProfileFileError> {
            let Some(root) = root else {
                return Ok(None);
            };
            let path = root.join(relative);
            if !fs.is_file(&path) {
                return Ok(None);
            }
            let bytes = fs.read(&path).map_err(ProfileFileError::Read)?;
            decode(&bytes).map(Some).map_err(ProfileFileError::Encoding)
        };
        let (datasets, visibility_problem) = match read(VISIBILITY_CONFIGURATION).and_then(|text| {
            crate::Datasets::of_workspace(text.as_deref()).map_err(ProfileFileError::Datasets)
        }) {
            Ok(datasets) => (datasets, None),
            Err(problem) => (
                // The host's; the configuration check reports the file.
                crate::Datasets::of_workspace(None).unwrap_or_default(),
                Some(format!(
                    "the declared datasets could not be read: {problem}"
                )),
            ),
        };
        let files = match read(ELASTIC_CONFIGURATION) {
            Ok(Some(text)) => vec![(ELASTIC_CONFIGURATION.to_owned(), text)],
            _ => Vec::new(),
        };
        let graylog_tenants = match read(GRAYLOG_CONFIGURATION) {
            Ok(Some(text)) => opentide_schema::configuration::toml::parse(&text)
                .map(|config| graylog::tenants_of(Some(config.node())))
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        let sysdig_tenants = root
            .map(|root| {
                opentide_workspace::catalogs::sysdig::tenant_names(fs, root, |tenant, error| {
                    tracing::warn!("the Sysdig snapshot of {tenant} was not read: {error}");
                })
            })
            .filter(|tenants| !tenants.is_empty())
            .map(std::sync::Arc::new);
        let falco_definitions = root
            .and_then(|root| {
                opentide_workspace::catalogs::falco::workspace(fs, root)
                    .inspect_err(|error| {
                        tracing::warn!(
                            "the Falco definitions were not read, the configuration is not usable: {error}"
                        );
                    })
                    .ok()
            })
            .filter(|workspace| !workspace.definitions.is_empty())
            .map(std::sync::Arc::new);
        let splunk_macros = root
            .and_then(|root| {
                opentide_workspace::splunk_macros::workspace(fs, root, |tenant, error| {
                    tracing::warn!("the Splunk snapshot of {tenant} was not read: {error}");
                })
                .inspect_err(|error| {
                    tracing::warn!(
                        "the Splunk macros were not read, the configuration is not usable: {error}"
                    );
                })
                .ok()
            })
            .filter(|workspace| !workspace.is_empty())
            .map(std::sync::Arc::new);
        Self {
            host: MemoryWorkspace { files },
            datasets,
            visibility_problem,
            graylog_tenants,
            sysdig_tenants,
            falco_definitions,
            splunk_macros,
        }
    }

    /// Every query in the object file `text` (as read, after a byte-order
    /// mark), each checked in its language with its platform's profile.
    pub fn check_object(&self, text: &str) -> Vec<CheckedQuery> {
        let text = universal_newlines(text);
        self.checked_queries(&text, None)
    }

    /// [`Profiles::check_object`] of the text `document` was read from, on
    /// its tree: the queries checked are those of the document the caller
    /// checks, which is not parsed again (#4806).
    pub fn check_document(&self, document: &opentide_core::node::Document) -> Vec<CheckedQuery> {
        match universal_newlines(document.source()) {
            Cow::Borrowed(text) => self.checked_queries(text, Some(document)),
            // The tree's positions are those of the text before its line
            // endings were rewritten: the rewritten text is parsed.
            Cow::Owned(text) => self.checked_queries(&text, None),
        }
    }

    /// The queries of `text` (its line endings `\n`), read from `document`
    /// where the caller has the parse of that very text.
    fn checked_queries(
        &self,
        text: &str,
        document: Option<&opentide_core::node::Document>,
    ) -> Vec<CheckedQuery> {
        let reports = self.datasets.scope(|| {
            self.with_sysdig(|| match document {
                Some(document) => crate::analyze_queries_parsed(&self.host, document),
                None => crate::analyze_queries(&self.host, text),
            })
        });
        if reports.is_empty() {
            return Vec::new();
        }
        let lines = LineStarts::new(text);
        let styles = crate::tide::ShownStyles::new(text);
        let mut checked: Vec<CheckedQuery> = reports
            .into_iter()
            .map(|report| {
                let (line, column, _, _) = lines.convert(text, report.range);
                CheckedQuery {
                    platform: report.platform,
                    language: report.language.as_str().to_owned(),
                    field_path: report.field_path,
                    line,
                    column,
                    placeholder: report.placeholder,
                    findings: report
                        .diagnostics
                        .into_iter()
                        .map(|diagnostic| finding_in(text, &lines, &styles, diagnostic))
                        .collect(),
                }
            })
            .collect();
        self.allow_leading_wildcards(text, document, &mut checked);
        one_secops_rule(checked)
    }

    /// [`Profiles::check_object`] for a caller that runs no schema check of
    /// the object (`opentide validate query`, MCP `validate_query`): a Google
    /// SecOps rule whose `name` or `meta` deploy cannot write is reported with
    /// the rule, by the block's own code (#4676).
    pub fn check_object_alone(&self, text: &str) -> Vec<CheckedQuery> {
        let mut checked = self.check_object(text);
        let Some(rule) = checked
            .iter_mut()
            .find(|query| query.platform == crate::tide::google_secops::PLATFORM)
        else {
            return checked;
        };
        let text = universal_newlines(text);
        let lines = LineStarts::new(&text);
        let styles = crate::tide::ShownStyles::new(&text);
        rule.findings.extend(
            crate::tide::google_secops::header(&text)
                .into_iter()
                .map(|diagnostic| finding_in(&text, &lines, &styles, diagnostic)),
        );
        rule.findings
            .sort_by_key(|finding| (finding.line, finding.column));
        checked
    }

    /// [`check_query_at`] with these profiles' declared datasets.
    pub fn check_query(
        &self,
        text: &str,
        language: crate::LanguageId,
        platform: Option<&str>,
        stack: Option<&str>,
        position: crate::QueryPosition,
    ) -> Vec<Finding> {
        self.datasets
            .scope(|| check_query_at(text, language, platform, stack, position))
    }

    /// These profiles' declared datasets in use on this thread until the
    /// guard drops: for engine calls outside the checks above.
    pub fn enter(&self) -> crate::DatasetsScope {
        self.datasets.enter()
    }

    /// The Graylog queries of `text` without `graylog_leading_wildcard` when
    /// every tenant the rule's Graylog block reaches sets
    /// `allow_leading_wildcard = true`: those servers take a leading `*` or
    /// `?`. With no tenant the code stays an error.
    fn allow_leading_wildcards(
        &self,
        text: &str,
        document: Option<&opentide_core::node::Document>,
        checked: &mut [CheckedQuery],
    ) {
        let wildcard = |finding: &Finding| finding.code == LEADING_WILDCARD;
        if !checked
            .iter()
            .any(|query| query.platform == GRAYLOG && query.findings.iter().any(wildcard))
        {
            return;
        }
        let loaded;
        let document = match document {
            Some(document) => document,
            None => match opentide_schema::node::load(text) {
                Ok(document) => {
                    loaded = document;
                    &loaded
                }
                Err(_) => return, // an unparsable file keeps every finding
            },
        };
        let Some(block) = document
            .root_node()
            .and_then(|root| root.get("configurations"))
            .and_then(|configurations| configurations.get("graylog"))
        else {
            return;
        };
        let tenants: Vec<_> = self
            .graylog_tenants
            .iter()
            .map(ConfiguredTenant::view)
            .collect();
        if !graylog::leading_wildcard_allowed(block, &tenants) {
            return;
        }
        for query in checked.iter_mut().filter(|query| query.platform == GRAYLOG) {
            query.findings.retain(|finding| !wildcard(finding));
        }
    }
}

impl Profiles {
    /// Runs `f` with the workspace's Sysdig names in scope: the snapshotted
    /// tenants and the `[[macros]]` and `[[lists]]` of `sysdig.toml`.
    fn with_sysdig<R>(&self, f: impl FnOnce() -> R) -> R {
        crate::tide::with_sysdig_tenants(self.sysdig_tenants.clone(), || {
            crate::tide::with_falco_definitions(self.falco_definitions.clone(), || {
                crate::tide::with_splunk_macros(self.splunk_macros.clone(), f)
            })
        })
    }

    /// Everything the engine reports for the object file `text` at `path`
    /// (`check_file`): its queries' findings and the platform blocks'
    /// advisories. The language server publishes `validate`'s and `lint`'s
    /// findings instead, and the engine's own analysis leaves the blocks to
    /// `lint` (UC-2.6, #821), so they are asked for here.
    pub fn check_file(&self, path: &Path, text: &str) -> Vec<Finding> {
        let text = universal_newlines(text);
        let lines = LineStarts::new(&text);
        let styles = crate::tide::ShownStyles::new(&text);
        let (response, blocks) = self.datasets.scope(|| {
            self.with_sysdig(|| {
                (
                    crate::analyze(
                        &self.host,
                        crate::AnalyzeRequest {
                            uri: path.to_string_lossy().into_owned(),
                            language: crate::LanguageId::TideYaml,
                            text: text.clone().into_owned(),
                        },
                    ),
                    crate::analyze_blocks(&self.host, &text),
                )
            })
        });
        response
            .diagnostics
            .into_iter()
            .chain(blocks)
            .map(|diagnostic| finding_in(&text, &lines, &styles, diagnostic))
            .collect()
    }

    /// [`Profiles::check_file`] on `text` (its line endings `\n`), whose
    /// parse after its byte-order mark is `document`: the queries and the
    /// blocks are read from that one tree (#1233).
    fn check_parsed(&self, text: &str, document: &opentide_core::node::Document) -> Vec<Finding> {
        let lines = LineStarts::new(text);
        let styles = crate::tide::ShownStyles::new(text);
        // The workspace's datasets, on the thread of lint's job (#1142).
        let (queries, blocks) = self.datasets.scope(|| {
            self.with_sysdig(|| {
                (
                    crate::tide_diagnostics_parsed(&self.host, text, document),
                    crate::analyze_blocks_parsed(&self.host, text, document),
                )
            })
        });
        queries
            .into_iter()
            .chain(blocks)
            .map(|diagnostic| finding_in(text, &lines, &styles, diagnostic))
            .collect()
    }
}

/// One query on its own (a query file), in its own coordinates, under
/// `platform`'s dialect when one is given (`check_query`), checked as a
/// file of its language is, whatever the platform, with the
/// datasets in use on this thread: [`Profiles::check_query`] checks it with
/// a workspace's.
pub fn check_query_text(
    text: &str,
    language: crate::LanguageId,
    platform: Option<&str>,
) -> Vec<Finding> {
    check_query_at(text, language, platform, None, crate::QueryPosition::Search)
}

/// [`check_query_text`] for an Elastic `stack` (`9.5`), which ES|QL's
/// checks read.
pub fn check_query_on_stack(
    text: &str,
    language: crate::LanguageId,
    platform: Option<&str>,
    stack: Option<&str>,
) -> Vec<Finding> {
    check_query_at(
        text,
        language,
        platform,
        stack,
        crate::QueryPosition::Search,
    )
}

/// [`check_query_on_stack`] at `position`: [`crate::QueryPosition::Rule`]
/// checks the query as `platform`'s rule block checks its own. The caller
/// refuses a rule without a platform first ([`crate::validate_position`]).
pub fn check_query_at(
    text: &str,
    language: crate::LanguageId,
    platform: Option<&str>,
    stack: Option<&str>,
    position: crate::QueryPosition,
) -> Vec<Finding> {
    let text = universal_newlines(text);
    let lines = LineStarts::new(&text);
    let styles = crate::tide::ShownStyles::new(&text);
    crate::analyze_query_at(
        &crate::QueryRequest::new(language, text.clone().into_owned())
            .with_platform(platform)
            .with_stack(stack),
        position,
    )
    .into_iter()
    .map(|diagnostic| finding_in(&text, &lines, &styles, diagnostic))
    .collect()
}

/// The marker `opentide new` writes after a value to fill in.
static PLACEHOLDER_MARK: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
    #[expect(clippy::expect_used, reason = "a literal pattern")]
    regex::Regex::new(r"\s#\s*opentide:placeholder\s*$").expect("valid regex")
});

/// Whether `line`, from a value's start, is the `...` stand-in `opentide
/// new` writes (`is_stand_in`).
pub fn is_stand_in(line: &str) -> bool {
    PLACEHOLDER_MARK.replace(line, "").trim() == "..."
}

/// Whether `finding` sits in a `...` stand-in under a marked key; `marked`
/// holds the 1-based marked lines.
fn in_placeholder(finding: &Finding, lines: &[&str], marked: &[usize]) -> bool {
    let line = finding.line;
    if !(marked.contains(&line) || marked.contains(&(line.wrapping_sub(1))))
        || line == 0
        || line > lines.len()
    {
        return false;
    }
    let mut text = lines[line - 1];
    if marked.contains(&line) {
        text = text.split_once(':').map_or(text, |(_, value)| value);
    }
    is_stand_in(text.trim_start())
}

/// The query engines' advisories that are lint's: Elastic's block settings.
const ELASTIC_ADVISORIES: [&str; 5] = [
    "lookback_zero",
    "lookback_long",
    "threshold_lookback",
    "risk_band",
    "technique_not_enterprise",
];

/// `lint`'s queries check on the query engines: each
/// object's query warnings and notes and its platform blocks' advisories. A
/// query the engine rejects is `validate`'s; a placeholder query is the
/// placeholders check's. Build it with [`EngineLintQueries::install`].
pub struct EngineLintQueries {
    profiles: Profiles,
}

impl EngineLintQueries {
    /// The profiles of the workspace at `root`, installed.
    pub fn install(fs: &dyn FileSystem, root: &Path) -> Self {
        Self {
            profiles: Profiles::install(fs, Some(root)),
        }
    }
}

impl opentide_workspace::lint::LintQueryCheck for EngineLintQueries {
    fn check(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
    ) -> Result<Vec<opentide_workspace::lint::LintFinding>, opentide_workspace::lint::LintCheckError>
    {
        Ok(self.findings(file, relative, uuid, text, None))
    }

    fn check_parsed(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
        document: &opentide_schema::node::Document,
    ) -> Result<Vec<opentide_workspace::lint::LintFinding>, opentide_workspace::lint::LintCheckError>
    {
        Ok(self.findings(file, relative, uuid, text, Some(document)))
    }

    /// The enabled blocks of the rule `document`, by what they find
    /// (`tide::same_query`), each with the finding it has if another rule's is
    /// the same.
    // unproved(pending #5382)
    fn same_queries(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
        document: &opentide_schema::node::Document,
    ) -> Vec<opentide_workspace::lint::copies::SameQuery> {
        let blocks = crate::tide::same_query::blocks(document);
        if blocks.is_empty() {
            return Vec::new();
        }
        let lines = LineStarts::new(text);
        let styles = crate::tide::ShownStyles::new(text);
        blocks
            .into_iter()
            .map(|block| {
                let platform = opentide_schema::platforms::Platform::of(block.platform).label;
                let diagnostic = crate::Diagnostic {
                    code: opentide_core::codes::QUERY_COPIED.to_owned(),
                    severity: EngineSeverity::Warning,
                    message: format!(
                        "another rule runs the same query on {platform}: the alerts come twice, or a copy was not changed"
                    ),
                    range: opentide_core::span_to_range(text, block.span),
                    field_path: Some(block.field_path),
                    suggestion: None,
                    object_uuid: None,
                    object_type: None,
                    undeclared: None,
                };
                let item = finding_in(text, &lines, &styles, diagnostic);
                let shown = relative.to_owned();
                let mut found = engine_diagnostic(&item, Severity::Warning, file, shown);
                found.help = Some("fix the copy, or keep one of the rules".to_owned());
                opentide_workspace::lint::copies::SameQuery {
                    platform: block.platform.as_str().to_owned(),
                    runs: block.runs,
                    finding: opentide_workspace::lint::LintFinding::from_engine(
                        relative, uuid, found,
                    ),
                }
            })
            .collect()
    }

    fn rejects(&self, file: &Path, text: &str) -> bool {
        let checked = self.profiles.check_file(file, &universal_newlines(text));
        checked
            .iter()
            .any(|item| item.severity == EngineSeverity::Error)
    }

    /// A query file's warnings and notes (#3416): checked as `validate
    /// --file` checks it without `--platform`, in the language its extension
    /// names, as a search. Its errors are `validate`'s, as an object's are.
    // unproved(pending #5283)
    fn check_query_file(
        &self,
        file: &Path,
        relative: &str,
        text: &str,
    ) -> Result<Vec<opentide_workspace::lint::LintFinding>, opentide_workspace::lint::LintCheckError>
    {
        let Some(language) = query_file_language(file) else {
            return Ok(Vec::new());
        };
        Ok(self
            .profiles
            .check_query(text, language, None, None, crate::QueryPosition::Search)
            .iter()
            .filter(|item| item.severity != EngineSeverity::Error && lint_owned(&item.code))
            .map(|item| lint_finding(item, file, relative, None))
            .collect())
    }
}

/// The language a query file's extension names, in any case (`.KQL` as
/// `.kql`): one of the platforms' query file suffixes, or none.
pub fn query_file_language(file: &Path) -> Option<crate::LanguageId> {
    query_file_language_on(file, None)
}

/// [`query_file_language`] on platform `platform`: the platform-free suffixes,
/// and the ones the platform names that are Tide's otherwise (`.yml` and
/// `.yaml` on `harfanglab`, Sigma by sigma-1.0). A suffix names Sigma only
/// there: `.yml` is a Tide rule everywhere else.
pub fn query_file_language_on(file: &Path, platform: Option<&str>) -> Option<crate::LanguageId> {
    let extension = file.extension()?.to_str()?.to_ascii_lowercase();
    if opentide_schema::platforms::TIDE_SUFFIXES.contains(&extension.as_str()) {
        // Sigma is the language of a Tide suffix on the platforms that read
        // them as queries; no other language has one.
        return opentide_schema::platforms::query_file_suffixes_of(platform)
            .contains(&extension.as_str())
            .then_some(crate::LanguageId::Sigma);
    }
    opentide_schema::platforms::query_file_suffixes()
        .contains(&extension.as_str())
        .then(|| crate::LanguageId::from_extension(&extension))
        .flatten()
}

/// The engine's finding `item` as lint's. One about a dataset the workspace
/// does not declare is about the workspace where the catalogue says so: its
/// subject is the dataset, `<system>::<name>` as a signal names it.
// unproved(pending #5283)
fn lint_finding(
    item: &Finding,
    file: &Path,
    relative: &str,
    uuid: Option<&str>,
) -> opentide_workspace::lint::LintFinding {
    use opentide_schema::configuration::lints::{CATALOGUE, Judged};
    let severity = if item.severity == EngineSeverity::Warning {
        Severity::Warning
    } else {
        Severity::Info
    };
    let mut diagnostic = engine_diagnostic(item, severity, file, relative.to_owned());
    let lint = CATALOGUE.lint(&item.code);
    let dataset = item
        .undeclared
        .as_ref()
        .filter(|_| lint.is_some_and(|lint| lint.judged == Judged::Workspace));
    let Some(dataset) = dataset else {
        return opentide_workspace::lint::LintFinding::from_engine(relative, uuid, diagnostic);
    };
    if item.suggestion.is_none() {
        diagnostic.help = Some(format!(
            "declare it once: a [[logsources]] entry with name = {} and system = \"{}\" in visibility.toml",
            opentide_schema::vocab::quote(&dataset.name),
            dataset.platform,
        ));
    }
    // A sourcetype is the same in any case (visibility.md, "Matching").
    let name = if dataset.platform == PlatformId::Splunk {
        dataset.name.to_lowercase()
    } else {
        dataset.name.clone()
    };
    opentide_workspace::lint::LintFinding::from_engine(relative, uuid, diagnostic).about(
        opentide_workspace::lint::Subject {
            key: format!("{}::{name}", dataset.platform),
            needs: 1,
        },
    )
}

impl EngineLintQueries {
    /// The queries check's findings on `text`, reading its YAML tree from
    /// `parsed` when lint already parsed it (#1233).
    // unproved(pending #5283)
    fn findings(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
        text: &str,
        parsed: Option<&opentide_schema::node::Document>,
    ) -> Vec<opentide_workspace::lint::LintFinding> {
        let text = universal_newlines(text);
        // The tree is `text`'s as the checks read it only when no line ending
        // was rewritten; otherwise they parse the rewritten text, as before.
        let parsed = parsed.filter(|_| matches!(text, Cow::Borrowed(_)));
        let loaded;
        let document = match parsed {
            Some(document) => Some(document),
            None => {
                loaded = opentide_schema::node::load(&text).ok();
                loaded.as_ref()
            }
        };
        let lines: Vec<&str> = opentide_core::text::lines(&text).collect();
        let marked: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| PLACEHOLDER_MARK.is_match(line))
            .map(|(number, _)| number + 1)
            .collect();
        let mut out = Vec::new();
        let harfanglab = HarfangLabAdvisories::of(&text, document);
        // Lint's parse is of the text after its byte-order mark, as the
        // engine reads it; the check's own parse above is the advisories'.
        let checked = match parsed {
            Some(document) => self.profiles.check_parsed(&text, document),
            None => self.profiles.check_file(file, &text),
        };
        for item in checked {
            if item.severity == EngineSeverity::Error || in_placeholder(&item, &lines, &marked) {
                continue;
            }
            // One finding per code, form and rule: opentide's, placed by key.
            if harfanglab.reports(&item) {
                continue;
            }
            if !lint_owned(&item.code) {
                continue;
            }
            out.push(lint_finding(&item, file, relative, uuid));
        }
        out.extend(document.map_or_else(Vec::new, |document| {
            block_advisories(
                file,
                relative,
                uuid,
                document,
                &self.profiles.graylog_tenants,
            )
        }));
        out.extend(harfanglab.findings(file, relative, uuid));
        out
    }
}

use opentide_schema::objects::platform::harfanglab::yara::{
    ADVISORY_CODES as HARFANGLAB_ADVISORIES, CONTEXT_PATH, SIGNATURE_PATH,
};

/// The HarfangLab profile's advisories on a rule file:
/// `yara_meta_missing` and `harfanglab_yara_context` are warnings, which
/// HarfangLab takes, but may not scan where the author meant. opentide's own,
/// on a `yara.signature` or the decomposed form's `meta.context`, placed in
/// the file; the engine's finding with the same key gives way to it.
struct HarfangLabAdvisories {
    /// `(code, message, 0-based line, field path, rule)`.
    found: Vec<(&'static str, String, usize, &'static [&'static str], String)>,
    /// The signature's rules, each with the 0-based file line of its header;
    /// `None` in the decomposed form.
    rules: Option<Vec<(String, usize)>>,
}

impl HarfangLabAdvisories {
    /// The advisories on `text`, whose parse is `document` (`None`: it does
    /// not parse).
    fn of(text: &str, document: Option<&opentide_schema::node::Document>) -> Self {
        let none = Self {
            found: Vec::new(),
            rules: None,
        };
        if !text.contains("harfanglab") {
            return none;
        }
        let Some(document) = document else {
            return none;
        };
        let Some(root) = document.root_node() else {
            return none;
        };
        let yara = SIGNATURE_PATH[..3]
            .iter()
            .try_fold(root, |node, key| node.get(key));
        let Some(yara) = yara else {
            return none;
        };
        if let Some(signature) = yara.get("signature") {
            let Some(value) = signature.as_str() else {
                return none;
            };
            let line_of = signature_lines(text, signature, value);
            let found = opentide_schema::objects::platform::harfanglab::yara::advisories(value)
                .into_iter()
                .map(|advisory| {
                    (
                        advisory.code,
                        advisory.message,
                        line_of(advisory.offset),
                        &SIGNATURE_PATH[..],
                        advisory.rule,
                    )
                })
                .collect();
            let rules = opentide_schema::objects::platform::harfanglab::yara::rule_headers(value)
                .into_iter()
                .map(|header| (header.name, line_of(header.start)))
                .collect();
            return Self {
                found,
                rules: Some(rules),
            };
        }
        let Some(entry) = yara.get("meta").and_then(|meta| meta.entry("context")) else {
            return none;
        };
        let os = opentide_schema::objects::platform::harfanglab::yara::os_names(
            yara.get("meta").and_then(|meta| meta.get("os")),
        );
        let found = opentide_schema::objects::platform::harfanglab::yara::decomposed_advisory(
            entry.value,
            &os,
        )
        .map(|(code, message)| {
            (
                code,
                message,
                entry.key.start().line().saturating_sub(1),
                &CONTEXT_PATH[..],
                String::new(),
            )
        })
        .into_iter()
        .collect();
        Self { found, rules: None }
    }

    /// Whether opentide's own check reports the engine `item`'s advisory:
    /// the same code, form (signature or decomposed) and YARA rule.
    fn reports(&self, item: &Finding) -> bool {
        if !HARFANGLAB_ADVISORIES.contains(&item.code.as_str()) {
            return false;
        }
        // In the signature form the rule is the one whose header is the last
        // at or before the finding's line; before every header, the first.
        let rule = self.rules.as_ref().map_or_else(String::new, |rules| {
            let line = item.line.saturating_sub(1);
            let mut rule = String::new();
            for (name, header) in rules {
                if *header > line && !rule.is_empty() {
                    break;
                }
                rule.clone_from(name);
            }
            rule
        });
        self.found
            .iter()
            .any(|(code, _, _, _, own)| *code == item.code && *own == rule)
    }

    fn findings(
        &self,
        file: &Path,
        relative: &str,
        uuid: Option<&str>,
    ) -> Vec<opentide_workspace::lint::LintFinding> {
        self.found
            .iter()
            .map(|(code, message, line, path, _)| {
                let mut diagnostic = Diagnostic::new(*code, Severity::Warning, message.clone())
                    .file(file)
                    .at(path.iter().map(|key| (*key).to_owned()).collect::<Vec<_>>());
                diagnostic.yaml_line = Some(*line);
                diagnostic.path = Some(relative.to_owned());
                diagnostic.line = Some(line + 1);
                opentide_workspace::lint::LintFinding::from_engine(relative, uuid, diagnostic)
            })
            .collect()
    }
}

/// The 0-based file line of each byte offset into a signature's `value`: a
/// literal block maps the value's lines one to one onto the lines after its
/// indicator; any other style places every offset on the scalar's first line.
fn signature_lines<'v>(
    text: &str,
    node: opentide_schema::tree::Node<'_>,
    value: &'v str,
) -> impl Fn(usize) -> usize + 'v {
    // A block scalar's node starts at its header: any anchor and tag, then
    // its indicator (`|`, `|-`, `>2+`); its content starts on the next line.
    let header: String = text
        .chars()
        .skip(node.start().index())
        .take_while(|c| !matches!(c, '\n' | '\r'))
        .collect();
    let indicator = header
        .split_whitespace()
        .find(|token| !token.starts_with(['&', '!']));
    let block = indicator.is_some_and(|token| token.starts_with(['|', '>']));
    let literal = indicator.is_some_and(|token| token.starts_with('|'));
    // Lines from 0: the node's own line, or for a block the line after it.
    let first = if block {
        node.start().line()
    } else {
        node.start().line().saturating_sub(1)
    };
    move |offset: usize| {
        if literal {
            // Newlines are single bytes, so an offset inside a character
            // counts the same as the character's start.
            first
                + value
                    .bytes()
                    .take(offset)
                    .filter(|byte| *byte == b'\n')
                    .count()
        } else {
            first
        }
    }
}

/// The platforms' block advisories of an object file: each a `queries`
/// warning at its field
/// path. A file that does not load as YAML has none: the parse error is
/// another check's finding.
fn block_advisories(
    file: &Path,
    relative: &str,
    uuid: Option<&str>,
    document: &opentide_schema::node::Document,
    graylog_tenants: &[ConfiguredTenant],
) -> Vec<opentide_workspace::lint::LintFinding> {
    let Some(root) = document.root_node() else {
        return Vec::new();
    };
    let locator = document.locator();
    let tenants: Vec<_> = graylog_tenants.iter().map(ConfiguredTenant::view).collect();
    opentide_schema::objects::platform::block_advisories(root, &tenants)
        .into_iter()
        .map(|advisory| {
            let mut diagnostic =
                Diagnostic::new(advisory.code, Severity::Warning, advisory.message)
                    .file(file)
                    .at(advisory.field_path);
            diagnostic.yaml_line = locator.yaml_line(&diagnostic.field_path);
            diagnostic.path = Some(relative.to_owned());
            // Where `validate` points the same finding (its annotate): the
            // block's key, not the line its value starts on (`yaml_line`,
            // from 0), which was a line below it (#922).
            if let Some(span) = locator.span(&diagnostic.field_path, false) {
                diagnostic.line = Some(span.line);
                diagnostic.column = Some(span.column);
                diagnostic.end_line = Some(span.end_line);
                diagnostic.end_column = Some(span.end_column);
            } else {
                diagnostic.line = diagnostic.yaml_line.map(|line| line + 1);
                diagnostic.end_line = diagnostic.line;
            }
            opentide_workspace::lint::LintFinding::from_engine(relative, uuid, diagnostic)
        })
        .collect()
}

/// `bytes` as UTF-8 text: without a leading byte-order mark, every line
/// ending a `\n`.
///
/// # Errors
///
/// The bytes are not UTF-8.
pub fn decode(bytes: &[u8]) -> Result<String, std::str::Utf8Error> {
    let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes);
    let text = std::str::from_utf8(body)?;
    Ok(universal_newlines(text).into_owned())
}

/// `text` with `\r\n` and a lone `\r` read as `\n`, as a text-mode read reads
/// a file: the positions the CLI reports count lines so.
pub use opentide_core::text::universal_newlines;

/// An engine finding in the CLI's coordinates: lines and columns from 1,
/// columns in code points (`opentide tui` places the language server's so).
pub fn finding(text: &str, lines: &LineStarts, diagnostic: crate::Diagnostic) -> Finding {
    finding_in(
        text,
        lines,
        &crate::tide::ShownStyles::new(text),
        diagnostic,
    )
}

/// [`finding`], with the styles of `text`'s scalars read once for all its
/// findings (`ShownStyles`), which their shown suggestions read.
// unproved(pending #5283)
pub fn finding_in(
    text: &str,
    lines: &LineStarts,
    styles: &crate::tide::ShownStyles,
    diagnostic: crate::Diagnostic,
) -> Finding {
    let (line, column, end_line, end_column) = lines.convert(text, diagnostic.range);
    let (end_line, end_column) = span_end(line, column, end_line, end_column, text);
    let shown_suggestion = diagnostic.suggestion.as_deref().map(|written| {
        // The start's byte offset through the line table (review of #3178):
        // `position_to_offset` scanned the file from its start per fix.
        let at = lines.offset(text, line, column);
        styles.shown(at, written)
    });
    Finding {
        message: diagnostic.message,
        code: diagnostic.code,
        severity: diagnostic.severity,
        line,
        column,
        end_line,
        end_column,
        field_path: diagnostic.field_path.unwrap_or_default(),
        suggestion: diagnostic.suggestion,
        shown_suggestion,
        undeclared: diagnostic.undeclared,
    }
}

/// The text of 0-based line `index` of `text`, without its break: LSP 3.17's
/// lines (`\n`, `\r\n` as one break, a lone `\r`), which include the empty
/// line after a final break.
fn lsp_line(text: &str, index: usize) -> Option<&str> {
    opentide_core::text::lines(text).nth(index).or_else(|| {
        // `lines` leaves out the empty line after a final break (or of an
        // empty text): it is the next one, when the text has `index` lines.
        let empty = text.is_empty() || text.ends_with(['\n', '\r']);
        (empty && opentide_core::text::lines(text).count() == index).then_some("")
    })
}

/// The end of a span on the line of its last character. The engine's end is
/// exclusive, so a span whose last character is a line's newline (an
/// "unexpected end" after `| where (`) ends at column 1 of the next line,
/// which holds none of it: it ends on the line before, after that line's
/// last character. `opentide_core::end_on_last_line` (proved with Verus,
/// #2604) never moves the end before the start.
fn span_end(
    line: usize,
    column: usize,
    end_line: usize,
    end_column: usize,
    text: &str,
) -> (usize, usize) {
    let last = end_line.wrapping_sub(1);
    // The chars of line `last`, without its `\r`, when the end moves there.
    let last_length = (end_column == 1 && end_line > line && last > 0)
        .then(|| lsp_line(text, last - 1))
        .flatten()
        .map(|content| content.chars().count());
    opentide_core::end_on_last_line(line, column, end_line, end_column, last_length)
}

/// The help line of an engine finding: `did you mean …?` when its code
/// declares its suggestion a replacement name
/// ([`suggestion_kind`](opentide_core::codes::suggestion_kind)), `try: …`
/// otherwise; without a suggestion, the address of the lint's page, the
/// language reference for a code that is no lint, or the code's
/// `opentide explain`. The message's words never decide it (#1950).
// unproved(no-promise): the wording of a help line
pub fn engine_help(code: &str, suggestion: Option<&str>) -> String {
    if let Some(suggestion) = suggestion.filter(|text| !text.is_empty()) {
        if opentide_core::codes::suggestion_kind(code)
            == Some(opentide_core::codes::SuggestionKind::Replacement)
        {
            return format!(
                "did you mean {}?",
                opentide_schema::vocab::quote(suggestion)
            );
        }
        return format!("try: {suggestion}");
    }
    if let Some(address) = opentide_schema::configuration::pages::address(code) {
        return address;
    }
    if let Some((_, language, url)) = ENGINE_REFERENCES
        .iter()
        .find(|(prefix, _, _)| code.starts_with(prefix))
    {
        return format!("the {language} reference: {url}");
    }
    format!("opentide explain {code} describes it")
}

/// An engine finding in `file` as a diagnostic, placed where the engine
/// placed it.
pub fn engine_diagnostic(
    finding: &Finding,
    severity: Severity,
    file: &Path,
    path: String,
) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(finding.code.clone(), severity, finding.message.clone())
        .file(file)
        .at(finding.field_path.iter().cloned())
        .suggest(finding.suggestion.clone());
    diagnostic.path = Some(path);
    diagnostic.line = Some(finding.line);
    diagnostic.column = Some(finding.column);
    diagnostic.end_line = Some(finding.end_line);
    diagnostic.end_column = Some(finding.end_column);
    diagnostic.help = Some(engine_help(
        &finding.code,
        finding
            .shown_suggestion
            .as_deref()
            .or(finding.suggestion.as_deref()),
    ));
    diagnostic
}

fn number(value: usize) -> ContextValue {
    ContextValue::Number(serde_json::Number::from(value))
}

/// Whether `query` is a text section of a Google SecOps block
/// (`configurations.google_secops.<section>`).
fn is_secops_section(query: &CheckedQuery) -> bool {
    matches!(
        query.field_path.as_slice(),
        [configurations, platform, _]
            if configurations == "configurations" && platform == "google_secops"
    )
}

/// `checked` with a Google SecOps block's sections as the one query they
/// are, the rule deploy assembles (0.28.0: "checks a google_secops block's
/// sections as the one rule deploy assembles"): at the block's field path,
/// where its first section's text starts, with every section's findings in
/// source order. Each finding keeps its own section's field path and place.
fn one_secops_rule(checked: Vec<CheckedQuery>) -> Vec<CheckedQuery> {
    let mut out: Vec<CheckedQuery> = Vec::with_capacity(checked.len());
    let mut rule: Option<usize> = None;
    for mut query in checked {
        if !is_secops_section(&query) {
            out.push(query);
            continue;
        }
        // The rule is the placeholder `opentide new` wrote, skipped as
        // 0.28.1 skipped it, while its `events` is the stand-in (B6: `events:
        // ...` beside the template's written `outcome` counted as "1 query
        // valid"). Once `events` is written the rule is checked, and a
        // section still the stand-in keeps the parse error the engine finds
        // in it (the `tide` module's `analyze_queries`): the rule cannot deploy.
        let stand_in_events =
            query.placeholder && query.field_path.last().map(String::as_str) == Some("events");
        match rule {
            Some(index) => {
                let merged = &mut out[index];
                if (query.line, query.column) < (merged.line, merged.column) {
                    (merged.line, merged.column) = (query.line, query.column);
                }
                merged.placeholder |= stand_in_events;
                merged.findings.extend(query.findings);
            }
            None => {
                query.placeholder = stand_in_events;
                query.field_path.truncate(2);
                rule = Some(out.len());
                out.push(query);
            }
        }
    }
    if let Some(index) = rule {
        out[index]
            .findings
            .sort_by_key(|finding| (finding.line, finding.column));
    }
    out
}

/// The queries check of `validate` on the query engines.
#[derive(Debug, Clone, Copy, Default)]
pub struct EngineQueries;

impl QueryCheck for EngineQueries {
    fn check(&self, ws: &Workspace, objects: Vec<QueryObject>, as_warnings: bool) -> QueryFindings {
        let fs = ws.fs().as_ref();
        let root = ws.root();
        let profiles = Profiles::install(fs, Some(root));
        let mut found = QueryFindings::default();
        let severity = if as_warnings {
            Severity::Warning
        } else {
            Severity::Error
        };
        // The engines analyse the objects on every core, each job with the
        // workspace's datasets; the findings are then gathered in the
        // objects' order. An object's document goes with its job: the trees
        // are freed while the engines build their catalogs (#1071).
        let checked: Vec<_> = objects
            .into_par_iter()
            .map(|object| {
                let queries = profiles.check_document(&object.document);
                (object.path, object.uuid, object.family, queries)
            })
            .collect();
        for (path, uuid, family, queries) in &checked {
            let mut shown = None;
            for query in queries {
                if query.placeholder {
                    continue;
                }
                found.queries += 1;
                for item in &query.findings {
                    let own_warning = item.is_validate_warning();
                    if item.severity != EngineSeverity::Error && !own_warning {
                        // Style: lint's queries check.
                        continue;
                    }
                    let shown_path = shown
                        .get_or_insert_with(|| relative_path(fs, path, root))
                        .clone();
                    let mut position = IndexMap::new();
                    position.insert("line".to_owned(), number(item.line));
                    position.insert("column".to_owned(), number(item.column));
                    position.insert("end_line".to_owned(), number(item.end_line));
                    position.insert("end_column".to_owned(), number(item.end_column));
                    let level = if own_warning {
                        Severity::Warning
                    } else {
                        severity
                    };
                    let mut diagnostic = engine_diagnostic(item, level, path, shown_path)
                        .object(uuid.as_str(), family.as_str())
                        .with("source", ENGINE_SOURCE)
                        .with("language", query.language.as_str())
                        .with("platform", query.platform.as_str())
                        .with("position", ContextValue::Map(position));
                    if diagnostic.field_path.is_empty() {
                        diagnostic.field_path.clone_from(&query.field_path);
                    }
                    diagnostic.yaml_line = Some(item.line - 1);
                    if own_warning {
                        // A warning of its own, whatever `--queries` says.
                        found.warnings.push(diagnostic);
                    } else if as_warnings {
                        diagnostic = diagnostic.with(REPORTED_AS_WARNING, true);
                        diagnostic
                            .notes
                            .push(("note".to_owned(), REPORTED_AS_WARNING_NOTE.to_owned()));
                        found.warnings.push(diagnostic);
                    } else {
                        found.errors.push(diagnostic);
                    }
                }
            }
        }
        falco_file_findings(&profiles, fs, root, severity, as_warnings, &mut found);
        splunk_file_findings(&profiles, fs, root, severity, as_warnings, &mut found);
        found
    }
}

/// What the Falco engine finds in `platforms/sysdig.toml`: each macro's
/// condition parsed (an append after its base's text) and each append's base
/// ([`crate::sysdig_falco::falco_entry_diagnostics`]), placed at the entry's
/// body or name. A finding the file's own reader reports (shape, tenants,
/// names, duplicates, cycles) is `validate`'s configuration check.
fn falco_file_findings(
    profiles: &Profiles,
    fs: &dyn FileSystem,
    root: &Path,
    severity: Severity,
    as_warnings: bool,
    found: &mut QueryFindings,
) {
    use opentide_workspace::sysdig_falco::FILE;
    let Some(workspace) = profiles.falco_definitions.as_deref() else {
        return;
    };
    let Ok(bytes) = fs.read(&root.join(FILE)) else {
        return;
    };
    let text = String::from_utf8_lossy(&bytes);
    let engine_only = crate::sysdig_falco::diagnostics(
        &text,
        &workspace.tenants,
        profiles.sysdig_tenants.as_deref(),
    )
    .into_iter()
    // What the file's reader finds is `validate`'s configuration check.
    .filter(|finding| {
        !matches!(
            finding.code.as_str(),
            "sysdig_falco_config"
                | "sysdig_falco_tenant"
                | "sysdig_falco_duplicate"
                | "falco_definition_name"
                | "falco_append_condition"
                | "falco_definition_cycle"
        )
    });
    for finding in engine_only {
        let (line, column) =
            opentide_workspace::validate::line_and_column(&text, finding.span.start);
        let (end_line, end_column) =
            opentide_workspace::validate::line_and_column(&text, finding.span.end);
        let level = if finding.severity == EngineSeverity::Error && !as_warnings {
            severity
        } else {
            Severity::Warning
        };
        let mut diagnostic = Diagnostic::new(finding.code, level, finding.message)
            .object("", "configuration")
            .with("source", ENGINE_SOURCE);
        diagnostic.file_path = Some(root.join(FILE));
        diagnostic.path = Some(FILE.to_owned());
        diagnostic.line = Some(line);
        diagnostic.column = Some(column);
        diagnostic.end_line = Some(end_line);
        diagnostic.end_column = Some(end_column);
        if level == Severity::Warning {
            found.warnings.push(diagnostic);
        } else {
            found.errors.push(diagnostic);
        }
    }
}

/// What the SPL engine finds in the `[[macros]]` of `platforms/splunk.toml`:
/// each enabled entry's definition and validation parsed standalone
/// (`splunk_macro_definition`, [`crate::splunk_macros::definition_findings`]),
/// at the value. A finding the file's own reader reports (shape, tenants,
/// names, arguments, duplicates, cycles) is `validate`'s configuration check.
fn splunk_file_findings(
    profiles: &Profiles,
    fs: &dyn FileSystem,
    root: &Path,
    severity: Severity,
    as_warnings: bool,
    found: &mut QueryFindings,
) {
    use opentide_workspace::splunk_macros::FILE;
    let Some(workspace) = profiles.splunk_macros.as_deref() else {
        return;
    };
    let Ok(bytes) = fs.read(&root.join(FILE)) else {
        return;
    };
    let text = String::from_utf8_lossy(&bytes);
    let engine_only = crate::splunk_macros::diagnostics(&text, &workspace.tenants)
        .into_iter()
        .filter(|finding| finding.code == opentide_core::codes::SPLUNK_MACRO_DEFINITION);
    for finding in engine_only {
        let (line, column) =
            opentide_workspace::validate::line_and_column(&text, finding.span.start);
        let (end_line, end_column) =
            opentide_workspace::validate::line_and_column(&text, finding.span.end);
        let level = if as_warnings {
            Severity::Warning
        } else {
            severity
        };
        let mut diagnostic = Diagnostic::new(finding.code, level, finding.message)
            .object("", "configuration")
            .with("source", ENGINE_SOURCE);
        diagnostic.file_path = Some(root.join(FILE));
        diagnostic.path = Some(FILE.to_owned());
        diagnostic.line = Some(line);
        diagnostic.column = Some(column);
        diagnostic.end_line = Some(end_line);
        diagnostic.end_column = Some(end_column);
        if level == Severity::Warning {
            found.warnings.push(diagnostic);
        } else {
            found.errors.push(diagnostic);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #3416: a query file's language is its extension's, in any case, among
    /// the platforms' query file suffixes; any other file has none.
    #[test]
    fn a_query_files_language_is_its_extensions() {
        let of = |name: &str| query_file_language(Path::new(name));
        assert_eq!(of("hunt.datadog"), Some(crate::LanguageId::Datadog));
        assert_eq!(of("a/b.KQL"), Some(crate::LanguageId::Kql));
        assert_eq!(of("r.yaml"), None);
        assert_eq!(of("r.yml"), None);
        assert_eq!(of("rule.sigma"), Some(crate::LanguageId::Sigma));
        assert_eq!(of("datadog"), None);
        assert_eq!(of("notes.txt"), None);
    }

    /// sigma-1.0: `.yml` and `.yaml` are Tide's, Sigma on HarfangLab alone.
    #[test]
    fn a_tide_suffix_is_sigma_only_on_a_platform_that_says_so() {
        let on =
            |name: &str, platform: Option<&str>| query_file_language_on(Path::new(name), platform);
        for name in ["r.yml", "r.yaml", "R.YML"] {
            assert_eq!(on(name, Some("harfanglab")), Some(crate::LanguageId::Sigma));
            assert_eq!(on(name, Some("elastic")), None, "{name}");
            assert_eq!(on(name, Some("a_plugin")), None, "{name}");
            assert_eq!(on(name, None), None, "{name}");
        }
        assert_eq!(
            on("r.sigma", Some("harfanglab")),
            Some(crate::LanguageId::Sigma)
        );
        assert_eq!(
            on("r.yar", Some("harfanglab")),
            Some(crate::LanguageId::Yara)
        );
    }

    /// #5137: lint gets each enabled block with what it finds and the finding
    /// it has when another rule's is the same, at the block's query.
    #[test]
    fn lint_gets_what_each_block_finds() {
        use opentide_workspace::lint::LintQueryCheck as _;
        let fs = opentide_workspace::MemoryFs::new();
        let check = EngineLintQueries::install(&fs, Path::new("/ws"));
        let blocks = |query: &str| {
            let text = format!(
                "metadata:\n  schema: rule::1.0\nconfigurations:\n  splunk:\n    enabled: true\n    query: |\n      {query}\n"
            );
            let document = opentide_core::node::load(&text).unwrap();
            check.same_queries(
                Path::new("/ws/r.yaml"),
                "r.yaml",
                Some("u-1"),
                &text,
                &document,
            )
        };
        let found = blocks("index=a x=1");
        let [block] = found.as_slice() else {
            panic!("{found:?}")
        };
        assert_eq!(block.platform, "splunk");
        assert_eq!(
            (
                block.finding.code(),
                block.finding.severity(),
                block.finding.path()
            ),
            ("query_copied", "warning", "r.yaml")
        );
        let same = |query: &str| blocks(query)[0].runs == block.runs;
        assert!(same("index=a   x=1"));
        assert!(!same("index=a x=2"));
    }

    /// #3416: lint's check of a query file keeps the search's warnings, as
    /// warnings, at their place, under the path shown; its errors are
    /// validate's, and a file of no query language gets nothing.
    #[test]
    fn lint_checks_a_query_file_as_a_search() {
        use opentide_workspace::lint::LintQueryCheck as _;
        let fs = opentide_workspace::MemoryFs::new();
        let check = EngineLintQueries::install(&fs, Path::new("/ws"));
        let found = check
            .check_query_file(
                Path::new("/ws/h.datadog"),
                "h.datadog",
                "*:x service:web and status:error\n",
            )
            .unwrap();
        let [finding] = found.as_slice() else {
            panic!("{found:?}")
        };
        assert_eq!(
            (finding.code(), finding.severity(), finding.path()),
            ("datadog_lowercase_operator", "warning", "h.datadog")
        );
        assert_eq!(
            (finding.entry.line, finding.entry.column),
            (Some(1), Some(17))
        );
        // An unclosed group is an error: validate's, not lint's.
        assert!(
            check
                .check_query_file(
                    Path::new("/ws/b.datadog"),
                    "b.datadog",
                    "service:(web OR api\n"
                )
                .unwrap()
                .is_empty()
        );
        assert!(
            check
                .check_query_file(Path::new("/ws/h.txt"), "h.txt", "a and b\n")
                .unwrap()
                .is_empty()
        );
    }

    /// #3125 (review of #3178): each shown fix finds its offset through the
    /// file's line table; `position_to_offset` scanned the file from its
    /// start once per fix, so many fixes cost time quadratic in the file.
    #[test]
    fn shown_fixes_do_not_scan_the_file_per_fix() {
        let scans = |n: u32| {
            let text: String = (0..n).map(|_| "q: \"x\"\n").collect();
            let lines = LineStarts::new(&text);
            let styles = crate::tide::ShownStyles::new(&text);
            let before = opentide_core::scans_from_the_start();
            for line in 0..n {
                let at = crate::Position::new(line, 4);
                let d = crate::Diagnostic::warning("c", "m", crate::Range::new(at, at))
                    .with_suggestion(r"\\x".to_owned());
                let found = finding_in(&text, &lines, &styles, d);
                assert_eq!(found.shown_suggestion.as_deref(), Some(r"\x"));
            }
            opentide_core::scans_from_the_start() - before
        };
        assert_eq!(scans(1_000), scans(10));
        assert_eq!(scans(10), 0);
    }

    #[test]
    fn a_google_secops_block_is_one_query_at_the_block() {
        let text = "name: A\nconfigurations:\n  google_secops:\n    events: |\n      \
                    $e.metadata.event_type = \"USER_LOGIN\"\n    outcome: |\n      \
                    $risk_score = 10\n    condition: |\n      $e\n  sentinel:\n    query: |\n      \
                    SecurityEvent\n";
        let profiles = Profiles {
            host: MemoryWorkspace { files: Vec::new() },
            datasets: crate::Datasets::of_workspace(None).unwrap(),
            visibility_problem: None,
            graylog_tenants: Vec::new(),
            sysdig_tenants: None,
            falco_definitions: None,
            splunk_macros: None,
        };
        let queries = profiles.check_object(text);
        assert_eq!(queries.len(), 2, "{queries:?}");
        let rule = &queries[0];
        assert_eq!(rule.field_path, ["configurations", "google_secops"]);
        assert_eq!(rule.language, "yaral");
        // Where the first section's text starts, as 0.28.1 reports it.
        assert_eq!((rule.line, rule.column), (5, 7));
        // A finding keeps its own section's field path.
        let broken = text.replace("$risk_score = 10", "$risk_score = $nowhere");
        let queries = profiles.check_object(&broken);
        let rule = &queries[0];
        assert_eq!(rule.errors(), 1, "{:?}", rule.findings);
        assert_eq!(
            rule.findings[0].field_path,
            ["configurations", "google_secops", "outcome"]
        );
        // A block with a section label in a text is not checked: no queries.
        let header = text.replace("$risk_score = 10", "condition:");
        let queries = profiles.check_object(&header);
        assert!(
            queries
                .iter()
                .all(|query| query.platform != "google_secops"),
            "{queries:?}"
        );
    }

    /// `validate query` runs no schema check: a header deploy cannot write is
    /// its finding, once, by the block's code. `validate` has the schema check
    /// for it, so the queries check stays silent (#4676).
    #[test]
    fn a_bad_google_secops_header_is_found_by_a_query_check_alone() {
        let rule = |header: &str| {
            format!(
                "name: A\nconfigurations:\n  google_secops:\n{header}    events: |\n      \
                 $e.metadata.event_type = \"USER_LOGIN\"\n    outcome: |\n      \
                 $risk_score = 10\n    condition: |\n      $e\n"
            )
        };
        let profiles = Profiles {
            host: MemoryWorkspace { files: Vec::new() },
            datasets: crate::Datasets::of_workspace(None).unwrap(),
            visibility_problem: None,
            graylog_tenants: Vec::new(),
            sysdig_tenants: None,
            falco_definitions: None,
            splunk_macros: None,
        };
        let good = rule("    name: a_rule\n    meta:\n      team: x\n");
        assert_eq!(profiles.check_object_alone(&good)[0].findings, []);
        for (header, code, field, line) in [
            (
                "    name: not a name 1!\n",
                "google_secops_rule_name",
                &["configurations", "google_secops", "name"][..],
                4,
            ),
            (
                "    meta:\n      bad key: x\n",
                "google_secops_meta_key",
                &["configurations", "google_secops", "meta", "bad key"][..],
                5,
            ),
        ] {
            let text = rule(header);
            assert_eq!(profiles.check_object(&text)[0].findings, [], "{header}");
            // On CRLF line endings too: the place is counted in the text read.
            for text in [text.clone(), text.replace('\n', "\r\n")] {
                let checked = profiles.check_object_alone(&text);
                assert_eq!(checked.len(), 1, "{checked:?}");
                assert_eq!(checked[0].errors(), 1, "{checked:?}");
                let found = &checked[0].findings[0];
                assert_eq!(found.code, code);
                assert_eq!(found.field_path, field);
                assert_eq!(found.line, line, "{found:?}");
            }
        }
    }

    #[test]
    fn a_google_secops_rule_with_a_stand_in_section_is_a_placeholder() {
        // B6 (smoke test): as `opentide new` writes the block, `events` and
        // `condition` the stand-in, `outcome` a value.
        let text = "name: A\nconfigurations:\n  google_secops:\n    events: |  # opentide:placeholder\n      \
                    ...\n    outcome: |  # opentide:placeholder\n      $risk_score = 40\n    \
                    condition: |  # opentide:placeholder\n      ...\n";
        let profiles = Profiles {
            host: MemoryWorkspace { files: Vec::new() },
            datasets: crate::Datasets::of_workspace(None).unwrap(),
            visibility_problem: None,
            graylog_tenants: Vec::new(),
            sysdig_tenants: None,
            falco_definitions: None,
            splunk_macros: None,
        };
        let queries = profiles.check_object(text);
        let rule = queries
            .iter()
            .find(|query| query.platform == "google_secops")
            .unwrap_or_else(|| panic!("{queries:?}"));
        assert!(rule.placeholder, "{rule:?}");
        let secops = |text: &str| -> CheckedQuery {
            let queries = profiles.check_object(text);
            queries
                .into_iter()
                .find(|query| query.platform == "google_secops")
                .unwrap_or_else(|| panic!("no google_secops query in {text}"))
        };
        let section = |finding: &Finding| finding.field_path.last().cloned().unwrap_or_default();
        // `events` the stand-in and `condition` written with an error: still
        // the placeholder, skipped as 0.28.1 skipped it.
        let bad_condition = text.replace(
            "condition: |  # opentide:placeholder\n      ...",
            "condition: |\n      $e and and",
        );
        assert!(secops(&bad_condition).placeholder);
        // `events` written with an engine error and `condition` the
        // stand-in: the rule is checked, and the error in the written
        // `events` is reported.
        let events_wrong = text.replace(
            "events: |  # opentide:placeholder\n      ...",
            "events: |\n      $e.metadata.event_type = = \"USER_LOGIN\"",
        );
        let rule = secops(&events_wrong);
        assert!(!rule.placeholder, "{rule:?}");
        assert!(
            rule.findings
                .iter()
                .any(|finding| section(finding) == "events" && finding.code == "yaral_parse_error"),
            "{:?}",
            rule.findings
        );
        // `events` written and right, `condition` still the stand-in: the
        // rule cannot deploy, and 0.28.1 refused it with
        // `yaral_parse_error` at `condition`.
        let events_written = text.replace(
            "events: |  # opentide:placeholder\n      ...",
            "events: |\n      $e.metadata.event_type = \"USER_LOGIN\"",
        );
        let rule = secops(&events_written);
        assert!(!rule.placeholder, "{rule:?}");
        assert!(
            rule.findings
                .iter()
                .any(|finding| section(finding) == "condition"
                    && finding.code == "yaral_parse_error"
                    && finding.severity == EngineSeverity::Error),
            "{:?}",
            rule.findings
        );
        assert!(
            rule.findings
                .iter()
                .all(|finding| section(finding) == "condition"),
            "{:?}",
            rule.findings
        );
        // Written out, it is a query again.
        let written = text
            .replace(
                "      ...\n    outcome",
                "      $e.metadata.event_type = \"USER_LOGIN\"\n    outcome",
            )
            .replace(
                "condition: |  # opentide:placeholder\n      ...",
                "condition: |\n      $e",
            );
        let queries = profiles.check_object(&written);
        assert!(
            queries.iter().all(|query| !query.placeholder),
            "{queries:?}"
        );
    }

    #[test]
    fn a_signature_offset_inside_a_character_is_on_that_character_s_line() {
        // #1946: an advisory's offset into a literal block counts the
        // newlines before it, wherever it falls in a multi-byte character.
        let text = "yara:\n  signature: |\n    é😀\n    rule x {}\n";
        let document = opentide_schema::node::load(text).unwrap();
        let signature = document
            .root_node()
            .unwrap()
            .get("yara")
            .unwrap()
            .get("signature")
            .unwrap();
        let value = signature.as_str().unwrap();
        let line_of = signature_lines(text, signature, value);
        assert_eq!(line_of(0), 2);
        assert_eq!(line_of("é".len() + 1), 2, "inside 😀");
        assert_eq!(line_of(value.find("rule").unwrap()), 3);
        assert_eq!(line_of(value.len() + 10), 4);
    }

    /// #3313: the YAML marks count lines as LSP 3.17 does (`\n`, `\r\n` as
    /// one break, a lone `\r`), so a node's line indexes the lines of
    /// `opentide_core::text::lines` and needs no conversion where it is used.
    #[test]
    fn yaml_node_lines_are_lsp_lines() {
        let text = "a: 1\rb: 2\r\nc: 3\rd: 4\n";
        let document = opentide_schema::node::load(text).unwrap();
        let root = document.root_node().unwrap();
        let lines: Vec<&str> = opentide_core::text::lines(text).collect();
        for (key, line) in [("a", 1), ("b", 2), ("c", 3), ("d", 4)] {
            let node = root.get(key).unwrap();
            assert_eq!(node.start().line(), line, "{key}");
            assert!(lines[line - 1].starts_with(key), "{key}: {lines:?}");
        }
    }

    /// #3313: a literal block's indicator is found, and its lines counted,
    /// when the lines end in a lone `\r` or `\r\n`.
    #[test]
    fn a_signature_on_lines_ending_in_cr_is_on_its_own_lines() {
        for break_ in ["\r", "\r\n"] {
            let text = "yara:\n  signature: |\n    é😀\n    rule x {}\n".replace('\n', break_);
            let document = opentide_schema::node::load(&text).unwrap();
            let signature = document
                .root_node()
                .unwrap()
                .get("yara")
                .unwrap()
                .get("signature")
                .unwrap();
            let value = signature.as_str().unwrap();
            let line_of = signature_lines(&text, signature, value);
            assert_eq!(line_of(0), 2, "{break_:?}");
            assert_eq!(line_of(value.find("rule").unwrap()), 3, "{break_:?}");
            assert_eq!(line_of(value.len() + 10), 4, "{break_:?}");
        }
    }

    /// saphyr 0.4 starts a block scalar's node at its header: an anchor or a
    /// tag before the indicator is still a block, its content on the next
    /// line; a folded block puts every offset on its first content line, and
    /// a plain scalar on its own line.
    #[test]
    fn a_signature_header_with_properties_or_folded_still_counts_its_lines() {
        // The line of the signature's text at the offset `at` picks.
        fn line_at(text: &str, at: fn(&str) -> usize) -> usize {
            let document = opentide_schema::node::load(text).unwrap();
            let signature = document
                .root_node()
                .unwrap()
                .get("yara")
                .unwrap()
                .get("signature")
                .unwrap();
            let value = signature.as_str().unwrap();
            signature_lines(text, signature, value)(at(value))
        }
        let start: fn(&str) -> usize = |_| 0;
        let rule: fn(&str) -> usize = |value| value.find("rule").unwrap();
        for header in ["&s |", "!!str |-", "&s !!str |2"] {
            let text = format!("yara:\n  signature: {header}\n    a\n    rule x {{}}\n");
            assert_eq!(line_at(&text, start), 2, "{header}");
            assert_eq!(line_at(&text, rule), 3, "{header}");
        }
        let folded = "yara:\n  signature: >\n    a\n    rule x {}\n";
        assert_eq!(line_at(folded, start), 2);
        assert_eq!(line_at(folded, rule), 2);
        assert_eq!(line_at("yara:\n  signature: rule x {}\n", str::len), 1);
    }

    /// #3313: a span that ends after a lone `\r` ends on its own line.
    #[test]
    fn a_span_ending_after_a_lone_cr_ends_on_its_own_line() {
        let text = "a\r| where (\rnext\r";
        assert_eq!(span_end(2, 9, 3, 1, text), (2, 10));
        assert_eq!(span_end(1, 1, 3, 1, text), (2, 10));
        assert_eq!(span_end(2, 3, 3, 2, text), (3, 2));
        // CRLF, and the empty line after a final break.
        assert_eq!(span_end(2, 9, 3, 1, "a\r\n| where (\r\nnext"), (2, 10));
        assert_eq!(span_end(1, 1, 3, 1, "a\r\n"), span_end(1, 1, 3, 1, "a\n"));
        assert_eq!(span_end(2, 1, 3, 1, "a\r\r"), span_end(2, 1, 3, 1, "a\n\n"));
        // An empty text has the one empty line the span ends on.
        assert_eq!(span_end(1, 1, 2, 1, ""), (1, 2));
        // Lines are 1-based: an end on line 1 has no line before it.
        assert_eq!(span_end(0, 1, 1, 1, "x"), (0, 2));
    }

    /// Lint reports an engine warning of each family below and no other:
    /// a retired code (`microsoft_defender_xdr_schedule`, #3500) or an unknown
    /// one is not lint's.
    #[test]
    fn lint_owns_each_engine_family_and_nothing_else() {
        let yara = opentide_schema::objects::platform::harfanglab::yara::ADVISORY_CODES[0];
        let reference = format!("{}x", ENGINE_REFERENCES[0].0);
        for owned in [
            yara,
            opentide_core::codes::MICROSOFT_DEFENDER_NRT_QUERY,
            reference.as_str(),
            ELASTIC_ADVISORIES[0],
            opentide_core::codes::SYSDIG_LIST_SELF_REFERENCE,
            DECLARED_DATASET_CODES[0],
            DEFENDER_OUTPUT_ADVISORIES[0],
        ] {
            assert!(lint_owned(owned), "{owned}");
        }
        for foreign in ["microsoft_defender_xdr_schedule", "nope", ""] {
            assert!(!lint_owned(foreign), "{foreign}");
        }
    }

    /// The codes the queries check of lint does not own, by the start of the code: those of the
    /// Tide objects, the configuration files and the platform blocks, errors and warnings, which
    /// other checks report. A prefix a query language's findings use is never here: it goes in
    /// [`ENGINE_REFERENCES`].
    const NOT_LINTS: [&str; 31] = [
        // Tide objects.
        "schema_validation",
        "vocab_unknown",
        "invalid_uuid",
        "binding_requires_1_1",
        "search_language",
        "signal_entry_mixed",
        "self_signal",
        "duplicate_",
        "signal_tlp",
        "invalid_ref",
        "chaining_relation_",
        "deprecated_field",
        // `opentide lint`'s `rules` check, on the object and not its query.
        "technique_removed",
        "false_positives_empty",
        // `validate`'s exclusion findings.
        "exclusion_",
        // Configuration files, macros and budgets.
        "config_check_failed",
        "splunk_macro_",
        "tenant_",
        "backtest_",
        "lint_",
        // The allow comments, which lint's rules check reads.
        "allow_",
        // Where a query sits.
        "query_",
        // Platform blocks.
        "sysdig_",
        "harfanglab_",
        "bitdefender_",
        "google_secops_",
        "sentinel_",
        "splunk_frequency",
        "splunk_real_time_bounds",
        "microsoft_defender_",
        "defender_output_columns",
    ];

    /// #4486: `cbc_unknown_field` was a warning no command reported, because its prefix had no
    /// owner. Every engine code has one: lint, or a prefix of [`NOT_LINTS`].
    #[test]
    fn every_engine_code_has_an_owner() {
        let orphans: Vec<&str> = opentide_core::codes::ALL
            .iter()
            .copied()
            .filter(|code| {
                !lint_owned(code) && !NOT_LINTS.iter().any(|prefix| code.starts_with(prefix))
            })
            .collect();
        assert!(
            orphans.is_empty(),
            "no command reports these codes' warnings: add the language to ENGINE_REFERENCES, or \
             the prefix to NOT_LINTS when it is not a query language's: {orphans:?}"
        );
        for (prefix, _, _) in ENGINE_REFERENCES {
            assert!(
                !NOT_LINTS.iter().any(|other| prefix.starts_with(other)),
                "{prefix} is a query language's"
            );
        }
        assert!(lint_owned(opentide_core::codes::CBC_UNKNOWN_FIELD));
    }

    #[test]
    fn a_span_ending_after_a_newline_ends_on_its_own_line() {
        let text = "a\n| where (\nnext\n";
        // From line 2 column 9 to the start of line 3: the `(` and its newline.
        assert_eq!(span_end(2, 9, 3, 1, text), (2, 10));
        // Over several lines: the last line it covers, at its end.
        assert_eq!(span_end(1, 1, 3, 1, text), (2, 10));
        // A span that ends inside a line is kept.
        assert_eq!(span_end(2, 3, 3, 2, text), (3, 2));
        assert_eq!(span_end(2, 3, 2, 5, text), (2, 5));
        // Past the text: one character, where the line is.
        assert_eq!(span_end(9, 2, 10, 1, text), (9, 3));
        assert_eq!(span_end(1, 1, 12, 1, text), (12, 1));
    }

    /// `[queries.codes]` takes the codes in `opentide_core::codes::ALL`: every
    /// code the queries check can report from outside the engine crates
    /// (the platforms' block advisories, Elastic's, the undeclared datasets
    /// and Sysdig's list self-reference) must be there, or a user cannot
    /// configure it (`graylog_all_streams` was missing, #1802).
    #[test]
    fn every_code_lint_reports_outside_the_engines_is_configurable() {
        use opentide_schema::objects::platform::{
            bitdefender, exabeam, google_secops, graylog, harfanglab, microsoft_defender, splunk,
        };
        let reported: Vec<&str> = ELASTIC_ADVISORIES
            .into_iter()
            .chain(DECLARED_DATASET_CODES)
            .chain([
                opentide_core::codes::SYSDIG_LIST_SELF_REFERENCE,
                opentide_core::codes::MICROSOFT_DEFENDER_NRT_QUERY,
            ])
            .chain(graylog::ADVISORY_CODES)
            .chain(harfanglab::yara::ADVISORY_CODES)
            .chain(harfanglab::ADVISORY_CODES)
            .chain(bitdefender::advisories::ADVISORY_CODES)
            .chain(exabeam::ADVISORY_CODES)
            .chain(google_secops::advisories::ADVISORY_CODES)
            .chain(microsoft_defender::ADVISORY_CODES)
            .chain(splunk::ADVISORY_CODES)
            .collect();
        for code in reported {
            assert!(
                opentide_core::codes::ALL.contains(&code),
                "{code} is reported by lint but missing from opentide_core::codes::ALL"
            );
        }
    }

    #[test]
    fn lint_keeps_the_graylog_dialects_warnings() {
        // 0.28.1 (#1015): lint dropped them for want of a reference.
        for code in [
            "graylog_analyzed_field",
            "graylog_regex_operator",
            "graylog_regex_quote",
            "graylog_double_backslash",
        ] {
            assert!(lint_owned(code), "{code}");
        }
        assert!(lint_owned(opentide_core::codes::SYSDIG_LIST_SELF_REFERENCE));
        assert!(lint_owned(
            opentide_core::codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT
        ));
        assert!(lint_owned(
            opentide_core::codes::MICROSOFT_DEFENDER_COLUMN_TYPE
        ));
        assert!(!lint_owned("vocab_unknown"));
        // A Graylog finding names Graylog's search syntax page.
        assert!(
            ENGINE_REFERENCES
                .iter()
                .any(|(prefix, language, _)| *prefix == "graylog_"
                    && *language == "Graylog search query")
        );
    }

    /// S1QL's reference is a file of a repository that moves: the link is pinned at the commit
    /// the catalogues were generated from (`data/catalogs/s1ql/SOURCES.md`), never at a branch.
    #[test]
    fn the_s1ql_reference_is_pinned_at_a_commit() {
        let (_, _, url) = ENGINE_REFERENCES
            .iter()
            .find(|(prefix, _, _)| *prefix == "s1ql_")
            .copied()
            .unwrap();
        assert!(
            url.contains("/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/"),
            "{url}"
        );
        assert!(!url.contains("/blob/main/"), "{url}");
        for (_, _, url) in ENGINE_REFERENCES {
            assert!(!url.contains("/blob/main/"), "{url}");
        }
    }

    #[test]
    fn a_span_on_an_empty_line_still_marks_a_character() {
        assert_eq!(span_end(2, 1, 3, 1, "a\n\nb"), (2, 2));
    }

    #[test]
    fn help_names_the_replacement_the_step_the_reference_or_the_page() {
        assert_eq!(
            engine_help("kql_unknown_table", Some("Y")),
            "did you mean \"Y\"?"
        );
        assert_eq!(
            engine_help("spl_unknown_command", Some("stats")),
            "did you mean \"stats\"?"
        );
        assert_eq!(engine_help("spl_search_operator", Some("=")), "try: =");
        // A code that declares no kind gets the step.
        assert_eq!(
            engine_help("esql_x", Some("FROM logs-*")),
            "try: FROM logs-*"
        );
        // A lint without a suggestion gives its page, and not the reference.
        assert_eq!(
            engine_help("falco_value_type", None),
            "https://opentide.org/docs/cli/lint-rules/falco_value_type/"
        );
        assert_eq!(
            engine_help("falco_x", None),
            "the Falco condition reference: https://falco.org/docs/concepts/rules/conditions/"
        );
        assert_eq!(
            engine_help("kql_table_not_declared", None),
            "https://opentide.org/docs/cli/lint-rules/kql_table_not_declared/"
        );
        assert_eq!(
            engine_help("sysdig_list_self_reference", None),
            "https://opentide.org/docs/cli/lint-rules/sysdig_list_self_reference/"
        );
        assert_eq!(
            engine_help("sysdig_x", None),
            "opentide explain sysdig_x describes it"
        );
        assert_eq!(
            engine_help("kql_x", Some("")),
            "the KQL reference: https://learn.microsoft.com/kusto/query/"
        );
    }

    /// A near miss of a known name is a replacement whatever its message
    /// says (#1950): these printed `try: …` while their messages named none
    /// of "unknown", "deprecated" or "not a command".
    #[test]
    fn a_near_miss_is_a_replacement() {
        for (code, suggestion) in [
            (opentide_core::codes::KQL_TABLE_MISSPELT, "SecurityEvent"),
            (
                opentide_core::codes::SPL_UNKNOWN_DATAMODEL,
                "Endpoint.Processes",
            ),
            (
                opentide_core::codes::SPL_UNKNOWN_DATAMODEL_FIELD,
                "Endpoint.Processes.process_name",
            ),
            (opentide_core::codes::SPL_DATAMODEL_VALUE, "success"),
            (opentide_core::codes::ECS_UNKNOWN_FIELD, "process.name"),
            (opentide_core::codes::CBC_UNKNOWN_FIELD, "process_name"),
            (opentide_core::codes::KQL_UNKNOWN_COLUMN, "FileName"),
            (opentide_core::codes::FALCO_UNKNOWN_FIELD, "proc.name"),
            (opentide_core::codes::FALCO_UNKNOWN_MACRO, "spawned_process"),
            (
                opentide_core::codes::FALCO_UNKNOWN_RULE,
                "Terminal shell in container",
            ),
            (opentide_core::codes::CQL_UNKNOWN_EVENT, "ProcessRollup2"),
            (opentide_core::codes::CQL_UNKNOWN_PARAMETER, "function"),
            (opentide_core::codes::ESQL_UNKNOWN_TYPE, "long"),
        ] {
            assert_eq!(
                engine_help(code, Some(suggestion)),
                format!("did you mean \"{suggestion}\"?"),
                "{code}"
            );
        }
    }

    /// ES|QL's parse errors and gates suggest the text to write, even where
    /// their message explains an "unknown command" (#1950).
    #[test]
    fn an_esql_fix_is_a_step() {
        assert_eq!(
            engine_help(opentide_core::codes::ESQL_PARSE_ERROR, Some("FROM é😀")),
            "try: FROM é😀"
        );
        assert_eq!(
            engine_help(opentide_core::codes::ESQL_UNAVAILABLE, Some("FROM (")),
            "try: FROM ("
        );
    }

    /// A finding of the engine on `line`.
    fn at(line: usize) -> Finding {
        Finding {
            code: "kuery_free_text".into(),
            severity: EngineSeverity::Hint,
            message: String::new(),
            line,
            column: 1,
            end_line: line,
            end_column: 4,
            field_path: Vec::new(),
            suggestion: None,
            shown_suggestion: None,
            undeclared: None,
        }
    }

    /// A dataset nobody declared is about the workspace: one name in one system,
    /// in any case for Splunk, and what to add for it unless a name is suggested.
    #[test]
    fn a_dataset_nobody_declared_is_about_the_workspace() {
        let found = |code: &str, platform: PlatformId, name: &str, suggestion: Option<&str>| {
            let item = Finding {
                code: code.to_owned(),
                severity: EngineSeverity::Warning,
                suggestion: suggestion.map(str::to_owned),
                undeclared: Some(opentide_core::datasets::UndeclaredDataset {
                    platform,
                    name: name.to_owned(),
                }),
                ..at(1)
            };
            let found = lint_finding(&item, Path::new("/ws/a.yaml"), "a.yaml", Some("id"));
            assert_eq!(
                (found.severity(), found.entry.uuid.as_deref()),
                ("warning", Some("id"))
            );
            (
                found.subject.map(|subject| (subject.key, subject.needs)),
                found.entry.help.unwrap(),
            )
        };
        let declare = |code: &str, name: &str, system: &str| {
            format!(
                "declare it once: a [[logsources]] entry with name = {name} and system = \"{system}\" in visibility.toml \
                 (https://opentide.org/docs/cli/lint-rules/{code}/)"
            )
        };
        assert_eq!(
            found("kql_unknown_table", PlatformId::Sentinel, "Mine_CL", None),
            (
                Some(("sentinel::Mine_CL".to_owned(), 1)),
                declare("kql_unknown_table", "\"Mine_CL\"", "sentinel")
            )
        );
        assert_eq!(
            found(
                "spl_dataset_not_declared",
                PlatformId::Splunk,
                "WinEvt",
                None
            ),
            (
                Some(("splunk::winevt".to_owned(), 1)),
                declare("spl_dataset_not_declared", "\"WinEvt\"", "splunk")
            )
        );
        let (subject, help) = found(
            "kql_unknown_table",
            PlatformId::Sentinel,
            "Min_CL",
            Some("Mine_CL"),
        );
        assert_eq!(subject.unwrap().0, "sentinel::Min_CL");
        assert!(
            help.contains("Mine_CL") && !help.contains("logsources"),
            "{help}"
        );
        // A misspelt table is judged in its own block: the fix is in the query.
        let (subject, help) = found(
            "kql_table_misspelt",
            PlatformId::Sentinel,
            "SecurityEvnt",
            Some("SecurityEvent"),
        );
        assert_eq!(subject, None);
        assert!(help.contains("SecurityEvent"), "{help}");
        let note = lint_finding(&at(1), Path::new("/ws/a.yaml"), "a.yaml", None);
        assert_eq!(note.severity(), "info");
        assert_eq!(note.subject, None);
    }

    #[test]
    fn a_finding_in_a_marked_stand_in_is_the_placeholders_check_s() {
        let text = "a:\n  query: ...  # opentide:placeholder\n  b: |  # opentide:placeholder\n    \
                    ...\n  c: |  # opentide:placeholder\n    written ...\n  d: ...\n";
        let lines: Vec<&str> = opentide_core::text::lines(text).collect();
        let marked: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| PLACEHOLDER_MARK.is_match(line))
            .map(|(number, _)| number + 1)
            .collect();
        assert_eq!(marked, [2, 3, 5]);
        // Inline: the value after the key; on the next line: the line itself.
        assert!(in_placeholder(&at(2), &lines, &marked));
        assert!(in_placeholder(&at(4), &lines, &marked));
        // The marked key's own line holds `|`, not the stand-in.
        assert!(!in_placeholder(&at(3), &lines, &marked));
        // A value written under a marker, and a stand-in nobody marked.
        assert!(!in_placeholder(&at(6), &lines, &marked));
        assert!(!in_placeholder(&at(7), &lines, &marked));
        // Outside the text.
        assert!(!in_placeholder(&at(0), &lines, &marked));
        assert!(!in_placeholder(&at(9), &lines, &[8]));
    }

    #[test]
    fn files_are_read_as_text_mode_reads_them() {
        assert_eq!(decode(b"\xef\xbb\xbfa\r\nb\rc\n").unwrap(), "a\nb\nc\n");
        assert!(decode(b"\xff").is_err());
        // The error says where the text stops being UTF-8, past a byte-order
        // mark, and reads as the standard library's.
        let error = decode(b"\xef\xbb\xbfab\xff").unwrap_err();
        assert_eq!(error.valid_up_to(), 2);
        assert_eq!(
            error.to_string(),
            "invalid utf-8 sequence of 1 bytes from index 2"
        );
        assert!(matches!(universal_newlines("a\nb"), Cow::Borrowed(_)));
    }

    /// #1962: the queries check spreads its objects over rayon's pool, and a
    /// thread-local scope does not follow work to a pool thread. Each job
    /// enters the profiles' datasets itself, so the check run in parallel
    /// reports what it reports run serially, whatever catalog the calling
    /// thread entered.
    #[test]
    fn a_parallel_check_sees_the_datasets_a_serial_one_sees() {
        use rayon::prelude::*;
        let declares = |table: &str| {
            format!(
                "[[logsources]]\nname = \"{table}\"\ndescription = \"x\"\nsystem = \"sentinel\"\n"
            )
        };
        let profiles = |visibility: Option<&str>| Profiles {
            host: MemoryWorkspace { files: Vec::new() },
            datasets: crate::Datasets::of_workspace(visibility).unwrap(),
            visibility_problem: None,
            graylog_tenants: Vec::new(),
            sysdig_tenants: None,
            falco_definitions: None,
            splunk_macros: None,
        };
        let workspace = profiles(Some(&declares("Declared_CL")));
        let objects: Vec<String> = (0..64)
            .map(|i| {
                let table = if i % 2 == 0 {
                    "Declared_CL"
                } else {
                    "Other_CL"
                };
                format!(
                    "name: Rule {i}\nconfigurations:\n  sentinel:\n    query: |\n      \
                     {table} | take {i}\n"
                )
            })
            .collect();
        let codes = |checked: Vec<CheckedQuery>| -> Vec<String> {
            checked
                .into_iter()
                .flat_map(|query| query.findings)
                .map(|finding| finding.code)
                .collect()
        };
        // The calling thread uses another catalog, which declares the
        // other table: neither run may see it.
        let _caller = crate::enter_catalog(&crate::Catalog {
            visibility: Some(declares("Other_CL")),
            ..crate::Catalog::default()
        })
        .unwrap();
        let serial: Vec<Vec<String>> = objects
            .iter()
            .map(|text| codes(workspace.check_object(text)))
            .collect();
        let parallel: Vec<Vec<String>> = objects
            .par_iter()
            .map(|text| codes(workspace.check_object(text)))
            .collect();
        assert_eq!(parallel, serial);
        // The workspace's datasets are the ones in use: the table it
        // declares is known, the other is not, and with no declarations
        // neither is.
        let unknown = |codes: &[String]| codes.iter().any(|code| code == "kql_unknown_table");
        assert!(!unknown(&serial[0]), "{serial:?}");
        assert!(unknown(&serial[1]), "{serial:?}");
        let undeclared = profiles(None);
        assert!(unknown(&codes(undeclared.check_object(&objects[0]))));
        // What the jobs enter is what makes them agree: a pool thread does
        // not see the calling thread's scope.
        let on_the_pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap()
            .install(|| crate::declared_datasets().declares("sentinel"));
        assert!(crate::declared_datasets().declares("sentinel"));
        assert!(!on_the_pool);
    }

    /// #3493 (c): the profiles read the workspace's committed Sysdig
    /// snapshots, and a Sysdig rule's condition then resolves its macros
    /// against them: one the tenant lacks is an error.
    #[test]
    fn a_committed_snapshot_makes_an_unknown_macro_an_error() {
        let fs = opentide_workspace::MemoryFs::new();
        let snapshot = "/ws/.opentide/catalogs/sysdig/eu3";
        fs.write(
            format!("{snapshot}/meta.json"),
            r#"{"taken": "t", "tenant": "eu3", "url": "https://sysdig.invalid"}"#,
        );
        fs.write(format!("{snapshot}/policies.json"), "[]");
        fs.write(format!("{snapshot}/rules.json"), "[]");
        fs.write(format!("{snapshot}/lists.json"), "[]");
        fs.write(
            format!("{snapshot}/macros.json"),
            r#"[{"condition": "evt.type = execve", "name": "tenant_spawn"}]"#,
        );
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        assert_eq!(
            profiles
                .sysdig_tenants
                .as_ref()
                .map(|t| t.keys().cloned().collect::<Vec<_>>()),
            Some(vec!["eu3".to_owned()])
        );
        let rule = |condition: &str| {
            format!(
                "name: R\nconfigurations:\n  sysdig:\n    status: DESIGN\n    source: syscall\n    condition: {condition}\n"
            )
        };
        let codes = |profiles: &Profiles, condition: &str| -> Vec<(String, EngineSeverity)> {
            profiles
                .check_object(&rule(condition))
                .into_iter()
                .flat_map(|query| query.findings)
                .map(|finding| (finding.code, finding.severity))
                .collect()
        };
        assert_eq!(codes(&profiles, "tenant_spawn and proc.name = bash"), []);
        assert_eq!(
            codes(&profiles, "spawned_process and proc.name = bash"),
            [("falco_unknown_macro".to_owned(), EngineSeverity::Error)]
        );
        // A block fault (`append_to_rule`) on lint's path, which reads the
        // host's parse: the snapshot's rules are the ones asked.
        let tuning = "name: R\nconfigurations:\n  sysdig:\n    status: DESIGN\n    append_to_rule: Not a tenant rule\n    condition: and proc.name = bash\n";
        let document = opentide_core::node::load(tuning).expect("the tuning parses");
        let unknown_rule = |profiles: &Profiles| -> Vec<(String, EngineSeverity)> {
            let path = Path::new("/ws/objects/rules/r.yaml");
            let only = |findings: Vec<Finding>| -> Vec<(String, EngineSeverity)> {
                findings
                    .into_iter()
                    .filter(|finding| finding.code == "falco_unknown_rule")
                    .map(|finding| (finding.code, finding.severity))
                    .collect()
            };
            let parsed = only(profiles.check_parsed(tuning, &document));
            assert_eq!(parsed, only(profiles.check_file(path, tuning)));
            parsed
        };
        assert_eq!(
            unknown_rule(&profiles),
            [("falco_unknown_rule".to_owned(), EngineSeverity::Error)]
        );
        // Without a snapshot, the bundled default is known.
        let none = Profiles::install(&opentide_workspace::MemoryFs::new(), Some(Path::new("/ws")));
        assert!(none.sysdig_tenants.is_none());
        assert!(codes(&none, "spawned_process and proc.name = bash").is_empty());
        assert_eq!(
            unknown_rule(&none),
            [("falco_unknown_rule".to_owned(), EngineSeverity::Warning)]
        );
    }

    /// #3493, sysdig-1.1 1.13: the profiles read the workspace's
    /// `[[macros]]` and `[[lists]]` of `sysdig.toml`, and a Sysdig rule's names resolve against
    /// them; one that does not deploy to the rule's tenant is an error.
    #[test]
    fn a_workspace_definition_resolves_a_rules_macro() {
        let fs = opentide_workspace::MemoryFs::new();
        // The tenants and the entry, in the one platform file (#3560).
        let falco = |tenants: &str| {
            format!(
                "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n[[macros]]\nname = \"ws_macro\"\ntenants = [{tenants}]\ncondition = \"evt.type = execve\"\n"
            )
        };
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            falco("\"eu3\", \"us2\""),
        );
        let rule = |tenants: &str| {
            format!(
                "name: R\nconfigurations:\n  sysdig:\n    status: DESIGN\n    source: syscall\n{tenants}    condition: ws_macro and proc.name = bash\n"
            )
        };
        let codes = |profiles: &Profiles, text: &str| -> Vec<(String, EngineSeverity)> {
            profiles
                .check_object(text)
                .into_iter()
                .flat_map(|query| query.findings)
                .map(|finding| (finding.code, finding.severity))
                .collect()
        };
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        assert_eq!(
            profiles
                .falco_definitions
                .as_ref()
                .map(|d| d.definitions.len()),
            Some(1)
        );
        // No `tenants`: every configured tenant, which the entry is for.
        assert_eq!(codes(&profiles, &rule("")), []);
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            falco("\"eu3\""),
        );
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        assert_eq!(codes(&profiles, &rule("    tenants: [eu3]\n")), []);
        assert_eq!(
            codes(&profiles, &rule("    tenants: [us2]\n")),
            [(
                "sysdig_falco_not_deployed".to_owned(),
                EngineSeverity::Error
            )]
        );
        // Without the definition, the macro is unknown, as before.
        let none = Profiles::install(&opentide_workspace::MemoryFs::new(), Some(Path::new("/ws")));
        assert!(none.falco_definitions.is_none());
        assert_eq!(
            codes(&none, &rule("")),
            [("falco_unknown_macro".to_owned(), EngineSeverity::Warning)]
        );
    }

    /// #3493: `sysdig_falco_name_taken` reaches `validate`'s queries check
    /// like the file's other engine findings: a base named after a bundled
    /// Falco default, on a tenant with no snapshot, is a warning at its entry.
    #[test]
    fn a_base_named_after_a_falco_default_is_a_warning_at_its_entry() {
        let fs = opentide_workspace::MemoryFs::new();
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[macros]]\nname = \"spawned_process\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n",
        );
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        let mut found = QueryFindings::default();
        falco_file_findings(
            &profiles,
            &fs,
            Path::new("/ws"),
            Severity::Error,
            false,
            &mut found,
        );
        assert!(found.errors.is_empty(), "{:?}", found.errors);
        assert_eq!(found.warnings.len(), 1, "{:?}", found.warnings);
        let taken = &found.warnings[0];
        assert_eq!(taken.code, "sysdig_falco_name_taken");
        // The entry's `name`, after the file's three lines of tenants.
        assert_eq!(taken.line, Some(5));
    }

    /// #3493: what the Falco engine finds in `sysdig.toml`'s entries is placed at
    /// its entry: an error as an error (a warning under `as_warnings`), a
    /// warning as a warning, and what the file's reader finds is left to
    /// `validate`'s configuration check.
    #[test]
    fn the_falco_files_engine_findings_are_placed_at_their_entries() {
        let fs = opentide_workspace::MemoryFs::new();
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\", \"nope\"]\ncondition = \"evt.type = = execve\"\n\n[[macros]]\nname = \"hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n",
        );
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        let run = |severity: Severity, as_warnings: bool| {
            let mut found = QueryFindings::default();
            falco_file_findings(
                &profiles,
                &fs,
                Path::new("/ws"),
                severity,
                as_warnings,
                &mut found,
            );
            found
        };
        let codes =
            |list: &[Diagnostic]| -> Vec<String> { list.iter().map(|d| d.code.clone()).collect() };
        // An error as an error, a warning as a warning; the reader's finding
        // (the tenant `nope`) is not repeated.
        let found = run(Severity::Error, false);
        assert_eq!(codes(&found.errors), ["falco_parse_error"]);
        assert_eq!(codes(&found.warnings), ["sysdig_falco_base_missing"]);
        let parse = &found.errors[0];
        assert_eq!(
            parse.path.as_deref(),
            Some(".opentide/configurations/platforms/sysdig.toml")
        );
        // The macro's `condition`, after the file's three lines of tenants.
        assert_eq!(parse.line, Some(7));
        assert!(parse.end_line >= parse.line);
        assert_eq!(
            parse.file_path.as_deref(),
            Some(Path::new(
                "/ws/.opentide/configurations/platforms/sysdig.toml"
            ))
        );
        // Reported as warnings: both are.
        let found = run(Severity::Warning, true);
        assert!(found.errors.is_empty());
        assert_eq!(
            codes(&found.warnings),
            ["falco_parse_error", "sysdig_falco_base_missing"]
        );
        // No file, or no definitions: nothing.
        let empty = opentide_workspace::MemoryFs::new();
        let none = Profiles::install(&empty, Some(Path::new("/ws")));
        let mut found = QueryFindings::default();
        falco_file_findings(
            &none,
            &empty,
            Path::new("/ws"),
            Severity::Error,
            false,
            &mut found,
        );
        assert!(found.errors.is_empty() && found.warnings.is_empty());
        let mut found = QueryFindings::default();
        falco_file_findings(
            &profiles,
            &empty,
            Path::new("/ws"),
            Severity::Error,
            false,
            &mut found,
        );
        assert!(found.errors.is_empty() && found.warnings.is_empty());
    }

    /// #3493: a rule that names no tenants reaches the workspace's
    /// configured tenants: a definition for another is not deployed to it.
    #[test]
    fn a_rule_with_no_tenants_reaches_only_the_configured_ones() {
        let fs = opentide_workspace::MemoryFs::new();
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[macros]]\nname = \"ws_macro\"\ntenants = [\"us2\"]\ncondition = \"evt.type = execve\"\n",
        );
        let profiles = Profiles::install(&fs, Some(Path::new("/ws")));
        let rule = "name: R\nconfigurations:\n  sysdig:\n    status: DESIGN\n    source: syscall\n    condition: ws_macro and proc.name = bash\n";
        let codes: Vec<String> = profiles
            .check_object(rule)
            .into_iter()
            .flat_map(|query| query.findings)
            .map(|finding| finding.code)
            .collect();
        assert_eq!(codes, ["sysdig_falco_not_deployed"]);
    }

    /// #1950: why the declared datasets could not be read is a typed error
    /// (the file's bytes, their encoding, the catalog) with the words
    /// `visibility_problem` has always carried.
    #[test]
    fn the_declared_datasets_problem_says_why() {
        let problem = |bytes: &[u8]| {
            let fs = opentide_workspace::MemoryFs::new();
            fs.create_dir("/ws/.opentide/configurations");
            fs.write("/ws/.opentide/configurations/visibility.toml", bytes);
            Profiles::install(&fs, Some(Path::new("/ws"))).visibility_problem
        };
        assert_eq!(problem(b"[[logsources]]\nname = \"a\"\n"), None);
        assert_eq!(
            problem(&[0xff]).as_deref(),
            Some(
                "the declared datasets could not be read: invalid utf-8 sequence of 1 bytes \
                 from index 0"
            )
        );
        let broken = problem(b"[[logsources").unwrap();
        assert!(
            broken.starts_with("the declared datasets could not be read: "),
            "{broken}"
        );
    }

    /// 64 rule files of a workspace in memory whose `visibility.toml` is
    /// `visibility`: rule `i` reads `table(i)` on `platform`'s query.
    fn parallel_workspace(
        visibility: &str,
        platform: &str,
        query: impl Fn(usize) -> String,
    ) -> (
        std::sync::Arc<opentide_workspace::MemoryFs>,
        Vec<(std::path::PathBuf, String, String)>,
    ) {
        let fs = std::sync::Arc::new(opentide_workspace::MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.create_dir("/ws/objects/rules");
        fs.write("/ws/.opentide/configurations/visibility.toml", visibility);
        let rules = (0..64)
            .map(|i| {
                let uuid = format!("11111111-1111-4111-8111-{i:012}");
                let path = std::path::PathBuf::from(format!("/ws/objects/rules/rule_{i}.yaml"));
                let text = format!(
                    "name: Rule {i}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.1\n\
                     configurations:\n  {platform}:\n    query: |\n      {}\n",
                    query(i)
                );
                fs.write(&path, text.as_str());
                (path, uuid, text)
            })
            .collect();
        (fs, rules)
    }

    /// #1962: `validate`'s queries check ([`EngineQueries::check`]) runs its
    /// objects on rayon's pool; each job enters the workspace's datasets, so
    /// every job sees the table `visibility.toml` declares, and only the
    /// other table is unknown (an error in Defender's closed schema). Without
    /// the job's scope a pool thread has no declarations, and every rule's
    /// table would be unknown.
    #[test]
    fn validate_s_parallel_check_sees_the_workspace_s_datasets_on_every_job() {
        let visibility = "[[logsources]]\nname = \"DeclaredEvents\"\ndescription = \"x\"\n\
                          system = \"microsoft_defender\"\n";
        let table = |i: usize| {
            if i.is_multiple_of(2) {
                "DeclaredEvents"
            } else {
                "OtherEvents"
            }
        };
        let (fs, rules) = parallel_workspace(visibility, "microsoft_defender", |i| {
            format!("{} | take {i}", table(i))
        });
        let ws = Workspace::open(
            fs as std::sync::Arc<dyn FileSystem>,
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some(std::path::PathBuf::from("/ws")),
                    cwd: std::path::PathBuf::from("/ws"),
                    ..opentide_workspace::RootOptions::default()
                },
            },
        )
        .unwrap();
        let objects: Vec<QueryObject> = rules
            .iter()
            .map(|(path, uuid, text)| QueryObject {
                path: path.clone(),
                uuid: uuid.clone(),
                family: "rule".to_owned(),
                document: std::sync::Arc::new(opentide_core::node::load(text).unwrap()),
            })
            .collect();
        // The calling thread's catalog declares the other table: no job sees it.
        let _caller = crate::enter_catalog(&crate::Catalog {
            visibility: Some(visibility.replace("DeclaredEvents", "OtherEvents")),
            ..crate::Catalog::default()
        })
        .unwrap();
        let found = EngineQueries.check(&ws, objects, false);
        assert_eq!(found.queries, 64);
        let mut unknown: Vec<String> = found
            .errors
            .iter()
            .filter(|error| error.code == "kql_unknown_table")
            .map(|error| error.object_uuid.clone())
            .collect();
        unknown.sort();
        let expected: Vec<String> = rules
            .iter()
            .enumerate()
            .filter(|(i, _)| table(*i) == "OtherEvents")
            .map(|(_, (_, uuid, _))| uuid.clone())
            .collect();
        assert_eq!(unknown, expected, "{:#?}", found.errors);
    }

    /// #1962: `lint`'s queries check runs each chunk's files on rayon's pool
    /// through [`EngineLintQueries`]' `check_parsed`; each job enters the
    /// workspace's datasets, so exactly the rules that read a sourcetype
    /// `visibility.toml` does not declare are warned about. Without the
    /// job's scope a pool thread has no declarations, and none would be.
    #[test]
    fn lint_s_parallel_check_sees_the_workspace_s_datasets_on_every_job() {
        use opentide_workspace::lint::{LintCheck, LintOptions, lint};
        let visibility = "[[logsources]]\nname = \"main\"\ndescription = \"x\"\n\
                          system = \"splunk\"\n[[logsources]]\nname = \"linux_secure\"\n\
                          description = \"x\"\nsystem = \"splunk\"\n";
        let sourcetype = |i: usize| {
            if i.is_multiple_of(2) {
                "linux_secure"
            } else {
                "other"
            }
        };
        let (fs, rules) = parallel_workspace(visibility, "splunk", |i| {
            format!("index=main sourcetype={} | head {i}", sourcetype(i))
        });
        let check = EngineLintQueries::install(fs.as_ref(), Path::new("/ws"));
        // The calling thread's catalog declares the other sourcetype: no job
        // sees it.
        let _caller = crate::enter_catalog(&crate::Catalog {
            visibility: Some(visibility.replace("linux_secure", "other")),
            ..crate::Catalog::default()
        })
        .unwrap();
        let report = lint(
            fs.as_ref(),
            None,
            Path::new("/ws"),
            &opentide_schema::configuration::lint::LintConfig::default(),
            &LintOptions {
                checks: vec![LintCheck::Queries],
                cwd: std::path::PathBuf::from("/ws"),
                query_check: Some(&check),
                ..LintOptions::default()
            },
        );
        let found: Vec<_> = report
            .findings
            .iter()
            .filter(|finding| finding.code() == "spl_dataset_not_declared")
            .collect();
        // One finding for the sourcetype, with every rule that reads it.
        assert_eq!(found.len(), 1, "{:#?}", report.findings);
        let mut undeclared: Vec<String> = found[0]
            .places
            .iter()
            .filter_map(|place| place.uuid.clone())
            .collect();
        undeclared.sort();
        let expected: Vec<String> = rules
            .iter()
            .enumerate()
            .filter(|(i, _)| sourcetype(*i) == "other")
            .map(|(_, (_, uuid, _))| uuid.clone())
            .collect();
        assert_eq!(undeclared, expected, "{:#?}", report.findings);
    }

    /// The queries are the document's own: its text is not parsed again (#4806).
    /// A tree that carries no query, under a text that does, shows which is read.
    #[test]
    fn a_document_s_queries_are_read_from_its_tree() {
        let text = "name: A\nconfigurations:\n  sentinel:\n    query: SecurityEvent | where (\n";
        let profiles =
            Profiles::install(&opentide_workspace::MemoryFs::new(), Some(Path::new("/ws")));
        let loaded = opentide_core::node::load(text).unwrap();
        assert_eq!(profiles.check_document(&loaded).len(), 1);
        let bare = opentide_core::node::load("name: A\n").unwrap();
        let other = opentide_core::node::Document::from_tree(text, &bare.root_ref().unwrap());
        assert_eq!(profiles.check_document(&other), []);
    }
}
