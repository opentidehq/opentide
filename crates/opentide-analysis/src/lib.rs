//! I/O-free analysis orchestrator. Filesystem lives behind [`WorkspaceHost`].
//!
//! The engine's entry point inside opentide: the language server, the browser build, and
//! bindings such as the `opentide` Python package depend on this crate alone. The
//! types its functions take and return are re-exported here, so a host never needs
//! the per-language crates behind it.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]

pub use opentide_core::datasets::{
    DatasetKind, Declaration, DeclaredColumn, DeclaredDatasets, DeclaredSource, UndeclaredDataset,
};
pub use opentide_core::platform::PlatformId;
pub use visibility::{DatasetDeclaration, DatasetEdit, VISIBILITY_CONFIGURATION, declare_dataset};

mod visibility;

mod position;
pub use position::LineStarts;

#[doc(hidden)]
pub mod backtest;
pub mod config;
#[cfg(feature = "queries")]
pub mod queries;
pub mod splunk_macros;
pub mod sysdig_falco;
pub mod sysdig_setup;
pub mod tide;
pub mod toml_string;
mod yara;
pub use crate::tide::sysdig_policies::{PolicyHint, SysdigPolicy, SysdigTenantPolicies};
pub use crate::tide::{DocumentSymbol, ElasticTenant, IndexEntry, IndexedObject};
pub use config::{
    CONFIGURATIONS_DIRECTORY, ConfigIssue, ConfigurationSchemas, SchemasError,
    configuration_completions, configuration_hover, configuration_path, is_configuration_path,
    place_configuration_issues,
};
pub use opentide_core::text_bound::{TextTooLarge, check_len as check_text_len};
pub use opentide_core::{
    CompletionItem, Diagnostic, LanguageId, Position, Range, Severity, SignatureHelp, codes,
};
pub use opentide_highlight::{HighlightResult, HighlightToken, SemanticTokens};

use crate::tide::TideAnalyzeResult;
use opentide_highlight::{HighlightSpec, Setting, encode_lsp_semantic_tokens};

// The README's example runs as a doctest, so the crates.io page cannot drift.
#[doc = include_str!("../README.md")]
#[cfg(doctest)]
pub struct ReadmeDoctests;

mod ecs;

#[cfg(test)]
mod dispatch_tests;

/// This engine's version: the one every `opentide-*` build reports
/// ([`opentide_core::VERSION`]): the crate version, or the release
/// candidate's when the build sets `OPENTIDE_BUILD_VERSION`.
pub const VERSION: &str = opentide_core::VERSION;

/// Host-supplied workspace snapshot. The analysis crate never calls `std::fs`.
pub trait WorkspaceHost {
    fn document(&self, uri: &str) -> Option<String>;
    fn documents(&self) -> Vec<(String, String)>;

    /// The workspace's objects, already indexed ([`index_object`] per file),
    /// for a host that keeps an index between requests. With `None` (the
    /// default), every Tide analysis, hover and completion re-indexes
    /// [`documents`](Self::documents), which parses every object file. A host
    /// that returns an index need not list object files in `documents`, but
    /// [`document`](Self::document) still finds them by path.
    fn indexed_objects(&self) -> Option<std::sync::Arc<[IndexedObject]>> {
        None
    }

    /// The object files `validate` indexes: the workspace's object folders
    /// with their families. The signal library claims for those files only,
    /// so a hover or completion names the owner `validate` names. `None`
    /// (the default): every object of the index counts, under the family
    /// its schema names. That is the answer for a document no workspace root
    /// holds (there is no configuration to name object folders, and no
    /// `validate` to agree with) and for a root whose configuration does not
    /// resolve (`validate` stops there), including one that resolved before and
    /// broke since: no scope is kept from the earlier load. A host with a root
    /// gives the scope as soon as the configuration says it, not once the
    /// workspace has loaded, and the one the configuration says now after it
    /// changes.
    fn signal_scope(&self) -> Option<crate::tide::SignalScope> {
        None
    }

    /// The text of the Elastic platform configuration
    /// ([`ELASTIC_CONFIGURATION`]) that [`crate::tide::elastic_tenants`] reads: by
    /// default the first of [`documents`](Self::documents) at that path. A
    /// host that holds many documents answers without copying them all.
    fn elastic_configuration(&self) -> Option<String> {
        self.documents()
            .into_iter()
            .find(|(path, _)| is_elastic_configuration(path))
            .map(|(_, text)| text)
    }

    /// The workspace's snapshotted Sysdig tenants, each with what its
    /// committed snapshot defines (`opentide sync sysdig`, read by
    /// `opentide_workspace::catalogs::sysdig::tenant_names`). A Sysdig
    /// block's names then resolve against the snapshots of the tenants it
    /// deploys to, and one they lack is an error (sysdig-1.1 1.7, #3493).
    /// `None` (the default): no snapshot, the bundled Falco defaults, and
    /// warnings.
    fn sysdig_tenants(&self) -> Option<std::sync::Arc<opentide_core::sysdig::Tenants>> {
        None
    }

    /// The workspace's Falco entries (the `[[macros]]` and `[[lists]]` of `.opentide/configurations/platforms/sysdig.toml`,
    /// read by `opentide_workspace::catalogs::falco::workspace`): a Sysdig
    /// block's bare names resolve against them after the block, before the
    /// snapshot, and one that does not deploy to the rule's tenant is
    /// `sysdig_falco_not_deployed` (sysdig-1.1 1.13, #3493). `None` (the default):
    /// none.
    fn falco_definitions(&self) -> Option<std::sync::Arc<opentide_core::sysdig::FalcoWorkspace>> {
        None
    }

    /// The workspace's Splunk search macros (the `[[macros]]` of
    /// `.opentide/configurations/platforms/splunk.toml`, the Splunk tenants
    /// with their apps and their snapshots, read by
    /// `opentide_workspace::splunk_macros::workspace`): a Splunk rule's
    /// backtick calls resolve and expand against them per tenant
    /// (splunk-macros-1.0, #3554). `None` (the default): none, and the calls
    /// stay opaque.
    fn splunk_macros(
        &self,
    ) -> Option<std::sync::Arc<opentide_core::splunk_macros::MacroWorkspace>> {
        None
    }

    /// The policies of each Sysdig tenant's snapshot (`opentide sync
    /// sysdig`, `.opentide/catalogs/sysdig/<tenant>/`) that a rule's
    /// `configurations.sysdig.policies` is completed and checked against
    /// (#3453). By default none: nothing is offered or checked.
    fn sysdig_policies(&self) -> std::sync::Arc<[SysdigTenantPolicies]> {
        std::sync::Arc::from([])
    }
}

/// Runs `f` with the host's Sysdig names in scope: its snapshotted tenants
/// ([`WorkspaceHost::sysdig_tenants`]) and its `[[macros]]` and `[[lists]]` of `sysdig.toml`
/// ([`WorkspaceHost::falco_definitions`]).
pub(crate) fn with_sysdig<R>(host: &dyn WorkspaceHost, f: impl FnOnce() -> R) -> R {
    crate::tide::with_sysdig_tenants(host.sysdig_tenants(), || {
        crate::tide::with_falco_definitions(host.falco_definitions(), || {
            crate::tide::with_splunk_macros(host.splunk_macros(), f)
        })
    })
}

/// The host's Sysdig policies for `text`, `None` when `text` names no Sysdig
/// block or the host has no snapshot: what neither has costs nothing more.
fn sysdig_policies_for(
    host: &dyn WorkspaceHost,
    text: &str,
) -> Option<std::sync::Arc<[SysdigTenantPolicies]>> {
    if !text.contains("sysdig") {
        return None;
    }
    Some(host.sysdig_policies()).filter(|policies| !policies.is_empty())
}

/// Whether `path` is the Elastic platform configuration
/// ([`ELASTIC_CONFIGURATION`]) of a workspace.
pub fn is_elastic_configuration(path: &str) -> bool {
    path.replace('\\', "/").ends_with(ELASTIC_CONFIGURATION)
}

pub use crate::tide::index_object;

/// The query-engine registry (#1953): one
/// [`QueryEngine`](opentide_highlight::QueryEngine) per query language
/// (`tide::engines`; ADR 0016).
pub use crate::tide::engines;

#[derive(Debug, Clone, Default)]
pub struct MemoryWorkspace {
    pub files: Vec<(String, String)>,
}

impl WorkspaceHost for MemoryWorkspace {
    fn document(&self, uri: &str) -> Option<String> {
        self.files
            .iter()
            .find(|(p, _)| p == uri)
            .map(|(_, s)| s.clone())
    }

    fn documents(&self) -> Vec<(String, String)> {
        self.files.clone()
    }
}

#[derive(Debug, Clone)]
pub struct AnalyzeRequest {
    pub uri: String,
    pub language: LanguageId,
    pub text: String,
}

#[derive(Debug, Clone)]
pub struct AnalyzeResponse {
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: Vec<HighlightToken>,
    pub symbols: Vec<DocumentSymbol>,
}

pub fn index_workspace(host: &dyn WorkspaceHost) -> Vec<IndexedObject> {
    workspace_index(host).to_vec()
}

/// The host's index when it keeps one, else one built from its documents:
/// [`index_workspace`] without the copy, for a host that serves many
/// requests from one index.
pub fn workspace_index(host: &dyn WorkspaceHost) -> std::sync::Arc<[IndexedObject]> {
    if let Some(index) = host.indexed_objects() {
        return index;
    }
    host.documents()
        .iter()
        .filter_map(|(path, src)| crate::tide::index_object(path, src))
        .collect()
}

/// Workspace-relative path of the Elastic platform configuration (elastic-1.0
/// Tenant setup). Hosts include it in [`WorkspaceHost::documents`] when it
/// exists.
pub const ELASTIC_CONFIGURATION: &str = ".opentide/configurations/platforms/elastic.toml";

/// Whether the object `text` can have an `elastic` block: it holds the word, or
/// a backslash, as a quoted key can spell any of its letters with an escape
/// (`"\x65lastic"`).
fn may_name_elastic(text: &str) -> bool {
    text.contains("elastic") || text.contains('\\')
}

/// The Elastic tenants declared in the workspace, if the host supplies the
/// configuration file, for the object `text`: none when it names no Elastic
/// block and no Elastic hunt, which costs nothing more.
fn elastic_tenants_for(host: &dyn WorkspaceHost, text: &str) -> Vec<ElasticTenant> {
    if !may_name_elastic(text) {
        return Vec::new();
    }
    host.elastic_configuration()
        .map(|text| crate::tide::elastic_tenants(&text))
        .unwrap_or_default()
}

/// The host's index for the advisories of `text`'s Elastic block, the one
/// block that reads other objects (its techniques): none when `text` names no
/// such block.
fn index_for_blocks(host: &dyn WorkspaceHost, text: &str) -> std::sync::Arc<[IndexedObject]> {
    if !may_name_elastic(text) {
        return std::sync::Arc::from([]);
    }
    workspace_index(host)
}

/// The engine's analysis of one document: the queries a Tide object carries,
/// its highlighting and its symbols. It reads no other object of the
/// workspace, so a host checking many files of one workspace calls it file
/// by file: the object's own checks are `validate`'s (UC-2.6, #821) and its
/// platform blocks' are [`analyze_blocks`], which `lint` reads.
pub fn analyze(host: &dyn WorkspaceHost, request: AnalyzeRequest) -> AnalyzeResponse {
    match request.language {
        // A configuration file's findings are the host's: it checks the
        // buffer with opentide-schema's models and places them
        // ([`place_configuration_issues`]).
        LanguageId::Config => AnalyzeResponse {
            diagnostics: Vec::new(),
            tokens: Vec::new(),
            symbols: Vec::new(),
        },
        LanguageId::Yara => {
            // One parse for the diagnostics and the outline (ADR 0014).
            let (r, symbols) = opentide_yara::analyze_document(&request.text);
            AnalyzeResponse {
                diagnostics: r.diagnostics,
                tokens: r.tokens,
                symbols: yara::outline(&request.text, symbols),
            }
        }
        LanguageId::TideYaml => {
            let r: TideAnalyzeResult = with_sysdig(host, || {
                crate::tide::analyze(crate::tide::AnalyzeInput {
                    path: &request.uri,
                    source: &request.text,
                    elastic_tenants: &elastic_tenants_for(host, &request.text),
                })
            });
            let mut diagnostics = r.diagnostics;
            let text = opentide_core::strip_bom(&request.text);
            if let Some(policies) = sysdig_policies_for(host, text) {
                diagnostics.extend(crate::tide::sysdig_policies::diagnostics(text, &policies));
            }
            AnalyzeResponse {
                diagnostics,
                tokens: r.tokens,
                symbols: r.symbols,
            }
        }
        // A query language's file is one query, read with its default
        // profile (a `.kql` file is Sentinel's, an `.exabeam` or a
        // `.datadog` file a search). `LanguageId` is non-exhaustive: a
        // language that is not a query language has no findings, tokens or
        // symbols. Every query language has an engine (the registry's test
        // and `every_query_language_is_analysed` hold it).
        language => {
            let engine = engines::engine(language);
            debug_assert!(
                engine.is_some() || !LanguageId::QUERY_LANGUAGES.contains(&language),
                "{language} is a query language with no engine in `engines::ENGINES`"
            );
            let r = engine
                .map(|engine| engine.analyze(&request.text))
                .unwrap_or_default();
            AnalyzeResponse {
                diagnostics: r.diagnostics,
                tokens: r.tokens,
                symbols: Vec::new(),
            }
        }
    }
}

/// One query a Tide object carries (`configurations.<platform>.query`, a hunt's
/// `query`), analyzed in its own language.
#[derive(Debug, Clone)]
pub struct QueryReport {
    pub language: LanguageId,
    /// The platform the query runs on, as a `configurations` key
    /// (`sentinel`, `splunk`, `elastic`): the block's key for a rule query,
    /// the entry's `system` for a hunt
    /// (`response.procedure.searches.<n>.query`), whose path does not name it.
    pub platform: String,
    /// YAML path of the query, list items by index
    /// (`["configurations", "sentinel", "query"]`,
    /// `["response", "procedure", "searches", "0", "query"]`).
    pub field_path: Vec<String>,
    /// The query text's range in the object file.
    pub range: Range,
    /// Ranges are in the object file, like [`AnalyzeResponse::diagnostics`].
    pub diagnostics: Vec<Diagnostic>,
    /// Whether the query is still the stand-in `opentide new` wrote (`...`
    /// under `# opentide:placeholder`): it has no diagnostics, and
    /// `opentide validate` does not count it as checked.
    pub placeholder: bool,
}

/// Every query injected into the Tide object `text`, each analyzed in its
/// language with the platform's profile (Sentinel or Defender KQL, Elastic or
/// Carbon Black Lucene, the ES|QL stack of the block's Elastic tenants). A
/// query with no finding is reported too, so a host can count what it
/// checked. Only the queries are checked: for the object's own fields, use
/// [`analyze`] with [`LanguageId::TideYaml`]. CrowdStrike queries are CQL,
/// checked as correlation rules; Exabeam sequence queries are checked under
/// the language's `rule` profile and `system: exabeam` hunts under `search`;
/// HarfangLab queries are not injected, so they never appear.
pub fn analyze_queries(host: &dyn WorkspaceHost, text: &str) -> Vec<QueryReport> {
    // Ranges are those of the text after a byte-order mark, as an editor shows them.
    let text = opentide_core::strip_bom(text);
    let queries = with_sysdig(host, || {
        crate::tide::analyze_queries(text, &elastic_tenants_for(host, text))
    });
    query_reports(text, queries)
}

/// [`analyze_queries`] of the text `document` was read from
/// ([`opentide_core::node::load`]), on its tree: the text is not parsed again
/// (#4806).
pub fn analyze_queries_parsed(
    host: &dyn WorkspaceHost,
    document: &opentide_core::node::Document,
) -> Vec<QueryReport> {
    let text = document.source();
    let queries = with_sysdig(host, || {
        crate::tide::analyze_queries_parsed(document, &elastic_tenants_for(host, text))
    });
    query_reports(text, queries)
}

/// `queries` of the object file `text` as a host reads them.
fn query_reports(text: &str, queries: Vec<crate::tide::QueryAnalysis>) -> Vec<QueryReport> {
    if queries.is_empty() {
        return Vec::new();
    }
    let lines = opentide_core::LineIndex::new(text);
    queries
        .into_iter()
        .map(|query| QueryReport {
            placeholder: crate::tide::is_placeholder_query(text, &query.query),
            language: query.query.language,
            platform: query.query.platform.as_str().to_owned(),
            field_path: query.query.field_path,
            range: lines.range(query.query.host_span),
            diagnostics: query.diagnostics,
        })
        .collect()
}

/// What the Tide object `text`'s platform blocks say, apart from the queries
/// they carry: the Elastic block's advisories and declared datasets, and the
/// Sysdig block's Falco and constraint checks
/// ([`crate::tide::block_diagnostics`]).
///
/// `opentide lint` reports these; `validate` reports the constraints as the
/// object's schema check, so [`analyze`] leaves them out and the language
/// server, which publishes `validate`'s and `lint`'s findings, does not
/// report a block fault twice (UC-2.6, #821).
pub fn analyze_blocks(host: &dyn WorkspaceHost, text: &str) -> Vec<Diagnostic> {
    with_sysdig(host, || {
        crate::tide::block_diagnostics(text, &index_for_blocks(host, text))
    })
}

/// [`analyze_blocks`] on `document`, the host's parse of `text` after its
/// byte-order mark ([`opentide_core::node::load`]), which it reads instead
/// of parsing the text again (#1233).
pub fn analyze_blocks_parsed(
    host: &dyn WorkspaceHost,
    text: &str,
    document: &opentide_core::node::Document,
) -> Vec<Diagnostic> {
    with_sysdig(host, || {
        crate::tide::block_diagnostics_parsed(text, document, &index_for_blocks(host, text))
    })
}

/// The diagnostics of [`analyze`] of the Tide object `text`
/// ([`LanguageId::TideYaml`]), without its tokens and symbols, on
/// `document`, the host's parse of `text` after its byte-order mark, which
/// it reads instead of parsing the text again (#1233).
pub fn tide_diagnostics_parsed(
    host: &dyn WorkspaceHost,
    text: &str,
    document: &opentide_core::node::Document,
) -> Vec<Diagnostic> {
    with_sysdig(host, || {
        crate::tide::diagnostics_parsed(text, document, &elastic_tenants_for(host, text))
    })
}

/// The diagnostics of [`analyze`] of the Tide object `text`
/// ([`LanguageId::TideYaml`]), all of them, without the tokens and symbols
/// only an open document shows. `document` is the host's parse of `text`
/// after its byte-order mark, where it has one: the text is parsed here only
/// without it.
pub fn tide_diagnostics(
    host: &dyn WorkspaceHost,
    text: &str,
    document: Option<&opentide_core::node::Document>,
) -> Vec<Diagnostic> {
    let text = opentide_core::strip_bom(text);
    let mut diagnostics = match document {
        Some(document) => tide_diagnostics_parsed(host, text, document),
        // A text that is not YAML is `validate`'s `yaml_parse`: nothing here.
        None => opentide_core::node::load(text)
            .map(|document| tide_diagnostics_parsed(host, text, &document))
            .unwrap_or_default(),
    };
    if let Some(policies) = sysdig_policies_for(host, text) {
        diagnostics.extend(crate::tide::sysdig_policies::diagnostics(text, &policies));
    }
    diagnostics
}

/// Where a query on its own will sit: the profile [`analyze_query_at`]
/// checks it under (ADR 0015 §4: a profile is chosen by where the text sits;
/// a caller that names the position says where it will sit).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum QueryPosition {
    /// A search: a query file, a hunt, `opentide query`. The default.
    #[default]
    Search,
    /// A rule block's query on the request's platform: checked as that
    /// block checks its query's text. It needs a platform
    /// ([`validate_position`]). Exabeam's `rule` profile, CQL's
    /// Next-Gen SIEM correlation rule, Datadog's `rule` profile, a Sentinel
    /// scheduled rule's KQL limits and YARA-L's assembled rule (the rule
    /// profile, its `meta` deploy's) differ from a search; every other language checks a rule's query as a search. The
    /// checks that read the rest of a block (Elastic's tenants and schedule,
    /// Sysdig's macros, Defender's alert mapping) need the object: see
    /// `Workspace::validate`. The platform is not checked to have a block in
    /// the query's language: the command line and MCP refuse that first.
    Rule,
}

impl QueryPosition {
    /// The position's name: `search` or `rule`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            QueryPosition::Search => "search",
            QueryPosition::Rule => "rule",
        }
    }

    /// The position named `name`: `search` or `rule`, as the command line
    /// and MCP spell them.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "search" => Some(QueryPosition::Search),
            "rule" => Some(QueryPosition::Rule),
            _ => None,
        }
    }
}

/// Why a [`QueryRequest`] cannot be checked at a position
/// ([`validate_position`]).
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum QueryRequestError {
    /// [`QueryPosition::Rule`] without a platform: a rule block is a
    /// platform's, so there is no rule to check the query as.
    #[error(
        "position `rule` needs a platform: name the platform whose rule block the query is for"
    )]
    RuleWithoutPlatform,
}

/// A query on its own, outside an object file.
#[derive(Debug, Clone)]
pub struct QueryRequest {
    pub language: LanguageId,
    /// The detection platform the query is for, as a `configurations` key.
    /// It names the language's dialect, the product's catalogs and checks
    /// (ADR 0015 §3): `microsoft_defender` picks the Defender KQL schema,
    /// `carbon_black_cloud` the Carbon Black Lucene dialect, `graylog` the
    /// Graylog one, and `harfanglab` or `bitdefender` that product's YARA
    /// checks. `None` for the language's default. It never picks the
    /// profile: the position does ([`analyze_query_at`]).
    pub platform: Option<String>,
    /// Elastic stack the query must run on (`"9.5"`, `"serverless"`), for
    /// ES|QL and Kibana KQL. `None`, or a value that does not parse, checks
    /// ES|QL against every supported stack and Kibana KQL against the oldest
    /// tracked Kibana (#3124).
    pub stack: Option<String>,
    pub text: String,
}

impl QueryRequest {
    /// A request to check `text` as `language`: no platform, every stack.
    #[must_use]
    pub fn new(language: LanguageId, text: impl Into<String>) -> Self {
        QueryRequest {
            language,
            platform: None,
            stack: None,
            text: text.into(),
        }
    }

    /// The request for `platform` (a `configurations` key), or for none.
    #[must_use]
    pub fn with_platform(mut self, platform: Option<&str>) -> Self {
        self.platform = platform.map(str::to_owned);
        self
    }

    /// The request for an Elastic `stack` (ES|QL, Kibana KQL), or for every one.
    #[must_use]
    pub fn with_stack(mut self, stack: Option<&str>) -> Self {
        self.stack = stack.map(str::to_owned);
        self
    }
}

/// Whether `request` can be checked at `position`: a [`QueryPosition::Rule`]
/// needs a platform. Hosts that refuse a usage error up front (the command
/// line, MCP) call it before [`analyze_query_at`], which answers a request
/// that fails it with one `query_position_needs_platform` error and nothing
/// else.
///
/// # Errors
///
/// [`QueryRequestError::RuleWithoutPlatform`] for a rule with no platform
/// (or an empty one).
pub fn validate_position(
    request: &QueryRequest,
    position: QueryPosition,
) -> Result<(), QueryRequestError> {
    let has_platform = request.platform.as_deref().is_some_and(|p| !p.is_empty());
    if position == QueryPosition::Rule && !has_platform {
        return Err(QueryRequestError::RuleWithoutPlatform);
    }
    Ok(())
}

/// Diagnostics for one query, in the query's own coordinates, under its
/// platform's dialect, at [`QueryPosition::Search`]: as a file of its
/// language is checked.
pub fn analyze_query(request: &QueryRequest) -> Vec<Diagnostic> {
    analyze_query_at(request, QueryPosition::Search)
}

/// [`analyze_query`] at `position`: the platform picks the dialect, the
/// position the profile (ADR 0015 §4). A request [`validate_position`]
/// refuses (a rule with no platform) gets one error,
/// `query_position_needs_platform`, on the query's start, and is not
/// checked: there is no rule block to check it as, and a search would be a
/// silent fallback.
pub fn analyze_query_at(request: &QueryRequest, position: QueryPosition) -> Vec<Diagnostic> {
    if let Err(error) = validate_position(request, position) {
        return vec![Diagnostic::error(
            codes::QUERY_POSITION_NEEDS_PLATFORM,
            error.to_string(),
            Range::point(0, 0),
        )];
    }
    // The platform names the dialect, and the stack ES|QL's target. The
    // profile comes from the position, never from the platform (ADR 0015
    // §4). A search is checked as a file of its language is: a `.cql` file
    // is plain LogScale, without the correlation rule's restrictions; a
    // `.exabeam` or `.datadog` file is the `search` profile; a `.yaral` file
    // is a rule or a search by its text; KQL's search profile adds nothing.
    // A rule is checked as the platform's block checks its query (Tide's
    // field paths): Sentinel's scheduled rule limits, CQL's correlation
    // rule, Exabeam's and Datadog's `rule` profile, YARA-L's assembled rule.
    let profile = match position {
        QueryPosition::Search => opentide_highlight::Profile::File,
        QueryPosition::Rule => opentide_highlight::Profile::Rule,
    };
    let setting = opentide_highlight::Setting {
        platform: request.platform.as_deref().unwrap_or(""),
        profile,
        stack: request.stack.as_deref(),
    };
    if let Some(engine) = engines::engine(request.language) {
        return engine.analyze_for(&request.text, &setting).diagnostics;
    }
    let host = MemoryWorkspace::default();
    analyze(
        &host,
        AnalyzeRequest {
            uri: "query".into(),
            language: request.language,
            text: request.text.clone(),
        },
    )
    .diagnostics
}

/// Workspace catalogs that replace the bundled ones: the Tide field catalog
/// as `opentide generate schemas` writes it under
/// `.opentide/lsp/catalogs/generated/`, and the declared datasets.
#[derive(Debug, Clone, Default)]
pub struct Catalog {
    /// `fields.json`: the Tide field catalog (hover, completion, enum checks).
    pub fields: Option<String>,
    /// The text of the workspace's `visibility.toml`: the table, index,
    /// sourcetype, macro, index pattern or data view each of its log sources
    /// declares (`table = "X"`, one per `[[logsources]]` entry), and the
    /// columns it lists. The query checks know a declared name, and warn
    /// about an undeclared one where the workspace declares names of that
    /// kind; KQL and Elastic checks use declared columns.
    pub visibility: Option<String>,
}

/// Declared datasets from the workspace ([`install_catalog`]) and from the
/// host ([`set_default_catalog`]); the workspace's win.
#[derive(Default)]
struct DatasetLayers {
    workspace: Option<DeclaredDatasets>,
    default: Option<DeclaredDatasets>,
}

fn dataset_layers() -> &'static std::sync::RwLock<DatasetLayers> {
    static LAYERS: std::sync::OnceLock<std::sync::RwLock<DatasetLayers>> =
        std::sync::OnceLock::new();
    LAYERS.get_or_init(Default::default)
}

/// Why a part of a [`Catalog`], or a `visibility.toml`, cannot be installed:
/// the text names the part, as a host reports it.
#[derive(Debug, thiserror::Error)]
pub enum CatalogError {
    /// `visibility.toml` does not parse.
    #[error("visibility.toml: {0}")]
    Visibility(opentide_core::datasets::VisibilityError),
    /// The Tide field catalog (`fields.json`) does not install.
    #[error("fields.json: {0}")]
    Fields(opentide_highlight::HighlightError),
}

fn parse_visibility(text: Option<&str>) -> Result<Option<DeclaredDatasets>, CatalogError> {
    text.map(DeclaredDatasets::from_visibility)
        .transpose()
        .map_err(CatalogError::Visibility)
}

/// Whether `visibility.toml` text parses, without installing it: a host
/// whose buffer is mid-edit keeps the declarations in use and need not
/// re-check what depends on them.
pub fn check_visibility(text: &str) -> Result<(), CatalogError> {
    parse_visibility(Some(text)).map(|_| ())
}

/// Install the datasets a workspace's `visibility.toml` declares, leaving the
/// Tide catalogs as they are: what a host calls when the file changes, so an
/// edit applies at once. `None` declares nothing. Text that is not TOML is an
/// error and keeps the declarations in use.
///
/// The installation is the process's, for one host at a time: a language
/// server's. A run that checks a workspace of its own carries that
/// workspace's datasets ([`Datasets`], [`enter_catalog`]) and never reads
/// or replaces these (#1142, #2199); there is no lock to take around it.
pub fn install_visibility(text: Option<&str>) -> Result<(), CatalogError> {
    let datasets = parse_visibility(text)?;
    set_dataset_layer(true, datasets);
    Ok(())
}

fn set_dataset_layer(workspace: bool, datasets: Option<DeclaredDatasets>) {
    let mut layers = dataset_layers()
        .write()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if workspace {
        layers.workspace = datasets;
    } else {
        layers.default = datasets;
    }
    opentide_core::datasets::install(layers.workspace.clone().or(layers.default.clone()));
}

/// The declared datasets a query checked on its own uses on this thread
/// until it is dropped: the host's ([`set_default_catalog`]), never a
/// workspace's that a run on another thread, or one this thread is in the
/// middle of, installed. It takes no lock.
#[must_use = "dropping it at once ends the scope at once"]
pub struct StandaloneDatasets {
    _scope: opentide_core::datasets::ThreadScope,
}

/// Checks on this thread ignore a workspace's declared datasets until the
/// returned scope drops; see [`StandaloneDatasets`].
pub fn standalone_datasets() -> StandaloneDatasets {
    let default = dataset_layers()
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .default
        .clone();
    StandaloneDatasets {
        _scope: opentide_core::datasets::scope_thread(default),
    }
}

/// The declared datasets of one run, passed to the checks explicitly
/// instead of installed for the whole process (#1142): runs on other threads,
/// a language server's installation and nested thread pools neither see nor
/// wait for each other's. Cheap to clone.
#[derive(Debug, Clone, Default)]
pub struct Datasets(std::sync::Arc<DeclaredDatasets>);

impl Datasets {
    /// The datasets a workspace whose `visibility.toml` holds `text`
    /// declares, as [`install_visibility`] would make them current: with no
    /// file, the host's ([`set_default_catalog`]), else none.
    ///
    /// # Errors
    ///
    /// The text is not a `visibility.toml`.
    pub fn of_workspace(text: Option<&str>) -> Result<Self, CatalogError> {
        let workspace = parse_visibility(text)?;
        Ok(Self::of(workspace.or_else(|| {
            dataset_layers()
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .default
                .clone()
        })))
    }

    /// `datasets` as they are (`None` declares nothing).
    pub fn of(datasets: Option<DeclaredDatasets>) -> Self {
        Self(std::sync::Arc::new(datasets.unwrap_or_default()))
    }

    /// Runs `run` on this thread with these datasets in use, whatever is
    /// installed; the thread's own come back after. A check that spreads
    /// over a thread pool enters them on each job: a scope does not follow
    /// work to another thread.
    pub fn scope<T>(&self, run: impl FnOnce() -> T) -> T {
        let _scope = self.enter();
        run()
    }

    /// [`Datasets::scope`] until the returned guard drops, on this thread.
    pub fn enter(&self) -> DatasetsScope {
        DatasetsScope {
            _scope: opentide_core::datasets::scope_shared(std::sync::Arc::clone(&self.0)),
        }
    }
}

/// The datasets of [`Datasets::enter`] in use on its thread while it lives.
#[must_use = "dropping it at once ends the scope at once"]
pub struct DatasetsScope {
    _scope: opentide_core::datasets::ThreadScope,
}

/// Install workspace catalogs for the whole process. A `None` part goes back
/// to the bundled catalog. A part that does not parse is an error and changes
/// nothing.
pub fn install_catalog(catalog: &Catalog) -> Result<(), CatalogError> {
    let datasets = parse_visibility(catalog.visibility.as_deref())?;
    opentide_highlight::install_tide_fields(catalog.fields.as_deref())
        .map_err(CatalogError::Fields)?;
    set_dataset_layer(true, datasets);
    Ok(())
}

/// [`install_catalog`] on this thread only, until the returned scope drops
/// (#1142): the catalog's Tide fields and declared datasets are the ones
/// this thread's checks use, whatever is installed, and the process's stay
/// as they are. A part that does not parse is an error and changes nothing.
///
/// # Errors
///
/// A part of the catalog does not parse.
pub fn enter_catalog(catalog: &Catalog) -> Result<CatalogScope, CatalogError> {
    let datasets = Datasets::of_workspace(catalog.visibility.as_deref())?;
    let fields = opentide_highlight::scope_tide_fields(catalog.fields.as_deref())
        .map_err(CatalogError::Fields)?;
    Ok(CatalogScope {
        _datasets: datasets.enter(),
        _fields: fields,
    })
}

/// The catalog of [`enter_catalog`] in use on its thread while it lives.
#[must_use = "dropping it at once ends the scope at once"]
pub struct CatalogScope {
    _datasets: DatasetsScope,
    _fields: opentide_highlight::TideFieldsScope,
}

/// Use `catalog` instead of the bundled catalogs whenever no workspace catalog
/// is installed ([`install_catalog`]), for the whole process: a host that
/// generates the catalogs from its own models (opentide, with
/// `opentide generate schemas`) is then never behind the snapshot
/// compiled into the engine, even after the language server's `initialize`
/// finds no workspace catalog. A `None` part goes back to the bundled one. A
/// part that does not parse is an error and changes nothing.
pub fn set_default_catalog(catalog: &Catalog) -> Result<(), CatalogError> {
    let datasets = parse_visibility(catalog.visibility.as_deref())?;
    opentide_highlight::set_default_tide_fields(catalog.fields.as_deref())
        .map_err(CatalogError::Fields)?;
    set_dataset_layer(false, datasets);
    Ok(())
}

/// The declared datasets the query checks use: the workspace's
/// ([`install_catalog`]), else the host's ([`set_default_catalog`]), else none.
pub fn declared_datasets() -> std::sync::Arc<DeclaredDatasets> {
    opentide_core::datasets::current()
}

/// The Tide catalogs compiled into the engine, as their files hold them.
///
/// A host that generates its own catalogs (the `opentide` package, with
/// `opentide generate schemas`) compares them with these to know
/// whether the engine it bundles is current: labels such as the opentide
/// version aside, the same models generate the same text.
pub fn bundled_catalog() -> Catalog {
    Catalog {
        fields: Some(opentide_highlight::tide_fields_json().to_string()),
        visibility: None,
    }
}

/// The opentide version the Tide field catalog in use was generated from.
pub fn catalog_version() -> String {
    opentide_highlight::tide_catalog_version()
}

/// Whether a workspace catalog ([`install_catalog`]) is in use.
pub fn catalog_is_workspace() -> bool {
    opentide_highlight::tide_catalog_is_workspace()
}

/// The semantic token legend: the HighlightSpec capture names, in the order
/// the semantic tokens' type indices refer to.
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub fn legend() -> Vec<String> {
    HighlightSpec::shared().expect("spec").legend.clone()
}

/// [`highlight`] of a text the engine may read: refused, with its error and no
/// tokens, when it is at or past the text bound (`opentide_core::text_bound`,
/// #2713), which the lexers' offsets assume. The hosts (the Python package,
/// the browser build) call this and raise the error.
///
/// # Errors
///
/// `text` is `u32::MAX` bytes or more.
pub fn try_highlight(
    language: LanguageId,
    text: &str,
) -> Result<HighlightResult, opentide_core::text_bound::TextTooLarge> {
    opentide_core::text_bound::check_text(text)?;
    Ok(highlight(language, text))
}

pub fn highlight(language: LanguageId, text: &str) -> HighlightResult {
    let host = MemoryWorkspace {
        files: vec![("memory".into(), text.to_string())],
    };
    let response = analyze(
        &host,
        AnalyzeRequest {
            uri: "memory".into(),
            language,
            text: text.to_string(),
        },
    );
    HighlightResult {
        language_id: language.as_str().to_string(),
        tokens: response.tokens,
        legend: legend(),
    }
}

pub fn semantic_tokens(language: LanguageId, text: &str) -> SemanticTokens {
    let result = highlight(language, text);
    SemanticTokens {
        data: encode_lsp_semantic_tokens(&result.tokens),
        legend: result.legend,
    }
}

/// Hover at byte `offset` of `text`. A host converts the editor's UTF-16
/// position once (`opentide_core::position_to_offset`); a byte-order mark at
/// the start counts as bytes, as in [`completions`].
pub fn hover(
    host: &dyn WorkspaceHost,
    language: LanguageId,
    text: &str,
    offset: usize,
) -> Option<String> {
    match language {
        LanguageId::TideYaml => {
            let (text, offset) = opentide_core::strip_bom_at(text, offset);
            if let Some((inj, inner)) = crate::tide::injection_at_offset(text, offset) {
                if inj.language == LanguageId::Falco {
                    // The snapshotted tenants' macros and lists (#3493 (c)).
                    let ctx =
                        with_sysdig(host, || crate::tide::falco_context(text, &inj.field_path));
                    return opentide_falco::hover(&inj.inner, inner, &ctx);
                }
                if let Some(md) = splunk_macro_hover(host, text, &inj, inner) {
                    return Some(md);
                }
                return query_hover(inj.language, &inj.inner, inner, &inj.editor_setting());
            }
            // Only a Sysdig rule, and only with snapshots, pays for the
            // cursor and the policies (the throughput budgets).
            if let Some(policies) = sysdig_policies_for(host, text) {
                let cursor = crate::tide::yaml_cursor(text, offset);
                if let Some(md) =
                    crate::tide::sysdig_policies::hover(text, offset, &cursor, &policies)
                {
                    return Some(md);
                }
            }
            let workspace = workspace_index(host);
            crate::tide::hover_tide_scoped(text, offset, &workspace, host.signal_scope().as_ref())
        }
        query => query_hover(query, text, offset, &Setting::default()),
    }
}

/// Whether `inj` is a Splunk rule's query, whose macro calls resolve
/// against the workspace's macros (splunk-macros-1.0).
fn splunk_rule_query(inj: &crate::tide::InjectedQuery) -> bool {
    inj.language == LanguageId::Spl
        && inj.platform == PlatformId::Splunk
        && inj.field_path.first().map(String::as_str) == Some("configurations")
}

/// The hover of a macro call in a Splunk rule's query: where it resolves on
/// each tenant, its definition and its expansion.
fn splunk_macro_hover(
    host: &dyn WorkspaceHost,
    text: &str,
    inj: &crate::tide::InjectedQuery,
    inner: usize,
) -> Option<String> {
    if !splunk_rule_query(inj) {
        return None;
    }
    let named = crate::tide::splunk_macros::object_tenants(text);
    crate::tide::with_splunk_macros(host.splunk_macros(), || {
        crate::tide::splunk_macros::hover(&inj.inner, inner, named.as_deref())
    })
}

/// The macro names a Splunk rule's query offers inside a call being typed,
/// with their signatures.
fn splunk_macro_completions(
    host: &dyn WorkspaceHost,
    text: &str,
    inj: &crate::tide::InjectedQuery,
    query: &str,
    at: usize,
) -> Option<Vec<CompletionItem>> {
    if !splunk_rule_query(inj) {
        return None;
    }
    let named = crate::tide::splunk_macros::object_tenants(text);
    crate::tide::with_splunk_macros(host.splunk_macros(), || {
        crate::tide::splunk_macros::completions(query, at, named.as_deref())
    })
}

/// The `[[macros]]` entry of `platforms/splunk.toml` that the call at byte
/// `offset` of the Tide object `text` resolves to, by its index among the
/// file's entries: on the first tenant the rule deploys to where it resolves
/// to the file. `None` off a call, or for a call the file does not define.
pub fn splunk_macro_entry(host: &dyn WorkspaceHost, text: &str, offset: usize) -> Option<usize> {
    let (text, offset) = opentide_core::strip_bom_at(text, offset);
    let (inj, inner) = crate::tide::injection_at_offset(text, offset)?;
    if !splunk_rule_query(&inj) {
        return None;
    }
    let workspace = host.splunk_macros()?;
    let call = crate::tide::splunk_macros::call_at(&inj.inner, inner)?;
    let named = crate::tide::splunk_macros::object_tenants(text);
    crate::tide::splunk_macros::resolutions(&workspace, named.as_deref(), &call.name, call.arity())
        .into_iter()
        .find_map(|(_, found)| match found {
            Ok(opentide_core::splunk_macros::Found::Macro(m)) => match m.origin {
                opentide_core::splunk_macros::Origin::File(index) => Some(index),
                opentide_core::splunk_macros::Origin::Snapshot => None,
            },
            _ => None,
        })
}

/// Hover inside one query language: its engine's, then, for the Elastic
/// languages, the ECS field under the cursor. The setting's platform selects the
/// KQL and Lucene dialects, and its profile S1QL's (a hunt is a pipeline).
fn query_hover(
    language: LanguageId,
    text: &str,
    offset: usize,
    setting: &Setting<'_>,
) -> Option<String> {
    // Configuration hover needs the file's path (configuration_hover), and
    // Tide YAML is not a query language: neither has an engine.
    if let Some(inner) = inner_query(language, text, offset) {
        return query_hover(inner.language, &inner.text, inner.offset, setting);
    }
    let engine = engines::engine(language)?;
    engine
        .hover(text, offset, setting)
        .or_else(|| ecs_applies(language, setting.platform).then(|| ecs::hover(text, offset))?)
}

/// The query the cursor is in inside ES|QL's `KQL("…")` or `QSTR("…")` (#4475): its own
/// language answers there, ECS fields included.
fn inner_query(
    language: LanguageId,
    text: &str,
    offset: usize,
) -> Option<opentide_esql::InnerQuery> {
    (language == LanguageId::Esql)
        .then(|| opentide_esql::query_at(text, offset))
        .flatten()
}

/// Whether a query in `language` on `platform` reads ECS fields: ES|QL, EQL,
/// Kibana KQL, and Lucene in its Elastic dialect. Carbon Black has its own
/// fields (#162), and Graylog its message fields.
fn ecs_applies(language: LanguageId, platform: &str) -> bool {
    match language {
        LanguageId::Esql | LanguageId::Eql | LanguageId::Kuery => true,
        LanguageId::Lucene => {
            opentide_lucene::Dialect::for_platform(platform) == opentide_lucene::Dialect::Elastic
        }
        _ => false,
    }
}

pub fn completions(
    host: &dyn WorkspaceHost,
    language: LanguageId,
    text: &str,
    offset: usize,
) -> Vec<CompletionItem> {
    match language {
        LanguageId::TideYaml => {
            let (text, offset) = opentide_core::strip_bom_at(text, offset);
            if let Some((inj, inner, typed)) = crate::tide::injection_typed_at(text, offset) {
                if inj.language == LanguageId::Falco {
                    let ctx =
                        with_sysdig(host, || crate::tide::falco_context(text, &inj.field_path));
                    // Blanks typed after the scalar's end, which YAML drops:
                    // they tell completion a new word starts.
                    let mut query = inj.inner.to_string();
                    if inner >= inj.inner.len()
                        && let Some(end) = inj.host_end(inj.inner.len().saturating_sub(1))
                        && let Some(gap) = text.get(end..offset)
                    {
                        query.push_str(gap);
                    }
                    let at = if inner >= inj.inner.len() {
                        query.len()
                    } else {
                        inner
                    };
                    if inj.field_path.last().map(String::as_str) == Some("output") {
                        return opentide_falco::output_completions(&query, at, &ctx);
                    }
                    return opentide_falco::completions(&query, at, &ctx);
                }
                // What is typed after a decomposed line and not in the
                // assembled text: blanks start a new word, a new line a new
                // expression (#1685).
                let mut query = inj.inner.to_string();
                query.insert_str(inner, &typed);
                let at = inner + typed.len();
                if let Some(items) = splunk_macro_completions(host, text, &inj, &query, at) {
                    return items;
                }
                return query_completions(inj.language, &query, at, &inj.editor_setting());
            }
            if let Some(policies) = sysdig_policies_for(host, text) {
                let cursor = crate::tide::yaml_cursor(text, offset);
                if let Some(items) =
                    crate::tide::sysdig_policies::completions(text, offset, &cursor, &policies)
                {
                    return items;
                }
            }
            let workspace = workspace_index(host);
            crate::tide::completions_tide_scoped(
                text,
                offset,
                &workspace,
                host.signal_scope().as_ref(),
            )
        }
        query => query_completions(query, text, offset, &Setting::default()),
    }
}

fn query_completions(
    language: LanguageId,
    text: &str,
    offset: usize,
    setting: &Setting<'_>,
) -> Vec<CompletionItem> {
    // Configuration completion needs the file's path
    // (configuration_completions): no engine, as for Tide YAML.
    if let Some(inner) = inner_query(language, text, offset) {
        return query_completions(inner.language, &inner.text, inner.offset, setting);
    }
    let Some(engine) = engines::engine(language) else {
        return Vec::new();
    };
    let mut items = engine.completions(text, offset, setting);
    if ecs_applies(language, setting.platform) {
        ecs::complete(language, text, offset, &mut items);
    }
    items
}

pub use yara::{RenameRefused, definition, folding, format, references, rename};

pub fn compiled_kql(text: &str, tenant: &str) -> String {
    // No exclusion, so no `let` name to refuse: the text is the compiled form.
    // A caller that passes exclusions must handle the error, not take this
    // fallback: it would return the query without its exclusions.
    let compiled = opentide_kql::compile_kql_query(text, &[], tenant);
    debug_assert!(compiled.is_ok(), "no exclusion, no `let` name to refuse");
    compiled.unwrap_or_else(|_| text.to_owned())
}

pub fn compiled_spl(text: &str) -> String {
    // Authored text is the compiled form; implicit `| search` is not rewritten.
    text.to_string()
}

/// Signature help at byte `offset` of `text`. A host converts the editor's
/// UTF-16 position once (`opentide_core::position_to_offset`); a byte-order
/// mark at the start counts as bytes, as in [`completions`].
pub fn signature_help(
    _host: &dyn WorkspaceHost,
    language: LanguageId,
    text: &str,
    offset: usize,
) -> Option<SignatureHelp> {
    let (text, offset) = if language == LanguageId::TideYaml {
        opentide_core::strip_bom_at(text, offset)
    } else {
        (text, offset)
    };
    match language {
        LanguageId::TideYaml => {
            let (inj, inner) = crate::tide::injection_at_offset(text, offset)?;
            query_signature_help(inj.language, &inj.inner, inner, &inj.editor_setting())
        }
        query => query_signature_help(query, text, offset, &Setting::default()),
    }
}

fn query_signature_help(
    language: LanguageId,
    text: &str,
    offset: usize,
    setting: &Setting<'_>,
) -> Option<SignatureHelp> {
    engines::engine(language)?.signature_help(text, offset, setting)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A host with one Sysdig tenant's policies.
    struct SnapshotHost(std::sync::Arc<[SysdigTenantPolicies]>);

    impl WorkspaceHost for SnapshotHost {
        fn document(&self, _uri: &str) -> Option<String> {
            None
        }
        fn documents(&self) -> Vec<(String, String)> {
            Vec::new()
        }
        fn sysdig_policies(&self) -> std::sync::Arc<[SysdigTenantPolicies]> {
            std::sync::Arc::clone(&self.0)
        }
    }

    /// A Splunk rule's query is SPL, in the `splunk` block, of a rule: each of the three.
    #[test]
    fn a_splunk_rules_query_is_spl_in_the_splunk_block_of_a_rule() {
        let is = |language, platform: &str, first: &str| {
            splunk_rule_query(&crate::tide::InjectedQuery {
                language,
                platform: PlatformId::parse(platform).unwrap(),
                field_path: vec![first.to_owned(), platform.to_owned(), "query".to_owned()],
                inner: "x".into(),
                host_map: vec![0].into(),
                escapes: Vec::new().into(),
                host_span: opentide_core::ByteSpan::new(0, 1),
                parts: Vec::new(),
                style: crate::tide::ScalarStyle::Plain,
                place: None,
            })
        };
        assert!(is(LanguageId::Spl, "splunk", "configurations"));
        assert!(!is(LanguageId::Kql, "sentinel", "configurations"));
        assert!(!is(LanguageId::Kql, "splunk", "configurations"));
        assert!(!is(LanguageId::Spl, "sentinel", "configurations"));
        assert!(!is(LanguageId::Spl, "splunk", "hunt"));
    }

    /// A host that names no object folders gives no scope: every object of
    /// its index counts.
    #[test]
    fn a_host_gives_no_signal_scope_by_default() {
        let host = SnapshotHost(std::sync::Arc::from([]));
        assert!(host.signal_scope().is_none());
    }

    /// A Sysdig rule is analysed, hovered and completed against the host's
    /// snapshots; without snapshots, or in an object that names no Sysdig
    /// block, nothing of them is asked for (#3453).
    #[test]
    fn a_sysdig_rule_reads_the_hosts_snapshots() {
        let policy = |id, name: &str, enabled| SysdigPolicy {
            id,
            name: name.to_owned(),
            kind: "falco".to_owned(),
            enabled,
            managed: false,
        };
        let host = SnapshotHost(std::sync::Arc::from([SysdigTenantPolicies {
            tenant: "eu3".to_owned(),
            policies: vec![policy(101, "Runtime", true), policy(102, "Quiet", false)],
            ..SysdigTenantPolicies::default()
        }]));
        let empty = SnapshotHost(std::sync::Arc::from([]));
        let text = "name: r\nconfigurations:\n  sysdig:\n    policies:\n      - 102\n      - \n";
        let request = || AnalyzeRequest {
            uri: "objects/rules/r.yaml".to_owned(),
            language: LanguageId::TideYaml,
            text: text.to_owned(),
        };
        let codes = |host: &dyn WorkspaceHost| -> Vec<String> {
            analyze(host, request())
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .filter(|code| code.starts_with("sysdig_policy_"))
                .collect()
        };
        assert_eq!(codes(&host), ["sysdig_policy_disabled"]);
        assert!(codes(&empty).is_empty());
        let at = text.find("102").unwrap() + 1;
        assert!(
            hover(&host, LanguageId::TideYaml, text, at).is_some_and(|md| md.contains("Quiet"))
        );
        let end = text.len() - 1;
        let labels: Vec<String> = completions(&host, LanguageId::TideYaml, text, end)
            .into_iter()
            .map(|item| item.label)
            .collect();
        assert_eq!(labels, ["Runtime · falco · 101"]);
        // An object that names no Sysdig block is not checked against them.
        assert!(sysdig_policies_for(&host, "name: r\n").is_none());
        assert!(sysdig_policies_for(&empty, text).is_none());
        assert!(sysdig_policies_for(&host, text).is_some());
    }

    #[test]
    fn a_kql_query_with_no_exclusions_compiles_to_its_own_text() {
        let text = "SecurityEvent | where EventID == 4688 | take 1";
        assert_eq!(compiled_kql(text, "tenant"), text);
    }

    /// A query in `language` that parses, and one that does not.
    /// `LanguageId` is non-exhaustive, so this `match` and the ones in this
    /// crate have a wildcard arm: a language added to `QUERY_LANGUAGES`
    /// panics here until it has samples, and then fails
    /// [`every_query_language_is_analysed`] until its arms are written.
    fn samples(language: LanguageId) -> (&'static str, &'static str) {
        match language {
            LanguageId::Kql => (
                "SecurityEvent | where EventID == 4688 | take 1",
                "SecurityEvent | where (",
            ),
            LanguageId::Spl => (
                "index=main | stats count by host",
                "index=main | stats count by (",
            ),
            LanguageId::Esql => ("FROM logs-* | WHERE x == 1", "FROM logs-* | WHERE ("),
            LanguageId::Eql => (
                "process where process.name : \"cmd.exe\"",
                "process where (",
            ),
            LanguageId::Kuery => (
                "event.category:process and not user.name:SYSTEM",
                "event.category:(process",
            ),
            LanguageId::Lucene => (
                "event.category:process AND process.name:cmd",
                "event.category:(process",
            ),
            LanguageId::Falco => (
                "spawned_process and proc.name = bash",
                "spawned_process and (",
            ),
            LanguageId::Cql => (
                "#event_simpleName=ProcessRollup2 | count()",
                "#event_simpleName=ProcessRollup2 | count(",
            ),
            LanguageId::Exabeam => (
                "activity_type:\"process-create\"",
                "activity_type:(\"process-create\"",
            ),
            LanguageId::Yara => (
                "rule demo { strings: $a = \"cmd.exe\" condition: $a }",
                "rule demo { condition: ( }",
            ),
            LanguageId::Yaral => (
                "rule demo { meta: author = \"a\" events: $e.metadata.event_type = \"PROCESS_LAUNCH\" condition: $e }",
                "rule demo { events: ( }",
            ),
            LanguageId::Datadog => ("source:okta @evt.outcome:FAILURE", "source:(okta"),
            LanguageId::S1ql => (
                "event.type = 'Process Creation' AND src.process.name contains:anycase 'cmd.exe'",
                "event.type = 'Process Creation' AND (",
            ),
            LanguageId::Sigma => (
                "title: Whoami\nlogsource:\n    category: process_creation\n    product: windows\ndetection:\n    selection:\n        Image|endswith: '\\whoami.exe'\n    condition: selection\n",
                "title: Whoami\ndetection:\n    selection:\n        a: b\n    condition: selection and\n",
            ),
            other => panic!("give {other} samples in samples()"),
        }
    }

    /// Every query language reaches its engine through each `match` on
    /// `LanguageId` here: a missing arm falls into a wildcard that reports
    /// nothing, highlights nothing and completes nothing.
    #[test]
    fn every_query_language_is_analysed() {
        let host = MemoryWorkspace { files: Vec::new() };
        for &language in LanguageId::QUERY_LANGUAGES {
            let (valid, broken) = samples(language);
            assert!(
                !highlight(language, valid).tokens.is_empty(),
                "{language}: no tokens"
            );
            let response = analyze(
                &host,
                AnalyzeRequest {
                    uri: "memory".into(),
                    language,
                    text: broken.to_string(),
                },
            );
            assert!(
                !response.diagnostics.is_empty(),
                "{language}: {broken:?} reports nothing"
            );
            assert!(
                !completions(&host, language, valid, valid.len()).is_empty()
                    || !completions(&host, language, "", 0).is_empty(),
                "{language}: no completion"
            );
        }
    }

    /// `analyze` of a query file is its engine's analysis: YARA's own arm
    /// (`analyze_document`, for the outline) included.
    #[test]
    fn analyze_agrees_with_each_engine() {
        let host = MemoryWorkspace { files: Vec::new() };
        for &language in LanguageId::QUERY_LANGUAGES {
            let Some(engine) = engines::engine(language) else {
                panic!("{language}: no engine");
            };
            let (valid, broken) = samples(language);
            for text in [valid, broken, "é 😀"] {
                let response = analyze(
                    &host,
                    AnalyzeRequest {
                        uri: "memory".into(),
                        language,
                        text: text.to_string(),
                    },
                );
                let direct = engine.analyze(text);
                assert_eq!(
                    (response.diagnostics, response.tokens),
                    (direct.diagnostics, direct.tokens),
                    "{language}: {text:?}"
                );
            }
        }
    }

    #[test]
    fn memory_workspace_indexes_objects() {
        let host = MemoryWorkspace {
            files: vec![(
                "objects/rules/a.yaml".into(),
                "name: A\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n".into(),
            )],
        };
        let idx = index_workspace(&host);
        assert_eq!(idx.len(), 1);
        assert_eq!(idx[0].object_type, "rule");
    }

    #[test]
    fn highlight_kql_returns_legend() {
        let h = highlight(LanguageId::Kql, "SecurityEvent | take 1");
        assert!(!h.legend.is_empty());
        assert!(!h.tokens.is_empty());
    }

    /// Punctuation and Tide YAML's key colons and list dashes get no semantic
    /// token (the TextMate scope colours them), and the pipe keeps its one.
    #[test]
    fn semantic_tokens_leave_gaps_for_punctuation() {
        // (line, start column) of every token in an encoding.
        fn starts(data: &[u32]) -> Vec<(u32, u32)> {
            let (mut line, mut col) = (0, 0);
            data.as_chunks::<5>()
                .0
                .iter()
                .map(|t| {
                    line += t[0];
                    col = if t[0] == 0 { col + t[1] } else { t[1] };
                    (line, col)
                })
                .collect()
        }
        let kql = "T | where x in (1, 2)";
        let at = starts(&semantic_tokens(LanguageId::Kql, kql).data);
        for punct in ["(", ",", ")"] {
            let col = u32::try_from(kql.find(punct).unwrap_or_default()).unwrap_or_default();
            assert!(!at.contains(&(0, col)), "`{punct}` has a token: {at:?}");
        }
        let pipe = u32::try_from(kql.find('|').unwrap_or_default()).unwrap_or_default();
        assert!(at.contains(&(0, pipe)), "the pipe keeps its token: {at:?}");

        let tide = "metadata:\n  tags:\n    - a\n";
        let at = starts(&semantic_tokens(LanguageId::TideYaml, tide).data);
        assert!(!at.contains(&(0, 8)), "key colon: {at:?}");
        assert!(!at.contains(&(2, 4)), "list dash: {at:?}");
        assert!(
            at.contains(&(0, 0)),
            "the key itself keeps its token: {at:?}"
        );
    }

    #[test]
    fn hover_and_completions_for_kql() {
        let host = MemoryWorkspace { files: vec![] };
        let items = completions(&host, LanguageId::Kql, "SecurityEvent | ", 16);
        assert!(items.iter().any(|i| i.label == "where"));
        let h = hover(
            &host,
            LanguageId::Kql,
            "SecurityEvent | where EventID == 1",
            16,
        );
        assert!(h.unwrap().contains("where"));
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn hover_and_completions_inside_tide_injected_kql() {
        let src = r#"name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
configurations:
  sentinel:
    query: |
      SecurityEvent
      | where EventID == 4688
"#;
        let host = MemoryWorkspace {
            files: vec![("objects/rules/rule.yaml".into(), src.to_string())],
        };
        let where_off = src.find("where").expect("where");
        let line = src
            .get(..where_off)
            .unwrap()
            .bytes()
            .filter(|b| *b == b'\n')
            .count() as u32;
        let col = src
            .get(..where_off)
            .unwrap()
            .rsplit_once('\n')
            .map(|(_, rest)| rest.len())
            .unwrap_or(where_off) as u32;
        let h = hover(
            &host,
            LanguageId::TideYaml,
            src,
            opentide_core::position_to_offset(src, Position::new(line, col)),
        );
        assert!(
            h.as_deref().unwrap_or("").contains("where"),
            "hover at injected where, got {h:?}"
        );
        let pipe = src.find("| where").expect("pipe") + 2;
        let items = completions(&host, LanguageId::TideYaml, src, pipe);
        assert!(
            items.iter().any(|i| i.label == "where"),
            "{:?}",
            items.iter().map(|i| &i.label).collect::<Vec<_>>()
        );
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn tide_field_hover_and_path_scoped_completions() {
        let src = r#"name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  tlp: clear
description: |
  hello
detection_model: 00000000-0000-4000-8002-000000000001
"#;
        let host = MemoryWorkspace {
            files: vec![
                ("objects/rules/rule.yaml".into(), src.to_string()),
                (
                    "objects/objectives/o.yaml".into(),
                    "name: Parent\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.0\n".into(),
                ),
            ],
        };
        let desc = src.find("description:").unwrap();
        let line = src
            .get(..desc)
            .unwrap()
            .bytes()
            .filter(|b| *b == b'\n')
            .count() as u32;
        let h = hover(
            &host,
            LanguageId::TideYaml,
            src,
            opentide_core::position_to_offset(src, Position::new(line, 0)),
        );
        assert!(
            h.as_deref().unwrap_or("").contains("Description"),
            "key hover, got {h:?}"
        );
        let tlp_val = src.find("clear").unwrap();
        let tlp_line = src
            .get(..tlp_val)
            .unwrap()
            .bytes()
            .filter(|b| *b == b'\n')
            .count() as u32;
        let col = src
            .get(..tlp_val)
            .unwrap()
            .rsplit_once('\n')
            .map(|(_, rest)| rest.len())
            .unwrap_or(tlp_val) as u32;
        let tlp = hover(
            &host,
            LanguageId::TideYaml,
            src,
            opentide_core::position_to_offset(src, Position::new(tlp_line, col)),
        );
        assert!(
            tlp.as_deref()
                .unwrap_or("")
                .to_lowercase()
                .contains("clear"),
            "{tlp:?}"
        );
        let meta_off = src.find("  tlp:").unwrap();
        let items = completions(&host, LanguageId::TideYaml, src, meta_off);
        assert!(
            items.iter().any(|i| i.label == "author"),
            "{:?}",
            items.iter().map(|i| &i.label).collect::<Vec<_>>()
        );
        assert!(items.iter().any(|i| i.documentation.is_some()));
        assert!(!items.iter().any(|i| i.label == "High"));
        let dm = src.find("detection_model:").unwrap() + "detection_model: ".len();
        let refs = completions(&host, LanguageId::TideYaml, src, dm);
        assert!(
            refs.iter()
                .any(|i| i.label == "00000000-0000-4000-8002-000000000001"),
            "{:?}",
            refs.iter().map(|i| &i.label).collect::<Vec<_>>()
        );
    }

    /// A host that holds one Splunk macro, defined as entry 3 of the file.
    struct MacroHost(std::sync::Arc<opentide_core::splunk_macros::MacroWorkspace>);

    impl WorkspaceHost for MacroHost {
        fn document(&self, _uri: &str) -> Option<String> {
            None
        }
        fn documents(&self) -> Vec<(String, String)> {
            Vec::new()
        }
        fn splunk_macros(
            &self,
        ) -> Option<std::sync::Arc<opentide_core::splunk_macros::MacroWorkspace>> {
            Some(std::sync::Arc::clone(&self.0))
        }
    }

    fn macro_host(origin: opentide_core::splunk_macros::Origin) -> MacroHost {
        use opentide_core::splunk_macros::{Macro, MacroWorkspace, Sharing, Tenant};
        MacroHost(std::sync::Arc::new(MacroWorkspace {
            macros: vec![Macro {
                name: "corp_m".to_owned(),
                args: Vec::new(),
                definition: "index=corp".to_owned(),
                iseval: false,
                validation: String::new(),
                description: String::new(),
                app: None,
                sharing: Sharing::App,
                tenants: vec!["prod".to_owned()],
                origin,
            }]
            .into(),
            tenants: vec![Tenant {
                name: "prod".to_owned(),
                app: "search".to_owned(),
            }],
            snapshots: std::collections::BTreeMap::new(),
            path: "splunk.toml".to_owned(),
        }))
    }

    /// A call in a Splunk rule's query hovers, completes and resolves to the
    /// file's entry; the same query under another platform's block, and a
    /// call that is not the cursor's, do not.
    #[test]
    fn a_splunk_rules_macro_call_hovers_completes_and_resolves_to_its_entry() {
        use opentide_core::splunk_macros::Origin;
        let host = macro_host(Origin::File(3));
        let rule = "name: r\nconfigurations:\n  splunk:\n    query: '`corp_m` | head 1'\n";
        let at = rule.find("corp_m").unwrap_or_default() + 2;
        let md = hover(&host, LanguageId::TideYaml, rule, at).unwrap_or_default();
        assert!(md.contains("corp_m"), "{md}");
        assert!(md.contains("index=corp"), "{md}");
        assert_eq!(splunk_macro_entry(&host, rule, at), Some(3));
        // Off the call, the entry is none.
        assert_eq!(splunk_macro_entry(&host, rule, rule.len() - 3), None);
        // A macro the tenant's snapshot defines is no entry of the file.
        let held = macro_host(Origin::Snapshot);
        assert_eq!(splunk_macro_entry(&held, rule, at), None);
        // Completion inside the call being typed.
        let typing = "name: r\nconfigurations:\n  splunk:\n    query: '`corp_'\n";
        let at = typing.find("`corp_").unwrap_or_default() + 6;
        let labels: Vec<String> = completions(&host, LanguageId::TideYaml, typing, at)
            .into_iter()
            .map(|item| item.label)
            .collect();
        assert!(labels.iter().any(|label| label == "corp_m"), "{labels:?}");
        // Another platform's block resolves no Splunk macro.
        let other = rule.replace("splunk:", "elastic:");
        let at = other.find("corp_m").unwrap_or_default() + 2;
        assert_eq!(splunk_macro_entry(&host, &other, at), None);
    }

    /// A Splunk rule's query is SPL under the `splunk` block: SPL under another platform, and
    /// another language under `splunk`, resolve no macro.
    #[test]
    fn a_splunk_rule_query_is_spl_on_the_splunk_block() {
        let rule = "name: r\nconfigurations:\n  splunk:\n    query: '`corp_m` | head 1'\n";
        let at = rule.find("corp_m").unwrap_or_default();
        let (inj, _) = crate::tide::injection_at_offset(rule, at).unwrap();
        assert!(splunk_rule_query(&inj));
        let mut other = inj.clone();
        other.platform = PlatformId::Sentinel;
        assert!(!splunk_rule_query(&other));
        let mut other = inj.clone();
        other.language = LanguageId::Kql;
        assert!(!splunk_rule_query(&other));
        let mut other = inj;
        other.field_path = vec!["response".to_owned(), "query".to_owned()];
        assert!(!splunk_rule_query(&other));
    }
}
