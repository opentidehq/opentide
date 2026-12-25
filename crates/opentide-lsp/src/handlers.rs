//! The LSP methods, typed with `lsp-types` (#185 P1.2). A request's params
//! that do not deserialize are `InvalidParams` (-32602); a method the server
//! does not know is `MethodNotFound` (-32601). Editor positions (UTF-16
//! columns) become byte offsets here, once, before any engine sees them
//! (P1.5).

use crate::checks::is_validates;
use crate::protocol::PullParts;
use crate::reply::Reply;
use crate::server::{host_info, path_to_uri_value};
use crate::session::{Document, Root, ScopeKind, Session, SessionHost, path_key};
use crate::uri::{path_to_uri, uri_to_path};
use lsp_server::{ErrorCode, Request};
use lsp_types as lsp;
use lsp_types::notification::Notification as _;
use opentide_analysis::{
    DatasetDeclaration, VISIBILITY_CONFIGURATION, WorkspaceHost, codes, compiled_kql, compiled_spl,
    completions, configuration_completions, configuration_hover, declare_dataset, hover,
    signature_help, workspace_index,
};
use opentide_core::datasets::UndeclaredDataset;
use opentide_core::{
    ByteSpan, CompletionKind, LanguageId, LineIndex, Position, Range, span_to_range,
};
use opentide_highlight::encode_lsp_semantic_tokens;
use opentide_schema::configuration::allow;
use opentide_workspace::lint::levels::Shown;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Where the diagnostics reference lives: `#<code>` is each code's section.
pub const DIAGNOSTICS_DOCS: &str = "https://opentide.org/docs/cli/diagnostics/";

/// Completion triggers. YAML is prose too: a space there opens no list
/// (P2.6), and is ignored when a client sends it.
const TRIGGERS: &[&str] = &["|", " ", ":", ".", "(", ",", "`", "="];

/// `textDocument/completion` with a result that may carry `itemDefaults`,
/// which `lsp-types` has no field for.
enum CompletionList {}
impl lsp::request::Request for CompletionList {
    type Params = lsp::CompletionParams;
    type Result = Option<CompletionReply>;
    const METHOD: &'static str = <lsp::request::Completion as lsp::request::Request>::METHOD;
}

/// `workspace/diagnostic`, its previous ids read as the text they are: a
/// client names every file it holds a report of, every two seconds, and
/// `lsp-types` parses each as a URI.
enum WorkspacePull {}
impl lsp::request::Request for WorkspacePull {
    type Params = WorkspacePullParams;
    type Result = lsp::WorkspaceDiagnosticReportResult;
    const METHOD: &'static str =
        <lsp::request::WorkspaceDiagnosticRequest as lsp::request::Request>::METHOD;
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct WorkspacePullParams {
    previous_result_ids: Vec<PreviousReport>,
}

/// The id of the report the client holds of a file.
#[derive(Debug, Serialize, Deserialize)]
struct PreviousReport {
    uri: String,
    value: String,
}

/// The `opentide/*` requests, and the test-only ones of debug builds.
pub mod custom {
    use serde::{Deserialize, Serialize};
    use serde_json::Value;

    /// Analyse a text that need not be open: `{ text, language?, uri? }` →
    /// `{ diagnostics }` in the engine's own shape.
    pub enum Analyze {}
    impl lsp_types::request::Request for Analyze {
        type Params = TextParams;
        type Result = Value;
        const METHOD: &'static str = "opentide/analyze";
    }

    /// Highlight a text: `{ text, language? }` → the engine's tokens.
    pub enum Highlight {}
    impl lsp_types::request::Request for Highlight {
        type Params = TextParams;
        type Result = Value;
        const METHOD: &'static str = "opentide/highlight";
    }

    /// The KQL Sentinel runs for a query: `{ query, tenant?, uri? }` →
    /// `{ compiled }`. With the `uri` of a rule, the query takes the
    /// exclusions of its Sentinel block for `tenant`.
    pub enum CompiledKql {}
    impl lsp_types::request::Request for CompiledKql {
        type Params = QueryParams;
        type Result = Compiled;
        const METHOD: &'static str = "opentide/compiledKql";
    }

    /// The SPL Splunk runs for a search: `{ query }` → `{ compiled }`.
    pub enum CompiledSpl {}
    impl lsp_types::request::Request for CompiledSpl {
        type Params = QueryParams;
        type Result = Compiled;
        const METHOD: &'static str = "opentide/compiledSpl";
    }

    /// A workspace file as the server sees it (the open buffer first):
    /// `{ path }` → `{ text }`.
    pub enum FsRead {}
    impl lsp_types::request::Request for FsRead {
        type Params = PathParams;
        type Result = Text;
        const METHOD: &'static str = "opentide/fs/read";
    }

    /// The workspace index, for catalogue and graph views (#198):
    /// `{ root? }` → `{ roots: [{ root, objects: [{ uuid, object_type,
    /// schema, name, uri, range, refs: [{ uuid, field_path, range }] }] }] }`.
    pub enum Catalog {}
    impl lsp_types::request::Request for Catalog {
        /// Every key is optional, so are the params: a request without
        /// them, or with `null`, asks for every root.
        type Params = Option<CatalogParams>;
        type Result = Value;
        const METHOD: &'static str = "opentide/catalog";
    }

    /// The workspace a host supplied on `initialize` changed: `{ documents?,
    /// objects?, removed?, visibility? }`, merged into it
    /// (`Supplied::apply`). A host with no filesystem sends it when the files
    /// it supplied change; `experimental.opentide.workspaceUpdates` says the
    /// server takes it.
    pub enum DidChangeWorkspace {}
    impl lsp_types::notification::Notification for DidChangeWorkspace {
        type Params = Value;
        const METHOD: &'static str = "opentide/didChangeWorkspace";
    }

    /// Sent after a root's index changed, once the client has asked for its
    /// catalog: `{ root }`.
    pub enum CatalogChanged {}
    impl lsp_types::notification::Notification for CatalogChanged {
        type Params = CatalogChangedParams;
        const METHOD: &'static str = "opentide/catalogChanged";
    }

    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct CatalogParams {
        /// A root's URI; every root without it.
        pub root: Option<String>,
    }

    #[derive(Debug, Deserialize, Serialize)]
    pub struct CatalogChangedParams {
        /// The root's URI, or `null` for the documents outside every root.
        pub root: Value,
    }

    /// Debug builds: a handler that panics, for the isolation test. These
    /// test hooks are left out of fuzz builds (`--cfg fuzzing`, which
    /// `cargo xtask fuzz` sets with debug assertions on): a fuzzer that finds
    /// `opentide/__panic` or a long `opentide/__sleep` reports the hook, not a
    /// bug.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub enum Panic {}
    #[cfg(all(debug_assertions, not(fuzzing)))]
    impl lsp_types::request::Request for Panic {
        type Params = Option<Value>;
        type Result = ();
        const METHOD: &'static str = "opentide/__panic";
    }

    /// Debug builds: a request that takes `ms` milliseconds, so the messages
    /// sent meanwhile queue up as one batch.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub enum Sleep {}
    #[cfg(all(debug_assertions, not(fuzzing)))]
    impl lsp_types::request::Request for Sleep {
        type Params = SleepParams;
        type Result = ();
        const METHOD: &'static str = "opentide/__sleep";
    }

    /// `until`: a path the sleep ends at as soon as it exists, so a test
    /// decides when a batch goes on (at most `ms` milliseconds).
    #[cfg(all(debug_assertions, not(fuzzing)))]
    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct SleepParams {
        pub ms: u64,
        pub until: Option<std::path::PathBuf>,
    }

    /// Debug builds: the batch that takes this request ends exactly
    /// `frames` frames after it; the source waits for them (#2010). The
    /// tests queue a batch with it, without a timing window.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub enum Hold {}
    #[cfg(all(debug_assertions, not(fuzzing)))]
    impl lsp_types::request::Request for Hold {
        type Params = HoldParams;
        type Result = ();
        const METHOD: &'static str = "opentide/__hold";
    }

    /// The source reads these params to find where the batch ends
    /// (`protocol::Hold::take`); the handler only answers.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct HoldParams {
        pub frames: u64,
    }

    /// Debug builds: how many analyses ran, and what the roots' workspaces
    /// read and parsed, for the cache and invalidation tests.
    #[cfg(all(debug_assertions, not(fuzzing)))]
    pub enum Stats {}
    #[cfg(all(debug_assertions, not(fuzzing)))]
    impl lsp_types::request::Request for Stats {
        type Params = Option<Value>;
        type Result = Value;
        const METHOD: &'static str = "opentide/__stats";
    }

    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct TextParams {
        pub text: String,
        pub language: Option<String>,
        pub uri: Option<String>,
    }

    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct QueryParams {
        pub query: String,
        pub tenant: String,
        pub uri: String,
    }

    /// The queries a rule's block is deployed as, its exclusions compiled
    /// in: `{ uri, platform, tenant? }` → `{ variants: [{ tenants,
    /// exclusions: [{ name, source, status, expires }], compiled }] }`.
    pub enum CompiledExclusions {}
    impl lsp_types::request::Request for CompiledExclusions {
        type Params = CompiledExclusionsParams;
        type Result = Value;
        const METHOD: &'static str = "opentide/compiledExclusions";
    }

    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct CompiledExclusionsParams {
        pub uri: String,
        pub platform: String,
        pub tenant: Option<String>,
    }

    #[derive(Debug, Default, Deserialize, Serialize)]
    #[serde(default)]
    pub struct PathParams {
        pub path: String,
    }

    #[derive(Debug, Deserialize, Serialize)]
    pub struct Compiled {
        pub compiled: String,
    }

    #[derive(Debug, Deserialize, Serialize)]
    pub struct Text {
        pub text: String,
    }
}

/// What a handler answers when it gives no result.
enum Refusal {
    /// Params that deserialize and mean nothing (an unknown `language`): the
    /// refusal is the one of params that do not parse.
    Invalid(String),
    /// A message for the client to show.
    Failed(String),
    /// The server cannot answer yet: the client asks again.
    Retrigger(String),
}

/// Routes one request to its handler, in the rust-analyzer pattern.
struct Dispatcher<'a> {
    session: &'a mut Session,
    request: &'a Request,
    /// The answer, once a handler took the request.
    reply: Option<Reply>,
}

impl Dispatcher<'_> {
    fn on<R: lsp_types::request::Request>(
        self,
        handler: impl FnOnce(&mut Session, R::Params) -> R::Result,
    ) -> Self {
        self.on_refusable::<R>(|session, params| Ok(handler(session, params)))
    }

    /// [`Dispatcher::on`] for a handler that can refuse.
    fn on_refusable<R: lsp_types::request::Request>(
        mut self,
        handler: impl FnOnce(&mut Session, R::Params) -> Result<R::Result, Refusal>,
    ) -> Self {
        let Request { id, method, params } = self.request;
        if self.reply.is_some() || method != R::METHOD {
            return self;
        }
        let id = id.clone();
        let answered = R::Params::deserialize(params)
            .map_err(|err| Refusal::Invalid(err.to_string()))
            .and_then(|params| handler(self.session, params));
        self.reply = Some(match answered {
            Ok(result) => Reply::ok(id, &result),
            Err(Refusal::Invalid(problem)) => Reply::err(
                id,
                ErrorCode::InvalidParams,
                format!("invalid params for {}: {problem}", R::METHOD),
            ),
            Err(Refusal::Failed(message)) => Reply::err(id, ErrorCode::RequestFailed, message),
            Err(Refusal::Retrigger(message)) => Reply::retrigger(id, message),
        });
        self
    }

    fn finish(self) -> Reply {
        self.reply.unwrap_or_else(|| {
            Reply::err(
                self.request.id.clone(),
                ErrorCode::MethodNotFound,
                format!("method not found: {}", self.request.method),
            )
        })
    }
}

/// The name of the one member a workspace pull is answered from.
const PREVIOUS_RESULT_IDS: &str = "previousResultIds";

/// Answer one request.
///
/// `parts`: where a workspace pull may send what is ready before its answer.
pub(crate) fn request(
    session: &mut Session,
    request: &Request,
    mut parts: Option<&mut PullParts<'_>>,
) -> Reply {
    if request.method != <WorkspacePull as lsp::request::Request>::METHOD {
        return dispatch(session, request, None);
    }
    // A pull that sent parts tells the client more than its ids do.
    let whole = parts.as_ref().is_none_or(|parts| parts.sent.is_empty());
    if whole && let Some(reply) = repeated_pull(session, request, parts.as_deref_mut()) {
        return reply;
    }
    let hits = session.workspace_report_hits.get();
    let reply = dispatch(session, request, parts.as_deref_mut());
    // Kept once the report itself is: a pull after a change is answered with
    // other ids, and is not repeated.
    if whole
        && session.workspace_report_hits.get() > hits
        && let Ok(result) = &reply.result
        && let Some(previous) = request.params.get(PREVIOUS_RESULT_IDS)
    {
        *session.answered_pull.borrow_mut() = Some(crate::session::AnsweredPull {
            key: session.state_key(),
            previous: previous.clone(),
            result: result.clone(),
            nothing_new: parts.is_some_and(|parts| parts.nothing_new),
        });
    }
    reply
}

/// The answer to a workspace pull that asks what the last one did, of a
/// workspace that did not change.
fn repeated_pull(
    session: &Session,
    request: &Request,
    parts: Option<&mut PullParts<'_>>,
) -> Option<Reply> {
    if !session.caps.watch_files || session.answered_pull.borrow().is_none() {
        return None;
    }
    // What a pull reads first (`handle_workspace_diagnostics`): it may move
    // the state key.
    for root in 0..session.roots.len() {
        let _ = session.host(Some(root));
    }
    let answered = session.answered_pull.borrow();
    let answered = answered.as_ref().filter(|answered| {
        answered.key == session.state_key()
            && request.params.get(PREVIOUS_RESULT_IDS) == Some(&answered.previous)
    })?;
    session.repeated_pulls.set(session.repeated_pulls.get() + 1);
    let hits = &session.workspace_report_hits;
    hits.set(hits.get() + 1);
    if let Some(parts) = parts {
        parts.nothing_new = answered.nothing_new;
    }
    Some(Reply {
        id: request.id.clone(),
        result: Ok(answered.result.clone()),
    })
}

/// [`request`], by the handler of its method.
fn dispatch(session: &mut Session, request: &Request, parts: Option<&mut PullParts<'_>>) -> Reply {
    // `allow`, not `expect`: clippy's glob-import lints never fulfil an expectation.
    #[allow(
        clippy::wildcard_imports,
        reason = "the dispatch table names most of lsp-types' requests"
    )]
    use lsp::request::*;
    let dispatcher = Dispatcher {
        session,
        request,
        reply: None,
    };
    #[cfg(all(debug_assertions, not(fuzzing)))]
    let dispatcher = dispatcher
        .on::<custom::Panic>(|_, _| panic!("opentide/__panic was requested"))
        .on::<custom::Stats>(|s, _| debug_stats(s))
        .on::<custom::Hold>(|_, _| ())
        .on::<custom::Sleep>(|_, p| {
            let wait = std::time::Duration::from_millis(p.ms);
            match p.until {
                None => std::thread::sleep(wait),
                Some(path) => {
                    // A deadline past what `Instant` holds is none: the
                    // sleep then waits for the path alone (#2041).
                    let deadline = std::time::Instant::now().checked_add(wait);
                    while !path.exists()
                        && deadline.is_none_or(|deadline| std::time::Instant::now() < deadline)
                    {
                        std::thread::sleep(std::time::Duration::from_millis(10));
                    }
                }
            }
        });
    dispatcher
        .on::<Initialize>(|s, p| initialize(s, p, &request.params))
        .on::<Shutdown>(|_, ()| ())
        .on::<HoverRequest>(handle_hover)
        .on::<CompletionList>(handle_completion)
        .on::<ResolveCompletionItem>(handle_resolve)
        .on::<SignatureHelpRequest>(handle_signature_help)
        .on::<GotoDefinition>(handle_definition)
        .on::<References>(handle_references)
        .on::<DocumentSymbolRequest>(handle_document_symbol)
        .on::<WorkspaceSymbolRequest>(handle_workspace_symbol)
        .on::<SemanticTokensFullRequest>(handle_semantic_tokens)
        .on_refusable::<DocumentDiagnosticRequest>(|s, p| {
            handle_pull_diagnostics(s, p).map_err(Refusal::Retrigger)
        })
        .on::<WorkspacePull>(|s, p| handle_workspace_diagnostics(s, p, parts))
        .on::<CodeActionRequest>(handle_code_action)
        .on::<FoldingRangeRequest>(handle_folding)
        .on::<PrepareRenameRequest>(handle_prepare_rename)
        .on_refusable::<Rename>(|s, p| handle_rename(s, p).map_err(Refusal::Failed))
        .on::<Formatting>(handle_formatting)
        .on::<DocumentHighlightRequest>(handle_document_highlight)
        .on::<SelectionRangeRequest>(handle_selection_range)
        .on::<InlayHintRequest>(handle_inlay)
        .on::<DocumentLinkRequest>(handle_document_link)
        .on::<CodeLensRequest>(handle_code_lens)
        .on_refusable::<custom::Analyze>(|s, p| {
            handle_custom_analyze(s, p).map_err(Refusal::Invalid)
        })
        .on_refusable::<custom::Highlight>(|_, p| {
            handle_custom_highlight(p).map_err(Refusal::Invalid)
        })
        .on::<custom::Catalog>(handle_catalog)
        .on::<custom::CompiledKql>(|s, p| custom::Compiled {
            compiled: s
                .compiled_with_exclusions(&p.uri, &p.query, &p.tenant)
                .unwrap_or_else(|| compiled_kql(&p.query, &p.tenant)),
        })
        .on::<custom::CompiledExclusions>(|s, p| s.compiled_exclusions(&p))
        .on::<custom::CompiledSpl>(|_, p| custom::Compiled {
            compiled: compiled_spl(&p.query),
        })
        .on::<custom::FsRead>(|s, p| custom::Text {
            text: fs_read(s, &p.path),
        })
        .finish()
}

/// Apply one notification. One whose params do not deserialize is logged and
/// dropped; an unknown one is dropped.
pub(crate) fn notification(session: &mut Session, notification: lsp_server::Notification) {
    // `allow`, not `expect`: clippy's glob-import lints never fulfil an expectation.
    #[allow(
        clippy::wildcard_imports,
        reason = "the dispatch table names most of lsp-types' notifications"
    )]
    use lsp::notification::*;
    fn on<N: lsp_types::notification::Notification>(
        session: &mut Session,
        notification: &mut Option<lsp_server::Notification>,
        handler: impl FnOnce(&mut Session, N::Params),
    ) {
        let Some(n) = notification.take_if(|n| n.method == N::METHOD) else {
            return;
        };
        match serde_json::from_value::<N::Params>(n.params) {
            Ok(params) => handler(session, params),
            Err(err) => session.log_warning(&format!("invalid params for {}: {err}", N::METHOD)),
        }
    }
    let mut n = Some(notification);
    on::<Initialized>(session, &mut n, |s, _| initialized(s));
    on::<DidOpenTextDocument>(session, &mut n, did_open);
    on::<DidChangeTextDocument>(session, &mut n, did_change);
    on::<DidCloseTextDocument>(session, &mut n, did_close);
    on::<DidChangeWatchedFiles>(session, &mut n, watched_files_changed);
    on::<DidChangeWorkspaceFolders>(session, &mut n, workspace_folders_changed);
    on::<custom::DidChangeWorkspace>(session, &mut n, supplied_workspace_changed);
}

// ---------------------------------------------------------------------------
// Lifecycle and capabilities.

/// Whether a client lists Markdown among the formats it renders. A client
/// that says nothing gets Markdown, as LSP's default clients render it.
fn plaintext_only(formats: Option<&Vec<lsp::MarkupKind>>) -> bool {
    formats.is_some_and(|f| !f.is_empty() && !f.contains(&lsp::MarkupKind::Markdown))
}

/// Whether the client resolves `property` of a completion item
/// (`completionItem.resolveSupport.properties`).
fn resolves(text: Option<&lsp::TextDocumentClientCapabilities>, property: &str) -> bool {
    text.and_then(|t| t.completion.as_ref())
        .and_then(|c| c.completion_item.as_ref())
        .and_then(|i| i.resolve_support.as_ref())
        .is_some_and(|support| support.properties.iter().any(|name| name == property))
}

/// `opentide/__stats`: what the cache and invalidation tests count.
#[cfg(all(debug_assertions, not(fuzzing)))]
fn debug_stats(s: &Session) -> Value {
    let loading = s.workspace_stats();
    json!({
        "analyses": s.analyses.get(),
        "digestedObjects": s.digested_objects.get(),
        "baseObjects": s.base_objects.get(),
        "textCopies": s.text_copies.get(),
        "docPathKeys": s.doc_path_keys.get(),
        "engineAnalyses": s.engine_analyses.get(),
        "catalogsStarted": crate::models::test_hooks::STARTED
            .load(std::sync::atomic::Ordering::Relaxed),
        "catalogsBuilt": crate::models::test_hooks::BUILT
            .load(std::sync::atomic::Ordering::Relaxed),
        "catalogInstalled": opentide_analysis::catalog_is_workspace(),
        "closedAnalyses": s.closed_analyses.get(),
        "workspaceReportHits": s.workspace_report_hits.get(),
        "repeatedPulls": s.repeated_pulls.get(),
        "heldPulls": s.held_pulls.get(),
        "filesVisited": s.files_visited.get(),
        "pullYields": s.pull_yields.get(),
        "validateStops": s.validate_stops(),
        "validations": { "full": s.validation_runs().0, "partial": s.validation_runs().1 },
        "editorIndexed": s.editor_indexed(),
        "editorParsed": s.editor_parsed(),
        "roots": s
            .workspace_stats_by_root()
            .iter()
            .map(|stats| json!({
                "fileReads": stats.file_reads,
                "parses": stats.parses,
                "configResolutions": stats.config_resolutions,
            }))
            .collect::<Vec<_>>(),
        "workspace": {
            "fileReads": loading.file_reads,
            "parses": loading.parses,
            "configResolutions": loading.config_resolutions,
        },
    })
}

fn read_caps(caps: &lsp::ClientCapabilities, raw: &Value) -> crate::session::ClientCaps {
    let text = caps.text_document.as_ref();
    let workspace = caps.workspace.as_ref();
    let publish = text.and_then(|t| t.publish_diagnostics.as_ref());
    let edit = workspace.and_then(|w| w.workspace_edit.as_ref());
    // LSP names it `workspace.diagnostics`; lsp-types 0.97 reads
    // `workspace.diagnostic`. Either counts.
    let diagnostic_refresh = ["diagnostics", "diagnostic"].iter().any(|key| {
        raw.pointer(&format!("/capabilities/workspace/{key}/refreshSupport"))
            .and_then(Value::as_bool)
            .unwrap_or(false)
    });
    crate::session::ClientCaps {
        hold_pulls: raw
            .pointer("/initializationOptions/holdWorkspaceDiagnostics")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        watch_files: workspace
            .and_then(|w| w.did_change_watched_files.as_ref())
            .and_then(|w| w.dynamic_registration)
            .unwrap_or(false),
        relative_watch_patterns: workspace
            .and_then(|w| w.did_change_watched_files.as_ref())
            .and_then(|w| w.relative_pattern_support)
            .unwrap_or(false),
        pull_diagnostics: text.and_then(|t| t.diagnostic.as_ref()).is_some() && diagnostic_refresh,
        plaintext_hover: plaintext_only(
            text.and_then(|t| t.hover.as_ref())
                .and_then(|h| h.content_format.as_ref()),
        ),
        resolve_completion_documentation: resolves(text, "documentation"),
        resolve_completion_detail: resolves(text, "detail"),
        completion_item_defaults: {
            let defaults = text
                .and_then(|t| t.completion.as_ref())
                .and_then(|c| c.completion_list.as_ref())
                .and_then(|list| list.item_defaults.as_ref());
            defaults.is_some_and(|names| {
                ["data", "editRange"]
                    .iter()
                    .all(|wanted| names.iter().any(|name| name == wanted))
            })
        },
        completion_label_details: text
            .and_then(|t| t.completion.as_ref())
            .and_then(|c| c.completion_item.as_ref())
            .and_then(|i| i.label_details_support)
            .unwrap_or(false),
        plaintext_completion: plaintext_only(
            text.and_then(|t| t.completion.as_ref())
                .and_then(|c| c.completion_item.as_ref())
                .and_then(|i| i.documentation_format.as_ref()),
        ),
        create_files: edit.and_then(|e| e.document_changes).unwrap_or(false)
            && edit
                .and_then(|e| e.resource_operations.as_ref())
                .is_some_and(|ops| ops.contains(&lsp::ResourceOperationKind::Create)),
        rename_files: edit.and_then(|e| e.document_changes).unwrap_or(false)
            && edit
                .and_then(|e| e.resource_operations.as_ref())
                .is_some_and(|ops| ops.contains(&lsp::ResourceOperationKind::Rename)),
        disabled_code_actions: text
            .and_then(|t| t.code_action.as_ref())
            .and_then(|c| c.disabled_support)
            .unwrap_or(false),
        code_description: publish
            .and_then(|p| p.code_description_support)
            .unwrap_or(false),
        deprecated_tag: publish
            .and_then(|p| p.tag_support.as_ref())
            .is_some_and(|t| t.value_set.contains(&lsp::DiagnosticTag::DEPRECATED)),
        unnecessary_tag: publish
            .and_then(|p| p.tag_support.as_ref())
            .is_some_and(|t| t.value_set.contains(&lsp::DiagnosticTag::UNNECESSARY)),
        related_information: publish.and_then(|p| p.related_information).unwrap_or(false),
        diagnostic_version: publish.and_then(|p| p.version_support).unwrap_or(false),
        semantic_tokens_refresh: workspace
            .and_then(|w| w.semantic_tokens.as_ref())
            .and_then(|s| s.refresh_support)
            .unwrap_or(false),
        inlay_hint_refresh: workspace
            .and_then(|w| w.inlay_hint.as_ref())
            .and_then(|s| s.refresh_support)
            .unwrap_or(false),
        code_lens_refresh: workspace
            .and_then(|w| w.code_lens.as_ref())
            .and_then(|s| s.refresh_support)
            .unwrap_or(false),
        workspace_folders: workspace.and_then(|w| w.workspace_folders).unwrap_or(false),
    }
}

/// The workspace folders a client names: `workspaceFolders`, else `rootUri`,
/// else `rootPath`.
fn initialize_folders(params: &lsp::InitializeParams) -> Vec<PathBuf> {
    #[expect(
        deprecated,
        reason = "`rootUri` and `rootPath`: what clients without folders send"
    )]
    let folders: Vec<PathBuf> = match (
        &params.workspace_folders,
        &params.root_uri,
        &params.root_path,
    ) {
        (Some(folders), _, _) if !folders.is_empty() => folders
            .iter()
            .map(|f| PathBuf::from(uri_to_path(f.uri.as_str())))
            .collect(),
        (_, Some(uri), _) => vec![PathBuf::from(uri_to_path(uri.as_str()))],
        (_, _, Some(path)) => vec![PathBuf::from(path)],
        _ => Vec::new(),
    };
    folders
}

/// What the server offers, given what the client can do.
fn server_capabilities(caps: &crate::session::ClientCaps) -> lsp::ServerCapabilities {
    let workspace = caps
        .workspace_folders
        .then_some(lsp::WorkspaceServerCapabilities {
            workspace_folders: Some(lsp::WorkspaceFoldersServerCapabilities {
                supported: Some(true),
                change_notifications: Some(lsp::OneOf::Left(true)),
            }),
            file_operations: None,
        });
    lsp::ServerCapabilities {
        // The engine's ranges count UTF-16 units, as every client can.
        position_encoding: Some(lsp::PositionEncodingKind::UTF16),
        text_document_sync: Some(lsp::TextDocumentSyncCapability::Kind(
            lsp::TextDocumentSyncKind::INCREMENTAL,
        )),
        hover_provider: Some(lsp::HoverProviderCapability::Simple(true)),
        completion_provider: Some(lsp::CompletionOptions {
            resolve_provider: Some(true),
            trigger_characters: Some(TRIGGERS.iter().map(|t| t.to_string()).collect()),
            ..Default::default()
        }),
        signature_help_provider: Some(lsp::SignatureHelpOptions {
            trigger_characters: Some(["(", ",", "=", "`"].map(String::from).to_vec()),
            ..Default::default()
        }),
        definition_provider: Some(lsp::OneOf::Left(true)),
        references_provider: Some(lsp::OneOf::Left(true)),
        // YARA string identifiers (`$name`), in `.yar` and `.yara` files.
        rename_provider: Some(lsp::OneOf::Right(lsp::RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
        })),
        // `.yar` files, with yara-x-fmt.
        document_formatting_provider: Some(lsp::OneOf::Left(true)),
        document_symbol_provider: Some(lsp::OneOf::Left(true)),
        workspace_symbol_provider: Some(lsp::OneOf::Left(true)),
        document_highlight_provider: Some(lsp::OneOf::Left(true)),
        code_action_provider: Some(lsp::CodeActionProviderCapability::Options(
            lsp::CodeActionOptions {
                code_action_kinds: Some(vec![lsp::CodeActionKind::QUICKFIX, fix_all_kind()]),
                ..Default::default()
            },
        )),
        folding_range_provider: Some(lsp::FoldingRangeProviderCapability::Simple(true)),
        selection_range_provider: Some(lsp::SelectionRangeProviderCapability::Simple(true)),
        inlay_hint_provider: Some(lsp::OneOf::Left(true)),
        document_link_provider: Some(lsp::DocumentLinkOptions {
            resolve_provider: Some(false),
            work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
        }),
        code_lens_provider: Some(lsp::CodeLensOptions {
            resolve_provider: Some(false),
        }),
        // Push only, unless the client pulls: a client given both shows
        // each diagnostic twice (P0.8).
        diagnostic_provider: caps.pull_diagnostics.then(|| {
            lsp::DiagnosticServerCapabilities::Options(lsp::DiagnosticOptions {
                identifier: Some("opentide".into()),
                inter_file_dependencies: true,
                workspace_diagnostics: true,
                work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
            })
        }),
        semantic_tokens_provider: Some(
            lsp::SemanticTokensServerCapabilities::SemanticTokensOptions(
                lsp::SemanticTokensOptions {
                    legend: lsp::SemanticTokensLegend {
                        token_types: opentide_highlight::LSP_TOKEN_TYPES
                            .iter()
                            .map(|t| lsp::SemanticTokenType::new(t))
                            .collect(),
                        token_modifiers: Vec::new(),
                    },
                    full: Some(lsp::SemanticTokensFullOptions::Bool(true)),
                    range: None,
                    work_done_progress_options: lsp::WorkDoneProgressOptions::default(),
                },
            ),
        ),
        workspace,
        experimental: Some(json!({ "opentide": host_info() })),
        ..Default::default()
    }
}

fn initialize(
    session: &mut Session,
    params: lsp::InitializeParams,
    raw: &Value,
) -> lsp::InitializeResult {
    session.caps = read_caps(&params.capabilities, raw);
    // A host with no filesystem hands over its workspace (a browser worker).
    session.supplied =
        crate::session::Supplied::from_options(raw.pointer("/initializationOptions/workspace"));
    session.set_folders(initialize_folders(&params));
    let capabilities = server_capabilities(&session.caps);
    session.initialized = true;
    lsp::InitializeResult {
        capabilities,
        server_info: Some(lsp::ServerInfo {
            name: "opentide-lsp".into(),
            version: Some(crate::VERSION.into()),
        }),
    }
}

/// Ask to watch what the analysis reads from disk: `objects/` and what is in
/// it (object YAML, and the folders, since a client reports a deleted folder
/// as one event for it), and the configuration TOML (with
/// `visibility.toml`). The field catalogs are generated from the models
/// (#926): `.opentide/lsp/catalogs/generated/` is not read.
fn initialized(session: &mut Session) {
    session.client_initialized.set(true);
    if !session.caps.watch_files {
        return;
    }
    let watchers = [
        "**/objects".to_string(),
        "**/objects/**".to_string(),
        "**/.opentide/configurations/**/*.toml".to_string(),
        // The deployment state shards `validate` checks, at any depth: it
        // reports a shard in a folder below `deployment/` too.
        "**/.opentide/states/deployment/**".to_string(),
        // The folders themselves: a client reports a deleted folder as one
        // event, for the folder (a branch switch).
        "**/.opentide/states".to_string(),
        "**/.opentide/states/deployment".to_string(),
        // The Falco entries deploy recorded per tenant, whose ids say which
        // of a snapshot's appends the file's entries already account for
        // (sysdig-falco 1.0), and their folder.
        "**/.opentide/states/sysdig-falco/**".to_string(),
        "**/.opentide/states/sysdig-falco".to_string(),
        // The Sysdig tenants' snapshots `opentide sync sysdig` writes, which
        // a rule's `policies` is completed and checked against (#3453) and a
        // Sysdig block's names resolve against (#3493), and their folders: a
        // sync swaps a tenant's folder in whole.
        "**/.opentide/catalogs/sysdig/**".to_string(),
        "**/.opentide/catalogs".to_string(),
        "**/.opentide/catalogs/sysdig".to_string(),
    ]
    .into_iter()
    .map(|glob| lsp::FileSystemWatcher {
        glob_pattern: lsp::GlobPattern::String(glob),
        kind: None,
    })
    .collect();
    let options = lsp::DidChangeWatchedFilesRegistrationOptions { watchers };
    session.send_request::<lsp::request::RegisterCapability>(lsp::RegistrationParams {
        registrations: vec![lsp::Registration {
            id: "opentide-watch".into(),
            method: lsp::notification::DidChangeWatchedFiles::METHOD.into(),
            register_options: serde_json::to_value(options).ok(),
        }],
    });
}

// ---------------------------------------------------------------------------
// Documents.

fn did_open(session: &mut Session, params: lsp::DidOpenTextDocumentParams) {
    let item = params.text_document;
    let uri = item.uri.as_str();
    let reported = Some(item.language_id.as_str());
    let Some(language) = session.document_language(uri, reported, &item.text) else {
        // Not a document this server reads: `Cargo.toml`, or some other YAML
        // (`.github/workflows/ci.yml`).
        return;
    };
    if let Some(error) = session.refuses_text(item.text.len()) {
        // Never read: its offsets would not fit the `u32`s every position
        // is made of (#2713).
        session.refuse_text(uri, "cannot open", error);
        return;
    }
    let path = uri_to_path(uri);
    session.discover_root(&path);
    // A byte-order mark is not text: the editor counts no column for it.
    let text = opentide_core::strip_bom(&item.text).to_string();
    let root = session.root_for(&path);
    let serial = session.next_text();
    session.docs.insert(
        uri.to_string(),
        Document {
            language,
            text,
            version: Some(item.version),
            root,
            serial,
        },
    );
    session.docs_changed();
    document_changed(session, uri, language, root);
    session.opened(uri);
}

fn did_change(session: &mut Session, params: lsp::DidChangeTextDocumentParams) {
    let uri = params.text_document.uri.as_str().to_string();
    let version = params.text_document.version;
    let known = session
        .docs
        .get(&uri)
        .map(|d| (d.language, d.version, d.root));
    let (language, root) = match known {
        Some((_, Some(current), _)) if version <= current => {
            // An edit older than the text the server has (P2.6).
            session.log_warning(&format!(
                "ignoring version {version} of {uri}: version {current} is applied"
            ));
            return;
        }
        Some((language, _, root)) => (language, root),
        // A document never opened is read only when it is not YAML (whose
        // kind its text decides at didOpen).
        None => match session
            .language_for(&uri, None)
            .filter(|l| *l != LanguageId::TideYaml)
        {
            Some(language) => (language, session.root_for(&uri_to_path(&uri))),
            None => return,
        },
    };
    if known.is_none()
        && params
            .content_changes
            .first()
            .is_none_or(|c| c.range.is_some())
    {
        // An edit of a range in a text the server does not hold (refused as
        // too large, #2713, or never opened) has no text to apply to: it is
        // not applied to an empty one. The next full-text change or `didOpen`
        // gives the server the document again.
        session.log_warning(&format!(
            "ignoring an incremental change of {uri}: the server does not hold the document"
        ));
        return;
    }
    // The document's text is edited in place, not copied (#1943): it is
    // replaced below whatever the edits are.
    let current = session
        .docs
        .get_mut(&uri)
        .map(|d| std::mem::take(&mut d.text))
        .unwrap_or_default();
    let mut text = apply_content_changes(current, params.content_changes);
    if let Some(error) = session.refuses_text(text.len()) {
        // The text was taken out of the document: close it, so nothing is
        // read from a stale or an oversize buffer (#2713).
        session.refuse_text(&uri, "cannot apply the change to", error);
        did_close(
            session,
            lsp::DidCloseTextDocumentParams {
                text_document: lsp::TextDocumentIdentifier {
                    uri: params.text_document.uri,
                },
            },
        );
        return;
    }
    if text.starts_with('\u{feff}') {
        text.drain(..'\u{feff}'.len_utf8());
    }
    let serial = session.next_text();
    session.docs.insert(
        uri.clone(),
        Document {
            language,
            text,
            version: Some(version),
            root,
            serial,
        },
    );
    if known.is_none() {
        session.docs_changed();
    }
    document_changed(session, &uri, language, root);
}

fn did_close(session: &mut Session, params: lsp::DidCloseTextDocumentParams) {
    let uri = params.text_document.uri.as_str();
    let Some(closed) = session.docs.remove(uri) else {
        return;
    };
    session.docs_changed();
    session.forget_analysis(uri);
    if closed.language == LanguageId::TideYaml {
        session.touch_object();
    } else {
        session.touch();
    }
    if closed.language == LanguageId::TideYaml {
        // The file on disk is the object again, as last saved.
        let path = uri_to_path(uri);
        let own = session.object_root(&path);
        if let Some(root) = own {
            session.roots[root].refresh_object(&path);
        }
        moved_objects_changed(session, &path, own);
        session.invalidate_index(closed.root);
        // Another document may reference the one closed.
        session.mark_open();
    }
    session.mark(uri);
    if Session::is_visibility(uri) {
        // Back to the file on disk (unsaved edits are dropped).
        if let Some(r) = closed.root.and_then(|i| session.roots.get_mut(i)) {
            r.visibility = None;
        }
        session.reactivate();
        session.mark_all();
    } else if closed.language == LanguageId::Config {
        // The others read the file on disk again.
        session.mark_all();
    }
}

/// Publish what an opened or edited document changes. `visibility.toml`
/// declares datasets every open document is checked against, one
/// configuration file changes what another may say (a `deployment.toml`
/// status names what `sharing.toml` may share), and a Tide object can be
/// referenced by the others, so those re-check every open document. Anything
/// else re-checks itself.
fn document_changed(session: &mut Session, uri: &str, language: LanguageId, root: Option<usize>) {
    if language == LanguageId::TideYaml {
        session.touch_object();
    } else {
        session.touch();
    }
    session.mark(uri);
    if language == LanguageId::TideYaml {
        session.invalidate_index(root);
        session.mark_open();
    }
    if Session::is_visibility(uri) {
        let text = session.docs.get(uri).map(|d| d.text.clone());
        let parses = text
            .as_deref()
            .is_none_or(|t| opentide_analysis::check_visibility(t).is_ok());
        if let Some(r) = root.and_then(|i| session.roots.get_mut(i)) {
            r.visibility = text;
        }
        if parses {
            session.reactivate();
            session.mark_all();
        } else {
            // Mid-edit text keeps the declarations in use: only the
            // configuration documents (`visibility.toml` among them) change.
            mark_configuration(session);
        }
    } else if language == LanguageId::Config {
        // A configuration buffer changes what validate reports on objects.
        session.mark_all();
    }
}

/// Re-check the open configuration documents only: a configuration file
/// that does not parse yet changes what the others may say, not the
/// settings the other documents are checked under.
fn mark_configuration(session: &Session) {
    let config: Vec<String> = session
        .docs
        .iter()
        .filter(|(_, d)| d.language == LanguageId::Config)
        .map(|(u, _)| u.clone())
        .collect();
    for uri in config {
        session.mark(&uri);
    }
}

/// The text after the editor's changes, in order (`didChange`): a change with
/// a range replaces it, one without replaces the whole text. Proved
/// (`crate::edit`, #2634): the result is the editor's text for every text and
/// every sequence of changes, and no position can fall off a char boundary,
/// since the edit counts chars and never slices bytes.
fn apply_content_changes(
    text: impl Into<String>,
    changes: impl IntoIterator<Item = lsp::TextDocumentContentChangeEvent>,
) -> String {
    let position = |p: lsp::Position| crate::edit::Pos {
        line: p.line,
        character: p.character,
    };
    let changes: Vec<crate::edit::Change> = changes
        .into_iter()
        .map(|change| crate::edit::Change {
            range: change.range.map(|r| (position(r.start), position(r.end))),
            text: change.text,
        })
        .collect();
    crate::edit::apply_changes(text.into(), &changes)
}

/// Read again the files a watcher reports: an object file re-indexes its
/// root, and so does a folder under `objects/` that is or was one of
/// objects; `visibility.toml` (unless open) or a configuration file
/// re-checks every open document.
fn watched_files_changed(session: &mut Session, params: lsp::DidChangeWatchedFilesParams) {
    let mut everything = false;
    for change in &params.changes {
        let uri = change.uri.as_str();
        let path = uri_to_path(uri);
        let normalized = path.replace('\\', "/");
        let own = session
            .object_root(&path)
            .or_else(|| session.folder_root(&path));
        // Whatever else the path is, and to every root that reads it: the
        // `objects/` of one root can be a folder another one names.
        everything |= moved_objects_changed(session, &path, own);
        if let Some(root) = session.object_root(&path) {
            if session.docs.contains_key(uri) {
                // The open document's text is the buffer, but the disk
                // decides which file its path names: it became a link, was
                // pointed elsewhere, or is a file again, and the buffer is
                // then another file's text (#2267). Any other event for it
                // (a save) changes nothing the workspace reads.
                let another = session.roots[root]
                    .checks
                    .borrow()
                    .documents_naming_another_file(Path::new(&path));
                if !another.is_empty() {
                    session.roots[root]
                        .checks
                        .borrow_mut()
                        .changed(another.iter().cloned());
                }
                // A link to the open file is no open document, and is read
                // from the disk (#2315): what it holds, or which file it
                // leads to, may be another after the event.
                let links = session.roots[root].refresh_links_to(&path, &|name| {
                    session.open_at(&crate::session::path_key(name)).is_some()
                });
                if !another.is_empty() || links {
                    session.touch_object();
                    everything = true;
                }
            } else {
                session.roots[root].refresh_object(&path);
                session.touch_object();
                everything = true;
            }
        } else if let Some(root) = session.folder_root(&path) {
            if session.roots[root].refresh_folder(&path) {
                session.touch();
                everything = true;
            }
        } else if let Some(index) = session.visibility_root(&path) {
            // A root's own `visibility.toml` (a parent's, layered in from
            // above, is a configuration file like any other: below).
            session.roots[index]
                .checks
                .borrow_mut()
                .changed([PathBuf::from(&path)]);
            // While the file is open the editor's buffer is the truth.
            if session.roots[index].visibility.is_none() {
                session.reactivate();
                everything = true;
            }
            // A root nested below this one layers this folder in: its
            // configuration reads the file too.
            if layered_roots_changed(session, &path, &[index]) {
                everything = true;
            }
        } else if let Some(scoped) = session.scoped_roots(&path) {
            // A folder `paths.toml` moved the objects to, or one layered in
            // from outside the root.
            let mut notified = Vec::new();
            for (root, kind) in scoped {
                session.roots[root]
                    .checks
                    .borrow_mut()
                    .changed([PathBuf::from(&path)]);
                notified.push(root);
                match kind {
                    ScopeKind::Objects => {
                        session.touch_object();
                    }
                    ScopeKind::Configuration => {
                        // The Falco entries and the Sysdig tenants it names
                        // are configuration.
                        session.roots[root].drop_falco();
                        session.roots[root].drop_splunk();
                        session.touch();
                    }
                }
            }
            // A folder that is one root's layer can be another root's own
            // configuration folder (nested roots): that root, and no other,
            // is told too.
            if let Some(owner) = session.own_configuration_root(&path) {
                if !notified.contains(&owner) {
                    session.roots[owner]
                        .checks
                        .borrow_mut()
                        .changed([PathBuf::from(&path)]);
                }
                session.touch();
            }
            everything = true;
        } else if is_falco_state(&normalized) {
            falco_state_changed(session, &path);
            everything = true;
        } else if crate::checks::is_state_shard(&normalized) {
            // Only `validate` reads a deployment state shard: the findings
            // it keeps are out of date, no analysis is.
            if let Some(root) = session.root_for(&path).and_then(|i| session.roots.get(i)) {
                root.checks.borrow_mut().changed([PathBuf::from(&path)]);
            }
            session.touch_object();
            everything = true;
        } else if normalized.contains(".opentide/configurations/") {
            configuration_changed(session, &path);
            everything = true;
        } else if is_splunk_snapshot(&normalized) || is_sysdig_snapshot(&normalized) {
            snapshot_changed(session, &path, is_sysdig_snapshot(&normalized));
            everything = true;
        }
    }
    if everything {
        session.mark_all();
    }
}

/// A tenant's snapshot changed. Every open Splunk rule's calls resolve
/// against the Splunk snapshots (splunk-macros-1.0); every open Sysdig rule
/// reads the Sysdig ones: its analysis is out of date
/// ([`Session::sysdig_policies`] reads them again), and its names resolve
/// against them (#3493). `.opentide/catalogs` itself holds both.
fn snapshot_changed(session: &Session, path: &str, sysdig: bool) {
    if let Some(root) = session.root_for(path).and_then(|i| session.roots.get(i)) {
        if sysdig {
            root.drop_sysdig();
            // The exclusions of a tuning compile by the source its snapshot
            // gives the rule.
            root.checks.borrow_mut().changed([PathBuf::from(path)]);
        }
        root.drop_splunk();
    }
    session.touch();
}

/// A tenant's Falco state file changed: the ids deploy recorded say which
/// appends of a snapshot are the file's already, so every open Sysdig rule's
/// names resolve against them again.
fn falco_state_changed(session: &Session, path: &str) {
    if let Some(root) = session.root_for(path).and_then(|i| session.roots.get(i)) {
        root.drop_sysdig();
        root.drop_falco();
    }
    session.touch();
}

/// Whether `path` (with `/` separators) is a tenant's Falco state file or the
/// folder holding them (`.opentide/states/sysdig-falco/`).
fn is_falco_state(path: &str) -> bool {
    path.ends_with("/.opentide/states/sysdig-falco")
        || path.contains("/.opentide/states/sysdig-falco/")
}

/// Whether `path` (with `/` separators) is a Splunk tenant's snapshot or
/// the folder holding them (`.opentide/catalogs/splunk/`).
fn is_splunk_snapshot(path: &str) -> bool {
    path.ends_with("/.opentide/catalogs/splunk") || path.contains("/.opentide/catalogs/splunk/")
}

/// Whether `path` (with `/` separators) is a Sysdig tenant's snapshot or a
/// folder holding them: anything under `.opentide/catalogs/sysdig/`, or one
/// of the two folders above it.
fn is_sysdig_snapshot(path: &str) -> bool {
    path.ends_with("/.opentide/catalogs")
        || path.ends_with("/.opentide/catalogs/sysdig")
        || path.contains("/.opentide/catalogs/sysdig/")
}

/// The roots other than `skip` that read the object file or folder at `path`
/// in a folder their `paths.toml` names read it again. Whether there were any.
fn moved_objects_changed(session: &Session, path: &str, skip: Option<usize>) -> bool {
    let mut any = false;
    for (index, root) in session.roots.iter().enumerate() {
        if Some(index) != skip
            && let Some(name) = root.moved_name(path)
        {
            root.checks.borrow_mut().changed([PathBuf::from(path)]);
            root.refresh_moved(&name);
            any = true;
        }
    }
    if any {
        session.touch_object();
    }
    any
}

/// The roots other than `skip` that layer the folder holding the file at
/// `path` in from above are told it changed. Whether there were any.
fn layered_roots_changed(session: &Session, path: &str, skip: &[usize]) -> bool {
    let mut any = false;
    for (root, kind) in session.scoped_roots(path).unwrap_or_default() {
        if kind == ScopeKind::Configuration && !skip.contains(&root) {
            session.roots[root]
                .checks
                .borrow_mut()
                .changed([PathBuf::from(path)]);
            session.touch();
            any = true;
        }
    }
    any
}

/// A configuration file changed: the workspace of the root it belongs to
/// resolves its configuration again.
fn configuration_changed(session: &Session, path: &str) {
    session.touch();
    if let Some(root) = session.root_for(path).and_then(|i| session.roots.get(i)) {
        // The Falco entries are `sysdig.toml`'s, and so are the configured
        // Sysdig tenants a rule that names none reaches.
        root.drop_falco();
        // The Splunk macros are `splunk.toml`'s, with its tenants' apps.
        root.drop_splunk();
        root.checks.borrow_mut().changed([PathBuf::from(path)]);
    }
}

/// `opentide/didChangeWorkspace`: merge the change into the supplied
/// workspace, and when it changed something, re-index and re-check.
fn supplied_workspace_changed(session: &mut Session, params: Value) {
    if !params.is_object() {
        session.log_warning("invalid params for opentide/didChangeWorkspace: not an object");
        return;
    }
    if session.supplied.apply(&params) {
        session.supplied_changed();
    }
}

fn workspace_folders_changed(session: &mut Session, params: lsp::DidChangeWorkspaceFoldersParams) {
    let removed: Vec<PathBuf> = params
        .event
        .removed
        .iter()
        .map(|f| PathBuf::from(uri_to_path(f.uri.as_str())))
        .collect();
    let mut folders: Vec<PathBuf> = session.roots[..session.folders]
        .iter()
        .map(|r: &Root| r.path.clone())
        .filter(|p| !removed.contains(p))
        .collect();
    for added in &params.event.added {
        let path = PathBuf::from(uri_to_path(added.uri.as_str()));
        if !folders.contains(&path) {
            folders.push(path);
        }
    }
    session.set_folders(folders);
}

// ---------------------------------------------------------------------------
// Conversions.

/// The byte offset of an editor position: its column counts UTF-16 units,
/// and the offset always falls on a character boundary. A column past the
/// end of its line clamps to the line's end.
fn offset(text: &str, position: lsp::Position) -> usize {
    opentide_core::position_to_offset(text, Position::new(position.line, position.character))
}

fn lsp_position(position: Position) -> lsp::Position {
    lsp::Position::new(position.line, position.character)
}

pub(crate) fn lsp_range(range: Range) -> lsp::Range {
    lsp::Range::new(lsp_position(range.start), lsp_position(range.end))
}

fn span_range(text: &str, span: ByteSpan) -> lsp::Range {
    lsp_range(span_to_range(text, span))
}

pub(crate) fn file_uri(path: &str) -> Option<lsp::Uri> {
    path_to_uri(path).parse().ok()
}

/// Markdown, or the same text as plain text for a client that renders no
/// Markdown (P2.6).
fn markup(plain: bool, value: String) -> lsp::MarkupContent {
    if plain {
        lsp::MarkupContent {
            kind: lsp::MarkupKind::PlainText,
            value: plain_text(&value),
        }
    } else {
        lsp::MarkupContent {
            kind: lsp::MarkupKind::Markdown,
            value,
        }
    }
}

/// Markdown read as text (`opentide_core::markdown`): its lines kept, a
/// link as `text (url)`, as SARIF's `help.text` reads.
fn plain_text(markdown: &str) -> String {
    use opentide_core::markdown::{Lines, Links, Options, to_text};
    to_text(
        markdown,
        Options {
            links: Links::TextAndUrl,
            lines: Lines::Keep,
        },
    )
}

/// The open document a position names, with the byte offset of the position.
fn at<'a>(
    session: &'a Session,
    params: &lsp::TextDocumentPositionParams,
) -> Option<(&'a str, &'a Document, usize)> {
    let (uri, doc) = session
        .docs
        .get_key_value(params.text_document.uri.as_str())?;
    Some((uri.as_str(), doc, offset(&doc.text, params.position)))
}

// ---------------------------------------------------------------------------
// Diagnostics.

/// One engine diagnostic as LSP sends it, pushed or pulled alike. The
/// optional parts follow what the client said it reads (P2.3).
// unproved(pending #5284)
fn lsp_diagnostic(
    session: &Session,
    root: Option<usize>,
    path: &str,
    d: &opentide_core::Diagnostic,
) -> lsp::Diagnostic {
    let caps = &session.caps;
    let tags = (caps.deprecated_tag && is_deprecation(&d.code))
        .then(|| vec![lsp::DiagnosticTag::DEPRECATED])
        .or_else(|| {
            (caps.unnecessary_tag && d.code == codes::EXCLUSION_EXPIRED)
                .then(|| vec![lsp::DiagnosticTag::UNNECESSARY])
        });
    let code_description = caps
        .code_description
        .then(|| {
            opentide_schema::configuration::pages::address(&d.code)
                .unwrap_or_else(|| format!("{DIAGNOSTICS_DOCS}#{}", d.code))
                .parse()
                .ok()
        })
        .flatten()
        .map(|href| lsp::CodeDescription { href });
    let related_information = caps
        .related_information
        .then(|| match d.code.as_str() {
            codes::DUPLICATE_ID => duplicates(session, root, path, d),
            codes::EXCLUSION_QUERY
            | codes::EXCLUSION_OPERATOR_UNSUPPORTED
            | codes::EXCLUSION_FIELD
            | codes::EXCLUSION_INVALID => session.exclusion_related(root, path, d),
            codes::EXCLUSION_ADDS_ALERTS => session.refusing_form_related(root, path, d),
            _ => Vec::new(),
        })
        .filter(|related| !related.is_empty());
    lsp::Diagnostic {
        range: lsp_range(d.range),
        severity: Some(match d.severity {
            opentide_core::Severity::Error => lsp::DiagnosticSeverity::ERROR,
            opentide_core::Severity::Warning => lsp::DiagnosticSeverity::WARNING,
            opentide_core::Severity::Information => lsp::DiagnosticSeverity::INFORMATION,
            opentide_core::Severity::Hint => lsp::DiagnosticSeverity::HINT,
        }),
        code: Some(lsp::NumberOrString::String(d.code.clone())),
        code_description,
        source: Some("opentide".into()),
        message: d.message.clone(),
        related_information,
        tags,
        data: Some(finding_data(d)),
    }
}

/// What the server reads back from a finding a client returns
/// ([`Finding::from_client`]). `undeclared` is there only for a dataset the
/// workspace does not declare.
fn finding_data(d: &opentide_core::Diagnostic) -> Value {
    let mut data = json!({ "field_path": d.field_path, "suggestion": d.suggestion });
    if let Some(undeclared) = &d.undeclared {
        data["undeclared"] = json!(undeclared);
    }
    data
}

/// Whether an editor strikes through what a finding covers.
fn is_deprecation(code: &str) -> bool {
    codes::marks_deprecated(code)
        || code == opentide_schema::configuration::codes::HARFANGLAB_SOURCE_ID_DEPRECATED
}

/// The other files that carry a duplicated UUID, each at its UUID.
fn duplicates(
    session: &Session,
    root: Option<usize>,
    path: &str,
    d: &opentide_core::Diagnostic,
) -> Vec<lsp::DiagnosticRelatedInformation> {
    // The UUID used twice is the finding's object: the file's own, or a
    // signal's.
    let Some(uuid) = d.object_uuid.as_deref() else {
        return Vec::new();
    };
    let host = session.host(root);
    let own = crate::session::path_key(path);
    workspace_index(&host)
        .iter()
        .filter(|o| {
            // The UUID the object claims, or the identifier it is indexed under: either is
            // what a duplicate shares.
            (opentide_core::ids::same_case(&o.uuid, uuid)
                || o.identifier
                    .as_deref()
                    .is_some_and(|id| opentide_core::ids::same_case(id, uuid)))
                && crate::session::path_key(&o.path) != own
        })
        .filter_map(|o| {
            let range = host
                .with_text(&o.path, |text| {
                    opentide_analysis::tide::uuid_span(text, uuid)
                        .map(|span| span_range(text, span))
                })
                .flatten()?;
            Some(lsp::DiagnosticRelatedInformation {
                location: lsp::Location {
                    uri: file_uri(&o.path)?,
                    range,
                },
                message: format!("{} {} also has this UUID", o.object_type, o.name),
            })
        })
        .collect()
}

/// An open document's diagnostics, from its cached analysis.
pub(crate) fn diagnostics_for(session: &Session, uri: &str) -> Vec<lsp::Diagnostic> {
    let Some(analysis) = session.analysis(uri) else {
        // A deployment state shard is no document the server reads, but a
        // client that pulls it open is shown what the workspace pull shows.
        let path = uri_to_path(uri);
        return session
            .shard_diagnostics(&path)
            .map(|found| {
                let root = session.root_for(&path);
                found
                    .iter()
                    .map(|d| lsp_diagnostic(session, root, &path, d))
                    .collect()
            })
            .unwrap_or_default();
    };
    let root = session.docs.get(uri).and_then(|d| d.root);
    let path = uri_to_path(uri);
    analysis
        .diagnostics
        .iter()
        .map(|d| lsp_diagnostic(session, root, &path, d))
        .collect()
}

/// A report's id: the same diagnostics give the same id, so a client that
/// pulls again gets `unchanged`.
fn result_id(items: &[lsp::Diagnostic]) -> String {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    serde_json::to_string(items)
        .unwrap_or_default()
        .hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

/// A document's pulled diagnostics: an open document's, from its analysis; a
/// deployment state shard's; and a file the editor has not opened (a pull
/// that overtook its `didOpen`, as a client's replay of its open documents
/// does) as the pull of the workspace reports it, from the file on disk.
/// What the server cannot answer (a file under no folder of the workspace, or
/// one the workspace does not hold) is refused, for the client to ask again
/// (once: see [`Session::retrigger_once`]): an empty report is one the client
/// keeps, and shows no finding until the document is edited.
fn pulled_diagnostics(
    session: &Session,
    uri: &str,
) -> Result<(Vec<lsp::Diagnostic>, Option<String>), String> {
    let path = uri_to_path(uri);
    if session.docs.contains_key(uri) || session.shard_diagnostics(&path).is_some() {
        return Ok((diagnostics_for(session, uri), None));
    }
    let key = crate::session::path_key(&path);
    let open: BTreeSet<String> = session
        .docs
        .keys()
        .map(|open| crate::session::path_key(&uri_to_path(open)))
        .collect();
    let Some(root) = session
        .root_containing(&path)
        .filter(|_| !open.contains(&key))
    else {
        return Err(format!(
            "{uri} is not open and is under no workspace folder: ask again once it is"
        ));
    };
    let host = session.host(Some(root));
    let build = |path: &str, diagnostics: Vec<opentide_core::Diagnostic>| {
        let found: Vec<lsp::Diagnostic> = diagnostics
            .iter()
            .map(|d| lsp_diagnostic(session, Some(root), path, d))
            .collect();
        let id = result_id(&found);
        Some(Arc::new((file_uri(path)?, id, found)))
    };
    let mut entries = session.closed_entries(root, &open, &host, &build, Some(&key), &mut |_| {});
    entries.extend(session.closed_falco_entries(root, &open, &build, Some(&key)));
    let Some(entry) = entries.first() else {
        return Err(format!(
            "{uri} is not open and is no object file the workspace holds (yet): ask again"
        ));
    };
    let (_, id, found) = &**entry;
    Ok((found.clone(), Some(id.clone())))
}

fn handle_pull_diagnostics(
    session: &mut Session,
    params: lsp::DocumentDiagnosticParams,
) -> Result<lsp::DocumentDiagnosticReportResult, String> {
    let uri = params.text_document.uri.as_str();
    let answer = pulled_diagnostics(session, uri);
    if !session.docs.contains_key(uri) && session.shard_diagnostics(&uri_to_path(uri)).is_none() {
        // Answered (or refused) without the text the document is opened with:
        // its `didOpen` is to have the client pull it again.
        session.pulled_unopened(uri);
    }
    let (items, kept_id) = match answer {
        Ok(found) => found,
        // Refused once already since it was last opened: a client retriggers
        // at once and again for as long as it is refused (`vscode-languageclient`
        // reschedules the pull with no delay), and a document that never opens
        // (another YAML, which `didOpen` leaves alone) would be a loop. It is
        // answered, with nothing to say; the `didOpen` that may still come asks
        // the client to pull again.
        Err(message) => {
            if session.retrigger_once(uri) {
                return Err(message);
            }
            (Vec::new(), None)
        }
    };
    let id = kept_id.unwrap_or_else(|| result_id(&items));
    let report = if params.previous_result_id.as_deref() == Some(id.as_str()) {
        lsp::DocumentDiagnosticReport::Unchanged(lsp::RelatedUnchangedDocumentDiagnosticReport {
            related_documents: None,
            unchanged_document_diagnostic_report: lsp::UnchangedDocumentDiagnosticReport {
                result_id: id,
            },
        })
    } else {
        lsp::DocumentDiagnosticReport::Full(lsp::RelatedFullDocumentDiagnosticReport {
            related_documents: None,
            full_document_diagnostic_report: lsp::FullDocumentDiagnosticReport {
                result_id: Some(id),
                items,
            },
        })
    };
    Ok(lsp::DocumentDiagnosticReportResult::Report(report))
}

/// The object files no editor has open, with what their analysis finds:
/// a `duplicate_id` or `invalid_ref` in a file nobody opened (P3.6). With
/// `parts`, the reports of the files that are ready are sent as the others are
/// made, [`PART`] at a time; LSP then wants the answer itself empty, so what
/// is left goes in a last part.
fn handle_workspace_diagnostics(
    session: &mut Session,
    params: WorkspacePullParams,
    mut parts: Option<&mut PullParts<'_>>,
) -> lsp::WorkspaceDiagnosticReportResult {
    let ids = params.previous_result_ids.into_iter();
    let mut previous = PreviousIds::new(ids.map(|p| (p.uri, p.value)).collect());
    // A pull that has done nothing yet gives way to a message already sent
    // (#2502), before it reads the disk or checks a file.
    if session.should_yield_at_start() {
        return lsp::WorkspaceDiagnosticReportResult::Report(lsp::WorkspaceDiagnosticReport {
            items: Vec::new(),
        });
    }
    // `host` first: it reads the disk again for a client that does not watch
    // it, and installs the catalogs, either of which moves the state key.
    for root in 0..session.roots.len() {
        let _span = crate::timing::Span::new("workspace/diagnostic: host");
        let _ = session.host(Some(root));
    }
    // A pull that yields to the messages behind it is answered later
    // (`protocol::Driver::answer_deferred`): this answer is not sent.
    let unsent = || {
        lsp::WorkspaceDiagnosticReportResult::Report(lsp::WorkspaceDiagnosticReport {
            items: Vec::new(),
        })
    };
    if session.should_yield() {
        return unsent();
    }
    let key = session.state_key();
    // A client that does not watch files is told nothing of what changes on
    // disk (the configuration is resolved again with each batch, and no
    // counter moves for it): nothing is kept for it, and each pull reads the
    // disk as it did before reports were kept.
    let keeps = session.caps.watch_files;
    let cached = session
        .workspace_report
        .borrow()
        .as_ref()
        .filter(|(at, _)| keeps && *at == key)
        .map(|(_, entries)| Arc::clone(entries));
    let entries = match cached {
        Some(entries) => {
            session
                .workspace_report_hits
                .set(session.workspace_report_hits.get() + 1);
            entries
        }
        None => {
            let mut ready = Vec::new();
            let entries = Arc::new(workspace_report(session, &mut |entries| {
                if let Some(parts) = parts.as_deref_mut().filter(|parts| parts.wanted()) {
                    send_ready(parts, &previous, &mut ready, entries);
                }
            }));
            if session.has_yielded() {
                // Part of the files: nothing is kept of the report itself.
                return unsent();
            }
            if keeps {
                *session.workspace_report.borrow_mut() = Some((key, Arc::clone(&entries)));
            }
            entries
        }
    };
    // What the parts said stands for what the client held: a file they
    // reported is left out, unless it is another report now.
    let sent = parts.as_ref().map(|parts| parts.sent.clone());
    let sent = sent.unwrap_or_default();
    let said = sent.iter().map(|(uri, id)| (uri.clone(), id.clone()));
    previous.by_uri.extend(said);
    let mut items: Vec<lsp::WorkspaceDocumentDiagnosticReport> = entries
        .iter()
        .filter(|entry| sent.get(entry.0.as_str()) != Some(&entry.1))
        .map(|entry| {
            let (uri, id, _) = &**entry;
            if previous.get(uri.as_str()) == Some(id) {
                lsp::WorkspaceDocumentDiagnosticReport::Unchanged(
                    lsp::WorkspaceUnchangedDocumentDiagnosticReport {
                        uri: uri.clone(),
                        version: None,
                        unchanged_document_diagnostic_report:
                            lsp::UnchangedDocumentDiagnosticReport {
                                result_id: id.clone(),
                            },
                    },
                )
            } else {
                full_report(entry)
            }
        })
        .collect();
    items.extend(cleared(session, &previous.by_uri, &entries));
    if let Some(parts) = parts {
        if !sent.is_empty() {
            if !items.is_empty() {
                parts.send(items, []);
            }
            return unsent();
        }
        parts.nothing_new = items
            .iter()
            .all(|item| matches!(item, lsp::WorkspaceDocumentDiagnosticReport::Unchanged(_)));
    }
    lsp::WorkspaceDiagnosticReportResult::Report(lsp::WorkspaceDiagnosticReport { items })
}

/// The id of the report the client holds of each file (`previousResultIds`).
struct PreviousIds {
    by_uri: HashMap<String, String>,
    /// The same by the file's path: a client may spell a URI another way than
    /// the server does (VS Code escapes a drive's `:`, and a `+`). Made when a
    /// file is not found as the server spells it.
    by_path: std::cell::OnceCell<HashMap<String, String>>,
}

impl PreviousIds {
    fn new(by_uri: HashMap<String, String>) -> Self {
        Self {
            by_uri,
            by_path: std::cell::OnceCell::new(),
        }
    }

    fn get(&self, uri: &str) -> Option<&String> {
        if self.by_uri.is_empty() {
            return None;
        }
        let key = |uri: &str| crate::session::path_key(&uri_to_path(uri));
        self.by_uri.get(uri).or_else(|| {
            let by_path = self.by_path.get_or_init(|| {
                let ids = self.by_uri.iter();
                ids.map(|(uri, id)| (key(uri), id.clone())).collect()
            });
            by_path.get(&key(uri))
        })
    }
}

/// How many files a part of a workspace pull's answer reports, but for the
/// last: enough that a
/// small workspace is answered at once, few enough that the first part of a
/// large one comes soon.
const PART: usize = 500;

/// Add to `ready` what `entries` tell a client that holds `previous` and what
/// `parts` sent, and send it once it makes a [`PART`].
fn send_ready(
    parts: &mut PullParts<'_>,
    previous: &PreviousIds,
    ready: &mut Vec<crate::session::ReportEntry>,
    entries: &[crate::session::ReportEntry],
) {
    ready.extend(
        entries
            .iter()
            .filter(|entry| {
                let uri = entry.0.as_str();
                parts.sent.get(uri).or_else(|| previous.get(uri)) != Some(&entry.1)
            })
            .cloned(),
    );
    if ready.len() >= PART {
        let reports = ready.iter().map(full_report).collect();
        let ids = ready
            .drain(..)
            .map(|entry| (entry.0.as_str().to_owned(), entry.1.clone()));
        parts.send(reports, ids);
    }
}

/// The whole report of a file.
fn full_report(entry: &crate::session::ReportEntry) -> lsp::WorkspaceDocumentDiagnosticReport {
    let (uri, id, found) = &**entry;
    lsp::WorkspaceDocumentDiagnosticReport::Full(lsp::WorkspaceFullDocumentDiagnosticReport {
        uri: uri.clone(),
        version: None,
        full_document_diagnostic_report: lsp::FullDocumentDiagnosticReport {
            result_id: Some(id.clone()),
            items: found.clone(),
        },
    })
}

/// An empty report for each closed file the client holds a report of
/// (`previousResultIds`) that this pull has no entry for: a deployment state
/// shard whose findings were fixed, or a file that is gone, moved, or no
/// longer an object (its UUID taken away, YAML that does not load, #1777). A
/// client keeps what a workspace pull reported on a file until a later pull
/// reports that file again (VS Code does), so leaving the file out would
/// leave its findings on screen.
fn cleared(
    session: &Session,
    previous: &HashMap<String, String>,
    entries: &[crate::session::ReportEntry],
) -> Vec<lsp::WorkspaceDocumentDiagnosticReport> {
    // Compared as paths: the client may spell a URI another way (VS Code
    // escapes a drive's `:`) than the server does.
    let key = |uri: &str| crate::session::path_key(&uri_to_path(uri));
    // A URI the entries spell as the client does is reported: only the rest
    // is compared as paths, which at 5,000 files was most of an unchanged
    // pull (#2502).
    let spelled: HashSet<&str> = entries.iter().map(|entry| entry.0.as_str()).collect();
    let reported: std::cell::OnceCell<HashSet<String>> = std::cell::OnceCell::new();
    let is_reported = |uri: &str| {
        spelled.contains(uri)
            || reported
                .get_or_init(|| entries.iter().map(|entry| key(entry.0.as_str())).collect())
                .contains(&key(uri))
    };
    let empty = result_id(&[]);
    let mut cleared: Vec<lsp::WorkspaceDocumentDiagnosticReport> = previous
        .iter()
        .filter(|(uri, id)| {
            **id != empty && !is_reported(uri) && !session.docs.contains_key(uri.as_str())
        })
        .filter_map(|(uri, _)| {
            Some(lsp::WorkspaceDocumentDiagnosticReport::Full(
                lsp::WorkspaceFullDocumentDiagnosticReport {
                    uri: uri.parse().ok()?,
                    version: None,
                    full_document_diagnostic_report: lsp::FullDocumentDiagnosticReport {
                        result_id: Some(empty.clone()),
                        items: Vec::new(),
                    },
                },
            ))
        })
        .collect();
    cleared.sort_by(|a, b| report_uri(a).cmp(report_uri(b)));
    cleared
}

fn report_uri(report: &lsp::WorkspaceDocumentDiagnosticReport) -> &str {
    match report {
        lsp::WorkspaceDocumentDiagnosticReport::Full(full) => full.uri.as_str(),
        lsp::WorkspaceDocumentDiagnosticReport::Unchanged(unchanged) => unchanged.uri.as_str(),
    }
}

/// What the pull reports for each closed object file, in the order of the
/// roots and their files: the workspace's findings and the engine's analysis,
/// as the client takes them. `ready` is given each file's as it is made, in
/// batches.
fn workspace_report(
    session: &Session,
    ready: &mut dyn FnMut(&[crate::session::ReportEntry]),
) -> Vec<crate::session::ReportEntry> {
    let mut open = BTreeSet::new();
    for uri in session.docs.keys() {
        let path = uri_to_path(uri);
        // A folder `paths.toml` names may hold the file by another name.
        let names = session
            .roots
            .iter()
            .filter_map(|root| root.moved_name(&path));
        open.extend(names.map(|name| crate::session::path_key(&name)));
        open.insert(crate::session::path_key(&path));
    }
    let mut entries = Vec::new();
    for root in 0..session.roots.len() {
        if session.has_yielded() {
            break;
        }
        // Each root's own catalogs and datasets are the ones installed while
        // its files are analysed.
        let host = session.host(Some(root));
        let build = |path: &str, diagnostics: Vec<opentide_core::Diagnostic>| {
            let uri = file_uri(path)?;
            let found: Vec<lsp::Diagnostic> = diagnostics
                .iter()
                .map(|d| lsp_diagnostic(session, Some(root), path, d))
                .collect();
            let id = result_id(&found);
            Some(Arc::new((uri, id, found)))
        };
        entries.extend(session.closed_entries(root, &open, &host, &build, None, ready));
        entries.extend(session.closed_falco_entries(root, &open, &build, None));
    }
    if session.roots.len() > 1 {
        // A file two roots hold (a folder inside another) is reported once, as
        // the last of them finds it: a client keeps the last report, and two
        // that differ would make the file new at every pull.
        let mut seen: HashSet<String> = HashSet::new();
        entries.reverse();
        entries.retain(|entry| seen.insert(entry.0.as_str().to_owned()));
        entries.reverse();
    }
    entries
}

// ---------------------------------------------------------------------------
// Hover, completion, signature help.

// unproved(pending #5284)
fn handle_hover(session: &mut Session, params: lsp::HoverParams) -> Option<lsp::Hover> {
    let position = params.text_document_position_params.position;
    let documented = documentation(session, &params.text_document_position_params);
    let lints = lint_pages(
        session,
        &params.text_document_position_params.text_document.uri,
        position,
    );
    let value = match (documented, lints) {
        (documented, None) => documented?,
        (None, Some(lints)) => lints,
        (Some(documented), Some(lints)) => {
            format!("{}\n\n---\n\n{lints}", documented.trim_end())
        }
    };
    Some(lsp::Hover {
        contents: lsp::HoverContents::Markup(markup(session.caps.plaintext_hover, value)),
        range: None,
    })
}

/// The page of each lint reported at `position`: the text `opentide explain`
/// prints.
// unproved(pending #5284)
fn lint_pages(session: &Session, uri: &lsp::Uri, position: lsp::Position) -> Option<String> {
    let mut codes: Vec<String> = Vec::new();
    for found in diagnostics_for(session, uri.as_str()) {
        if let Some(lsp::NumberOrString::String(code)) = found.code
            && found.range.start <= position
            && position <= found.range.end
            && !codes.contains(&code)
        {
            codes.push(code);
        }
    }
    let pages: Vec<String> = codes
        .iter()
        .filter_map(|code| opentide_schema::configuration::pages::markdown(code))
        .collect();
    (!pages.is_empty()).then(|| pages.join("\n---\n\n"))
}

/// What the editor knows of the word at a position.
// unproved(pending #5284)
fn documentation(session: &mut Session, place: &lsp::TextDocumentPositionParams) -> Option<String> {
    let (uri, doc, offset) = at(session, place)?;
    let path = uri_to_path(uri);
    let setup = (doc.language == LanguageId::Config
        && opentide_analysis::sysdig_setup::is_sysdig_configuration(&path))
    .then(|| {
        opentide_analysis::sysdig_setup::hover(
            &doc.text,
            offset,
            &session.sysdig_policies(doc.root),
        )
    })
    .flatten()
    .or_else(|| {
        crate::falco_config::is_falco_configuration(&path)
            .then(|| crate::falco_config::hover(&doc.text, offset))
            .flatten()
    })
    .or_else(|| {
        crate::splunk_config::is_splunk_configuration(&path)
            .then(|| crate::splunk_config::hover(&doc.text, offset))
            .flatten()
    });
    if let Some(value) = setup {
        Some(value)
    } else if doc.language == LanguageId::Config {
        configuration_hover(
            crate::models::configuration_schemas(),
            &uri_to_path(uri),
            &doc.text,
            offset,
        )
    } else {
        let host = session.host(doc.root);
        let documented = hover(&host, doc.language, &doc.text, offset);
        let reach = (doc.language == LanguageId::TideYaml)
            .then(|| crate::exclusions::reach_hover(&doc.text, offset))
            .flatten();
        match (documented, reach) {
            (documented, None) => documented,
            (None, Some(reach)) => Some(reach),
            (Some(documented), Some(reach)) => {
                Some(format!("{}\n\n{reach}", documented.trim_end()))
            }
        }
    }
}

/// The kind an editor shows for each kind of completion. No wildcard: a new
/// one does not compile until it has its own.
fn completion_kind(kind: CompletionKind) -> lsp::CompletionItemKind {
    use CompletionKind as K;
    match kind {
        K::Operator | K::Keyword | K::Command => lsp::CompletionItemKind::KEYWORD,
        K::Function | K::Plugin => lsp::CompletionItemKind::FUNCTION,
        K::Table | K::Type => lsp::CompletionItemKind::CLASS,
        K::Column | K::Property | K::Field => lsp::CompletionItemKind::FIELD,
        K::Variable => lsp::CompletionItemKind::VARIABLE,
        K::Constant => lsp::CompletionItemKind::CONSTANT,
        K::Macro => lsp::CompletionItemKind::TYPE_PARAMETER,
        K::Enum => lsp::CompletionItemKind::ENUM,
        K::Reference => lsp::CompletionItemKind::REFERENCE,
        K::Module => lsp::CompletionItemKind::MODULE,
        K::Value => lsp::CompletionItemKind::VALUE,
    }
}

/// What resolve needs to find an item's documentation again: the language,
/// and for a Tide value the schema and field it is a value of (P0.9).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
struct ItemData {
    language: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    schema: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    field_path: Option<String>,
}

/// The range a dotted completion replaces: from `word_start` to the caret,
/// both read from the text. The client's own column is not used: past the end
/// of its line it names no character, while `offset` is clamped to the line
/// (#2930). `offset` is the clamped caret, `word_start` at or before it.
/// Where the value being typed at the end of `before` starts: after the
/// last `[`, `{` or `,` of its line and the blanks after it (a flow list or
/// mapping), else after a block list's `- `, else at `word_start`. Where
/// that leaves a `key:` (`- reuse: 0000`, `{reuse: 0000`), the value starts
/// after the key and its blanks, and after an opening quote: the key and the
/// quote stay (a bare quoted value, with no key, is replaced with its quote).
fn value_start(before: &str, word_start: usize) -> usize {
    let line_start = before.rfind('\n').map_or(0, |at| at + 1);
    let line = crate::cut(before, line_start, before.len());
    let skip_blanks = |from: usize| {
        let rest = crate::cut(line, from, line.len());
        from + (rest.len() - rest.trim_start_matches([' ', '\t']).len())
    };
    let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
    let from = if let Some(at) = line.rfind(['[', '{', ',']) {
        skip_blanks(at + 1)
    } else if crate::cut(line, indent, line.len()).starts_with('-') {
        skip_blanks(indent + 1)
    } else {
        return word_start;
    };
    let mut start = from;
    let rest = crate::cut(line, from, line.len());
    if let Some(colon) = rest.find(':') {
        let key = crate::cut(rest, 0, colon);
        let after = crate::cut(rest, colon + 1, rest.len());
        let entry = !key.is_empty()
            && key
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
            && (after.is_empty() || after.starts_with([' ', '\t']));
        if entry {
            start = skip_blanks(from + colon + 1);
            // The quote a value is written in stays, as the key does: an item
            // that inserts its own text inserts the value alone.
            if crate::cut(line, start, line.len()).starts_with(['"', '\'']) {
                start += 1;
            }
        }
    }
    line_start + start
}

fn completion_edit_range(text: &str, word_start: usize, offset: usize) -> lsp::Range {
    span_range(text, ByteSpan::new(word_start, offset))
}

fn handle_completion(
    session: &mut Session,
    params: lsp::CompletionParams,
) -> Option<CompletionReply> {
    let (uri, doc, offset) = at(session, &params.text_document_position)?;
    let typed_space = params.context.as_ref().is_some_and(|c| {
        c.trigger_kind == lsp::CompletionTriggerKind::TRIGGER_CHARACTER
            && c.trigger_character.as_deref() == Some(" ")
    });
    // A space typed in YAML prose opens no list (P2.6); in a query inside a
    // rule it does, as in a query file: `| ` lists the operators.
    if typed_space
        && doc.language == LanguageId::TideYaml
        && opentide_analysis::tide::injection_at_offset(&doc.text, offset).is_none()
    {
        return None;
    }
    if doc.language == LanguageId::TideYaml
        && let Some(choices) = session.exclusion_field_choices(uri, &doc.text, offset)
    {
        let range = completion_edit_range(&doc.text, choices.start, offset);
        return Some(completion_reply(session, field_items(choices, range)));
    }
    // A dotted field label (`process.parent.name`) replaces the whole dotted
    // prefix already typed. Editors split words at `.`, so plain insertText
    // would append after `process.`.
    let before = crate::cut(&doc.text, 0, offset.min(doc.text.len()));
    let word_start = opentide_core::word_start(before, |c| {
        c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '@' | '-')
    });
    let dotted = crate::cut(before, word_start, before.len());
    let edit_range = completion_edit_range(&doc.text, word_start, offset);
    // An item with its own insert text replaces the item's whole value typed
    // so far: a policy searched by `Runtime det` or a non-ASCII name (#3453).
    let value_range = completion_edit_range(&doc.text, value_start(before, word_start), offset);
    let found = candidates(session, uri, doc, offset);
    let plain = session.caps.plaintext_completion;
    let items = found
        .into_iter()
        .map(|c| {
            // Any label that extends the typed word replaces the whole of
            // it: a client that splits words at `.` would otherwise filter
            // and insert after the last dot.
            // An item with its own insert text replaces the typed word too:
            // `10` typed for `Runtime · falco · 101` is a prefix of the id,
            // not of the label.
            let dotted_edit =
                (!dotted.is_empty() && c.label.starts_with(dotted)) || c.insert_text.is_some();
            let field = (c.kind == CompletionKind::Enum)
                .then(|| c.detail.as_deref()?.split_once(' '))
                .flatten();
            let data = ItemData {
                language: doc.language.as_str().into(),
                schema: field.map(|(schema, _)| schema.to_string()),
                field_path: field.map(|(_, path)| path.to_string()),
            };
            // A value of a Tide field is documented, and its detail made, from
            // the schema and field its `data` names (`completionItem/resolve`):
            // for a client that resolves them, the list holds labels, a few
            // hundred of them for the ATT&CK techniques.
            // Only where resolving gives back exactly what the list would
            // say: a value that is not a field of the Tide models (an ECS
            // value, a Bitdefender target, `configurations.elastic.type`,
            // whose documentation is made elsewhere) keeps its own.
            // A vocabulary value (an ATT&CK technique, an actor) is
            // documented from its vocabulary entry, whatever the list's own
            // documentation of it: the catalog keeps no docs for a list that
            // long, and resolve gives the entry's.
            let resolvable = session.caps.resolve_completion_documentation
                && field.is_some_and(|(schema, path)| {
                    opentide_highlight::tide_field_at(schema, path).is_some_and(|tide| {
                        opentide_analysis::tide::vocab_value(&tide, &c.label).is_some()
                            || own_documentation(schema, path, &c.label) == c.documentation
                    })
                });
            let detail_resolved = resolvable && session.caps.resolve_completion_detail;
            // An item that inserts other text than its label (a Sysdig
            // policy's id, #3453) says so.
            let new_text = c
                .insert_text
                .clone()
                .unwrap_or_else(|| insert_text(&c.label, c.label_detail.as_deref()));
            // A client that shows no `labelDetails` reads the name as the detail.
            let named_detail = c
                .label_detail
                .clone()
                .filter(|_| !session.caps.completion_label_details);
            let item = lsp::CompletionItem {
                kind: Some(completion_kind(c.kind)),
                detail: named_detail.or_else(|| c.detail.clone().filter(|_| !detail_resolved)),
                label_details: c
                    .label_detail
                    .clone()
                    .filter(|_| session.caps.completion_label_details)
                    .map(|name| lsp::CompletionItemLabelDetails {
                        detail: None,
                        description: Some(name),
                    }),
                documentation: c
                    .documentation
                    .filter(|_| !resolvable)
                    .map(|d| lsp::Documentation::MarkupContent(markup(plain, d))),
                insert_text: Some(new_text.clone()),
                // A value found by its name and aliases as well; a dotted
                // edit's label otherwise, which the client matches against
                // the whole dotted word.
                filter_text: c
                    .filter_text
                    .clone()
                    .or_else(|| dotted_edit.then(|| c.label.clone())),
                text_edit: dotted_edit.then_some(lsp::CompletionTextEdit::Edit(lsp::TextEdit {
                    range: if c.insert_text.is_some() {
                        value_range
                    } else {
                        edit_range
                    },
                    new_text,
                })),
                label: c.label,
                ..Default::default()
            };
            ListedItem {
                item,
                data: Some(data),
                text_edit_text: None,
            }
        })
        .collect();
    Some(completion_reply(session, items))
}

/// The items of an exclusion's `field` where the rule says which fields it
/// takes or has, each replacing the value typed so far (`range`).
fn field_items(choices: crate::exclusions::FieldChoices, range: lsp::Range) -> Vec<ListedItem> {
    choices
        .fields
        .into_iter()
        .map(|(label, new_text)| ListedItem {
            item: lsp::CompletionItem {
                kind: Some(completion_kind(CompletionKind::Field)),
                detail: Some(choices.detail.to_owned()),
                insert_text: Some(new_text.clone()),
                text_edit: Some(lsp::CompletionTextEdit::Edit(lsp::TextEdit {
                    range,
                    new_text,
                })),
                label,
                ..Default::default()
            },
            data: None,
            text_edit_text: None,
        })
        .collect()
}

/// The items completion offers at `offset`, before the editor's shaping:
/// `sysdig.toml`'s tenant policies from the snapshots (#3453), a
/// configuration file's keys and values, or the engine's.
fn candidates(
    session: &Session,
    uri: &str,
    doc: &Document,
    offset: usize,
) -> Vec<opentide_core::CompletionItem> {
    if doc.language != LanguageId::Config {
        let host = session.host(doc.root);
        return completions(&host, doc.language, &doc.text, offset);
    }
    let path = uri_to_path(uri);
    if opentide_analysis::sysdig_setup::is_sysdig_configuration(&path)
        && let Some(items) = opentide_analysis::sysdig_setup::completions(
            &doc.text,
            offset,
            &session.sysdig_policies(doc.root),
        )
    {
        return items;
    }
    if crate::falco_config::is_falco_configuration(&path)
        && let Some(items) = crate::falco_config::completions(&doc.text, offset)
    {
        return items;
    }
    configuration_completions(
        crate::models::configuration_schemas(),
        &path,
        &doc.text,
        offset,
    )
}

/// Whether a vocabulary value is inserted with its entry's name as a YAML
/// comment (`T1548 #Abuse Elevation Control Mechanism`), as the search
/// hints of the generated JSON schemas insert it. Off: a value is inserted
/// bare. The one place to switch it; [`insert_text`] reads it.
const INSERT_NAME_COMMENT: bool = false;

/// The text a completion inserts for `label`: the label, or with
/// [`INSERT_NAME_COMMENT`] a vocabulary value followed by its `name`.
fn insert_text(label: &str, name: Option<&str>) -> String {
    match name {
        Some(name) if INSERT_NAME_COMMENT && !name.is_empty() => format!("{label} #{name}"),
        _ => label.to_owned(),
    }
}

/// The items a completion offers, as the client takes them.
#[derive(Debug, Serialize, Deserialize)]
#[serde(untagged)]
enum CompletionReply {
    Items(Vec<ListedItem>),
    /// For a client that reads `itemDefaults`.
    #[serde(rename_all = "camelCase")]
    List {
        is_incomplete: bool,
        item_defaults: ItemDefaults,
        items: Vec<ListedItem>,
    },
}

/// What every item of a list says, said once.
#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct ItemDefaults {
    data: ItemData,
    edit_range: lsp::Range,
}

/// An item, with the members `lsp-types` has no field for or holds as a tree
/// of values.
#[derive(Debug, Serialize, Deserialize)]
struct ListedItem {
    #[serde(flatten)]
    item: lsp::CompletionItem,
    /// What `completionItem/resolve` reads.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    data: Option<ItemData>,
    /// The text the item inserts over the list's `editRange`, when that is
    /// not its label.
    #[serde(
        default,
        rename = "textEditText",
        skip_serializing_if = "Option::is_none"
    )]
    text_edit_text: Option<String>,
}

/// The list as the client takes it: an array of items, or, for a client that
/// reads `itemDefaults`, a list that says once what each item would say again
/// when they all say the same (the `data` that `completionItem/resolve` reads,
/// and the range every item replaces).
fn completion_reply(session: &Session, mut items: Vec<ListedItem>) -> CompletionReply {
    let range_of = |listed: &ListedItem| match &listed.item.text_edit {
        Some(lsp::CompletionTextEdit::Edit(edit)) => Some(edit.range),
        _ => None,
    };
    let shared = items
        .first()
        .filter(|_| session.caps.completion_item_defaults)
        .and_then(|first| {
            let range = range_of(first)?;
            items
                .iter()
                .all(|item| range_of(item) == Some(range) && item.data == first.data)
                .then(|| first.data.clone().map(|data| (range, data)))?
        });
    let Some((edit_range, data)) = shared else {
        return CompletionReply::Items(items);
    };
    for ListedItem {
        item,
        data,
        text_edit_text,
    } in &mut items
    {
        *data = None;
        item.insert_text = None;
        // The text an item inserts is its label unless it says otherwise.
        *text_edit_text = match item.text_edit.take() {
            Some(lsp::CompletionTextEdit::Edit(edit)) => Some(edit.new_text),
            _ => None,
        }
        .filter(|text| *text != item.label);
        if item.filter_text.as_ref() == Some(&item.label) {
            item.filter_text = None;
        }
    }
    CompletionReply::List {
        is_incomplete: false,
        item_defaults: ItemDefaults { data, edit_range },
        items,
    }
}

/// The client's item with documentation (and a detail) added: its edit and
/// filter text are left as they are (P0.9). A Tide value is documented from
/// the field its `data` names, not from the first field with that value.
fn handle_resolve(session: &mut Session, mut item: lsp::CompletionItem) -> lsp::CompletionItem {
    let data: ItemData = item
        .data
        .clone()
        .and_then(|d| serde_json::from_value(d).ok())
        .unwrap_or_default();
    // An item that names a field of the Tide models is documented from that
    // field's own documentation of the value and from no other field (a
    // value two fields share, `High`, is not documented as the other one's);
    // one that names no such field, a query language's item among them, is
    // left as the list made it.
    let named = data
        .schema
        .as_deref()
        .zip(data.field_path.as_deref())
        .filter(|(schema, path)| opentide_highlight::tide_field_at(schema, path).is_some());
    let resolved_documentation =
        named.and_then(|(schema, path)| own_documentation(schema, path, &item.label));
    // A vocabulary value's detail is its entry's name, as the list gives it
    // to a client that shows no `labelDetails`.
    let resolved_detail = named.map(|(schema, path)| {
        opentide_highlight::tide_field_at(schema, path)
            .and_then(|field| opentide_analysis::tide::vocab_value(&field, &item.label))
            .map(|entry| entry.name)
            .filter(|name| !name.is_empty())
            .map_or_else(|| format!("{schema} {path}"), str::to_owned)
    });
    if item.documentation.is_none()
        && let Some(docs) = resolved_documentation
    {
        item.documentation = Some(lsp::Documentation::MarkupContent(markup(
            session.caps.plaintext_completion,
            docs,
        )));
    }
    if item.detail.is_none() {
        item.detail = resolved_detail;
    }
    item
}

/// The documentation of the value `label` of the Tide field `path` of
/// `schema`, from that field alone (as the list makes it for the field's
/// values); `None` when there is no such field or it says nothing of the value.
fn own_documentation(schema: &str, path: &str, label: &str) -> Option<String> {
    let field = opentide_highlight::tide_field_at(schema, path)?;
    // A vocabulary value: its entry's name, identifier and description.
    if let Some(markdown) = opentide_analysis::tide::vocab_markdown(&field, label) {
        return Some(markdown.to_owned());
    }
    let index = field.enum_values.iter().position(|value| value == label)?;
    let doc = field.enum_docs.get(index).filter(|doc| !doc.is_empty())?;
    Some(format!("**{label}**\n\n{doc}"))
}

fn handle_signature_help(
    session: &mut Session,
    params: lsp::SignatureHelpParams,
) -> Option<lsp::SignatureHelp> {
    let (_, doc, offset) = at(session, &params.text_document_position_params)?;
    let host = session.host(doc.root);
    let help = signature_help(&host, doc.language, &doc.text, offset)?;
    Some(lsp::SignatureHelp {
        signatures: help
            .signatures
            .into_iter()
            .map(|s| lsp::SignatureInformation {
                label: s.label,
                documentation: s.documentation.map(lsp::Documentation::String),
                parameters: Some(
                    s.parameters
                        .into_iter()
                        .map(|p| lsp::ParameterInformation {
                            label: lsp::ParameterLabel::Simple(p.label),
                            documentation: p.documentation.map(lsp::Documentation::String),
                        })
                        .collect(),
                ),
                active_parameter: None,
            })
            .collect(),
        active_signature: Some(help.active_signature),
        active_parameter: Some(help.active_parameter),
    })
}

// ---------------------------------------------------------------------------
// Navigation.

/// The UUID under the cursor and its byte span in `text`, the cursor touching either end. A
/// column past the end of its line is on no UUID. The cursor's offset is converted once.
pub(crate) fn uuid_match_at(text: &str, position: lsp::Position) -> Option<(String, ByteSpan)> {
    let line = opentide_core::text::lines(text).nth(position.line as usize)?;
    if position.character as usize > line.encode_utf16().count() {
        return None;
    }
    let at = offset(text, position);
    opentide_core::ids::finder()
        .find_iter(text)
        .find(|m| m.start() <= at && at <= m.end())
        .map(|m| (m.as_str().to_string(), ByteSpan::new(m.start(), m.end())))
}

/// Where an object's UUID is in its file (the open buffer first), or its
/// first line.
fn object_location(host: &SessionHost<'_>, path: &str, uuid: &str) -> Option<lsp::Location> {
    let range = host
        .with_text(path, |source| {
            opentide_analysis::tide::uuid_span(source, uuid).map(|span| span_range(source, span))
        })
        .flatten()
        .unwrap_or_default();
    Some(lsp::Location {
        uri: file_uri(path)?,
        range,
    })
}

fn handle_definition(
    session: &mut Session,
    params: lsp::GotoDefinitionParams,
) -> Option<lsp::GotoDefinitionResponse> {
    let position = &params.text_document_position_params;
    let doc = session.docs.get(position.text_document.uri.as_str())?;
    if doc.language == LanguageId::TideYaml
        && let Some(location) = splunk_macro_location(session, doc, position.position)
    {
        return Some(lsp::GotoDefinitionResponse::Scalar(location));
    }
    let Some((uuid, found)) = uuid_match_at(&doc.text, position.position) else {
        // A YARA string or rule.
        let at = offset(&doc.text, position.position);
        let span = opentide_analysis::definition(doc.language, &doc.text, at)?;
        return Some(lsp::GotoDefinitionResponse::Scalar(lsp::Location {
            uri: position.text_document.uri.clone(),
            range: span_range(&doc.text, span),
        }));
    };
    // The UUID under the caret goes nowhere when it sits in a reference with more than the UUID
    // in it (blanks around it): `validate` finds no object there (RFC 0011).
    if !opentide_analysis::tide::ReferenceFields::of(&doc.text).is_whole(found, &uuid) {
        return None;
    }
    let host = session.host(doc.root);
    let workspace = workspace_index(&host);
    // The UUID goes to its first claim: an object, else a signal definition.
    let scope = host.signal_scope();
    let library = opentide_analysis::tide::SignalLibrary::scoped(&workspace, scope.as_ref());
    // A reference names a library signal first, else an object by the identifier `validate`
    // indexes it under, in any case.
    if let Some(signal) = library.signal(&uuid) {
        // The `uuid` line of its definition in the owner's file.
        return Some(lsp::GotoDefinitionResponse::Scalar(lsp::Location {
            uri: file_uri(&signal.owner.path)?,
            range: lsp_range(signal.uuid_range()?),
        }));
    }
    let object = library.object(&uuid)?;
    object_location(
        &host,
        &object.path,
        object.identifier.as_deref().unwrap_or(&object.uuid),
    )
    .map(lsp::GotoDefinitionResponse::Scalar)
}

/// Where the Splunk macro a rule's call at `position` resolves to is defined:
/// its entry's `name` in `platforms/splunk.toml`, as the editor holds the
/// file, else as it is on disk (splunk-macros-1.0).
fn splunk_macro_location(
    session: &Session,
    doc: &Document,
    position: lsp::Position,
) -> Option<lsp::Location> {
    let at = offset(&doc.text, position);
    let host = session.host(doc.root);
    let index = opentide_analysis::splunk_macro_entry(&host, &doc.text, at)?;
    let root = doc.root.and_then(|i| session.roots.get(i))?;
    let path = root.path.join(opentide_workspace::splunk_macros::FILE);
    let uri = file_uri(&path.display().to_string())?;
    let text = session
        .docs
        .get(uri.as_str())
        .map(|open| open.text.clone())
        .or_else(|| crate::session::read_text(&path).ok())?;
    let text = opentide_core::strip_bom(&text);
    let span = crate::splunk_config::entry_location(text, index)?;
    Some(lsp::Location {
        uri,
        range: span_range(text, ByteSpan::new(span.start, span.end)),
    })
}

/// The spans of the YARA string or rule at a position, in the document.
fn yara_references(
    doc: &Document,
    position: lsp::Position,
    with_definition: bool,
) -> Vec<ByteSpan> {
    let at = offset(&doc.text, position);
    opentide_analysis::references(doc.language, &doc.text, at, with_definition)
}

fn handle_references(
    session: &mut Session,
    params: lsp::ReferenceParams,
) -> Option<Vec<lsp::Location>> {
    let position = &params.text_document_position;
    let doc = session.docs.get(position.text_document.uri.as_str())?;
    let Some((uuid, found)) = uuid_match_at(&doc.text, position.position) else {
        let uri = &position.text_document.uri;
        let lines = LineIndex::new(&doc.text);
        return Some(
            yara_references(doc, position.position, params.context.include_declaration)
                .into_iter()
                .map(|span| lsp::Location {
                    uri: uri.clone(),
                    range: lsp_range(lines.range(span)),
                })
                .collect(),
        );
    };
    // A UUID inside a reference with more than the UUID in it names nothing (RFC 0011), so
    // nothing refers to it.
    if !opentide_analysis::tide::ReferenceFields::of(&doc.text).is_whole(found, &uuid) {
        return Some(Vec::new());
    }
    let host = session.host(doc.root);
    let workspace = workspace_index(&host);
    let scope = host.signal_scope();
    let library = opentide_analysis::tide::SignalLibrary::scoped(&workspace, scope.as_ref());
    if library.signal(&uuid).is_some() {
        // A signal: its definition (with the declaration), bindings,
        // parents and the rules' `detection_model`s, each where it is written.
        return Some(
            library
                .refs(&uuid, params.context.include_declaration)
                .into_iter()
                .filter_map(|(object, found)| {
                    Some(lsp::Location {
                        uri: file_uri(&object.path)?,
                        range: lsp_range(found.range),
                    })
                })
                .collect(),
        );
    }
    Some(
        opentide_analysis::tide::find_refs(&workspace, &uuid)
            .into_iter()
            .filter_map(|o| {
                // Where the object writes the UUID as a reference, not where it first spells it
                // (a description, a padded value).
                let range = host
                    .with_text(&o.path, |source| {
                        opentide_analysis::tide::ReferenceFields::of(source)
                            .first_named(source, &uuid)
                            .or_else(|| opentide_analysis::tide::uuid_span(source, &uuid))
                            .map(|span| span_range(source, span))
                    })
                    .flatten()?;
                Some(lsp::Location {
                    uri: file_uri(&o.path)?,
                    range,
                })
            })
            .collect(),
    )
}

fn handle_document_highlight(
    session: &mut Session,
    params: lsp::DocumentHighlightParams,
) -> Option<Vec<lsp::DocumentHighlight>> {
    let position = &params.text_document_position_params;
    let doc = session.docs.get(position.text_document.uri.as_str())?;
    let Some((uuid, found)) = uuid_match_at(&doc.text, position.position) else {
        let lines = LineIndex::new(&doc.text);
        return Some(
            yara_references(doc, position.position, true)
                .into_iter()
                .map(|span| lsp::DocumentHighlight {
                    range: lsp_range(lines.range(span)),
                    kind: Some(lsp::DocumentHighlightKind::TEXT),
                })
                .collect(),
        );
    };
    let lines = LineIndex::new(&doc.text);
    // Every spelling of the UUID, in any case (RFC 0011); the ASCII fold keeps the offsets.
    let folded = opentide_core::ids::fold_case(&doc.text);
    // A spelling inside a reference with more than the UUID in it is no occurrence of it: it
    // names nothing (RFC 0011). What the buffer parses to is read once for all of them.
    let fields = opentide_analysis::tide::ReferenceFields::of(&doc.text);
    if !fields.is_whole(found, &uuid) {
        return Some(Vec::new());
    }
    Some(
        folded
            .match_indices(opentide_core::ids::fold_case(&uuid).as_ref())
            .filter(|(start, _)| fields.is_whole(ByteSpan::new(*start, start + uuid.len()), &uuid))
            .map(|(start, _)| lsp::DocumentHighlight {
                range: lsp_range(lines.range(ByteSpan::new(start, start + uuid.len()))),
                kind: Some(lsp::DocumentHighlightKind::TEXT),
            })
            .collect(),
    )
}

#[expect(
    deprecated,
    reason = "`DocumentSymbol::deprecated`, superseded by tags, is still a field to fill"
)]
fn symbol(text: &str, node: &opentide_analysis::tide::OutlineNode) -> lsp::DocumentSymbol {
    lsp::DocumentSymbol {
        name: node.name.clone(),
        detail: node.detail.clone(),
        kind: match node.kind {
            opentide_analysis::tide::OutlineKind::Object => lsp::SymbolKind::CLASS,
            opentide_analysis::tide::OutlineKind::Section => lsp::SymbolKind::NAMESPACE,
            opentide_analysis::tide::OutlineKind::Platform => lsp::SymbolKind::OBJECT,
            opentide_analysis::tide::OutlineKind::Query => lsp::SymbolKind::STRING,
        },
        tags: None,
        deprecated: None,
        range: span_range(text, node.span),
        selection_range: span_range(text, node.selection),
        children: Some(node.children.iter().map(|c| symbol(text, c)).collect()),
    }
}

/// A Tide object as a tree: the object, its sections, each platform block
/// and each query (P3.1). Any other document lists the engine's symbols.
#[expect(
    deprecated,
    reason = "`DocumentSymbol::deprecated`, superseded by tags, is still a field to fill"
)]
fn handle_document_symbol(
    session: &mut Session,
    params: lsp::DocumentSymbolParams,
) -> Option<lsp::DocumentSymbolResponse> {
    let uri = params.text_document.uri.as_str();
    let doc = session.docs.get(uri)?;
    if doc.language == LanguageId::TideYaml {
        let tree = opentide_analysis::tide::outline(&doc.text);
        return Some(lsp::DocumentSymbolResponse::Nested(
            tree.iter().map(|node| symbol(&doc.text, node)).collect(),
        ));
    }
    let analysis = session.analysis(uri)?;
    Some(lsp::DocumentSymbolResponse::Nested(
        analysis
            .symbols
            .iter()
            .map(|s| lsp::DocumentSymbol {
                name: s.name.clone(),
                detail: s.detail.clone(),
                kind: lsp::SymbolKind::CLASS,
                tags: None,
                deprecated: None,
                range: lsp_range(s.range),
                selection_range: lsp_range(s.range),
                children: None,
            })
            .collect(),
    ))
}

#[expect(
    deprecated,
    reason = "`SymbolInformation::deprecated`, superseded by tags, is still a field to fill"
)]
fn handle_workspace_symbol(
    session: &mut Session,
    params: lsp::WorkspaceSymbolParams,
) -> Option<lsp::WorkspaceSymbolResponse> {
    let mut symbols = Vec::new();
    let roots: Vec<Option<usize>> = if session.roots.is_empty() {
        vec![None]
    } else {
        (0..session.roots.len()).map(Some).collect()
    };
    let mut seen = std::collections::HashSet::new();
    for root in roots {
        let host = session.host(root);
        let workspace = workspace_index(&host);
        for o in opentide_analysis::tide::workspace_symbols(&workspace, &params.query) {
            if !seen.insert(crate::session::path_key(&o.path)) {
                continue;
            }
            let Some(uri) = file_uri(&o.path) else {
                continue;
            };
            // Where the index found the name, in the open buffer or the
            // file it read: no copy of the file (#1944).
            symbols.push(lsp::SymbolInformation {
                name: o.name.clone(),
                kind: lsp::SymbolKind::CLASS,
                tags: None,
                deprecated: None,
                location: lsp::Location {
                    uri,
                    range: lsp_range(o.name_range),
                },
                container_name: Some(o.object_type.clone()),
            });
        }
    }
    Some(lsp::WorkspaceSymbolResponse::Flat(symbols))
}

/// ATT&CK ids to their pages, and UUIDs to the object's file (P3.2).
fn handle_document_link(
    session: &mut Session,
    params: lsp::DocumentLinkParams,
) -> Option<Vec<lsp::DocumentLink>> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    if doc.language != LanguageId::TideYaml {
        return Some(Vec::new());
    }
    let host = session.host(doc.root);
    let workspace = workspace_index(&host);
    let lines = LineIndex::new(&doc.text);
    Some(
        opentide_analysis::tide::document_links(&doc.text, &workspace)
            .into_iter()
            .filter_map(|link| {
                let target = match link.target {
                    opentide_analysis::tide::LinkTarget::Url(url) => url.parse().ok()?,
                    opentide_analysis::tide::LinkTarget::Object { path } => file_uri(&path)?,
                };
                Some(lsp::DocumentLink {
                    range: lsp_range(lines.range(link.span)),
                    target: Some(target),
                    tooltip: Some(link.tooltip),
                    data: None,
                })
            })
            .collect(),
    )
}

/// The command a reference lens runs: a client shows the locations it is
/// given (`opentide.showReferences`, see docs/engine/EDITORS.md).
pub const SHOW_REFERENCES: &str = "opentide.showReferences";

/// "N rules use this objective" on an object's UUID, from the cached index
/// (P3.3).
fn handle_code_lens(
    session: &mut Session,
    params: lsp::CodeLensParams,
) -> Option<Vec<lsp::CodeLens>> {
    let uri = params.text_document.uri;
    let doc = session.docs.get(uri.as_str())?;
    if doc.language != LanguageId::TideYaml {
        return Some(session.exclusion_file_lenses(uri.as_str()));
    }
    let mut lenses = session.rule_exclusion_lenses(uri.as_str());
    let doc = session.docs.get(uri.as_str())?;
    let host = session.host(doc.root);
    let workspace = workspace_index(&host);
    let Some(lens) = opentide_analysis::tide::reference_lens(&doc.text, &workspace) else {
        return Some(lenses);
    };
    let schema = opentide_analysis::tide::document_schema_id(&doc.text);
    let own_type = schema.split("::").next().unwrap_or("object");
    if lens.referenced_by.is_empty() && !matches!(own_type, "objective" | "threat") {
        return Some(lenses);
    }
    let mut counts: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for object in &lens.referenced_by {
        *counts.entry(object.object_type.as_str()).or_default() += 1;
    }
    let title = if counts.is_empty() {
        format!("No object uses this {own_type}")
    } else {
        let parts: Vec<String> = counts
            .iter()
            .map(|(kind, n)| format!("{n} {kind}{}", if *n == 1 { "" } else { "s" }))
            .collect();
        let verb = if lens.referenced_by.len() == 1 {
            "uses"
        } else {
            "use"
        };
        format!("{} {verb} this {own_type}", parts.join(", "))
    };
    let range = span_range(&doc.text, lens.span);
    let locations: Vec<lsp::Location> = lens
        .referenced_by
        .iter()
        .filter_map(|o| object_location(&host, &o.path, &lens.uuid))
        .collect();
    lenses.insert(
        0,
        lsp::CodeLens {
            range,
            command: Some(lsp::Command {
                title,
                command: SHOW_REFERENCES.into(),
                arguments: Some(vec![json!(uri), json!(range.start), json!(locations)]),
            }),
            data: None,
        },
    );
    Some(lenses)
}

// ---------------------------------------------------------------------------
// Code actions.

/// What a quick fix needs of a diagnostic.
struct Finding {
    diagnostic: lsp::Diagnostic,
    code: String,
    field_path: Vec<String>,
    suggestion: Option<String>,
    undeclared: Option<UndeclaredDataset>,
}

impl Finding {
    /// A diagnostic the client sends back: its `data` carries the suggestion
    /// and the undeclared dataset the server put there ([`finding_data`]).
    // unproved(library): serde_json reads the client's data
    fn from_client(d: lsp::Diagnostic) -> Option<Self> {
        let lsp::NumberOrString::String(code) = d.code.clone()? else {
            return None;
        };
        let data = d.data.clone().unwrap_or(Value::Null);
        Some(Self {
            code,
            field_path: data
                .get("field_path")
                .and_then(|v| serde_json::from_value(v.clone()).ok())
                .unwrap_or_default(),
            undeclared: data
                .get("undeclared")
                .and_then(|v| serde_json::from_value(v.clone()).ok()),
            suggestion: data
                .get("suggestion")
                .and_then(Value::as_str)
                .map(String::from),
            diagnostic: d,
        })
    }
}

/// `d` with the `data` the server put on it, read again from the document's
/// findings for a client that does not send it back (one without
/// `publishDiagnostics.dataSupport`).
fn with_data(session: &Session, uri: &str, mut d: lsp::Diagnostic) -> lsp::Diagnostic {
    if d.data.is_none()
        && let Some(lsp::NumberOrString::String(code)) = &d.code
        && let Some(analysis) = session.analysis(uri)
    {
        d.data = analysis
            .diagnostics
            .iter()
            .find(|own| {
                own.code == *code && lsp_range(own.range) == d.range && own.message == d.message
            })
            .map(finding_data);
    }
    d
}

fn fix_all_kind() -> lsp::CodeActionKind {
    lsp::CodeActionKind::new("source.fixAll.opentide")
}

/// Whether a kind is one `only` asks for: itself or a kind it starts with
/// (`source` asks for `source.fixAll.opentide`).
fn wanted(only: Option<&Vec<lsp::CodeActionKind>>, kind: &lsp::CodeActionKind) -> bool {
    let Some(only) = only else {
        // Source actions are only given when asked for.
        return !kind.as_str().starts_with("source");
    };
    only.iter().any(|o| {
        kind.as_str() == o.as_str()
            || o.as_str().is_empty()
            || kind.as_str().starts_with(&format!("{}.", o.as_str()))
    })
}

/// Quick fixes for the diagnostics the client names (each carries its own
/// suggestion in `data`), or for the diagnostics in the range when it names
/// none; and, when asked for, `source.fixAll.opentide`, every suggestion of
/// the document at once (P2.4, P3.4).
// unproved(library): lsp-types' edits, one for each finding
fn handle_code_action(
    session: &mut Session,
    params: lsp::CodeActionParams,
) -> Option<lsp::CodeActionResponse> {
    let uri = params.text_document.uri.clone();
    let only = params.context.only.as_ref();
    let mut actions = Vec::new();
    let findings: Vec<Finding> = if params.context.diagnostics.is_empty() {
        let root = session.docs.get(uri.as_str())?.root;
        let path = uri_to_path(uri.as_str());
        let analysis = session.analysis(uri.as_str())?;
        analysis
            .diagnostics
            .iter()
            .filter(|d| {
                d.range.start.line <= params.range.end.line
                    && d.range.end.line >= params.range.start.line
            })
            .map(|d| Finding {
                diagnostic: lsp_diagnostic(session, root, &path, d),
                code: d.code.clone(),
                field_path: d.field_path.clone().unwrap_or_default(),
                suggestion: d.suggestion.clone(),
                undeclared: d.undeclared.clone(),
            })
            .collect()
    } else {
        params
            .context
            .diagnostics
            .iter()
            .filter(|d| d.source.as_deref().is_none_or(|s| s == "opentide"))
            .cloned()
            .map(|d| with_data(session, uri.as_str(), d))
            .filter_map(Finding::from_client)
            .collect()
    };
    if wanted(only, &lsp::CodeActionKind::QUICKFIX) {
        // The styles of the document's scalars and its line table, built
        // once for every title (#3125, review of #3178).
        let shown_by = session.docs.get(uri.as_str()).map(|doc| {
            (
                opentide_analysis::tide::ShownStyles::new(&doc.text),
                opentide_core::LineIndex::new(&doc.text),
            )
        });
        for finding in &findings {
            let Some(suggestion) = &finding.suggestion else {
                continue;
            };
            if finding.code == FILENAME_MISMATCH {
                // A file name, not text: rename the file where the client can.
                actions.extend(rename_action(session, &uri, finding, suggestion));
                continue;
            }
            let text = session.docs.get(uri.as_str()).map(|doc| doc.text.as_str());
            let range = finding.diagnostic.range;
            let start = Position::new(range.start.line, range.start.character);
            let end = Position::new(range.end.line, range.end.character);
            // A suggestion that is a next step in words gets no quick fix
            // (#4681): the finding's help still shows it.
            let Some((replaced, new_text)) =
                suggestion_edit(&finding.code, Range::new(start, end), suggestion, text)
            else {
                continue;
            };
            // The title shows the engine's text; the edit writes it for the
            // YAML scalar that holds the query, with its escapes (#3125).
            let shown = match &shown_by {
                Some((styles, index)) => {
                    let at = index.offset(opentide_core::Position::new(
                        range.start.line,
                        range.start.character,
                    ));
                    styles.shown(at, suggestion)
                }
                None => suggestion.clone(),
            };
            let title = if finding.code == codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT {
                format!("Append {shown}")
            } else {
                format!("Apply suggestion: {shown}")
            };
            actions.push(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
                title,
                kind: Some(lsp::CodeActionKind::QUICKFIX),
                diagnostics: Some(vec![finding.diagnostic.clone()]),
                edit: Some(lsp::WorkspaceEdit {
                    changes: Some(HashMap::from([(
                        uri.clone(),
                        vec![lsp::TextEdit {
                            range: lsp_range(replaced),
                            new_text,
                        }],
                    )])),
                    ..Default::default()
                }),
                // The one fix the diagnostic offers.
                is_preferred: Some(true),
                ..Default::default()
            }));
        }
        actions.extend(declare_actions(session, &uri, &findings));
        actions.extend(allow_actions(session, &uri, &findings));
    }
    if wanted(only, &fix_all_kind())
        && let Some(action) = fix_all(session, &uri)
    {
        actions.push(action);
    }
    Some(actions)
}

/// "Allow {code} with a comment" for each finding that a comment can accept
/// (`specs/linting.md`, "Allow comments"). The author writes the reason after
/// it: until then `allow_reason_missing` stands beside the finding.
// unproved(library): saphyr-parser reads the text; where the comment goes is `insertion`'s answer
fn allow_actions(
    session: &Session,
    uri: &lsp::Uri,
    findings: &[Finding],
) -> Vec<lsp::CodeActionOrCommand> {
    let Some(doc) = session
        .docs
        .get(uri.as_str())
        .filter(|doc| !findings.is_empty() && doc.language == LanguageId::TideYaml)
    else {
        return Vec::new();
    };
    let Ok(document) = opentide_schema::node::load(&doc.text) else {
        return Vec::new();
    };
    let (levels, file) = session.levels_of(uri.as_str(), doc);
    let analysis = session.unleveled(uri.as_str(), doc);
    let mut seen = BTreeSet::new();
    let mut actions = Vec::new();
    for finding in findings {
        let lsp::Range { start, end } = finding.diagnostic.range;
        let range = Range::new(
            Position::new(start.line, start.character),
            Position::new(end.line, end.character),
        );
        let line = start.line as usize + 1;
        let severity = finding.diagnostic.severity;
        let accepted = levels.accepts(
            Some(&file),
            &Shown {
                code: &finding.code,
                note: severity != Some(lsp::DiagnosticSeverity::WARNING),
                field_path: &finding.field_path,
                line,
                error: severity == Some(lsp::DiagnosticSeverity::ERROR)
                    && is_validates(&finding.code, range, &analysis.diagnostics),
            },
        );
        // One comment covers every finding of a code on its line.
        if !accepted || !seen.insert((line, &finding.code)) {
            continue;
        }
        let Some(insertion) = allow::insertion(&document, line, &finding.code) else {
            continue;
        };
        let at = insertion_position(&doc.text, &insertion);
        actions.push(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
            title: format!("Allow {} with a comment", finding.code),
            kind: Some(lsp::CodeActionKind::QUICKFIX),
            diagnostics: Some(vec![finding.diagnostic.clone()]),
            edit: Some(lsp::WorkspaceEdit {
                changes: Some(HashMap::from([(
                    uri.clone(),
                    vec![lsp::TextEdit {
                        range: lsp_range(Range::new(at, at)),
                        new_text: insertion.text,
                    }],
                )])),
                ..Default::default()
            }),
            ..Default::default()
        }));
    }
    actions
}

/// Where `insertion` goes in `text`, in LSP's lines and UTF-16 columns.
#[expect(
    clippy::cast_possible_truncation,
    reason = "LSP positions are u32: a document of more than 4 billion lines is not one an editor holds"
)]
// unproved(no-decision): the UTF-16 units of the characters before the column, added up
fn insertion_position(text: &str, insertion: &allow::Insertion) -> Position {
    let line = opentide_core::text::lines(text).nth(insertion.line - 1);
    let before = line.unwrap_or_default().chars().take(insertion.column - 1);
    let units: usize = before.map(char::len_utf16).sum();
    Position::new(insertion.line as u32 - 1, units as u32)
}

/// lint's file-name finding, whose suggestion is the file name the object
/// should have (KG-03: it retires the editor's `filename_slug`; the server
/// reports it from `Workspace::editor_lint`, #926).
const FILENAME_MISMATCH: &str = "filename_mismatch";

/// "Rename the file to {name}" for a file-name finding (#215): its suggestion is
/// the file name the object should have, next to the file. Only for a client
/// that applies `RenameFile`; the others get no action, since editing the
/// text the finding underlines (the object's name) would rename the object.
/// Only for a `file:` document, into its own directory, and never onto a
/// file that exists, is open or was supplied, except the document itself
/// under another case (a case-insensitive filesystem).
fn rename_action(
    session: &Session,
    uri: &lsp::Uri,
    finding: &Finding,
    file_name: &str,
) -> Option<lsp::CodeActionOrCommand> {
    if !session.caps.rename_files {
        return None;
    }
    let path = PathBuf::from(uri_to_path(uri.as_str()));
    let target = rename_target(uri.as_str(), file_name)?;
    if target.exists() && !(is_case_only_rename(&path, &target) && same_file(&path, &target)) {
        return None;
    }
    let key = path_key(&target.to_string_lossy());
    let taken = session
        .docs
        .keys()
        .any(|open| open != uri.as_str() && path_key(&uri_to_path(open)) == key)
        || session.supplied.files.contains_key(&key);
    if taken {
        return None;
    }
    let new_uri = path_to_uri_value(&target)?;
    Some(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
        title: format!("Rename the file to {file_name}"),
        kind: Some(lsp::CodeActionKind::QUICKFIX),
        diagnostics: Some(vec![finding.diagnostic.clone()]),
        edit: Some(lsp::WorkspaceEdit {
            document_changes: Some(lsp::DocumentChanges::Operations(vec![
                lsp::DocumentChangeOperation::Op(lsp::ResourceOp::Rename(lsp::RenameFile {
                    old_uri: uri.clone(),
                    new_uri,
                    options: Some(lsp::RenameFileOptions {
                        overwrite: Some(false),
                        ignore_if_exists: Some(false),
                    }),
                    annotation_id: None,
                })),
            ])),
            ..Default::default()
        }),
        is_preferred: Some(true),
        ..Default::default()
    }))
}

/// Where a `filename_slug` rename moves the document at `uri`: `file_name`
/// in the document's own, non-empty directory. `None` for a document that is
/// not a `file:` URI (`untitled:Untitled-1`, a host's virtual file), a name
/// that is not one plain file name, or the document's own name.
fn rename_target(uri: &str, file_name: &str) -> Option<PathBuf> {
    if url::Url::parse(uri).ok()?.scheme() != "file" {
        return None;
    }
    if file_name.is_empty() || matches!(file_name, "." | "..") || file_name.contains(['/', '\\']) {
        return None;
    }
    let path = PathBuf::from(uri_to_path(uri));
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty())?;
    let target = parent.join(file_name);
    (target != path && target.parent() == Some(parent)).then_some(target)
}

/// Whether `target` is `path` with another case in its file name, in the
/// same directory: what a case-insensitive filesystem reports as existing
/// because it is the document itself.
fn is_case_only_rename(path: &std::path::Path, target: &std::path::Path) -> bool {
    let name = |p: &std::path::Path| p.file_name().and_then(|n| n.to_str()).map(str::to_string);
    match (name(path), name(target)) {
        (Some(from), Some(to)) => {
            path.parent() == target.parent()
                && from != to
                && from.to_lowercase() == to.to_lowercase()
        }
        _ => false,
    }
}

/// Whether two paths name one file on disk.
fn same_file(a: &std::path::Path, b: &std::path::Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        match (std::fs::metadata(a), std::fs::metadata(b)) {
            (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
            _ => false,
        }
    }
    #[cfg(not(unix))]
    {
        match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
            (Ok(a), Ok(b)) => a == b,
            _ => false,
        }
    }
}

/// "Declare it in visibility.toml" for an undeclared table, sourcetype or
/// index pattern. Creating the file needs a client that can create one
/// (`resourceOperations: ["create"]`); the action is left out otherwise.
fn declare_actions(
    session: &Session,
    uri: &lsp::Uri,
    findings: &[Finding],
) -> Vec<lsp::CodeActionOrCommand> {
    let path = uri_to_path(uri.as_str());
    let root = session
        .docs
        .get(uri.as_str())
        .map(|d| d.root)
        .unwrap_or_else(|| session.root_for(&path));
    let Some(r) = root.and_then(|i| session.roots.get(i)) else {
        return Vec::new();
    };
    let file = r.path.join(VISIBILITY_CONFIGURATION);
    // An open buffer may hold edits not yet saved: the edit applies to it.
    let existing = r
        .visibility
        .clone()
        .or_else(|| crate::session::read_text(&file).ok());
    if existing.is_none() && !session.caps.create_files {
        return Vec::new();
    }
    let Some(target) = path_to_uri_value(&file) else {
        return Vec::new();
    };
    let mut seen = BTreeSet::new();
    let mut actions = Vec::new();
    for finding in findings {
        let Some(UndeclaredDataset { platform, name }) = &finding.undeclared else {
            continue;
        };
        if !seen.insert((platform, name)) {
            continue;
        }
        let edit = match declare_dataset(existing.as_deref(), platform.as_str(), name) {
            DatasetDeclaration::Edit(edit) => edit,
            // Declared already (the diagnostic is stale): nothing to add.
            DatasetDeclaration::AlreadyDeclared => continue,
            // The file cannot be edited safely (#2795): say why, where the
            // client shows a disabled action; otherwise offer nothing.
            DatasetDeclaration::Refused(reason) => {
                if session.caps.disabled_code_actions {
                    actions.push(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
                        title: format!(
                            "Add a [[logsources]] entry declaring '{name}' to visibility.toml"
                        ),
                        kind: Some(lsp::CodeActionKind::QUICKFIX),
                        diagnostics: Some(vec![finding.diagnostic.clone()]),
                        disabled: Some(lsp::CodeActionDisabled { reason }),
                        ..Default::default()
                    }));
                }
                continue;
            }
        };
        let text_edit = lsp::TextEdit {
            range: lsp_range(edit.range),
            new_text: edit.new_text,
        };
        let workspace_edit = if existing.is_some() {
            lsp::WorkspaceEdit {
                changes: Some(HashMap::from([(target.clone(), vec![text_edit])])),
                ..Default::default()
            }
        } else {
            lsp::WorkspaceEdit {
                document_changes: Some(lsp::DocumentChanges::Operations(vec![
                    lsp::DocumentChangeOperation::Op(lsp::ResourceOp::Create(lsp::CreateFile {
                        uri: target.clone(),
                        options: Some(lsp::CreateFileOptions {
                            overwrite: None,
                            ignore_if_exists: Some(true),
                        }),
                        annotation_id: None,
                    })),
                    lsp::DocumentChangeOperation::Edit(lsp::TextDocumentEdit {
                        text_document: lsp::OptionalVersionedTextDocumentIdentifier {
                            uri: target.clone(),
                            version: None,
                        },
                        edits: vec![lsp::OneOf::Left(text_edit)],
                    }),
                ])),
                ..Default::default()
            }
        };
        actions.push(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
            title: edit.title,
            kind: Some(lsp::CodeActionKind::QUICKFIX),
            diagnostics: Some(vec![finding.diagnostic.clone()]),
            edit: Some(workspace_edit),
            is_preferred: Some(true),
            ..Default::default()
        }));
    }
    actions
}

/// The edit a suggestion makes, or `None` when it is words for a next step
/// rather than text to write. It replaces [`suggestion_range`], except
/// `microsoft_defender_unprojected_output`'s, a `| project` appended after
/// the query's last operator, which the finding underlines (#1885): on the
/// same line, so a block scalar's indentation and a trailing comment stay;
/// and the codes [`crate::rewrite`] knows (#4681).
fn suggestion_edit(
    code: &str,
    range: Range,
    suggestion: &str,
    text: Option<&str>,
) -> Option<(Range, String)> {
    if code == codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT {
        return Some((Range::new(range.end, range.end), format!(" {suggestion}")));
    }
    if let Some(text) = text {
        match crate::rewrite::edit(code, range, suggestion, text) {
            crate::rewrite::Rewrite::Usual => {}
            crate::rewrite::Rewrite::Words => return None,
            crate::rewrite::Rewrite::Edit(replaced, written) => return Some((replaced, written)),
        }
    }
    Some((suggestion_range(code, range, text), suggestion.to_owned()))
}

/// What a suggestion replaces: the diagnostic's range, but for the codes
/// whose range is a whole pipe stage (an unknown KQL operator, an unknown SPL
/// command), only the word the stage starts with, so applying the suggestion
/// keeps the stage's arguments (#887). Without the text, the range.
fn suggestion_range(code: &str, range: Range, text: Option<&str>) -> Range {
    if code != codes::KQL_UNKNOWN_OPERATOR && code != codes::SPL_UNKNOWN_COMMAND {
        return range;
    }
    let Some(text) = text else {
        return range;
    };
    let start = opentide_core::position_to_offset(text, range.start);
    let word = crate::cut(text, start, text.len())
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '-'))
        .next()
        .unwrap_or_default();
    if word.is_empty() {
        return range;
    }
    let units: usize = word.chars().map(char::len_utf16).sum();
    // Proved (`crate::fixes::narrowed`, #2665): inside `range`, on its first
    // line, unless it is the range itself.
    let narrowed = crate::fixes::narrowed(fix_span(range), units);
    Range::new(
        Position::new(narrowed.start.line, narrowed.start.character),
        Position::new(narrowed.end.line, narrowed.end.character),
    )
}

/// `range` as the fix-all kernel reads it.
fn fix_span(range: Range) -> crate::fixes::Span {
    let pos = |p: Position| crate::edit::Pos {
        line: p.line,
        character: p.character,
    };
    crate::fixes::Span {
        start: pos(range.start),
        end: pos(range.end),
    }
}

/// Every suggestion of the document as one edit; overlapping ones after the
/// first are left for another run.
fn fix_all(session: &Session, uri: &lsp::Uri) -> Option<lsp::CodeActionOrCommand> {
    let analysis = session.analysis(uri.as_str())?;
    let mut fixes: Vec<(Range, String)> = analysis
        .diagnostics
        .iter()
        // A file name is not an edit of the text (#215). The `| project`
        // of an unprojected Defender query changes what the rule returns:
        // only its own quick fix applies it (#1885).
        .filter(|d| {
            d.code != FILENAME_MISMATCH && d.code != codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT
        })
        .filter_map(|d| {
            let text = session.docs.get(uri.as_str()).map(|doc| doc.text.as_str());
            suggestion_edit(&d.code, d.range, d.suggestion.as_deref()?, text)
        })
        .collect();
    fixes.sort_by_key(|(range, _)| (range.start.line, range.start.character));
    // Proved (`crate::fixes::select_disjoint`, #2665): each edit is a
    // suggestion's own, and they are sorted and pairwise disjoint.
    let spans: Vec<crate::fixes::Span> = fixes.iter().map(|(range, _)| fix_span(*range)).collect();
    let edits: Vec<lsp::TextEdit> = crate::fixes::select_disjoint(&spans)
        .into_iter()
        .map(|at| lsp::TextEdit {
            range: lsp_range(fixes[at].0),
            new_text: fixes[at].1.clone(),
        })
        .collect();
    if edits.is_empty() {
        return None;
    }
    Some(lsp::CodeActionOrCommand::CodeAction(lsp::CodeAction {
        title: format!(
            "Apply {} opentide suggestion{}",
            edits.len(),
            if edits.len() == 1 { "" } else { "s" }
        ),
        kind: Some(fix_all_kind()),
        edit: Some(lsp::WorkspaceEdit {
            changes: Some(HashMap::from([(uri.clone(), edits)])),
            ..Default::default()
        }),
        ..Default::default()
    }))
}

// ---------------------------------------------------------------------------
// Structure.

fn handle_semantic_tokens(
    session: &mut Session,
    params: lsp::SemanticTokensParams,
) -> Option<lsp::SemanticTokensResult> {
    let analysis = session.analysis(params.text_document.uri.as_str());
    let data = analysis
        .map(|a| encode_lsp_semantic_tokens(&a.tokens))
        .unwrap_or_default();
    Some(lsp::SemanticTokensResult::Tokens(lsp::SemanticTokens {
        result_id: None,
        data: data
            .as_chunks::<5>()
            .0
            .iter()
            .map(|t| lsp::SemanticToken {
                delta_line: t[0],
                delta_start: t[1],
                length: t[2],
                token_type: t[3],
                token_modifiers_bitset: t[4],
            })
            .collect(),
    }))
}

/// The name part of the YARA string identifier at a position (`a` of `#a`):
/// only strings are renamed.
fn handle_prepare_rename(
    session: &mut Session,
    params: lsp::TextDocumentPositionParams,
) -> Option<lsp::PrepareRenameResponse> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    let at = offset(&doc.text, params.position);
    let definition = opentide_analysis::definition(doc.language, &doc.text, at)?;
    if !crate::cut(&doc.text, definition.start, doc.text.len()).starts_with('$') {
        return None;
    }
    let span = opentide_analysis::references(doc.language, &doc.text, at, true)
        .into_iter()
        .find(|s| at >= s.start && at <= s.end)?;
    Some(lsp::PrepareRenameResponse::Range(span_range(
        &doc.text,
        ByteSpan::new(span.start + 1, span.end),
    )))
}

fn handle_rename(
    session: &mut Session,
    params: lsp::RenameParams,
) -> Result<Option<lsp::WorkspaceEdit>, String> {
    let position = &params.text_document_position;
    let Some(doc) = session.docs.get(position.text_document.uri.as_str()) else {
        return Ok(None);
    };
    let at = offset(&doc.text, position.position);
    let edits = opentide_analysis::rename(doc.language, &doc.text, at, &params.new_name)
        .map_err(|refused| refused.to_string())?;
    let lines = LineIndex::new(&doc.text);
    let edits = edits
        .into_iter()
        .map(|(span, new_text)| lsp::TextEdit {
            range: lsp_range(lines.range(span)),
            new_text,
        })
        .collect();
    Ok(Some(lsp::WorkspaceEdit {
        changes: Some(HashMap::from([(position.text_document.uri.clone(), edits)])),
        ..Default::default()
    }))
}

/// A `.yar` file formatted with yara-x-fmt: one edit over the whole text,
/// none when it is already formatted or does not parse.
fn handle_formatting(
    session: &mut Session,
    params: lsp::DocumentFormattingParams,
) -> Option<Vec<lsp::TextEdit>> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    let formatted = opentide_analysis::format(doc.language, &doc.text)?;
    if formatted == doc.text {
        return Some(Vec::new());
    }
    Some(vec![lsp::TextEdit {
        range: span_range(&doc.text, ByteSpan::new(0, doc.text.len())),
        new_text: formatted,
    }])
}

fn handle_folding(
    session: &mut Session,
    params: lsp::FoldingRangeParams,
) -> Option<Vec<lsp::FoldingRange>> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    if let Some(spans) = opentide_analysis::folding(doc.language, &doc.text) {
        let lines = LineIndex::new(&doc.text);
        return Some(
            spans
                .into_iter()
                .map(|s| lsp::FoldingRange {
                    start_line: lines.position(s.start).line,
                    end_line: lines.position(s.end.saturating_sub(1)).line,
                    kind: Some(
                        if crate::cut(&doc.text, s.start, doc.text.len()).starts_with("/*") {
                            lsp::FoldingRangeKind::Comment
                        } else {
                            lsp::FoldingRangeKind::Region
                        },
                    ),
                    ..Default::default()
                })
                .collect(),
        );
    }
    Some(
        folding_ranges(&doc.text)
            .into_iter()
            .map(|(start, end)| lsp::FoldingRange {
                start_line: start,
                end_line: end,
                kind: Some(lsp::FoldingRangeKind::Region),
                ..Default::default()
            })
            .collect(),
    )
}

/// Each object UUID a document names, with the object's type and name; the
/// name leads to the object's file (P3.5).
fn handle_inlay(
    session: &mut Session,
    params: lsp::InlayHintParams,
) -> Option<Vec<lsp::InlayHint>> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    if doc.language != LanguageId::TideYaml {
        return Some(Vec::new());
    }
    let host = session.host(doc.root);
    let workspace = workspace_index(&host);
    let requested = params.range;
    Some(
        opentide_analysis::tide::inlay_hints(&doc.text, &workspace)
            .into_iter()
            .filter(|h| {
                h.position.line >= requested.start.line && h.position.line <= requested.end.line
            })
            .map(|h| {
                let location = object_location(&host, &h.path, &h.uuid);
                lsp::InlayHint {
                    position: lsp_position(h.position),
                    label: lsp::InlayHintLabel::LabelParts(vec![lsp::InlayHintLabelPart {
                        value: h.label,
                        tooltip: None,
                        location,
                        command: None,
                    }]),
                    kind: Some(lsp::InlayHintKind::TYPE),
                    text_edits: None,
                    tooltip: None,
                    padding_left: Some(true),
                    padding_right: None,
                    data: None,
                }
            })
            .chain(
                // A policy's current name after a stale `# <name>` (#3453).
                opentide_analysis::tide::sysdig_policies::inlay_hints(
                    &doc.text,
                    &host.sysdig_policies(),
                )
                .into_iter()
                .filter(|h| {
                    h.position.line >= requested.start.line && h.position.line <= requested.end.line
                })
                .map(|h| lsp::InlayHint {
                    position: lsp_position(h.position),
                    label: lsp::InlayHintLabel::String(h.label),
                    kind: None,
                    text_edits: None,
                    tooltip: None,
                    padding_left: Some(true),
                    padding_right: None,
                    data: None,
                }),
            )
            .collect(),
    )
}

fn handle_selection_range(
    session: &mut Session,
    params: lsp::SelectionRangeParams,
) -> Option<Vec<lsp::SelectionRange>> {
    let doc = session.docs.get(params.text_document.uri.as_str())?;
    Some(selection_ranges(&doc.text, &params.positions))
}

/// The selection chains at `positions`: the text's lines and indents are
/// read once for the request, not once per position (#2929's follow-up).
fn selection_ranges(text: &str, positions: &[lsp::Position]) -> Vec<lsp::SelectionRange> {
    // The byte span of each line, its break excluded: LSP 3.17's lines (`\n`,
    // `\r\n` as one break, a lone `\r`), with the empty last line of a text
    // that ends in a break (#3313).
    let spans: Vec<ByteSpan> = opentide_core::text::line_bounds(text)
        .into_iter()
        .map(|(start, end)| ByteSpan::new(start, end))
        .collect();
    let lines: Vec<&str> = spans
        .iter()
        .map(|span| text.get(span.start..span.end).unwrap_or(""))
        .collect();
    let indents = indents(&lines);
    positions
        .iter()
        .map(|p| selection_range_at(text, &spans, &indents, *p))
        .collect()
}

/// The selection chain at `position`: the line, then the indented block that
/// encloses it. Every parent contains its child (LSP 3.17, `SelectionRange`),
/// at every position. Lines are the server's own (`opentide_core`'s proved
/// position model, which every other answer uses): they end at `\n`, `\r\n`
/// or a lone `\r`, so a text that ends in a line break has a
/// last, empty line, and a caret there is answered by that empty range alone
/// (nothing on earlier lines contains it). A position past the end of the
/// text is clamped to its last line. A parent equal to its child is left out.
///
/// `spans` and `indents` are the text's, one per line (never empty: a text
/// has a last line).
fn selection_range_at(
    text: &str,
    spans: &[ByteSpan],
    indents: &[Option<usize>],
    position: lsp::Position,
) -> lsp::SelectionRange {
    let line = (position.line as usize).min(spans.len() - 1);
    let range = span_range(text, spans[line]);
    // The block ends at `line` or after it, even when `line` is blank
    // (`crate::blocks::enclosing`, proved: `parent <= line <= end < lines.len()`).
    let (block_start, block_end) = crate::blocks::enclosing(indents, line);
    let block = span_range(
        text,
        ByteSpan::new(spans[block_start].start, spans[block_end].end),
    );
    lsp::SelectionRange {
        range,
        parent: (block != range).then(|| {
            Box::new(lsp::SelectionRange {
                range: block,
                parent: None,
            })
        }),
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "LSP positions are u32 (lines, UTF-16 units); a document past 4 GiB is out of scope (#843)"
)]
pub(crate) fn folding_ranges(text: &str) -> Vec<(u32, u32)> {
    let lines: Vec<&str> = opentide_core::text::lines(text).collect();
    let last = lines.len().saturating_sub(1);
    // The blocks are `crate::blocks`' (proved): each line is read once.
    crate::blocks::fold_ends(&indents(&lines))
        .into_iter()
        .enumerate()
        .filter_map(|(start, end)| {
            let end = end?;
            (!(start == 0 && end == last)).then_some((start as u32, end as u32))
        })
        .collect()
}

#[cfg(test)]
thread_local! {
    /// Lines `content_indent` has read on this thread: the work a request does.
    static LINES_READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn indents(lines: &[&str]) -> Vec<Option<usize>> {
    lines.iter().map(|line| content_indent(line)).collect()
}

fn content_indent(line: &str) -> Option<usize> {
    #[cfg(test)]
    LINES_READ.with(|n| n.set(n.get() + 1));
    if line.trim().is_empty() {
        None
    } else {
        Some(line.chars().take_while(|c| *c == ' ').count())
    }
}

// ---------------------------------------------------------------------------
// `opentide/*`.

/// The language a custom request names, `default` when it names none; a
/// name that is no language id or alias is refused, rather than read as the
/// default (which would answer "no findings" for a query never analysed).
/// `opentide-config` is refused too: a configuration file is checked as a
/// file the editor opens (its path names its model), not as a text.
fn requested_language(language: Option<&str>, default: LanguageId) -> Result<LanguageId, String> {
    let Some(name) = language else {
        return Ok(default);
    };
    match LanguageId::parse(name) {
        Some(LanguageId::Config) => Err(format!(
            "language {name:?} is checked as a file under .opentide/configurations/, which the \
             editor opens, not by this request"
        )),
        Some(language) => Ok(language),
        None => {
            let known: Vec<&str> = std::iter::once(LanguageId::TideYaml)
                .chain(LanguageId::QUERY_LANGUAGES.iter().copied())
                .map(LanguageId::as_str)
                .collect();
            Err(format!(
                "unknown language {name:?}: one of {}, or an alias of one",
                known.join(", ")
            ))
        }
    }
}

/// `opentide/fs/read`: the file at `path` as the server sees it, the open
/// buffer first. A relative path is a workspace file: it is looked up in each
/// workspace folder, in order.
fn fs_read(session: &Session, path: &str) -> String {
    let read = |path: &str| session.host_for(path).document(path);
    if let Some(text) = read(path) {
        return text;
    }
    let given = std::path::Path::new(path);
    if path.contains("://") || given.is_absolute() || path.is_empty() {
        return String::new();
    }
    // `./objects/a.yaml` is `objects/a.yaml`: the `.` parts name nothing.
    let relative: std::path::PathBuf = given
        .components()
        .filter(|part| !matches!(part, std::path::Component::CurDir))
        .collect();
    session
        .roots
        .iter()
        .find_map(|root| read(&root.path.join(&relative).to_string_lossy()))
        .unwrap_or_default()
}

// unproved(pending #5284)
fn handle_custom_analyze(
    session: &mut Session,
    params: custom::TextParams,
) -> Result<Value, String> {
    let language = requested_language(params.language.as_deref(), LanguageId::TideYaml)?;
    let uri = params.uri.unwrap_or_else(|| "memory".to_string());
    let host = session.host_for(&uri);
    let response = opentide_analysis::analyze(
        &host,
        opentide_analysis::AnalyzeRequest {
            uri: uri.clone(),
            language,
            text: params.text.clone(),
        },
    );
    // The object checks are validate's, as for an open document.
    let diagnostics = if language == LanguageId::TideYaml {
        let text = opentide_core::strip_bom(&params.text);
        session.analyze_findings(&uri, text, &response.diagnostics)
    } else {
        let root = session.root_for(&uri_to_path(&uri));
        session.query_findings(root, &response.diagnostics)
    };
    Ok(json!({ "diagnostics": diagnostics }))
}

/// `opentide/catalog` (#198): each root's indexed objects, with their
/// references, from the index the other requests share. Open documents are
/// read as edited, the rest from disk.
fn handle_catalog(session: &mut Session, params: Option<custom::CatalogParams>) -> Value {
    let params = params.unwrap_or_default();
    let wanted = params
        .root
        .as_deref()
        .map(|uri| crate::session::root_key(&uri_to_path(uri)));
    let roots: Vec<Option<usize>> = session
        .catalog_roots()
        .into_iter()
        .filter(|root| match (&wanted, root) {
            (None, _) => true,
            (Some(want), Some(i)) => {
                crate::session::root_key(&session.roots[*i].path.display().to_string()) == *want
            }
            (Some(_), None) => false,
        })
        .collect();
    if wanted.is_none() {
        session.catalog_every_root();
    }
    let range = |r: Range| serde_json::to_value(lsp_range(r)).unwrap_or(Value::Null);
    let entries: Vec<Value> = roots
        .into_iter()
        .map(|root| {
            let index = session.catalog_index(root);
            let mut objects: Vec<&opentide_analysis::IndexedObject> = index.iter().collect();
            objects.sort_by(|a, b| (&a.path, &a.uuid).cmp(&(&b.path, &b.uuid)));
            let objects: Vec<Value> = objects
                .into_iter()
                .map(|o| {
                    json!({
                        "uuid": o.uuid,
                        "object_type": o.object_type,
                        "schema": o.schema,
                        "name": o.name,
                        "uri": path_to_uri(&o.path),
                        "range": range(o.name_range),
                        "refs": o.refs.iter().map(|r| json!({
                            "uuid": r.uuid,
                            "field_path": r.field_path,
                            "range": range(r.range),
                        })).collect::<Vec<_>>(),
                    })
                })
                .collect();
            json!({ "root": session.catalog_root_uri(root), "objects": objects })
        })
        .collect();
    json!({ "roots": entries })
}

fn handle_custom_highlight(params: custom::TextParams) -> Result<Value, String> {
    let language = requested_language(params.language.as_deref(), LanguageId::Kql)?;
    Ok(json!(opentide_analysis::highlight(language, &params.text)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn uuid_at(text: &str, position: lsp::Position) -> Option<String> {
        uuid_match_at(text, position).map(|(uuid, _)| uuid)
    }

    /// Kinds an editor has an icon for show it; a workspace's or tenant's
    /// value (a Sysdig policy) is a value, not plain text (#4704).
    #[test]
    fn a_completion_shows_the_icon_of_its_kind() {
        use lsp::CompletionItemKind as Icon;
        for (kind, icon) in [
            (CompletionKind::Command, Icon::KEYWORD),
            (CompletionKind::Operator, Icon::KEYWORD),
            (CompletionKind::Keyword, Icon::KEYWORD),
            (CompletionKind::Function, Icon::FUNCTION),
            (CompletionKind::Plugin, Icon::FUNCTION),
            (CompletionKind::Table, Icon::CLASS),
            (CompletionKind::Type, Icon::CLASS),
            (CompletionKind::Column, Icon::FIELD),
            (CompletionKind::Property, Icon::FIELD),
            (CompletionKind::Field, Icon::FIELD),
            (CompletionKind::Variable, Icon::VARIABLE),
            (CompletionKind::Constant, Icon::CONSTANT),
            (CompletionKind::Macro, Icon::TYPE_PARAMETER),
            (CompletionKind::Enum, Icon::ENUM),
            (CompletionKind::Reference, Icon::REFERENCE),
            (CompletionKind::Module, Icon::MODULE),
            (CompletionKind::Value, Icon::VALUE),
        ] {
            assert_eq!(completion_kind(kind), icon, "{kind:?}");
        }
    }

    /// A tenant's Falco state file, and its folder, are what the Falco
    /// resolution watches; the deployment shards and the snapshots are not.
    #[test]
    fn a_falco_state_file_is_told_from_the_other_state() {
        assert!(is_falco_state("/w/.opentide/states/sysdig-falco/eu3.json"));
        assert!(is_falco_state("/w/.opentide/states/sysdig-falco"));
        assert!(!is_falco_state("/w/.opentide/states/deployment/a.json"));
        assert!(!is_falco_state("/w/.opentide/states/sysdig-falco2/a.json"));
        assert!(!is_falco_state(
            "/w/.opentide/catalogs/sysdig/eu3/meta.json"
        ));
    }

    /// An item that inserts its own text replaces the value typed: after a
    /// flow list's `[` or `,` and blanks, a block list's `- `, else the word.
    #[test]
    fn a_value_starts_after_its_list_marker() {
        for (before, start) in [
            ("x\n    - Runtime det", 8),
            ("x\n    -  Dé", 9),
            ("x\n    policies: [101,  Run", 23),
            ("x\n    policies: [Run", 17),
            ("x\n\tpolicies:[a, b", 16),
            ("x\n    name: Run", 99),
            // A `key:` stays: the value starts after it, and after a quote.
            ("x\n    - reuse: 0000", 15),
            ("x\n    - reuse:   0000", 17),
            ("x\n    - reuse: ", 15),
            ("x\n    - reuse: \"0000", 16),
            ("x\n    - reuse: '0000", 16),
            ("x\n    - {reuse: 0000", 16),
            ("x\n    - {name: n, reuse: \"00", 26),
            ("x\n    - Runtime det: x", 8),
            // A quoted value with no key is replaced with its quote.
            ("x\n    - \"Runtime", 8),
            ("x\n    policies: [\"a\", \"lab", 22),
        ] {
            assert_eq!(value_start(before, 99), start, "{before:?}");
        }
    }

    /// A Sysdig snapshot, a tenant's folder, and the two folders above it
    /// are snapshot changes; nothing else under `.opentide/catalogs/` is.
    #[test]
    fn a_snapshot_change_is_one_under_the_sysdig_catalogs() {
        for path in [
            "/ws/.opentide/catalogs",
            "/ws/.opentide/catalogs/sysdig",
            "/ws/.opentide/catalogs/sysdig/eu3",
            "/ws/.opentide/catalogs/sysdig/eu3/policies.json",
        ] {
            assert!(is_sysdig_snapshot(path), "{path}");
        }
        for path in [
            "/ws/.opentide/catalogs/other/x.json",
            "/ws/.opentide/catalogs/sysdigs",
            "/ws/objects/catalogs/sysdig.yaml",
            "/ws/.opentide/configurations/platforms/sysdig.toml",
        ] {
            assert!(!is_sysdig_snapshot(path), "{path}");
        }
    }

    /// A Splunk tenant's snapshot and the folder holding them are changes
    /// the macros resolution watches; nothing else is, not even a Sysdig
    /// snapshot.
    #[test]
    fn a_snapshot_change_is_one_under_the_splunk_catalogs() {
        for path in [
            "/ws/.opentide/catalogs/splunk",
            "/ws/.opentide/catalogs/splunk/prod",
            "/ws/.opentide/catalogs/splunk/prod/macros.json",
        ] {
            assert!(is_splunk_snapshot(path), "{path}");
        }
        for path in [
            "/ws/.opentide/catalogs",
            "/ws/.opentide/catalogs/sysdig/eu3/meta.json",
            "/ws/.opentide/catalogs/splunks/prod/meta.json",
            "/ws/objects/catalogs/splunk/x.json",
            "/ws/.opentide/configurations/platforms/splunk.toml",
        ] {
            assert!(!is_splunk_snapshot(path), "{path}");
        }
    }

    fn selection_range_of(text: &str, p: lsp::Position) -> lsp::SelectionRange {
        selection_ranges(text, &[p]).remove(0)
    }

    fn contains(outer: lsp::Range, inner: lsp::Range) -> bool {
        outer.start <= inner.start && inner.end <= outer.end
    }

    /// Every parent contains its child, and the innermost range holds the
    /// position when the position lies within the text.
    fn assert_nested(text: &str, p: lsp::Position) {
        let chain = selection_range_of(text, p);
        let mut child = chain.range;
        let mut parent = chain.parent.as_deref();
        while let Some(up) = parent {
            assert!(
                contains(up.range, child),
                "{text:?} at {p:?}: {:?} does not contain {child:?}",
                up.range
            );
            child = up.range;
            parent = up.parent.as_deref();
        }
    }

    /// #2930: the edit starts at the UTF-16 column of the word's start, on the
    /// word's line, and ends at the caret.
    #[test]
    fn completion_edit_range_is_the_word_to_the_caret() {
        let text = "a\u{1F600}b process.pa\nx";
        let caret = text.find('\n').unwrap();
        let word = text.find("process").unwrap();
        assert_eq!(
            completion_edit_range(text, word, caret),
            lsp::Range::new(lsp::Position::new(0, 5), lsp::Position::new(0, 15))
        );
        let end = text.len();
        assert_eq!(
            completion_edit_range(text, end, end),
            lsp::Range::new(lsp::Position::new(1, 1), lsp::Position::new(1, 1))
        );
    }

    #[test]
    fn selection_range_at_the_end_of_a_text_ending_in_a_line_break() {
        let end = selection_range_of("\n", lsp::Position::new(1, 0));
        assert_eq!(
            end.range,
            lsp::Range::new(lsp::Position::new(1, 0), lsp::Position::new(1, 0))
        );
        assert!(end.parent.is_none(), "nothing before it contains it");
        let rule = "rule a { condition: true }\n";
        let end = selection_range_of(rule, lsp::Position::new(1, 0));
        assert_eq!(end.range.start, lsp::Position::new(1, 0));
        assert!(end.parent.is_none());
        // The line before still answers its own line and block.
        let line = selection_range_of(rule, lsp::Position::new(0, 3));
        assert_eq!(line.range.end, lsp::Position::new(0, 26));
    }

    #[test]
    fn selection_ranges_nest_at_every_position() {
        let texts = [
            "",
            "\n",
            "\n\n",
            "T\n",
            "T",
            "a\r\nb\r\n",
            "a\rb",
            "a\r",
            "a\r\n",
            "\r\n",
            "name: \u{1F600}x\n  child: \u{1F600}\n\n  other\nlast\n",
            "metadata:\n  uuid: a\n\n  schema: b\nname: x",
            "rule a { condition: true }\n",
        ];
        for text in texts {
            let lines = u32::try_from(text.split('\n').count()).unwrap_or(u32::MAX);
            for line in 0..lines + 2 {
                for character in 0..40 {
                    assert_nested(text, lsp::Position::new(line, character));
                }
            }
        }
    }

    fn change(
        sl: u32,
        sc: u32,
        el: u32,
        ec: u32,
        text: &str,
    ) -> lsp::TextDocumentContentChangeEvent {
        lsp::TextDocumentContentChangeEvent {
            range: Some(lsp::Range::new(
                lsp::Position::new(sl, sc),
                lsp::Position::new(el, ec),
            )),
            range_length: None,
            text: text.into(),
        }
    }

    fn whole(text: &str) -> lsp::TextDocumentContentChangeEvent {
        lsp::TextDocumentContentChangeEvent {
            range: None,
            range_length: None,
            text: text.into(),
        }
    }

    fn open_params(uri: &str, text: &str, version: i32) -> lsp::DidOpenTextDocumentParams {
        lsp::DidOpenTextDocumentParams {
            text_document: lsp::TextDocumentItem {
                uri: uri.parse().expect("a uri"),
                language_id: "kql".into(),
                version,
                text: text.into(),
            },
        }
    }

    fn errors(session: &mut Session) -> Vec<String> {
        session
            .take_outbox()
            .into_iter()
            .filter_map(|message| match message {
                lsp_server::Message::Notification(n)
                    if n.method == "window/showMessage" && n.params["type"] == 1 =>
                {
                    n.params["message"].as_str().map(str::to_string)
                }
                _ => None,
            })
            .collect()
    }

    /// The decision is a length: the first refused one is `u32::MAX`.
    #[test]
    fn the_session_refuses_a_text_at_the_bound_and_not_below_it() {
        let session = Session::default();
        assert!(session.refuses_text(0).is_none());
        assert!(session.refuses_text(u32::MAX as usize - 1).is_none());
        assert!(session.refuses_text(u32::MAX as usize).is_some());
        assert!(session.refuses_text(u32::MAX as usize + 1).is_some());
    }

    #[test]
    fn did_open_refuses_a_text_at_the_bound_with_an_error_and_keeps_nothing() {
        let mut session = Session::default();
        session.initialized = true;
        session.text_limit = Some(8);
        did_open(&mut session, open_params("file:///w/a.kql", "T | take", 1));
        let shown = errors(&mut session);
        assert_eq!(shown.len(), 1, "{shown:?}");
        assert!(
            shown[0].contains("cannot open file:///w/a.kql"),
            "{shown:?}"
        );
        assert!(shown[0].contains("too large"), "{shown:?}");
        assert!(session.docs.is_empty());
        // One byte under the bound opens.
        did_open(&mut session, open_params("file:///w/a.kql", "T | tak", 1));
        assert!(errors(&mut session).is_empty());
        assert_eq!(session.docs["file:///w/a.kql"].text, "T | tak");
    }

    #[test]
    fn did_change_refuses_a_text_at_the_bound_and_closes_the_document() {
        let mut session = Session::default();
        session.initialized = true;
        session.text_limit = Some(8);
        did_open(&mut session, open_params("file:///w/a.kql", "T", 1));
        assert!(session.docs.contains_key("file:///w/a.kql"));
        let edit = |version: i32, text: &str| lsp::DidChangeTextDocumentParams {
            text_document: lsp::VersionedTextDocumentIdentifier {
                uri: "file:///w/a.kql".parse().expect("a uri"),
                version,
            },
            content_changes: vec![whole(text)],
        };
        did_change(&mut session, edit(2, "T | tak"));
        assert!(errors(&mut session).is_empty());
        assert_eq!(session.docs["file:///w/a.kql"].text, "T | tak");
        did_change(&mut session, edit(3, "T | take"));
        let shown = errors(&mut session);
        assert_eq!(shown.len(), 1, "{shown:?}");
        assert!(shown[0].contains("cannot apply the change"), "{shown:?}");
        assert!(!session.docs.contains_key("file:///w/a.kql"));
        // The client still has the document open, and sends a ranged edit
        // of it: not applied to an empty text, which would be a wrong one.
        let ranged = lsp::DidChangeTextDocumentParams {
            text_document: lsp::VersionedTextDocumentIdentifier {
                uri: "file:///w/a.kql".parse().expect("a uri"),
                version: 4,
            },
            content_changes: vec![change(0, 0, 0, 0, "x")],
        };
        did_change(&mut session, ranged);
        assert!(!session.docs.contains_key("file:///w/a.kql"));
        // A full text under the bound gives the server the document again.
        did_change(&mut session, edit(5, "T | tak"));
        assert_eq!(session.docs["file:///w/a.kql"].text, "T | tak");
    }

    fn at(text: &str, line: u32, character: u32) -> usize {
        offset(text, lsp::Position::new(line, character))
    }

    #[test]
    fn a_suggestion_replaces_the_stage_s_first_word_hyphens_included() {
        let stage =
            |start: u32, end: u32| Range::new(Position::new(0, start), Position::new(0, end));
        let text = "T | project-awy a, b";
        // A hyphenated operator is one word (#887): `project-awy`, not `project`.
        assert_eq!(
            suggestion_range(codes::KQL_UNKNOWN_OPERATOR, stage(4, 20), Some(text)),
            stage(4, 15)
        );
        assert_eq!(
            suggestion_range(codes::SPL_UNKNOWN_COMMAND, stage(4, 20), Some(text)),
            stage(4, 15)
        );
        // Never past the diagnostic's own end.
        assert_eq!(
            suggestion_range(codes::KQL_UNKNOWN_OPERATOR, stage(4, 8), Some(text)),
            stage(4, 8)
        );
        // Another code, or no text: the diagnostic's range.
        assert_eq!(
            suggestion_range(codes::KQL_UNKNOWN_TABLE, stage(4, 20), Some(text)),
            stage(4, 20)
        );
        assert_eq!(
            suggestion_range(codes::KQL_UNKNOWN_OPERATOR, stage(4, 20), None),
            stage(4, 20)
        );
        // Multi-byte text before and in the word: UTF-16 columns.
        let text = "é😀 | éà-wy 😀";
        assert_eq!(
            suggestion_range(codes::KQL_UNKNOWN_OPERATOR, stage(6, 20), Some(text)),
            stage(6, 11)
        );
    }

    #[test]
    fn incremental_edits_apply_in_order_and_full_replace_wins() {
        let text = "name: Rule\n";
        let edited =
            apply_content_changes(text, [change(0, 6, 0, 6, "X"), change(0, 7, 0, 7, "Y")]);
        assert_eq!(edited, "name: XYRule\n");
        assert_eq!(apply_content_changes(text, [whole("other")]), "other");
    }

    #[test]
    fn offsets_count_utf16_and_clamp() {
        let src = "aéX";
        assert_eq!(at(src, 0, 0), 0);
        assert_eq!(at(src, 0, 1), 1);
        // UTF-16 column 2 is `X`, after the two bytes of `é`.
        assert_eq!(at(src, 0, 2), 1 + "é".len());
        // An emoji is two UTF-16 units; column 3 is `b`.
        let src = "a😀b";
        assert_eq!(at(src, 0, 3), 1 + "😀".len());
        assert_eq!(apply_content_changes(src, [change(0, 1, 0, 3, "X")]), "aXb");
        let src = "ab\ncd";
        assert_eq!(at(src, 0, 99), 2);
        assert_eq!(at(src, 9, 0), src.len());
        assert_eq!(
            apply_content_changes(src, [change(0, 99, 0, 99, "Z")]),
            "abZ\ncd"
        );
        assert_eq!(
            apply_content_changes("ab", [change(5, 0, 5, 0, "Z")]),
            "abZ"
        );
        // The CR stays in the line the splice indexes.
        let src = "ab\r\ncd";
        assert_eq!(at(src, 0, 2), 2);
        assert_eq!(at(src, 1, 1), "ab\r\n".len() + 1);
    }

    /// #178: an edit after a multi-byte character used to slice inside it.
    #[test]
    fn edits_after_multi_byte_characters_land_where_the_editor_put_them() {
        let src = "T | where Name == \"日本\"";
        let edited = apply_content_changes(src, [change(0, 20, 0, 20, "x")]);
        assert_eq!(edited, "T | where Name == \"日x本\"");
        let edited = apply_content_changes(src, [change(0, 21, 0, 21, "x")]);
        assert_eq!(edited, "T | where Name == \"日本x\"");
        assert_eq!(
            apply_content_changes("é😀", [change(0, 3, 0, 3, "!")]),
            "é😀!"
        );
        // A column inside a surrogate pair moves past the character, never into it.
        assert_eq!(
            apply_content_changes("😀z", [change(0, 1, 0, 1, "!")]),
            "😀!z"
        );
        // A reversed range inserts at its start.
        assert_eq!(
            apply_content_changes("abc", [change(0, 2, 0, 1, "!")]),
            "ab!c"
        );
    }

    #[test]
    fn folding_skips_blank_lines_and_does_not_fold_the_whole_buffer() {
        let with_blank = "metadata:\n  uuid: a\n\n  schema: b\nname: x\n";
        assert_eq!(folding_ranges(with_blank), vec![(0, 3)]);
        assert!(folding_ranges("root:\n  a\n  b\n").is_empty());
        let nested = "outer:\n  inner:\n    leaf\nname: x\n";
        assert_eq!(folding_ranges(nested), vec![(0, 2), (1, 2)]);
        assert!(folding_ranges("meta:\n\tuuid: a\n").is_empty());
    }

    /// #2929: every line deeper than the last, the worst case for scanning
    /// each fold to its end again: 4000 lines took the scan about 8M steps of
    /// a line's width each (it did not finish in five minutes); one pass reads
    /// each line once. The bound is generous for a loaded host.
    #[test]
    fn a_deepening_indent_folds_in_linear_time() {
        const LINES: usize = 4000;
        let mut text = String::new();
        for i in 0..LINES {
            text.push_str(&" ".repeat(i));
            text.push_str("x\n");
        }
        let started = std::time::Instant::now();
        let folds = folding_ranges(&text);
        let took = started.elapsed();
        let last = u32::try_from(LINES - 1).unwrap();
        // Every line but the last starts a fold to the last; the first is the whole text.
        assert_eq!(folds.len(), LINES - 2);
        assert_eq!(folds.first(), Some(&(1, last)));
        assert!(folds.iter().all(|(start, end)| start < end && *end == last));
        assert!(
            took < std::time::Duration::from_secs(5),
            "{LINES} lines took {took:?}"
        );
    }

    /// #2929's follow-up: a request for many positions reads each line once,
    /// not once per position (200 positions on 200 lines read 40000 lines
    /// before; a count, so it holds on a loaded host).
    #[test]
    fn selection_ranges_read_each_line_once_per_request() {
        const LINES: u32 = 200;
        let text = "a:\n  b\n".repeat(LINES as usize / 2);
        let positions: Vec<lsp::Position> =
            (0..LINES).map(|line| lsp::Position::new(line, 1)).collect();
        let before = LINES_READ.with(std::cell::Cell::get);
        let chains = selection_ranges(&text, &positions);
        let read = LINES_READ.with(std::cell::Cell::get) - before;
        assert_eq!(chains.len(), positions.len());
        // The text has one more (empty) line than its line breaks.
        assert_eq!(read, LINES as usize + 1);
        // The answers are the per-position answers.
        for (p, chain) in positions.iter().zip(&chains) {
            assert_eq!(*chain, selection_range_of(&text, *p));
        }
    }

    #[test]
    fn selection_parent_includes_blank_lines_inside_the_block() {
        let lines: Vec<&str> = "metadata:\n  uuid: a\n\n  schema: b\nname: x"
            .lines()
            .collect();
        let indents = indents(&lines);
        assert_eq!(crate::blocks::enclosing(&indents, 1), (0, 3));
        assert_eq!(crate::blocks::enclosing(&indents, 4), (4, 4));
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn uuid_at_matches_the_caret_including_the_end_boundary() {
        let uuid = "00000000-0000-4000-8000-000000000001";
        let text = format!("id: {uuid}\n");
        let start = text.find(uuid).unwrap() as u32;
        let pos = |c: u32| lsp::Position::new(0, c);
        assert_eq!(uuid_at(&text, pos(start)).as_deref(), Some(uuid));
        assert_eq!(
            uuid_at(&text, pos(start + uuid.len() as u32)).as_deref(),
            Some(uuid)
        );
        assert_eq!(uuid_at(&text, pos(start + uuid.len() as u32 + 1)), None);
        assert_eq!(uuid_at(&text, lsp::Position::new(1, 0)), None);
    }

    /// #3313: a lone `\r` ends a line, so a caret on the second line of a
    /// `\r` text finds the UUID there, and a caret past the first line's end
    /// does not borrow the next line.
    #[test]
    fn uuid_at_reads_lines_that_end_in_a_lone_cr() {
        let uuid = "00000000-0000-4000-8000-000000000001";
        let text = format!("name: x\rid: {uuid}\r\nend: 1\r");
        assert_eq!(
            uuid_at(&text, lsp::Position::new(1, 6)).as_deref(),
            Some(uuid)
        );
        assert_eq!(uuid_at(&text, lsp::Position::new(0, 6)), None);
        assert_eq!(uuid_at(&text, lsp::Position::new(2, 0)), None);
    }

    #[test]
    fn code_action_kinds_follow_only() {
        let quickfix = lsp::CodeActionKind::QUICKFIX;
        let fix_all = fix_all_kind();
        assert!(wanted(None, &quickfix));
        assert!(!wanted(None, &fix_all));
        let source = vec![lsp::CodeActionKind::SOURCE];
        assert!(wanted(Some(&source), &fix_all));
        assert!(!wanted(Some(&source), &quickfix));
        let exact = vec![lsp::CodeActionKind::SOURCE_FIX_ALL];
        assert!(wanted(Some(&exact), &fix_all));
        let quick = vec![lsp::CodeActionKind::QUICKFIX];
        assert!(wanted(Some(&quick), &quickfix));
        assert!(!wanted(Some(&quick), &fix_all));
    }

    /// A hover for a client that renders no Markdown reads as SARIF's
    /// `help.text` does (#1957).
    #[test]
    fn plain_text_drops_markdown_marks() {
        for (markdown, text) in [
            (
                "**SecurityEvent**\n\n```kql\nT | take 1\n```\n`x` column",
                "SecurityEvent\n\nT | take 1\n\nx column",
            ),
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
            (
                "```kql\n// é\nT | where Name == \"`é`\"\n```\nAprès",
                "// é\nT | where Name == \"`é`\"\n\nAprès",
            ),
            (
                "_italique_ et snake_case_name et **open",
                "italique et snake_case_name et **open",
            ),
            (
                "## Section\nTexte sous le titre:\n\n---\n\n**Label:** valeur",
                "Section\n\nTexte sous le titre:\n\n---\n\nLabel: valeur",
            ),
            ("a\\*b &amp; c", "a*b & c"),
            (
                "| a | b |\n|---|---|\n| `x` | y |",
                "| a | b |\n|---|---|\n| x | y |",
            ),
        ] {
            assert_eq!(plain_text(markdown), text, "{markdown:?}");
        }
    }

    #[test]
    fn deprecations_are_tagged() {
        assert!(is_deprecation(codes::DEPRECATED_FIELD));
        assert!(is_deprecation(codes::KQL_DEPRECATED_OPERATOR));
        assert!(!is_deprecation(codes::DUPLICATE_ID));
    }

    /// #219: a `filename_slug` rename is for a `file:` document, into its own
    /// directory, with one plain file name.
    #[test]
    fn rename_targets_stay_beside_a_file() {
        let dir = std::env::temp_dir().join("opentide-rename-target");
        let uri = path_to_uri(&dir.join("old-name.yaml").to_string_lossy());
        assert_eq!(
            rename_target(&uri, "new-name.yaml"),
            Some(dir.join("new-name.yaml"))
        );
        assert_eq!(rename_target(&uri, "old-name.yaml"), None);
        for name in ["", ".", "..", "sub/new.yaml", "..\\new.yaml"] {
            assert_eq!(rename_target(&uri, name), None, "{name:?}");
        }
        assert_eq!(rename_target("untitled:Untitled-1", "new-name.yaml"), None);
        assert_eq!(
            rename_target(
                "vscode-vfs://github/org/repo/objects/rules/x.yaml",
                "y.yaml"
            ),
            None
        );
    }

    #[test]
    fn case_only_renames_are_the_same_name_in_the_same_directory() {
        let dir = std::path::Path::new("/w/objects/rules");
        let from = dir.join("Rule-Name.yaml");
        assert!(is_case_only_rename(&from, &dir.join("rule-name.yaml")));
        assert!(!is_case_only_rename(&from, &from));
        assert!(!is_case_only_rename(&from, &dir.join("other.yaml")));
        assert!(!is_case_only_rename(
            &from,
            &std::path::Path::new("/w/objects/other").join("rule-name.yaml")
        ));
    }

    /// The document itself under another case is not another file; on a
    /// case-sensitive filesystem the other case does not exist at all.
    #[test]
    fn a_case_only_target_that_exists_is_the_document_itself() {
        let dir = std::env::temp_dir().join(format!("opentide-case-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let from = dir.join("Rule-Name.yaml");
        let other = dir.join("other.yaml");
        std::fs::write(&from, "name: x\n").unwrap();
        std::fs::write(&other, "name: y\n").unwrap();
        let lower = dir.join("rule-name.yaml");
        assert!(same_file(&from, &from));
        assert!(!same_file(&from, &other));
        if lower.exists() {
            // Case-insensitive: the rename is still offered.
            assert!(same_file(&from, &lower));
        } else {
            assert!(!same_file(&from, &lower));
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
