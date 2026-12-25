//! The rmcp [`ServerHandler`]: the handshake, the lists, and each call
//! routed to its tool or resource.

use std::future::Future;
use std::path::PathBuf;
use std::sync::Arc;

use rmcp::model::{
    CallToolRequestParams, CallToolResponse, CallToolResult, CompleteRequestParams, CompleteResult,
    ConstString, CustomRequest, CustomResult, ErrorCode, ListResourceTemplatesResult,
    ListResourcesResult, ListToolsResult, PaginatedRequestParams, ReadResourceRequestParams,
    ReadResourceResponse, ReadResourceResult, ServerConfig,
};
use rmcp::service::RequestContext;
use rmcp::{ErrorData, RoleServer, ServerHandler, ServiceExt};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

use super::{resources, tools};
use crate::app::Interrupt;
use crate::env::Env;
use crate::redact::{Redactor, workspace_redactor};

/// What the server says of itself: `data/mcp/manifest.json`, edited by hand.
const MANIFEST: &str = include_str!("../../data/mcp/manifest.json");

/// The manifest's parts, as rmcp types.
struct Manifest {
    info: ServerConfig,
    tools: ListToolsResult,
    resources: ListResourcesResult,
    templates: ListResourceTemplatesResult,
}

impl Manifest {
    /// The compiled-in manifest, with the package's `version`.
    #[expect(
        clippy::expect_used,
        reason = "the manifest is compiled in, and the_manifest_reads_into_every_part reads every part of it"
    )]
    fn load(version: &str) -> Manifest {
        let manifest: Value = serde_json::from_str(MANIFEST).expect("data/mcp/manifest.json");
        let info = json!({
            "protocolVersion": manifest["protocolVersion"],
            "capabilities": manifest["capabilities"],
            "serverInfo": {"name": manifest["name"], "version": version},
            "instructions": manifest["instructions"],
        });
        Manifest {
            info: from_value(info).expect("the manifest's initialize result"),
            tools: from_value(complete(json!({"tools": manifest["tools"]})))
                .expect("the manifest's tools"),
            resources: from_value(complete(json!({"resources": manifest["resources"]})))
                .expect("the manifest's resources"),
            templates: from_value(complete(
                json!({"resourceTemplates": manifest["resourceTemplates"]}),
            ))
            .expect("the manifest's resource templates"),
        }
    }
}

/// The tools the server lists: the manifest's, and `backtest_rule` while a
/// platform's backtest is available (`advertised`). If none were, the tool
/// would answer `operation_unsupported` and not be listed, so no client plans
/// around it.
fn listed_tools(manifest: &ListToolsResult, advertised: bool) -> ListToolsResult {
    let mut listed = manifest.clone();
    if advertised && let Ok(tool) = from_value(super::backtest::definition()) {
        listed.tools.push(tool);
    }
    listed
}

fn from_value<T: DeserializeOwned>(value: Value) -> Result<T, serde_json::Error> {
    serde_json::from_value(value)
}

/// *result* as a complete result: `resultType: "complete"`, which revision
/// 2026-07-28 of MCP requires on every result. rmcp takes it off again for a
/// peer on an older revision (`ServerResult::strip_result_type_for_legacy_peer`),
/// so a session that began with `initialize` keeps the shape it always had.
fn complete(mut result: Value) -> Value {
    if let Some(members) = result.as_object_mut() {
        members.insert(
            "resultType".to_owned(),
            Value::String("complete".to_owned()),
        );
    }
    result
}

/// The MCP server.
///
/// Each tool call and resource read runs apart from the runtime's thread
/// (`Server::apart`), so the server keeps reading the client meanwhile: a
/// `ping` or a list is answered, and `notifications/cancelled` stops the
/// call. They run one at a time, in the order they came, as they ran when
/// the server waited for each.
pub struct Server {
    manifest: Manifest,
    state: Arc<State>,
    /// Held by the call or read running; queued ones wait for it.
    turn: Arc<tokio::sync::Mutex<()>>,
    /// The session's end ([`Server::run`]): the call running, interrupted,
    /// and whether the session is over, so a queued call does not start.
    ending: Arc<Ending>,
    /// Where a call's work runs: with the thread that drives the session,
    /// outside the runtime (WASI).
    #[cfg(target_os = "wasi")]
    jobs: Option<tokio::sync::mpsc::UnboundedSender<Job>>,
}

/// A tool call's work, handed to the thread that drives the session (WASI):
/// [`Server::offloading`].
#[cfg(any(target_os = "wasi", test))]
pub(crate) type Job = Box<dyn FnOnce() + Send>;

/// What [`Server::run`] stops when the session ends.
#[derive(Default)]
struct Ending {
    /// The running call's [`Interrupt`].
    running: std::sync::Mutex<Option<Interrupt>>,
    /// The session is over: a call that gets its turn now does not run.
    over: std::sync::atomic::AtomicBool,
}

/// Interrupts a call's work when its handler ends ([`Server::apart`]).
#[cfg(not(target_os = "wasi"))]
struct StopOnDrop(Interrupt);

#[cfg(not(target_os = "wasi"))]
impl Drop for StopOnDrop {
    fn drop(&mut self) {
        self.0.request();
    }
}

/// What the tools and resources run against.
struct State {
    env: Env,
    cwd: Option<PathBuf>,
    repo: Option<String>,
    version: String,
    workspace_problem: Option<String>,
}

impl State {
    fn context<'a>(&'a self, interrupt: Option<&'a Interrupt>) -> tools::Context<'a> {
        tools::Context {
            env: &self.env,
            cwd: self.cwd.as_deref(),
            repo: self.repo.as_deref(),
            version: &self.version,
            workspace_problem: self.workspace_problem.clone().or_else(|| {
                let cwd = self
                    .cwd
                    .clone()
                    .or_else(|| std::env::current_dir().ok())
                    .unwrap_or_default();
                super::plugin::missing_workspace(
                    &opentide_workspace::OsFs,
                    &self.env,
                    &cwd,
                    self.repo.as_deref(),
                )
            }),
            interrupt,
        }
    }

    /// The folders the server reads its workspace from, as a run lists them
    /// (`Run::workspaces`): `--repo`, the variables that name one, the
    /// working directory; a relative one against that directory.
    fn workspaces(&self) -> Vec<PathBuf> {
        let cwd = self.cwd.clone().or_else(|| std::env::current_dir().ok());
        let resolve = |path: &str| match &cwd {
            Some(cwd) => cwd.join(path),
            None => PathBuf::from(path),
        };
        let mut out: Vec<PathBuf> = self.repo.as_deref().map(resolve).into_iter().collect();
        for name in ["OPENTIDE_TIDE_WORKSPACE", "OPENTIDE_REPO_ROOT"] {
            if let Some(value) = self.env.get(name).filter(|value| !value.is_empty()) {
                out.push(resolve(value));
            }
        }
        out.extend(cwd);
        out
    }

    /// What no answer may hold: the secrets of the server's variables and of
    /// its workspaces' configuration, read again for each answer (the server
    /// is long-lived, and a platform file can gain a credential meanwhile).
    fn redactor(&self) -> Redactor {
        workspace_redactor(&self.workspaces(), &self.env)
    }

    /// The `tools/call` result of `name`, its secrets masked.
    fn call(
        &self,
        name: &str,
        arguments: &serde_json::Map<String, Value>,
        interrupt: Option<&Interrupt>,
    ) -> Value {
        let result = tools::call(name, arguments, &self.context(interrupt));
        masked(result, &self.redactor())
    }

    /// The `resources/read` answer for `uri`, its secrets masked.
    fn read(&self, uri: &str, interrupt: Option<&Interrupt>) -> Answer {
        let redactor = self.redactor();
        match resources::read(uri, &self.context(interrupt)) {
            Answer::Result(result) => Answer::Result(masked(result, &redactor)),
            Answer::Error(error) => Answer::Error(masked(error, &redactor)),
        }
    }
}

/// *value* with each secret of *redactor* masked in every string and key.
///
/// An answer repeats what the client sent (an unknown UUID, a URI, its
/// percent escapes decoded) beside what the workspace holds; when that holds
/// the value of a credential the server was given, the answer must not print
/// it back, as the command line's usage errors do not (#2996, #3707). Only
/// the secrets themselves are masked: a rule or a query that merely looks
/// like a credential is the catalogue's text, which the client asked for.
/// A string is masked before it is written as JSON, so an escaped secret is
/// still found. The text of a `content` part is a JSON document already: a
/// secret is escaped in it as JSON escapes it (a `"`, a `\`, a control
/// character), and the redactor masks that form too (#3901).
///
/// Two keys of an object that mask to the same text (`S3cret` and `***`
/// when `S3cret` is held) would be one key: the first in the object's key
/// order is kept with its value, and the others are dropped (#3901). Which
/// secret a key held is what the mask hides.
fn masked(value: Value, redactor: &Redactor) -> Value {
    if redactor.secrets.is_empty() {
        return value;
    }
    match value {
        Value::String(text) => Value::String(redactor.mask_secrets(&text)),
        Value::Array(items) => Value::Array(
            items
                .into_iter()
                .map(|item| masked(item, redactor))
                .collect(),
        ),
        Value::Object(members) => {
            let mut kept = serde_json::Map::new();
            for (key, item) in members {
                if let serde_json::map::Entry::Vacant(entry) =
                    kept.entry(redactor.mask_secrets(&key))
                {
                    entry.insert(masked(item, redactor));
                }
            }
            Value::Object(kept)
        }
        other => other,
    }
}

impl Server {
    /// A server for the workspace `env`, `cwd` and `repo` (`--repo`) place,
    /// answering for the package `version`; `workspace_problem` is why there
    /// is no workspace to serve (an Agent Plugin launch that found none).
    pub fn new(
        env: Env,
        cwd: Option<PathBuf>,
        repo: Option<String>,
        version: &str,
        workspace_problem: Option<String>,
    ) -> Server {
        Server {
            manifest: Manifest::load(version),
            state: Arc::new(State {
                env,
                cwd,
                repo,
                version: version.to_owned(),
                workspace_problem,
            }),
            turn: Arc::default(),
            ending: Arc::default(),
            #[cfg(target_os = "wasi")]
            jobs: None,
        }
    }

    /// Has each call's work run where *jobs* are taken (WASI).
    ///
    /// The server's tasks run on the one thread's runtime, and a call that
    /// reaches a tenant blocks on that same runtime (`opentide_connectors::runtime::block_on`),
    /// which it may not from inside it: the call's work is handed to the
    /// thread that drives the session, which runs it between two polls of the
    /// session, outside the runtime, and the call answers once it is done.
    #[cfg(target_os = "wasi")]
    pub(crate) fn offloading(mut self, jobs: tokio::sync::mpsc::UnboundedSender<Job>) -> Server {
        self.jobs = Some(jobs);
        self
    }

    /// Runs `work` on the runtime's blocking pool once the calls before it
    /// are done, with an [`Interrupt`] of its own that `cancelled` sets: the
    /// commands it runs stop as Ctrl-C stops them, and no other call is
    /// interrupted. A cancelled call answers nothing (rmcp drops the answer
    /// of a cancelled request, as MCP has it); the next call waits until it
    /// has stopped. WASI has no threads: there the work runs on this thread,
    /// and the server reads the client again once it is done.
    async fn apart<T: Send + 'static>(
        &self,
        cancelled: &CancellationToken,
        work: impl FnOnce(&State, &Interrupt) -> T + Send + 'static,
    ) -> Result<T, ErrorData> {
        let stopped = || ErrorData::internal_error("Request cancelled", None);
        let turn = tokio::select! {
            turn = Arc::clone(&self.turn).lock_owned() => turn,
            () = cancelled.cancelled() => return Err(stopped()),
        };
        let state = Arc::clone(&self.state);
        let interrupt = Interrupt::default();
        {
            // Under the lock the session's end takes: a call either starts
            // before it, and is interrupted, or sees it and does not start.
            let mut running = self
                .ending
                .running
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if self.ending.over.load(std::sync::atomic::Ordering::SeqCst) {
                return Err(stopped());
            }
            *running = Some(interrupt.clone());
        }
        #[cfg(target_os = "wasi")]
        {
            let _turn = turn;
            let Some(jobs) = &self.jobs else {
                return Ok(work(&state, &interrupt));
            };
            let (done, result) = tokio::sync::oneshot::channel();
            let job: Job = Box::new(move || {
                let _sent = done.send(work(&state, &interrupt));
            });
            jobs.send(job).map_err(|_| stopped())?;
            result
                .await
                .map_err(|_| ErrorData::internal_error("the call stopped unexpectedly", None))
        }
        #[cfg(not(target_os = "wasi"))]
        {
            let running = tokio::task::spawn_blocking({
                let interrupt = interrupt.clone();
                move || {
                    let _turn = turn;
                    work(&state, &interrupt)
                }
            });
            // Cancelled, or dropped unfinished (the session ending drops its
            // handlers), the work is interrupted; once it has finished,
            // interrupting it changes nothing.
            let _stop = StopOnDrop(interrupt);
            tokio::select! {
                ran = running => ran.map_err(|_| {
                    ErrorData::internal_error("the call stopped unexpectedly", None)
                }),
                () = cancelled.cancelled() => Err(stopped()),
            }
        }
    }

    /// Serves on `input` (stdin) and `rpc` until the client closes `input`.
    ///
    /// # Errors
    ///
    /// The transport failed to start or the service stopped abnormally.
    pub async fn run<I, O>(self, input: I, rpc: O) -> std::io::Result<()>
    where
        I: tokio::io::AsyncRead + Send + Unpin + 'static,
        O: tokio::io::AsyncWrite + Send + Unpin + 'static,
    {
        // A last message without its newline is still read at end of input:
        // the transport only takes whole lines.
        let stdin = tokio::io::AsyncReadExt::chain(input, &b"\n"[..]);
        let (turn, ending) = (Arc::clone(&self.turn), Arc::clone(&self.ending));
        let served = self.serve_until_closed(stdin, rpc).await;
        // The session is over, but its handlers live on in the process's
        // runtime, which is never dropped (#1558): no queued call starts, the
        // running one is interrupted as Ctrl-C interrupts a command, and the
        // server returns once it has stopped (its deploy state written), as
        // it did when dropping a runtime of its own waited for it.
        {
            let mut running = ending
                .running
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            ending.over.store(true, std::sync::atomic::Ordering::SeqCst);
            if let Some(running) = running.take() {
                running.request();
            }
        }
        drop(turn.lock_owned().await);
        served
    }

    /// [`Server::run`]'s service, until the client closes its input.
    async fn serve_until_closed<I, O>(self, stdin: I, rpc: O) -> std::io::Result<()>
    where
        I: tokio::io::AsyncRead + Send + Unpin + 'static,
        O: tokio::io::AsyncWrite + Send + Unpin + 'static,
    {
        // A line that names a request wrongly is answered with the `id` JSON-RPC requires (#2880).
        let (rpc, stdin, written) = super::frames::pair(rpc, stdin);
        let served = match self.serve((stdin, rpc)).await {
            Ok(service) => service
                .waiting()
                .await
                .map(drop)
                .map_err(std::io::Error::other),
            Err(error) => {
                // The client left (or never sent `initialize`): nothing to serve.
                tracing::debug!(%error, "the MCP session did not start");
                Ok(())
            }
        };
        // `rmcp` closes the transport by dropping it, not by shutting the writer
        // down: the answers still queued (the last request's, when the input ended
        // right after it) are written after that, so wait for them before the
        // server returns and the process can end (#2974).
        if let Err(error) = written.finish().await {
            if error.kind() == std::io::ErrorKind::TimedOut {
                tracing::warn!(%error, "the MCP session ended with frames unwritten");
            } else {
                tracing::debug!(%error, "the MCP session's last frames were not written");
            }
        }
        served
    }

    /// The turn the calls take, which the running call holds until its work
    /// has returned.
    #[cfg(test)]
    pub(crate) fn turn(&self) -> Arc<tokio::sync::Mutex<()>> {
        Arc::clone(&self.turn)
    }

    /// The answer to `tools/call`.
    pub fn call(&self, name: &str, arguments: &serde_json::Map<String, Value>) -> Answer {
        Answer::Result(self.state.call(name, arguments, None))
    }

    /// The answer to `resources/read`.
    pub fn read(&self, uri: &str) -> Answer {
        self.state.read(uri, None)
    }
}

/// An answer: the JSON-RPC `result` or `error`.
#[derive(Debug, Clone, PartialEq)]
pub enum Answer {
    /// The `result`.
    Result(Value),
    /// The `error`: `{code, message, data}`.
    Error(Value),
}

fn error_data(error: &Value) -> ErrorData {
    let code = error
        .get("code")
        .and_then(Value::as_i64)
        .and_then(|code| i32::try_from(code).ok())
        .unwrap_or(ErrorCode::INTERNAL_ERROR.0);
    let message = error
        .get("message")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_owned();
    ErrorData::new(ErrorCode(code), message, error.get("data").cloned())
}

fn invalid_result(error: &serde_json::Error) -> ErrorData {
    ErrorData::internal_error(format!("Handler returned an invalid result: {error}"), None)
}

impl ServerHandler for Server {
    fn get_info(&self) -> ServerConfig {
        self.manifest.info.clone()
    }

    fn list_tools(
        &self,
        _request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> impl Future<Output = Result<ListToolsResult, ErrorData>> + Send + '_ {
        std::future::ready(Ok(listed_tools(
            &self.manifest.tools,
            super::backtest::advertised(),
        )))
    }

    async fn call_tool(
        &self,
        request: CallToolRequestParams,
        context: RequestContext<RoleServer>,
    ) -> Result<CallToolResponse, ErrorData> {
        let arguments = request.arguments.unwrap_or_default();
        let result = self
            .apart(&context.ct, move |state, interrupt| {
                state.call(&request.name, &arguments, Some(interrupt))
            })
            .await?;
        from_value::<CallToolResult>(complete(result))
            .map(CallToolResponse::from)
            .map_err(|error| invalid_result(&error))
    }

    fn list_resources(
        &self,
        _request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> impl Future<Output = Result<ListResourcesResult, ErrorData>> + Send + '_ {
        std::future::ready(Ok(self.manifest.resources.clone()))
    }

    fn list_resource_templates(
        &self,
        _request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> impl Future<Output = Result<ListResourceTemplatesResult, ErrorData>> + Send + '_ {
        std::future::ready(Ok(self.manifest.templates.clone()))
    }

    async fn read_resource(
        &self,
        request: ReadResourceRequestParams,
        context: RequestContext<RoleServer>,
    ) -> Result<ReadResourceResponse, ErrorData> {
        let answer = self
            .apart(&context.ct, move |state, interrupt| {
                state.read(&request.uri, Some(interrupt))
            })
            .await?;
        match answer {
            Answer::Result(result) => from_value::<ReadResourceResult>(complete(result))
                .map(ReadResourceResponse::from)
                .map_err(|error| invalid_result(&error)),
            Answer::Error(error) => Err(error_data(&error)),
        }
    }

    /// `completion/complete`: no suggestions, a complete result (docs/cli/mcp.md).
    /// rmcp 3.11 and later answer it `Method not found` for a server that does
    /// not advertise `completions`, where 3.9 answered this; the server keeps it.
    fn complete(
        &self,
        _request: CompleteRequestParams,
        _context: RequestContext<RoleServer>,
    ) -> impl Future<Output = Result<CompleteResult, ErrorData>> + Send + '_ {
        std::future::ready(Ok(CompleteResult::default()))
    }

    /// A method the server has no handler for: `Method not found`, with the
    /// method as its data. A method of MCP's whose params rmcp could not read
    /// (`tools/call` without `params`, a `resources/read` without its `uri`)
    /// comes here too: it exists, so its answer is `Invalid params`.
    fn on_custom_request(
        &self,
        request: CustomRequest,
        _context: RequestContext<RoleServer>,
    ) -> impl Future<Output = Result<CustomResult, ErrorData>> + Send + '_ {
        std::future::ready(Err(unhandled(request.method)))
    }
}

/// MCP's client requests that take params, as rmcp names them: a request
/// for one that reaches [`Server::on_custom_request`] had params rmcp could
/// not read.
const METHODS_WITH_PARAMS: [&str; 13] = [
    <rmcp::model::InitializeResultMethod as ConstString>::VALUE,
    <rmcp::model::CallToolRequestMethod as ConstString>::VALUE,
    <rmcp::model::ReadResourceRequestMethod as ConstString>::VALUE,
    <rmcp::model::ReadResourceDirectoryRequestMethod as ConstString>::VALUE,
    <rmcp::model::SubscribeRequestMethod as ConstString>::VALUE,
    <rmcp::model::UnsubscribeRequestMethod as ConstString>::VALUE,
    <rmcp::model::GetPromptRequestMethod as ConstString>::VALUE,
    <rmcp::model::CompleteRequestMethod as ConstString>::VALUE,
    <rmcp::model::SetLevelRequestMethod as ConstString>::VALUE,
    <rmcp::model::GetTaskMethod as ConstString>::VALUE,
    <rmcp::model::UpdateTaskMethod as ConstString>::VALUE,
    <rmcp::model::CancelTaskMethod as ConstString>::VALUE,
    <rmcp::model::GetSkillRequestMethod as ConstString>::VALUE,
];

/// The error for a request no handler took: `Invalid params` for a method of
/// MCP's whose params did not read, else `Method not found`.
fn unhandled(method: String) -> ErrorData {
    if METHODS_WITH_PARAMS.contains(&method.as_str()) {
        let message = format!("Invalid params: {method} needs its params (missing or malformed)");
        return ErrorData::new(
            ErrorCode::INVALID_PARAMS,
            message,
            Some(Value::String(method)),
        );
    }
    ErrorData::new(
        ErrorCode::METHOD_NOT_FOUND,
        "Method not found",
        Some(Value::String(method)),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_tool_has_a_title_and_annotations() {
        let manifest = Manifest::load("1.2.3");
        assert_eq!(manifest.tools.tools.len(), 14);
        for tool in &manifest.tools.tools {
            let name = &tool.name;
            assert!(
                tool.title.as_deref().is_some_and(|title| !title.is_empty()),
                "{name} has a title"
            );
            let hints = tool
                .annotations
                .as_ref()
                .unwrap_or_else(|| panic!("{name} has annotations"));
            for (hint, value) in [
                ("readOnlyHint", hints.read_only_hint),
                ("destructiveHint", hints.destructive_hint),
                ("idempotentHint", hints.idempotent_hint),
                ("openWorldHint", hints.open_world_hint),
            ] {
                assert!(value.is_some(), "{name} states {hint}");
            }
        }
        let hints_of = |name: &str| {
            manifest
                .tools
                .tools
                .iter()
                .find(|tool| tool.name == name)
                .and_then(|tool| tool.annotations.clone())
                .unwrap_or_else(|| panic!("{name} has annotations"))
        };
        let deploy = hints_of("deploy_rule");
        assert_eq!(deploy.destructive_hint, Some(true));
        assert_eq!(deploy.read_only_hint, Some(false));
        assert_eq!(deploy.idempotent_hint, Some(false));
        assert_eq!(deploy.open_world_hint, Some(true));
        let run = hints_of("run_query");
        assert_eq!(run.open_world_hint, Some(true));
        assert_eq!(run.destructive_hint, Some(false));
        assert_eq!(hints_of("validate_query").open_world_hint, Some(true));
        for name in [
            "search",
            "get_chaining",
            "coverage",
            "graph",
            "validate_rule",
            "validation_report",
            "explain",
            "explain_query",
            "deployment_status",
            "list_exclusions",
            "explain_exclusions",
        ] {
            let hints = hints_of(name);
            assert_eq!(hints.read_only_hint, Some(true), "{name}");
            assert_eq!(hints.idempotent_hint, Some(true), "{name}");
            assert_eq!(hints.open_world_hint, Some(false), "{name}");
        }
    }

    #[test]
    fn the_manifest_reads_into_every_part() {
        let manifest = Manifest::load("1.2.3");
        assert_eq!(manifest.info.server_info.name, "opentide");
        assert_eq!(manifest.info.server_info.version, "1.2.3");
        let instructions = manifest.info.instructions.unwrap_or_default();
        assert!(
            instructions.starts_with(
                "opentide: Spec-driven development for agentic detection engineering."
            ),
            "{instructions}"
        );
        let chaining = manifest
            .tools
            .tools
            .iter()
            .find(|tool| tool.name == "get_chaining")
            .expect("the manifest lists get_chaining");
        let depth = &chaining.input_schema["properties"]["depth"];
        assert_eq!(depth["type"], "integer", "{depth}");
        assert_eq!(depth["minimum"], 0, "{depth}");
        // The default the tool applies, so a client sees it before a call.
        assert_eq!(
            depth["default"],
            super::super::catalog::DEFAULT_CHAINING_DEPTH,
            "{depth}"
        );
        assert!(
            chaining.input_schema["required"]
                .as_array()
                .is_some_and(|required| required.iter().all(|name| name != "depth")),
            "depth is optional"
        );
        assert!(
            chaining
                .description
                .as_deref()
                .unwrap_or_default()
                .contains("depth 2 from a rule includes the other\nrules of its objective")
        );
        let names: Vec<&str> = manifest
            .tools
            .tools
            .iter()
            .map(|tool| tool.name.as_ref())
            .collect();
        assert_eq!(
            names,
            super::super::TOOLS,
            "every tool of the manifest is answered"
        );
        assert!(!manifest.resources.resources.is_empty());
        assert!(!manifest.templates.resource_templates.is_empty());
    }

    #[test]
    fn backtest_rule_is_listed_only_while_a_backtest_is_available() {
        let manifest = Manifest::load("1.2.3");
        let names = |advertised: bool| -> Vec<String> {
            listed_tools(&manifest.tools, advertised)
                .tools
                .iter()
                .map(|tool| tool.name.to_string())
                .collect()
        };
        assert_eq!(names(false).len(), 14);
        assert!(!names(false).contains(&"backtest_rule".to_owned()));
        let listed = names(true);
        assert_eq!(listed.len(), 15);
        assert_eq!(listed.last().map(String::as_str), Some("backtest_rule"));
        // The registry says a backtest has shipped: the server lists the tool.
        assert!(super::super::backtest::advertised());
        assert_eq!(
            listed_tools(&manifest.tools, super::super::backtest::advertised())
                .tools
                .len(),
            15
        );
        // The definition reads, and is the tool's own.
        let definition = super::super::backtest::definition();
        assert_eq!(definition["name"], super::super::backtest::TOOL);
        assert_eq!(definition["inputSchema"]["type"], "object");
        assert_eq!(definition["annotations"]["openWorldHint"], true);
    }

    #[test]
    fn a_known_method_with_unreadable_params_is_invalid_params() {
        for method in ["tools/call", "resources/read", "initialize", "tasks/get"] {
            let error = unhandled(method.to_owned());
            assert_eq!(error.code, ErrorCode::INVALID_PARAMS, "{method}");
            assert_eq!(error.data, Some(json!(method)));
        }
        let error = unhandled("tools/nothing".to_owned());
        assert_eq!(error.code, ErrorCode::METHOD_NOT_FOUND);
        assert_eq!(error.message, "Method not found");
    }

    #[test]
    fn an_error_keeps_its_code_and_data() {
        let error = json!({"code": -32602, "message": "Unknown resource: x", "data": {"uri": "x"}});
        let data = error_data(&error);
        assert_eq!(data.code, ErrorCode::INVALID_PARAMS);
        assert_eq!(data.message, "Unknown resource: x");
        assert_eq!(data.data, Some(json!({"uri": "x"})));
        assert_eq!(error_data(&json!({})).code, ErrorCode::INTERNAL_ERROR);
    }

    #[test]
    fn a_catalogue_tool_refuses_where_there_is_no_workspace() {
        // C1 (smoke test): started in an empty folder, or with
        // OPENTIDE_REPO_ROOT naming none, the server answered an empty
        // catalogue and `validation_report` said `ok: true`.
        let scratch = tempfile::tempdir().unwrap();
        let empty = scratch.path().join("empty");
        std::fs::create_dir_all(&empty).unwrap();
        let missing = scratch.path().join("missing");
        let text = |server: &Server, tool: &str, arguments: Value| -> (Value, String) {
            let arguments = serde_json::from_value(arguments).unwrap();
            let Answer::Result(result) = server.call(tool, &arguments) else {
                panic!("not a result");
            };
            let text = result["content"][0]["text"]
                .as_str()
                .unwrap_or("")
                .to_owned();
            (result, text)
        };
        let in_empty = Server::new(
            Env::from_pairs::<&str, &str>([]),
            Some(empty.clone()),
            None,
            "1",
            None,
        );
        let (result, said) = text(&in_empty, "validation_report", json!({}));
        assert_eq!(result["isError"], true, "{said}");
        assert!(
            said.contains("workspace_not_found: no detection workspace at"),
            "{said}"
        );
        let (result, said) = text(&in_empty, "search", json!({"query": "x"}));
        assert_eq!(result["isError"], true, "{said}");
        // `explain` needs no workspace.
        let (result, said) = text(&in_empty, "explain", json!({"code": "yaml_parse"}));
        assert_ne!(result["isError"], true, "{said}");
        // A workspace made while the server runs is served.
        std::fs::create_dir_all(empty.join(".opentide")).unwrap();
        let (_, said) = text(&in_empty, "validation_report", json!({}));
        assert!(!said.contains("workspace_not_found"), "{said}");

        let shown = missing.to_string_lossy().into_owned();
        let named = Server::new(
            Env::from_pairs([("OPENTIDE_REPO_ROOT", shown.as_str())]),
            Some(empty.clone()),
            None,
            "1",
            None,
        );
        let (result, said) = text(&named, "validation_report", json!({}));
        assert_eq!(result["isError"], true, "{said}");
        assert!(
            said.contains(&format!(
                "workspace_not_found: OPENTIDE_REPO_ROOT names {shown}, which is not a folder"
            )),
            "{said}"
        );

        // A repository root with no markers and its detections in
        // OPENTIDE_TIDE_WORKSPACE is a workspace, as the command line
        // serves it (`commands::unplaced_root`).
        let mono = scratch.path().join("mono");
        std::fs::create_dir_all(mono.join("detections/.opentide")).unwrap();
        let root = mono.to_string_lossy().into_owned();
        let detections = mono.join("detections").to_string_lossy().into_owned();
        let split = Server::new(
            Env::from_pairs([
                ("OPENTIDE_REPO_ROOT", root.as_str()),
                ("OPENTIDE_TIDE_WORKSPACE", detections.as_str()),
            ]),
            Some(empty.clone()),
            None,
            "1",
            None,
        );
        for (tool, arguments) in [
            ("validation_report", json!({})),
            ("search", json!({"query": "x"})),
        ] {
            let (result, said) = text(&split, tool, arguments);
            assert!(!said.contains("workspace_not_found"), "{tool}: {said}");
            assert_ne!(result["isError"], true, "{tool}: {said}");
        }
        // Every variable set must name a folder, the second one too.
        let gone = mono.join("gone").to_string_lossy().into_owned();
        let typo = Server::new(
            Env::from_pairs([
                ("OPENTIDE_REPO_ROOT", root.as_str()),
                ("OPENTIDE_TIDE_WORKSPACE", gone.as_str()),
            ]),
            Some(empty.clone()),
            None,
            "1",
            None,
        );
        let (result, said) = text(&typo, "search", json!({"query": "x"}));
        assert_eq!(result["isError"], true, "{said}");
        assert!(
            said.contains(&format!("OPENTIDE_TIDE_WORKSPACE names {gone}")),
            "{said}"
        );
    }

    #[test]
    fn a_configuration_file_that_does_not_parse_is_config_parse() {
        // D9, B10 (smoke test): MCP answered `command_failed` with an
        // absolute path and no position, where the command line says
        // `config_parse` and `path:line:column`.
        let dir = tempfile::tempdir().unwrap();
        let platforms = dir.path().join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("sentinel.toml"),
            "enabled = true\n[platform\n",
        )
        .unwrap();
        let server = Server::new(
            Env::from_pairs::<&str, &str>([]),
            Some(dir.path().to_path_buf()),
            None,
            "1",
            None,
        );
        for (tool, arguments) in [
            ("validation_report", json!({})),
            ("search", json!({"query": "x"})),
        ] {
            let arguments = serde_json::from_value(arguments).unwrap();
            let Answer::Result(result) = server.call(tool, &arguments) else {
                panic!("not a result");
            };
            let said = result["content"][0]["text"].as_str().unwrap_or("");
            assert_eq!(result["isError"], true, "{tool}: {said}");
            assert!(
                said.contains("config_parse: .opentide/configurations/platforms/sentinel.toml:2:"),
                "{tool}: {said}"
            );
        }
    }

    #[test]
    fn a_catalogue_tool_hears_the_launchs_workspace_problem() {
        let server = Server::new(
            Env::from_pairs::<&str, &str>([]),
            None,
            None,
            "1",
            Some("workspace_not_found: nothing here".into()),
        );
        let arguments = serde_json::from_value(json!({"queries": "loud"})).unwrap();
        let Answer::Result(result) = server.call("validation_report", &arguments) else {
            panic!("not a result");
        };
        assert_eq!(result["isError"], true);
        assert_eq!(
            result["content"][0]["text"],
            "Error executing tool validation_report: workspace_not_found: nothing here"
        );
        let Answer::Error(error) = server.read("opentide://index") else {
            panic!("a resource without a workspace is an error");
        };
        assert_eq!(error["message"], "Error reading resource opentide://index");
        let Answer::Result(_) = server.read("opentide://vocabularies") else {
            panic!("a bundled resource needs no workspace");
        };
    }

    /// #3707: each string and key is masked where it holds a secret, an
    /// escaped one too; numbers, booleans, null and the rest of each string
    /// are kept.
    #[test]
    fn an_answer_is_masked_in_every_string_and_key_and_nothing_else() {
        let redactor = Redactor::new(
            ["S3cret-v4lue".to_owned(), "qu\"ote-token".to_owned()],
            Vec::<String>::new(),
        );
        let answer = json!({
            "text": "Objective S3cret-v4lue not found",
            "content": [{"type": "text", "text": "{\"error\": \"qu\\\"ote-token\"}"}],
            "S3cret-v4lue": [1, true, null, "aS3cret-v4lueS3cret-v4lueb"],
            "kept": "S3cret-v4lu",
        });
        assert_eq!(
            masked(answer, &redactor),
            json!({
                "text": "Objective *** not found",
                "content": [{"type": "text", "text": "{\"error\": \"***\"}"}],
                "***": [1, true, null, "a******b"],
                "kept": "S3cret-v4lu",
            })
        );
        // No secret: the answer as it was, `***` and all.
        let plain = json!({"a": ["S3cret-v4lue", "***", 2]});
        assert_eq!(masked(plain.clone(), &Redactor::default()), plain);
    }

    /// #3901: keys that mask to one text are one key, the first in the
    /// object's key order with its value; a secret in a JSON document the
    /// answer carries as text is masked as JSON escapes it, a control
    /// character too.
    #[test]
    fn keys_that_mask_alike_keep_the_first_and_escaped_secrets_are_masked() {
        let redactor = Redactor::new(
            [
                "S3cret-v4lue".to_owned(),
                "Other-s3cret".to_owned(),
                "ctl\u{1}secret".to_owned(),
            ],
            Vec::<String>::new(),
        );
        // `***` sorts before any letter, `Other` before `S3cret`.
        assert_eq!(
            masked(json!({"S3cret-v4lue": 1, "Other-s3cret": 2}), &redactor),
            json!({"***": 2})
        );
        assert_eq!(
            masked(json!({"S3cret-v4lue": 1, "***": 3}), &redactor),
            json!({"***": 3})
        );
        let document = json!({"error": "ctl\u{1}secret"}).to_string();
        assert_eq!(document, "{\"error\":\"ctl\\u0001secret\"}");
        assert_eq!(
            masked(json!({"text": document}), &redactor),
            json!({"text": "{\"error\":\"***\"}"})
        );
    }

    /// The server reads its secrets from the folders a run would (`--repo`,
    /// both variables, the working directory), each relative one against
    /// the working directory; an empty variable names none.
    #[test]
    fn the_secrets_are_read_from_the_folders_a_run_reads() {
        let state = |env: Env, cwd: Option<&str>, repo: Option<&str>| State {
            env,
            cwd: cwd.map(PathBuf::from),
            repo: repo.map(str::to_owned),
            version: "1".to_owned(),
            workspace_problem: None,
        };
        let both = state(
            Env::from_pairs([
                ("OPENTIDE_REPO_ROOT", "/root"),
                ("OPENTIDE_TIDE_WORKSPACE", "tide"),
            ]),
            Some("/cwd"),
            Some("repo"),
        );
        assert_eq!(
            both.workspaces(),
            ["/cwd/repo", "/cwd/tide", "/root", "/cwd"].map(PathBuf::from)
        );
        let empty = state(
            Env::from_pairs([
                ("OPENTIDE_REPO_ROOT", ""),
                ("OPENTIDE_TIDE_WORKSPACE", "/tide"),
            ]),
            Some("/cwd"),
            Some("/repo"),
        );
        assert_eq!(
            empty.workspaces(),
            ["/repo", "/tide", "/cwd"].map(PathBuf::from)
        );
        // No working directory given: the process's.
        let here = std::env::current_dir().unwrap();
        let none = state(Env::from_pairs::<&str, &str>([]), None, Some("repo"));
        assert_eq!(none.workspaces(), [here.join("repo"), here]);
    }

    fn runtime() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap()
    }

    #[test]
    fn a_call_queued_when_the_session_ends_does_not_start() {
        let server = Server::new(Env::default(), None, None, "1", None);
        server
            .ending
            .over
            .store(true, std::sync::atomic::Ordering::SeqCst);
        let refused = runtime()
            .block_on(server.apart(&CancellationToken::new(), |_, _| "started"))
            .unwrap_err();
        assert_eq!(refused.message, "Request cancelled");
    }

    #[test]
    fn a_call_whose_work_panics_is_an_internal_error_and_the_next_one_runs() {
        let server = Server::new(Env::default(), None, None, "1", None);
        let runtime = runtime();
        let token = CancellationToken::new();
        let failed = runtime
            .block_on(server.apart(&token, |_, _| -> () { panic!("the work broke") }))
            .unwrap_err();
        assert_eq!(failed.code, ErrorCode::INTERNAL_ERROR);
        assert_eq!(failed.message, "the call stopped unexpectedly");
        let next = runtime.block_on(server.apart(&token, |_, _| 7));
        assert_eq!(next.unwrap(), 7);
    }

    #[test]
    fn a_query_run_hears_the_launchs_workspace_problem() {
        let server = Server::new(
            Env::from_pairs::<&str, &str>([]),
            None,
            None,
            "1",
            Some("workspace_not_found: nothing here".into()),
        );
        let arguments =
            serde_json::from_value(json!({"platform": "sentinel", "query": "Heartbeat"})).unwrap();
        let Answer::Result(result) = server.call("run_query", &arguments) else {
            panic!("not a result");
        };
        assert_eq!(result["isError"], true);
        assert_eq!(
            result["content"][0]["text"],
            "Error executing tool run_query: workspace_not_found: nothing here"
        );
    }
}
