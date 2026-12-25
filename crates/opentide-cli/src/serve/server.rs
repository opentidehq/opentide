//! The JSON-RPC loop: reads requests, runs commands one at a time, writes answers.
//!
//! [`Server::receive`] takes each line on the reading thread: a parse error
//! or an invalid request is answered at once, `$/cancelRequest` and `exit`
//! act at once, and everything else is queued. [`Server::serve`] handles the
//! queue in order on its own thread, so `invalidate` takes effect after the
//! running command and before the next one. Answers go through one writer,
//! under a lock; once a write fails the client has gone and the session
//! ends. A message whose handling fails unexpectedly is answered `-32603`
//! and the loop goes on.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{BufRead, BufReader, Read};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use serde::Deserialize as _;

use super::runner::{EventSink, Job, RunOutcome, RunRequest, Runner, compact, failure};
use crate::envelope::INTERRUPTED_EXIT_CODE;
use crate::json::{Json, Object};

/// How long the loop waits for a message before it checks `stop` again.
const STOP_POLL: Duration = Duration::from_millis(100);

/// `initialize`'s `protocol`: bumped only when a message changes meaning.
pub const PROTOCOL_VERSION: i64 = 1;

/// JSON-RPC 2.0's error codes.
pub const PARSE_ERROR: i64 = -32700;
/// The message is not a request.
pub const INVALID_REQUEST: i64 = -32600;
/// No such method.
pub const METHOD_NOT_FOUND: i64 = -32601;
/// The parameters are wrong.
pub const INVALID_PARAMS: i64 = -32602;
/// The server failed handling the message.
pub const INTERNAL_ERROR: i64 = -32603;

/// Writes one message (a JSON text without its newline).
pub type Writer = Box<dyn Fn(&str) -> std::io::Result<()> + Send + Sync>;

/// The loop, shared by the reading thread, the serving thread and the runs.
#[derive(Clone)]
pub struct Server {
    inner: Arc<Inner>,
}

struct Inner {
    write: Writer,
    /// Held while writing; `true` once a write failed.
    output_closed: Mutex<bool>,
    runner: Arc<dyn Runner>,
    queue: Mutex<VecDeque<Option<Json>>>,
    ready: Condvar,
    state: Mutex<State>,
    version: String,
    /// The client's input, read on this thread when no thread reads it
    /// ([`Server::read_inline`]: the WASI build, which has no threads).
    inline: Mutex<Option<Lines<Box<dyn Read + Send>>>>,
    /// The client's `opentide/fetch`, once `initialize` asked for it: the
    /// requests in flight, and the transport factory every run's tenant
    /// clients use until the server ends.
    fetch: Mutex<
        Option<(
            Arc<super::fetch::Fetcher>,
            opentide_connectors::transport::Installed,
        )>,
    >,
}

/// The lines of a stream, one at a time, without their `\n`; a last line
/// without one is read at the end of input.
///
/// Read with [`BufRead::read_until`], as the MCP server does (linear in the
/// line's length, std's documented behaviour). No length is capped, as in the
/// MCP server: the client owns this pipe and a message is parsed whole, so a
/// cap would be a protocol change with an error of its own (#2934).
pub struct Lines<R> {
    source: BufReader<R>,
    ended: bool,
}

impl<R: Read> Lines<R> {
    /// The lines `source` will give.
    pub fn new(source: R) -> Lines<R> {
        Lines {
            source: BufReader::new(source),
            ended: false,
        }
    }

    /// The next line already read, without reading more: `None` when no
    /// whole line is waiting (a last line without its `\n` waits for the end
    /// of input).
    pub fn buffered_line(&mut self) -> Option<Vec<u8>> {
        let waiting = self.source.buffer();
        let end = waiting.iter().position(|byte| *byte == b'\n')?;
        let line = waiting[..end].to_vec();
        self.source.consume(end + 1);
        Some(line)
    }

    /// The next line, reading as much as it takes; `None` at the end of
    /// input (or once reading fails).
    pub fn next_line(&mut self) -> Option<Vec<u8>> {
        if self.ended {
            return None;
        }
        let mut line = Vec::new();
        match self.source.read_until(b'\n', &mut line) {
            Ok(_) if line.last() == Some(&b'\n') => {
                line.pop();
                Some(line)
            }
            // The end of input, or a failed read: what came is the last line.
            _ => {
                self.ended = true;
                (!line.is_empty()).then_some(line)
            }
        }
    }
}

#[derive(Default)]
struct State {
    /// The run in progress: its id, as a key, and its job.
    active: Option<(String, Arc<Job>)>,
    /// Ids of queued runs a cancel named: each is answered 130 when reached.
    cancelled: HashSet<String>,
    /// Ids of the runs queued and not yet reached, each as often as queued.
    queued: HashMap<String, usize>,
    shut_down: bool,
    /// Set by `exit` or the end of input: queued runs answer 130 unrun.
    closing: bool,
    digest: Option<String>,
}

/// A request id as a set member.
fn id_key(id: &Json) -> String {
    compact(id)
}

/// One line from the client as a message. It is read into serde_json's
/// map first, where a key written twice keeps its last value, so every
/// object in a message has each key once.
fn parse_message(text: &str) -> Result<Json, serde_json::Error> {
    serde_json::from_str::<serde_json::Value>(text).and_then(Json::deserialize)
}

/// A protocol problem, answered with a JSON-RPC error.
struct ProtocolError(i64, &'static str);

/// `run`'s `argv`, `cwd` and `env`, or the error it is answered with.
fn run_params(params: &Json) -> Result<RunRequest, ProtocolError> {
    let Json::Object(_) = params else {
        return Err(ProtocolError(
            INVALID_PARAMS,
            "run takes an object: {argv, cwd?, env?}",
        ));
    };
    let bad_argv = ProtocolError(
        INVALID_PARAMS,
        "run needs argv: a non-empty list of strings",
    );
    let Some(Json::Array(items)) = params.get("argv") else {
        return Err(bad_argv);
    };
    let mut argv = Vec::with_capacity(items.len());
    for item in items {
        let Json::Str(text) = item else {
            return Err(bad_argv);
        };
        argv.push(text.clone());
    }
    if argv.is_empty() {
        return Err(bad_argv);
    }
    let cwd = match params.get("cwd") {
        None | Some(Json::Null) => None,
        Some(Json::Str(text)) => Some(text.clone()),
        Some(_) => return Err(ProtocolError(INVALID_PARAMS, "cwd must be a string")),
    };
    let env = match params.get("env") {
        None | Some(Json::Null) => None,
        Some(Json::Object(members)) => {
            let mut pairs: Vec<(String, String)> = Vec::new();
            for (name, value) in members {
                let Json::Str(value) = value else {
                    return Err(ProtocolError(
                        INVALID_PARAMS,
                        "env must map names to strings",
                    ));
                };
                pairs.push((name.clone(), value.clone()));
            }
            Some(pairs)
        }
        Some(_) => {
            return Err(ProtocolError(
                INVALID_PARAMS,
                "env must map names to strings",
            ));
        }
    };
    // --json is implied. A leading copy is dropped; any other stays where it
    // is: it may be an option's value (`--query --json`) or follow `--`.
    let start = argv.iter().take_while(|token| *token == "--json").count();
    argv.drain(..start);
    if argv.is_empty() {
        return Err(ProtocolError(
            INVALID_PARAMS,
            "run needs argv: a command to run",
        ));
    }
    Ok(RunRequest { argv, cwd, env })
}

/// sha256 of `opentide --json commands`'s document without `duration_ms`,
/// its keys sorted at every level and written compactly: the digest names
/// the command tree and nothing about the run that printed it.
pub fn commands_digest(document: &Json) -> String {
    fn sorted(value: &Json) -> Json {
        match value {
            Json::Object(members) => {
                let mut members: Object = members
                    .iter()
                    .map(|(key, value)| (key.clone(), sorted(value)))
                    .collect();
                members.sort_keys();
                Json::Object(members)
            }
            Json::Array(items) => Json::Array(items.iter().map(sorted).collect()),
            other => other.clone(),
        }
    }
    let stable = match document {
        Json::Object(members) => Json::Object(
            members
                .iter()
                .filter(|(key, _)| *key != "duration_ms")
                .map(|(key, value)| (key.clone(), value.clone()))
                .collect(),
        ),
        other => other.clone(),
    };
    opentide_core::text::sha256_hex(compact(&sorted(&stable)).as_bytes())
}

impl Server {
    /// A server that answers through `write` and runs through `runner`;
    /// `version` is the package's, which `initialize` names.
    pub fn new(write: Writer, runner: Arc<dyn Runner>, version: &str) -> Server {
        Server {
            inner: Arc::new(Inner {
                write,
                output_closed: Mutex::new(false),
                runner,
                queue: Mutex::new(VecDeque::new()),
                ready: Condvar::new(),
                state: Mutex::new(State::default()),
                version: version.to_owned(),
                inline: Mutex::new(None),
                fetch: Mutex::new(None),
            }),
        }
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.inner
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    // --- output ---------------------------------------------------------------------

    /// Writes `message`; once a write fails, nothing more is written and the
    /// session ends.
    pub fn send(&self, message: &str) {
        {
            let mut closed = self
                .inner
                .output_closed
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if *closed {
                return;
            }
            if (self.inner.write)(message).is_ok() {
                return;
            }
            *closed = true;
        }
        tracing::debug!("serve_output_closed");
        self.close();
    }

    fn respond(&self, id: &Json, result: &str) {
        self.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{result}}}",
            compact(id)
        ));
    }

    fn error(&self, id: &Json, code: i64, message: &str) {
        self.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"error\":{{\"code\":{code},\"message\":{}}}}}",
            compact(id),
            compact(&Json::str(message))
        ));
    }

    fn progress(&self, id: &Json, event: &str) {
        self.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"progress\",\"params\":{{\"id\":{},\"event\":{event}}}}}",
            compact(id)
        ));
    }

    // --- input ----------------------------------------------------------------------

    /// Reads the client's input on the serving thread instead of a reading
    /// thread of its own (the WASI build, which has none): [`Server::serve`]
    /// takes a line from `source` whenever its queue is empty.
    pub fn read_inline(&self, source: Box<dyn Read + Send>) {
        *self
            .inner
            .inline
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(Lines::new(source));
    }

    /// Reads one line of the inline input ([`Server::read_inline`]) and takes
    /// it, with every other whole line that read brought, as the reading
    /// thread takes lines as fast as they come; at the end of input, closes
    /// it. Returns whether a line came. A part of the server that waits for the
    /// client's answer to a request of its own (a host-handled request)
    /// pumps until that answer is taken; the other messages queue as usual.
    /// Without inline input it reads nothing and returns `false`.
    pub fn pump(&self) -> bool {
        let lines = {
            let mut inline = self
                .inner
                .inline
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let Some(source) = inline.as_mut() else {
                return false;
            };
            match source.next_line() {
                Some(first) => {
                    let mut lines = vec![first];
                    while let Some(line) = source.buffered_line() {
                        lines.push(line);
                    }
                    Some(lines)
                }
                None => {
                    *inline = None;
                    None
                }
            }
        };
        match lines {
            Some(lines) => {
                for line in lines {
                    self.receive(&line);
                }
                true
            }
            None => {
                self.close_input();
                false
            }
        }
    }

    /// Whether the input is read on the serving thread.
    fn reads_inline(&self) -> bool {
        self.inner
            .inline
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .is_some()
    }

    /// Takes one line from the client, on the reading thread.
    pub fn receive(&self, line: &[u8]) {
        let text = String::from_utf8_lossy(line);
        if text.trim().is_empty() {
            return;
        }
        let message = match parse_message(&text) {
            Ok(message) => message,
            Err(problem) => {
                self.error(&Json::Null, PARSE_ERROR, &format!("Parse error: {problem}"));
                return;
            }
        };
        if let Json::Array(_) = message {
            self.error(
                &Json::Null,
                INVALID_REQUEST,
                "Batches are not supported: send one message a line",
            );
            return;
        }
        let method = match message.get("method") {
            Some(Json::Str(method)) => method.clone(),
            _ if self.answered_fetch(&message) => return,
            _ => {
                let id = message.get("id").cloned().unwrap_or(Json::Null);
                self.error(&id, INVALID_REQUEST, "Invalid request: no method");
                return;
            }
        };
        match method.as_str() {
            "$/cancelRequest" => {
                if let Some(params @ Json::Object(_)) = message.get("params")
                    && let Some(id) = params.get("id")
                {
                    self.cancel(id);
                }
                return;
            }
            "exit" => {
                self.close();
                return;
            }
            "run" => {
                if let Some(id) = message.get("id") {
                    *self.state().queued.entry(id_key(id)).or_default() += 1;
                }
            }
            _ => {}
        }
        self.push(Some(message));
    }

    /// Hands the client's answer to one of the server's `opentide/fetch`
    /// requests to the run waiting for it; whether *message* was one.
    fn answered_fetch(&self, message: &Json) -> bool {
        let Some(Json::Str(id)) = message.get("id") else {
            return false;
        };
        if !id.starts_with(super::fetch::ID_PREFIX) {
            return false;
        }
        let reply = match (message.get("result"), message.get("error")) {
            (Some(result), None) => Ok(result.clone()),
            (None, Some(error)) => Err(error.clone()),
            _ => return false,
        };
        let fetcher = self
            .inner
            .fetch
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .map(|(fetcher, _)| Arc::clone(fetcher));
        fetcher.is_some_and(|fetcher| fetcher.deliver(id, reply))
    }

    /// Has every run's tenant requests made by the client from now on
    /// (`initialize`'s `capabilities.fetch`).
    fn enable_fetch(&self) {
        let mut slot = self
            .inner
            .fetch
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if slot.is_some() {
            return;
        }
        let writer = Arc::downgrade(&self.inner);
        let runs = Arc::downgrade(&self.inner);
        let input = Arc::downgrade(&self.inner);
        let jobs = Arc::downgrade(&self.inner);
        let fetcher = super::fetch::Fetcher::with_input(
            move |message: &str| {
                if let Some(inner) = writer.upgrade() {
                    Server { inner }.send(message);
                }
            },
            move || {
                let inner = runs.upgrade()?;
                let state = inner.state.lock().unwrap_or_else(PoisonError::into_inner);
                state.active.as_ref().map(|(id, _)| id.clone())
            },
            // Reads nothing unless the server reads its input inline (WASI).
            move || input.upgrade().is_some_and(|inner| Server { inner }.pump()),
            move || {
                jobs.upgrade().is_some_and(|inner| {
                    let state = inner.state.lock().unwrap_or_else(PoisonError::into_inner);
                    state
                        .active
                        .as_ref()
                        .is_some_and(|(_, job)| job.cancelled())
                })
            },
        );
        let installed =
            opentide_connectors::transport::install(super::fetch::ClientFetch::new(&fetcher));
        *slot = Some((fetcher, installed));
    }

    fn push(&self, message: Option<Json>) {
        self.inner
            .queue
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push_back(message);
        self.inner.ready.notify_all();
    }

    /// The client closed its input: as `exit`.
    pub fn close_input(&self) {
        self.close();
    }

    /// Stops the running command now and runs no queued one, then leaves:
    /// each queued `run` is answered 130, as a cancelled one is.
    pub fn close(&self) {
        if let Some((fetcher, _)) = self
            .inner
            .fetch
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
        {
            fetcher.close();
        }
        let active = {
            let mut state = self.state();
            state.closing = true;
            state.active.as_ref().map(|(_, job)| Arc::clone(job))
        };
        if let Some(job) = active
            && job.cancel()
        {
            self.inner.runner.interrupt();
        }
        self.push(None);
    }

    /// Cancels the `run` `id`: the running one now, a queued one when it is
    /// reached. A cancel for a run that has answered, or was never sent,
    /// changes nothing.
    pub fn cancel(&self, id: &Json) {
        let key = id_key(id);
        let job = {
            let mut state = self.state();
            match &state.active {
                Some((active, job)) if *active == key => Arc::clone(job),
                _ => {
                    if state.queued.get(&key).copied().unwrap_or_default() > 0 {
                        state.cancelled.insert(key);
                    }
                    return;
                }
            }
        };
        if job.cancel() {
            self.inner.runner.interrupt();
        }
    }

    /// How many queued runs a cancel named that have not been reached.
    pub fn pending_cancels(&self) -> usize {
        self.state().cancelled.len()
    }

    // --- the loop -------------------------------------------------------------------

    /// Handles queued messages until `exit` or the end of input. `stop` is
    /// polled while the queue is empty: when it answers true (Ctrl-C), the
    /// server closes and this returns `false`; otherwise `true`.
    pub fn serve(&self, stop: &dyn Fn() -> bool) -> bool {
        loop {
            let message = {
                let mut queue = self
                    .inner
                    .queue
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner);
                loop {
                    if let Some(message) = queue.pop_front() {
                        break message;
                    }
                    if stop() {
                        drop(queue);
                        self.close();
                        return false;
                    }
                    if self.reads_inline() {
                        drop(queue);
                        self.pump();
                        queue = self
                            .inner
                            .queue
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner);
                        continue;
                    }
                    queue = self
                        .inner
                        .ready
                        .wait_timeout(queue, STOP_POLL)
                        .unwrap_or_else(PoisonError::into_inner)
                        .0;
                }
            };
            let Some(message) = message else {
                return true;
            };
            let handled = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                self.handle(&message);
            }));
            if handled.is_err() {
                tracing::error!("serve_message_failed");
                if let Some(id) = message.get("id") {
                    self.error(id, INTERNAL_ERROR, "Internal error");
                }
            }
        }
    }

    fn handle(&self, message: &Json) {
        let method = match message.get("method") {
            Some(Json::Str(method)) => method.as_str(),
            _ => return,
        };
        let id = message.get("id");
        let params = match message.get("params") {
            None | Some(Json::Null) => Json::Object(Object::new()),
            Some(params) => params.clone(),
        };
        if method == "invalidate" {
            if let Some(Json::Array(paths)) = params.get("paths") {
                let paths: Vec<String> = paths.iter().map(Json::to_text).collect();
                self.inner.runner.invalidate(&paths);
                tracing::debug!(paths = paths.len(), "serve_invalidated");
            }
            return;
        }
        // An unknown notification is ignored, as JSON-RPC asks.
        let Some(id) = id else { return };
        if self.state().shut_down {
            if method == "run" {
                // It leaves the queue unrun.
                drop(self.reach(id));
            }
            self.error(id, INVALID_REQUEST, "The server is shut down; send exit");
            return;
        }
        match method {
            "initialize" => {
                let fetch = params
                    .get("capabilities")
                    .and_then(|capabilities| capabilities.get("fetch"))
                    == Some(&Json::Bool(true));
                if fetch {
                    self.enable_fetch();
                }
                let result = self.initialize(fetch);
                self.respond(id, &result);
            }
            "run" => match (self.reach(id), run_params(&params)) {
                (active, Ok(request)) => {
                    let outcome = self.run(id, &request, &active.job);
                    // It has its outcome: a cancel changes nothing from here on.
                    drop(active);
                    self.respond(id, &outcome.result_text());
                }
                (active, Err(ProtocolError(code, message))) => {
                    drop(active);
                    self.error(id, code, message);
                }
            },
            "shutdown" => {
                self.state().shut_down = true;
                self.respond(id, "null");
            }
            other => self.error(id, METHOD_NOT_FOUND, &format!("Method not found: {other}")),
        }
    }

    fn initialize(&self, fetch: bool) -> String {
        let known = self.state().digest.clone();
        let digest = known.unwrap_or_else(|| {
            let request = RunRequest {
                argv: vec!["commands".into()],
                ..RunRequest::default()
            };
            let runner = &self.inner.runner;
            let plan = runner.plan(&request);
            let outcome = runner.run(&request, &plan, &Arc::new(Job::default()), Arc::new(|_| {}));
            let digest = commands_digest(&outcome.document());
            self.state().digest = Some(digest.clone());
            digest
        });
        // A client that asked for `opentide/fetch` is told it is on; any
        // other gets the answer it always had.
        let capabilities = if fetch {
            ",\"capabilities\":{\"fetch\":true}"
        } else {
            ""
        };
        format!(
            "{{\"protocol\":{PROTOCOL_VERSION},\"version\":{},\"commands_digest\":{}{capabilities}}}",
            compact(&Json::str(&self.inner.version)),
            compact(&Json::str(digest))
        )
    }

    /// Takes the queued `run` *id* off the queue and makes it the active one,
    /// in one step: a cancel, or the end of input, finds it in one place or the
    /// other, never in neither (#4998). One that came first has already
    /// cancelled its job.
    fn reach(&self, id: &Json) -> Active<'_> {
        let key = id_key(id);
        let job = Arc::new(Job::default());
        let mut state = self.state();
        if let Some(count) = state.queued.get_mut(&key) {
            *count = count.saturating_sub(1);
            if *count == 0 {
                state.queued.remove(&key);
            }
        }
        if state.cancelled.remove(&key) || state.closing {
            job.cancel();
        }
        state.active = Some((key, Arc::clone(&job)));
        Active { server: self, job }
    }

    fn run(&self, id: &Json, request: &RunRequest, job: &Arc<Job>) -> RunOutcome {
        let runner = Arc::clone(&self.inner.runner);
        let plan = runner.plan(request);
        if job.cancelled() {
            return failure(&plan.words, "Interrupted", INTERRUPTED_EXIT_CODE);
        }
        let server = self.clone();
        let id_for_events = id.clone();
        let event: EventSink =
            Arc::new(move |event: String| server.progress(&id_for_events, &event));
        runner.run(request, &plan, job, event)
    }
}

/// The active run, until this is dropped (a panic of its runner included).
struct Active<'a> {
    server: &'a Server,
    job: Arc<Job>,
}

impl Drop for Active<'_> {
    fn drop(&mut self) {
        self.server.state().active = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A source that gives at most `step` bytes a read, as a pipe does, from
    /// `head`, then `fill` bytes of `b'x'`, then `tail`.
    struct Pipe {
        head: Vec<u8>,
        fill: usize,
        tail: Vec<u8>,
        step: usize,
    }

    impl Read for Pipe {
        fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
            let room = out.len().min(self.step);
            if !self.head.is_empty() {
                let n = room.min(self.head.len());
                out[..n].copy_from_slice(&self.head[..n]);
                self.head.drain(..n);
                return Ok(n);
            }
            if self.fill > 0 {
                let n = room.min(self.fill);
                out[..n].fill(b'x');
                self.fill -= n;
                return Ok(n);
            }
            let n = room.min(self.tail.len());
            out[..n].copy_from_slice(&self.tail[..n]);
            self.tail.drain(..n);
            Ok(n)
        }
    }

    fn pipe(head: &[u8], fill: usize, tail: &[u8], step: usize) -> Lines<Pipe> {
        Lines::new(Pipe {
            head: head.to_vec(),
            fill,
            tail: tail.to_vec(),
            step,
        })
    }

    #[test]
    fn lines_are_split_at_each_newline_however_the_reads_fall() {
        for step in [1, 2, 3, 8192] {
            let mut lines = pipe(b"a\nbc\n\r\n\nlast", 0, b"", step);
            let mut got = Vec::new();
            while let Some(line) = lines.next_line() {
                got.push(line);
            }
            let want: [&[u8]; 5] = [b"a", b"bc", b"\r", b"", b"last"];
            assert_eq!(got, want, "reads of {step}");
            assert_eq!(lines.next_line(), None, "reads of {step}");
        }
        let mut lines = pipe(b"", 0, b"", 8192);
        assert_eq!(lines.next_line(), None, "no input, no line");
        let mut lines = pipe(b"\n", 0, b"", 8192);
        assert_eq!(lines.next_line(), Some(Vec::new()), "an empty line");
        assert_eq!(lines.next_line(), None);
    }

    #[test]
    fn buffered_line_gives_the_whole_lines_a_read_brought_and_no_more() {
        let mut lines = pipe(b"one\ntwo\nthr", 0, b"", 8192);
        assert_eq!(lines.next_line().as_deref(), Some(&b"one"[..]));
        assert_eq!(lines.buffered_line().as_deref(), Some(&b"two"[..]));
        assert_eq!(lines.buffered_line(), None, "`thr` is not a whole line");
        assert_eq!(lines.next_line().as_deref(), Some(&b"thr"[..]));
        assert_eq!(lines.next_line(), None);
    }

    /// #2934: one line of 64 MiB, read 8 KiB at a time, is read in time that
    /// grows with its length. Searching `pending` again from its start after
    /// every read took about 8192 x 32 MiB byte comparisons, tens of seconds;
    /// the bound is generous for a loaded host and far under the old time.
    #[test]
    fn a_long_line_is_read_in_linear_time() {
        const LEN: usize = 64 << 20;
        let mut lines = pipe(b"", LEN, b"\nnext\n", 8192);
        let started = std::time::Instant::now();
        let line = lines.next_line().expect("the long line");
        let took = started.elapsed();
        assert_eq!(line.len(), LEN);
        assert!(line.iter().all(|byte| *byte == b'x'));
        assert_eq!(lines.next_line().as_deref(), Some(&b"next"[..]));
        assert!(
            took < Duration::from_secs(8),
            "64 MiB in 8 KiB reads took {took:?}"
        );
    }

    fn params(text: &str) -> Result<RunRequest, &'static str> {
        run_params(&parse_message(text).unwrap_or(Json::Null)).map_err(|ProtocolError(_, m)| m)
    }

    #[test]
    fn run_params_are_checked_before_the_command_runs() {
        for bad in [
            "null",
            "{}",
            "{\"argv\": []}",
            "{\"argv\": \"validate\"}",
            "{\"argv\": [1]}",
            "{\"argv\": [\"--json\"]}",
            "{\"argv\": [\"info\"], \"env\": {\"A\": 1}}",
            "{\"argv\": [\"info\"], \"env\": []}",
            "{\"argv\": [\"info\"], \"cwd\": 3}",
        ] {
            assert!(params(bad).is_err(), "{bad}");
        }
        for argv in [
            vec!["validate", "--", "--json"],
            vec!["query", "--platform", "sentinel", "--query", "--json"],
        ] {
            let text = |argv: &[&str]| {
                format!(
                    "{{\"argv\": {}}}",
                    compact(&Json::Array(argv.iter().map(|a| Json::str(*a)).collect()))
                )
            };
            let mut with_json = vec!["--json"];
            with_json.extend(&argv);
            for given in [text(&argv), text(&with_json)] {
                assert_eq!(
                    params(&given).map(|request| request.argv),
                    Ok(argv.iter().map(|a| (*a).to_owned()).collect::<Vec<_>>())
                );
            }
        }
    }

    #[test]
    fn a_key_written_twice_keeps_its_last_value() {
        let message = parse_message(
            "{\"method\": \"shutdown\", \"id\": 1, \"method\": \"run\", \
             \"params\": {\"id\": 1, \"id\": \"two\"}}",
        )
        .unwrap_or(Json::Null);
        assert_eq!(message.get("method"), Some(&Json::str("run")));
        assert_eq!(
            message.get("params").and_then(|params| params.get("id")),
            Some(&Json::str("two"))
        );
        let request = params(
            "{\"argv\": [\"info\"], \"argv\": [\"validate\"], \
             \"env\": {\"A\": \"1\", \"B\": \"b\", \"A\": \"2\"}}",
        );
        assert_eq!(
            request.as_ref().map(|request| request.argv.clone()),
            Ok(vec!["validate".to_owned()])
        );
        let mut env = request
            .ok()
            .and_then(|request| request.env)
            .unwrap_or_default();
        env.sort();
        assert_eq!(
            env,
            [
                ("A".to_owned(), "2".to_owned()),
                ("B".to_owned(), "b".to_owned())
            ]
        );
        // What JSON does not allow is still a parse error.
        assert!(parse_message("{\"a\": NaN}").is_err());
    }

    #[test]
    fn the_digest_ignores_the_duration() {
        let digest = |text: &str| commands_digest(&Json::parse(text).unwrap_or(Json::Null));
        assert_eq!(
            digest("{\"a\":1,\"duration_ms\":3}"),
            digest("{\"duration_ms\":9,\"a\":1}")
        );
        assert_ne!(digest("{\"a\":1}"), digest("{\"a\":2}"));
        // Compact JSON with the keys sorted, non-ASCII characters as written: the
        // digest must match the one computed outside Rust over that text.
        assert_eq!(
            digest("{\"b\":{\"z\":1,\"é\":[2]},\"a\":\"x\"}"),
            "dca7015199a10e069c267f7485ce26dac9e49b1e989dedd6db2c5e58add16e5f"
        );
    }

    use crate::serve::Plan;

    /// Runs that print an empty document.
    struct Quiet;

    impl Runner for Quiet {
        fn plan(&self, request: &RunRequest) -> Plan {
            Plan {
                words: request.argv.clone(),
                ..Plan::default()
            }
        }

        fn run(&self, _: &RunRequest, plan: &Plan, job: &Arc<Job>, _: EventSink) -> RunOutcome {
            job.finish();
            crate::serve::runner::document(&plan.words, "{}", 0)
        }

        fn interrupt(&self) {}

        fn invalidate(&self, _: &[String]) {}
    }

    /// A server and the messages it wrote.
    fn recorded() -> (Server, Arc<Mutex<Vec<Json>>>) {
        let written = Arc::new(Mutex::new(Vec::new()));
        let write: Writer = {
            let written = Arc::clone(&written);
            Box::new(move |message: &str| {
                written
                    .lock()
                    .unwrap()
                    .push(Json::parse(message).unwrap_or(Json::Null));
                Ok(())
            })
        };
        (Server::new(write, Arc::new(Quiet), "1.0.0"), written)
    }

    fn inline(text: &str) -> Box<dyn Read + Send> {
        Box::new(std::io::Cursor::new(text.as_bytes().to_vec()))
    }

    /// The messages a read brought are all taken before the first run starts:
    /// a cancellation that came with it stops it.
    #[test]
    fn a_server_reading_its_own_input_sees_a_cancel_before_the_run_it_names() {
        let (server, written) = recorded();
        server.read_inline(inline(concat!(
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"run\",\"params\":{\"argv\":[\"info\"]}}\n",
            "{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":1}}\n",
        )));
        assert!(server.serve(&|| false), "the input ended");
        let written = written.lock().unwrap();
        assert_eq!(written.len(), 1, "{written:?}");
        assert_eq!(written[0].get("id"), Some(&Json::Int(1)));
        assert_eq!(
            written[0]
                .get("result")
                .and_then(|result| result.get("exit_code")),
            Some(&Json::Int(i64::from(INTERRUPTED_EXIT_CODE)))
        );
    }

    #[test]
    fn a_server_reads_nothing_itself_without_an_input_of_its_own_or_after_its_end() {
        let (server, _written) = recorded();
        assert!(!server.pump());
        server.read_inline(inline("\n"));
        assert!(server.pump(), "a line came");
        assert!(!server.pump(), "the input ended");
        assert!(!server.reads_inline());
        assert!(
            server.serve(&|| false),
            "the end of input closes the server"
        );
    }

    #[test]
    fn an_answer_to_no_request_of_the_servers_is_an_invalid_request() {
        let (server, written) = recorded();
        server.receive(br#"{"jsonrpc":"2.0","id":"theirs-1","result":{}}"#);
        let written = written.lock().unwrap();
        assert_eq!(written.len(), 1, "{written:?}");
        assert_eq!(written[0].get("id"), Some(&Json::str("theirs-1")));
        assert_eq!(
            written[0].get("error").and_then(|error| error.get("code")),
            Some(&Json::Int(INVALID_REQUEST))
        );
    }

    #[test]
    fn a_second_initialize_keeps_the_requests_still_waiting() {
        let (server, written) = recorded();
        server.enable_fetch();
        let fetcher = server
            .inner
            .fetch
            .lock()
            .unwrap()
            .as_ref()
            .map(|(fetcher, _)| Arc::clone(fetcher))
            .expect("fetch is on");
        let (id, mut reply) = fetcher.ask(Json::Null);
        server.enable_fetch();
        server.receive(format!(r#"{{"jsonrpc":"2.0","id":"{id}","result":7}}"#).as_bytes());
        assert_eq!(reply.try_recv().expect("answered"), Ok(Json::Int(7)));
        assert_eq!(written.lock().unwrap().len(), 1, "only the request");
    }

    #[test]
    fn a_document_that_is_no_object_is_digested_as_it_is() {
        let digest = |text: &str| commands_digest(&Json::parse(text).unwrap());
        assert_ne!(digest("[1]"), digest("[2]"));
        assert_eq!(digest("[1]"), opentide_core::text::sha256_hex(b"[1]"));
    }
}
