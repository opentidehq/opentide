//! Verus: out of scope (rule 4): a command's I/O, over the workspace's files and the network.
//!
//! `opentide deploy change-states --output FILE` (deployment-state 1.30,
//! "Forge answers", CI requirement 10): asks the forge the generated
//! `staging_cleanup` and production jobs run on for the state of every
//! change an inflight record names, and writes the answers as a
//! `--change-states` file for `opentide deploy retire-staging` and for the
//! fold of a `RELEASE` deploy (#4438).
//!
//! The file is all or nothing. Any fault (a record that does not read, a
//! variable the forge needs that is not set, a request that fails once its
//! retries are spent, an answer that does not read, the time limit) writes
//! no file and removes the change-states file *FILE* names (anything else
//! there is left): the job then runs without `--change-states`, so a closed
//! change waits for the age rule (`inflight_max_age`) in `retire-staging`,
//! and a `RELEASE` fold guesses from the rule versions. A change the forge holds in a passing state (a
//! GitLab merge request being `locked`, an Azure DevOps pull request
//! `notSet`), or answers HTTP 404 for, is left out of the file, and only the
//! age rule retires its copies; when every change answers 404 the
//! repository itself is asked, so a token that cannot see it fails the run.
//! A change every record marks merged is not asked. *FILE* inside the
//! workspace's `.opentide/` is refused. The file is checked against the rules
//! `--change-states` reads ([`ChangeStates::parse`]) before it is written,
//! and written whole, by a rename.
//!
//! Only a read token is sent, the job's own where it has one: GitHub's `GITHUB_TOKEN` (the
//! workflow grants `pull-requests: read`), GitLab's `CI_JOB_TOKEN`
//! (`JOB-TOKEN`, which may read the project's merge requests), or the
//! `OPENTIDE_FORGE_TOKEN` a project sets in its place (`PRIVATE-TOKEN`, a
//! `read_api` token), and Azure DevOps' `SYSTEM_ACCESSTOKEN`. An Azure
//! pipeline that builds a GitHub repository asks GitHub, for which it holds
//! no token of its own: it sends `OPENTIDE_FORGE_TOKEN`. A token is sent
//! over `https` only, except to this machine. Change numbers are read as
//! JSON whole numbers from 1 and are path segments of the URL, never text
//! spliced into it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use opentide_compile::git::Ci;
use opentide_connectors::transport::Method;
use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};
use opentide_workspace::state::fold::ChangeStates;
use opentide_workspace::state::inflight::Forge;
use serde_json::Value;
use tokio_util::sync::CancellationToken;

use super::deploy_replay::{FALCO_RECORDS, MACROS_RECORDS, RECORDS};
use super::deploy_retire_staging::FORGE_UNKNOWN;
use super::result::{ExitCode, Status};
use super::{Report, counted};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};

/// The command's name in its `--json` document.
pub const COMMAND: &str = "deploy change-states";

/// The forge's answers could not all be read: no file is written.
pub const UNANSWERED: &str = "change_states_unanswered";

/// A request's timeout: the job falls back to the age rule rather than wait.
const TIMEOUT: Duration = Duration::from_secs(30);

/// The longest the questions may take in all, retries and `Retry-After`
/// waits included: past it no further change is asked, and no file is
/// written.
pub const TOTAL: Duration = Duration::from_secs(300);

/// `--output` names a file under `.opentide/`: refused, and nothing written
/// or removed.
pub const OUTPUT_REFUSED: &str = "change_states_output_refused";

/// The variable that holds a read token of the forge where the job's own
/// does not read its changes: on GitLab, a `read_api` token, sent as
/// `PRIVATE-TOKEN`, when the job token may not read merge requests; on an
/// Azure pipeline that builds a GitHub repository, a GitHub token.
pub const FORGE_TOKEN: &str = "OPENTIDE_FORGE_TOKEN";

/// The command's options.
#[derive(Debug, Default)]
pub struct Args {
    /// `--forge`: the forge to ask, else the CI's.
    pub forge: Option<String>,
    /// `--output`: the file to write, relative to the working directory.
    pub output: String,
}

/// What the command runs with.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The process's environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed: no request is sent after it.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// The longest the questions may take in all ([`TOTAL`] from the
    /// command line).
    pub time_limit: Duration,
}

/// A change's state, as the file writes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// Merged into the default branch.
    Merged,
    /// Open.
    Open,
    /// Closed without merging into the default branch (a stacked pull
    /// request merged into another branch included).
    Closed,
}

impl State {
    /// The word the file writes.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Merged => "merged",
            Self::Open => "open",
            Self::Closed => "closed",
        }
    }
}

/// What the forge answered, by change number.
struct Answers {
    forge: Forge,
    path: String,
    states: BTreeMap<u64, State>,
    /// Changes in a passing state: left out of the file.
    unanswered: Vec<u64>,
    /// Changes the forge does not know (HTTP 404), with the record that
    /// names each: left out of the file.
    not_found: Vec<(u64, String)>,
}

/// Runs the command.
pub fn report(args: &Args, cx: &Context<'_>) -> Report {
    let output = cx.cwd.join(&args.output);
    match run(args, cx, &output) {
        Ok(answers) => answers.report(),
        // Nothing at a refused path is touched.
        Err((code, message)) if code == OUTPUT_REFUSED => refused(code, &message),
        Err((code, message)) => {
            let message = match discard(&output) {
                Ok(()) => message,
                Err(why) => format!("{message}; {why}"),
            };
            refused(code, &message)
        }
    }
}

/// Whether *output* is in the `.opentide` folder of the workspace at
/// *root*, at any depth: its parent folder with links resolved (as written
/// when it does not exist yet), taken relative to the workspace, has a part
/// that is `.opentide` in any letter case. A folder above the workspace
/// with that name does not count.
fn under_opentide(output: &Path, root: &Path) -> bool {
    let resolved = |path: &Path| std::fs::canonicalize(path).unwrap_or_else(|_| lexical(path));
    let parent = output.parent().map_or_else(|| lexical(output), resolved);
    let root = resolved(root);
    parent.strip_prefix(&root).is_ok_and(|inside| {
        inside
            .components()
            .any(|part| part.as_os_str().eq_ignore_ascii_case(".opentide"))
    })
}

/// *path* with `.` and `..` folded away, without reading the disk.
fn lexical(path: &Path) -> PathBuf {
    let mut folded = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::ParentDir => {
                folded.pop();
            }
            std::path::Component::CurDir => {}
            other => folded.push(other),
        }
    }
    folded
}

/// Removes the change-states file at *output*, so a run that could not ask
/// the forge leaves no answer behind. A file there that is not a
/// change-states file is left as it is: it was never this command's.
///
/// # Errors
///
/// The file could not be read or removed, or is not a change-states file.
pub fn discard(output: &Path) -> Result<(), String> {
    let text = match std::fs::read_to_string(output) {
        Ok(text) => text,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => {
            return Err(format!("{} could not be read ({error})", output.display()));
        }
    };
    if ChangeStates::parse(&text).is_err() {
        return Err(format!(
            "{} is not a change-states file, and is left as it is",
            output.display()
        ));
    }
    std::fs::remove_file(output)
        .map_err(|error| format!("{} could not be removed ({error})", output.display()))
}

/// A run that wrote no file.
fn refused(code: &str, message: &str) -> Report {
    let mut report = Report::completed(COMMAND, []);
    report.outcome.status = Status::Failed;
    message.clone_into(&mut report.outcome.message);
    report.outcome.exit_code = ExitCode::Failure;
    report.outcome.failure = Some(Failure::new(code, message.to_owned()));
    report
}

impl Answers {
    fn report(self) -> Report {
        let states = Object::from_iter(
            self.states
                .iter()
                .map(|(number, state)| (number.to_string(), Json::str(state.as_str()))),
        );
        let int = |count: usize| Json::Int(i64::try_from(count).unwrap_or(i64::MAX));
        let mut report = Report::completed(
            COMMAND,
            [
                ("forge".to_owned(), Json::str(self.forge.as_str())),
                ("path".to_owned(), Json::str(&self.path)),
                ("states".to_owned(), Json::Object(states)),
                (
                    "not_found".to_owned(),
                    Json::Array(
                        self.not_found
                            .iter()
                            .map(|(number, record)| {
                                Json::Object(Object::from([
                                    (
                                        "number".to_owned(),
                                        Json::Int(i64::try_from(*number).unwrap_or(i64::MAX)),
                                    ),
                                    ("record".to_owned(), Json::str(record)),
                                ]))
                            })
                            .collect(),
                    ),
                ),
                (
                    "unanswered".to_owned(),
                    Json::Array(
                        self.unanswered
                            .iter()
                            .map(|number| Json::Int(i64::try_from(*number).unwrap_or(i64::MAX)))
                            .collect(),
                    ),
                ),
            ],
        );
        let count = |state: State| self.states.values().filter(|s| **s == state).count();
        report.outcome.summary = Object::from([
            ("merged".to_owned(), int(count(State::Merged))),
            ("open".to_owned(), int(count(State::Open))),
            ("closed".to_owned(), int(count(State::Closed))),
            ("unanswered".to_owned(), int(self.unanswered.len())),
            ("not_found".to_owned(), int(self.not_found.len())),
        ]);
        report.outcome.message = format!(
            "Asked {} for {} · {} merged, {} open, {} closed",
            self.forge.as_str(),
            counted(
                self.states.len() + self.unanswered.len() + self.not_found.len(),
                "change"
            ),
            count(State::Merged),
            count(State::Open),
            count(State::Closed),
        );
        let not_found = self.not_found.iter().map(|(number, record)| {
            format!(
                "change_not_found: {} has no change {number} (HTTP 404), which {record} names; left out of {}, it is left to the age rule (inflight_max_age)",
                self.forge.as_str(),
                self.path
            )
        });
        report.warnings = self
            .unanswered
            .iter()
            .map(|number| {
                format!(
                    "change_state_unknown: {} change {number} is in a passing state; left out of {}, it is left to the age rule (inflight_max_age)",
                    self.forge.as_str(),
                    self.path
                )
            })
            .chain(not_found)
            .collect();
        report
    }
}

fn run(args: &Args, cx: &Context<'_>, output: &Path) -> Result<Answers, (&'static str, String)> {
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let forge = match &args.forge {
        Some(name) => Forge::parse(name).ok_or_else(|| {
            (
                FORGE_UNKNOWN,
                format!("--forge {name}: not github, gitlab or azure"),
            )
        })?,
        None => opentide_compile::generate::inflight::forge(&lookup).ok_or_else(|| {
            (
                FORGE_UNKNOWN,
                "no CI forge: pass --forge github, gitlab or azure".to_owned(),
            )
        })?,
    };
    let (_, options) = super::placement(cx.repo, cx.env, cx.cwd);
    let workspace = super::open_coded(COMMAND, options)?;
    if under_opentide(output, workspace.root()) {
        return Err((
            OUTPUT_REFUSED,
            format!(
                "--output {} is under .opentide/, which holds the workspace's own state: \
                 name a file outside it",
                args.output
            ),
        ));
    }
    let numbers = recorded_changes(workspace.root(), forge).map_err(|why| (UNANSWERED, why))?;
    // No change to ask about needs no token: a pipeline whose forge cannot
    // be asked (an Azure pipeline on GitHub without its token) still writes
    // the empty answer, and the deploys after it run without a warning.
    let (states, unanswered, not_found) = if numbers.is_empty() {
        (BTreeMap::new(), Vec::new(), Vec::new())
    } else {
        let asker = Asker::new(forge, workspace.root(), cx).map_err(|why| (UNANSWERED, why))?;
        ask_all(&asker, numbers, cx)?
    };
    let text = render(forge, &states);
    ChangeStates::parse(&text).map_err(|why| {
        (
            UNANSWERED,
            format!("the answers do not make a change-states file: {why}"),
        )
    })?;
    write_whole(output, &text).map_err(|why| (UNANSWERED, why))?;
    Ok(Answers {
        forge,
        path: args.output.clone(),
        states,
        unanswered,
        not_found,
    })
}

/// What the changes found and their states.
type Answered = (BTreeMap<u64, State>, Vec<u64>, Vec<(u64, String)>);

/// Asks *asker* for every change of *numbers*, within the time limit: the
/// states, the changes in a passing state, and those the forge does not
/// know.
fn ask_all(
    asker: &Asker,
    numbers: BTreeMap<u64, String>,
    cx: &Context<'_>,
) -> Result<Answered, (&'static str, String)> {
    let started = std::time::Instant::now();
    let mut states = BTreeMap::new();
    let mut unanswered = Vec::new();
    let mut not_found = Vec::new();
    let late = || {
        (
            UNANSWERED,
            format!(
                "the forge was not done answering after {} seconds",
                cx.time_limit.as_secs()
            ),
        )
    };
    if (cx.interrupted)() {
        return Err((
            UNANSWERED,
            "interrupted before the forge was asked".to_owned(),
        ));
    }
    for (number, record) in numbers {
        if (cx.interrupted)() {
            return Err((
                UNANSWERED,
                "interrupted before every change was asked".to_owned(),
            ));
        }
        let remaining = cx
            .time_limit
            .checked_sub(started.elapsed())
            .filter(|left| !left.is_zero())
            .ok_or_else(late)?;
        match asker
            .ask(number, remaining)
            .map_err(|why| (UNANSWERED, why))?
        {
            Asked::State(state) => {
                states.insert(number, state);
            }
            Asked::Passing => unanswered.push(number),
            Asked::NotFound => not_found.push((number, record)),
            Asked::Late => return Err(late()),
        }
    }
    // A token that may not see the repository gets 404 for everything, as
    // a deleted change does: when every change asked is unknown, the
    // repository itself must answer.
    if !not_found.is_empty() && states.is_empty() && unanswered.is_empty() {
        let remaining = cx
            .time_limit
            .checked_sub(started.elapsed())
            .filter(|left| !left.is_zero())
            .ok_or_else(late)?;
        asker
            .probe(remaining)
            .map_err(|why| (UNANSWERED, why))?
            .then_some(())
            .ok_or_else(late)?;
    }
    if (cx.interrupted)() {
        return Err((
            UNANSWERED,
            "interrupted before the answers were written".to_owned(),
        ));
    }
    Ok((states, unanswered, not_found))
}

/// The file's text: the forge's object of change numbers, in number order.
fn render(forge: Forge, states: &BTreeMap<u64, State>) -> String {
    let changes: serde_json::Map<String, Value> = states
        .iter()
        .map(|(number, state)| (number.to_string(), Value::from(state.as_str())))
        .collect();
    let mut file = serde_json::Map::new();
    file.insert(forge.as_str().to_owned(), Value::Object(changes));
    let mut text =
        serde_json::to_string_pretty(&Value::Object(file)).unwrap_or_else(|_| "{}".to_owned());
    text.push('\n');
    text
}

/// Writes *text* to *output* whole: to a file beside it, then renamed over
/// it, so a reader never sees part of it.
fn write_whole(output: &Path, text: &str) -> Result<(), String> {
    let name = output
        .file_name()
        .ok_or_else(|| format!("{} names no file", output.display()))?;
    let mut partial = name.to_os_string();
    partial.push(format!(".partial-{}", std::process::id()));
    let partial = output.with_file_name(partial);
    std::fs::write(&partial, text)
        .and_then(|()| std::fs::rename(&partial, output))
        .map_err(|error| {
            let _ = std::fs::remove_file(&partial);
            format!("{} could not be written ({error})", output.display())
        })
}

/// The numbers of *forge*'s changes the inflight records under *root* name,
/// in order, each once with the first record that names it: every `changes`
/// list of the deployment, Sysdig Falco and Splunk macro records. A change a
/// record marks `merged` everywhere it appears is left out: it is never asked
/// again, so a renamed default branch cannot turn its old base into
/// `closed`. One entry not marked merged is enough to ask it.
///
/// # Errors
///
/// A record that cannot be read as JSON, or a change of *forge* whose number
/// is not a whole number from 1.
pub fn recorded_changes(root: &Path, forge: Forge) -> Result<BTreeMap<u64, String>, String> {
    let mut numbers = BTreeMap::new();
    // Whether every entry of a number is marked merged so far.
    let mut merged: BTreeMap<u64, bool> = BTreeMap::new();
    for dir in [RECORDS, FALCO_RECORDS, MACROS_RECORDS] {
        for path in json_files(&root.join(dir))? {
            let shown = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            let text = std::fs::read_to_string(&path)
                .map_err(|error| format!("{shown} could not be read ({error})"))?;
            let record: Value = serde_json::from_str(&text)
                .map_err(|error| format!("{shown} is not JSON ({error})"))?;
            let mut found = Vec::new();
            collect(&record, false, forge, &mut found).map_err(|why| format!("{shown}: {why}"))?;
            for (number, is_merged) in found {
                *merged.entry(number).or_insert(true) &= is_merged;
                numbers.entry(number).or_insert_with(|| shown.clone());
            }
        }
    }
    numbers.retain(|number, _| merged.get(number) != Some(&true));
    Ok(numbers)
}

/// The JSON files directly in *dir*, in name order; none when it does not
/// exist.
fn json_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries = match opentide_workspace::fs::list(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(format!("{} could not be read ({error})", dir.display())),
    };
    let mut paths = Vec::new();
    for entry in entries {
        let path = entry.into_path();
        let json = path
            .extension()
            .and_then(|extension| extension.to_str())
            .is_some_and(|extension| extension.eq_ignore_ascii_case("json"));
        if json && path.is_file() {
            paths.push(path);
        }
    }
    paths.sort();
    Ok(paths)
}

/// Adds to *numbers* the number of every change of *forge* in *value*, and
/// whether the record marks it merged: the items of every list under a
/// `changes` key, at any depth (a deployment record's lists are by platform
/// and tenant).
fn collect(
    value: &Value,
    in_changes: bool,
    forge: Forge,
    numbers: &mut Vec<(u64, bool)>,
) -> Result<(), String> {
    match value {
        Value::Object(map) => {
            for (key, inner) in map {
                collect(inner, in_changes || key == "changes", forge, numbers)?;
            }
        }
        Value::Array(items) if in_changes => {
            for item in items {
                let Some(change) = item.as_object() else {
                    continue;
                };
                if change.get("platform").and_then(Value::as_str) != Some(forge.as_str()) {
                    continue;
                }
                let number = change
                    .get("number")
                    .and_then(Value::as_u64)
                    .filter(|number| *number >= 1)
                    .ok_or_else(|| {
                        format!(
                            "a {} change's number is {}, not a whole number from 1",
                            forge.as_str(),
                            change
                                .get("number")
                                .map_or_else(|| "missing".to_owned(), Value::to_string)
                        )
                    })?;
                let merged = change.get("merged").and_then(Value::as_bool) == Some(true);
                numbers.push((number, merged));
            }
        }
        Value::Array(items) => {
            for item in items {
                collect(item, false, forge, numbers)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// How one forge is asked: its API, its token and its default branch.
struct Asker {
    forge: Forge,
    client: HttpClient,
    /// The API's base: the URL each change's path segments are added to.
    base: url::Url,
    /// The segments before the change number.
    segments: Vec<String>,
    /// The query string, if any.
    query: Option<&'static str>,
    /// The headers sent with each request, the token's included.
    headers: Vec<(&'static str, String)>,
    /// The default branch: a change merged into another is closed.
    default_branch: Option<String>,
    /// Whether GitHub is asked from an Azure pipeline, with `FORGE_TOKEN`.
    github_from_azure: bool,
}

impl Asker {
    /// The asker of *forge*, from the job's variables.
    fn new(forge: Forge, root: &Path, cx: &Context<'_>) -> Result<Self, String> {
        let var = |name: &str| {
            cx.env
                .get(name)
                .map(str::trim)
                .filter(|value| !value.is_empty())
                .map(str::to_owned)
        };
        let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
        let ci = match forge {
            Forge::GitHub => Ci::GitHub,
            Forge::GitLab => Ci::GitLab,
            Forge::Azure => Ci::Azure,
        };
        // The branch `retire-staging` takes for the tip
        // (`head_is_default_tip`): the two never disagree on what merged.
        let os = |name: &str| cx.env.get(name).map(std::ffi::OsString::from);
        let default_branch = opentide_compile::git::default_branch(ci, &lookup).or_else(|| {
            opentide_compile::git::checkout(root, &os).and_then(|checkout| checkout.default_branch)
        });
        let (base, segments, query, mut headers) = request_of(forge, &var)?;
        // GitHub refuses a request without one; every forge gets the same.
        headers.push(("User-Agent", format!("opentide/{}", crate::VERSION)));
        let base = url::Url::parse(&base)
            .ok()
            .filter(|url| !url.cannot_be_a_base())
            .ok_or_else(|| format!("the {} API URL is not a URL", forge.as_str()))?;
        let host = base.host_str().unwrap_or("forge").to_owned();
        let loopback = super::doctor_gitlab::is_loopback(&host);
        if base.scheme() != "https" && !(base.scheme() == "http" && loopback) {
            return Err(format!(
                "not sending the token to {host} over {}: the API is read over https",
                base.scheme()
            ));
        }
        // The connectors' retries: a 429 or a 5xx is sent again, after the
        // wait its `Retry-After` asks.
        let settings = HttpSettings {
            timeout: TIMEOUT,
            retry: opentide_connectors::retry::RetryPolicy::standard(),
            ..HttpSettings::default()
        };
        let label = TenantLabel::new(forge.as_str(), &host);
        let env = Environment::from_pairs(cx.env.iter());
        let client = if loopback {
            HttpClient::direct(&label, &settings, &env)
        } else {
            HttpClient::new(&label, &settings, &env, cx.proxy)
        }
        .map_err(|error| error.to_string())?;
        Ok(Self {
            forge,
            client,
            base,
            segments,
            query,
            headers,
            default_branch,
            github_from_azure: forge == Forge::GitHub && builds_github_on_azure(&var),
        })
    }

    /// The URL of change *number*: the base, its segments, then the number,
    /// each a path segment of its own.
    fn url(&self, number: u64) -> String {
        let mut url = self.base.clone();
        if let Ok(mut path) = url.path_segments_mut() {
            path.pop_if_empty();
            path.extend(&self.segments);
            path.push(&number.to_string());
        }
        url.set_query(self.query);
        url.into()
    }

    /// The repository's own URL: the change path without its last segment
    /// (`pulls`, `merge_requests`, `pullrequests`).
    fn repository_url(&self) -> String {
        let mut url = self.base.clone();
        if let Ok(mut path) = url.path_segments_mut() {
            path.pop_if_empty();
            path.extend(self.segments.split_last().map_or(&[][..], |(_, rest)| rest));
        }
        url.set_query(self.query);
        url.into()
    }

    /// Whether the token may read the repository, within *remaining*:
    /// `Ok(false)` when the time ran out.
    fn probe(&self, remaining: Duration) -> Result<bool, String> {
        let forge = self.forge.as_str();
        let Some((status, _)) = self.get(&self.repository_url(), remaining, || {
            format!("the request for the {forge} repository stopped unexpectedly")
        })?
        else {
            return Ok(false);
        };
        if status == 200 {
            return Ok(true);
        }
        Err(format!(
            "{forge} answered HTTP 404 for every change asked, and HTTP {status} for the repository itself: the token may not read it{}",
            self.token_hint()
        ))
    }

    /// The hint for a token the forge refuses.
    fn token_hint(&self) -> String {
        match self.forge {
            Forge::GitLab => format!(
                "; if the job token may not read merge requests, set {FORGE_TOKEN} to a read_api token"
            ),
            Forge::GitHub if self.github_from_azure => format!(
                "; {FORGE_TOKEN} must be a GitHub token that reads the repository's pull requests"
            ),
            Forge::GitHub => "; the job needs pull-requests: read".to_owned(),
            Forge::Azure => {
                "; the build service account needs read access to the repository".to_owned()
            }
        }
    }

    /// GETs *url* within *remaining*: the status and body, or `None` when
    /// the time ran out.
    fn get(
        &self,
        url: &str,
        remaining: Duration,
        stopped: impl Fn() -> String + Sync,
    ) -> Result<Option<(u16, Vec<u8>)>, String> {
        opentide_connectors::runtime::sync_call(|| {
            opentide_connectors::runtime::block_on(async {
                let cancel = CancellationToken::new();
                let asked = async {
                    let mut request = self.client.request(Method::GET, url);
                    for (name, value) in &self.headers {
                        request = request.header(*name, value.as_str());
                    }
                    let request = request.build().map_err(|error| error.to_string())?;
                    let answer = self
                        .client
                        .send(request, &cancel)
                        .await
                        .map_err(|error| error.to_string())?;
                    let status = answer.status().as_u16();
                    let body = self
                        .client
                        .bytes(answer, &cancel)
                        .await
                        .map_err(|error| error.to_string())?;
                    Ok::<_, String>((status, body))
                };
                match tokio::time::timeout(remaining, asked).await {
                    Ok(answer) => answer.map(Some),
                    Err(_) => {
                        cancel.cancel();
                        Ok(None)
                    }
                }
            })
            .unwrap_or_else(|_| Err(stopped()))
        })
        .unwrap_or_else(|_| Err(stopped()))
    }

    /// What the forge says of change *number*, within *remaining*: the
    /// requests, their retries and their waits included.
    fn ask(&self, number: u64, remaining: Duration) -> Result<Asked, String> {
        let url = self.url(number);
        let forge = self.forge.as_str();
        let answered = self.get(&url, remaining, || {
            format!("the request for {forge} change {number} stopped unexpectedly")
        })?;
        let Some((status, body)) = answered else {
            return Ok(Asked::Late);
        };
        match status {
            200 => {}
            // A change the forge does not know (deleted, or of another
            // repository): no answer, never `closed`.
            404 => return Ok(Asked::NotFound),
            _ => {
                let hint = match (self.forge, status) {
                    (Forge::GitLab | Forge::GitHub, 401 | 403) => self.token_hint(),
                    _ => String::new(),
                };
                return Err(format!(
                    "{forge} answered HTTP {status} for change {number}{hint}"
                ));
            }
        }
        let answer: Value = serde_json::from_slice(&body)
            .map_err(|_| format!("{forge}'s answer for change {number} is not JSON"))?;
        match state_of(self.forge, &answer, number, self.default_branch.as_deref()) {
            Ok(Some(state)) => Ok(Asked::State(state)),
            Ok(None) => Ok(Asked::Passing),
            Err(why) => Err(format!("{forge}'s answer for change {number} {why}")),
        }
    }
}

/// What the forge said of one change.
enum Asked {
    /// Its state.
    State(State),
    /// A passing state: left out of the file.
    Passing,
    /// HTTP 404: left out of the file.
    NotFound,
    /// No answer within the time left.
    Late,
}

/// What a request to *forge* is made of, from the job's variables (*var*
/// gives a set, non-blank one): the API's base URL, the path segments
/// before the change number, the query string, and the headers, the
/// token's included.
type Request = (
    String,
    Vec<String>,
    Option<&'static str>,
    Vec<(&'static str, String)>,
);

/// Whether the job is an Azure pipeline that builds a GitHub repository: it
/// holds none of GitHub Actions' variables, nor a token for GitHub.
fn builds_github_on_azure(var: &dyn Fn(&str) -> Option<String>) -> bool {
    opentide_compile::git::ci(var) == Ci::Azure
        && opentide_compile::generate::inflight::forge(var) == Some(Forge::GitHub)
}

/// The [`Request`] of *forge*.
fn request_of(forge: Forge, var: &dyn Fn(&str) -> Option<String>) -> Result<Request, String> {
    let need = |name: &str| var(name).ok_or_else(|| format!("{name} is not set"));
    Ok(match forge {
        Forge::GitHub => {
            let api = var("GITHUB_API_URL").unwrap_or_else(|| "https://api.github.com".to_owned());
            let azure = builds_github_on_azure(var);
            let named = if azure {
                "BUILD_REPOSITORY_NAME"
            } else {
                "GITHUB_REPOSITORY"
            };
            let repository = need(named)?;
            let (owner, name) = repository
                .split_once('/')
                .filter(|(owner, name)| {
                    !owner.is_empty() && !name.is_empty() && !name.contains('/')
                })
                .ok_or_else(|| format!("{named} is {repository:?}, not owner/name"))?;
            let token = if azure {
                var(FORGE_TOKEN).ok_or_else(|| {
                    format!(
                        "{FORGE_TOKEN} is not set: an Azure pipeline that builds a GitHub \
                         repository needs a GitHub token that reads its pull requests"
                    )
                })?
            } else {
                need("GITHUB_TOKEN")?
            };
            (
                api,
                vec![
                    "repos".to_owned(),
                    owner.to_owned(),
                    name.to_owned(),
                    "pulls".to_owned(),
                ],
                None,
                vec![
                    ("Authorization", format!("Bearer {token}")),
                    ("Accept", "application/vnd.github+json".to_owned()),
                    ("X-GitHub-Api-Version", "2022-11-28".to_owned()),
                ],
            )
        }
        Forge::GitLab => {
            let api = need("CI_API_V4_URL")?;
            let project = need("CI_PROJECT_ID")?;
            if !project.bytes().all(|byte| byte.is_ascii_digit()) {
                return Err(format!("CI_PROJECT_ID is {project:?}, not a project id"));
            }
            let header = match var(FORGE_TOKEN) {
                Some(token) => ("PRIVATE-TOKEN", token),
                None => (
                    "JOB-TOKEN",
                    var("CI_JOB_TOKEN")
                        .ok_or_else(|| format!("neither {FORGE_TOKEN} nor CI_JOB_TOKEN is set"))?,
                ),
            };
            (
                api,
                vec!["projects".to_owned(), project, "merge_requests".to_owned()],
                None,
                vec![header],
            )
        }
        Forge::Azure => {
            let collection = need("SYSTEM_COLLECTIONURI")?;
            let project = need("SYSTEM_TEAMPROJECT")?;
            let repository = need("BUILD_REPOSITORY_ID")?;
            let token = need("SYSTEM_ACCESSTOKEN")?;
            (
                collection,
                vec![
                    project,
                    "_apis".to_owned(),
                    "git".to_owned(),
                    "repositories".to_owned(),
                    repository,
                    "pullrequests".to_owned(),
                ],
                Some("api-version=7.1"),
                vec![("Authorization", format!("Bearer {token}"))],
            )
        }
    })
}

/// The state *answer*, the forge's object for change *number*, says: `None`
/// for a passing state. A change merged into a branch other than
/// *default_branch* is closed (a stacked pull request).
///
/// # Errors
///
/// The answer names another change, or lacks what the state is read from.
pub fn state_of(
    forge: Forge,
    answer: &Value,
    number: u64,
    default_branch: Option<&str>,
) -> Result<Option<State>, String> {
    let text = |pointer: &str| answer.pointer(pointer).and_then(Value::as_str);
    let id = match forge {
        Forge::GitHub => "number",
        Forge::GitLab => "iid",
        Forge::Azure => "pullRequestId",
    };
    if answer.get(id).and_then(Value::as_u64) != Some(number) {
        return Err(format!("names another change (its {id} is not {number})"));
    }
    let default = || -> Result<String, String> {
        default_branch
            .filter(|name| !name.is_empty())
            .map(str::to_owned)
            .ok_or_else(|| {
                "merged, and the default branch is not known (set OPENTIDE_DEFAULT_BRANCH)"
                    .to_owned()
            })
    };
    let merged_into = |target: Option<&str>, default: &str| -> Result<State, String> {
        let target = target.ok_or("holds no target branch")?;
        Ok(if target == default {
            State::Merged
        } else {
            State::Closed
        })
    };
    match forge {
        Forge::GitHub => match text("/state") {
            Some("open") => Ok(Some(State::Open)),
            Some("closed") => {
                let merged = answer.pointer("/merged").and_then(Value::as_bool) == Some(true)
                    || answer
                        .pointer("/merged_at")
                        .is_some_and(|at| at.is_string());
                if merged {
                    let default = default()?;
                    merged_into(text("/base/ref"), &default).map(Some)
                } else {
                    Ok(Some(State::Closed))
                }
            }
            other => Err(format!("holds state {other:?}")),
        },
        Forge::GitLab => match text("/state") {
            Some("opened") => Ok(Some(State::Open)),
            Some("closed") => Ok(Some(State::Closed)),
            Some("merged") => {
                let default = default()?;
                merged_into(text("/target_branch"), &default).map(Some)
            }
            Some("locked") => Ok(None),
            other => Err(format!("holds state {other:?}")),
        },
        Forge::Azure => match text("/status") {
            Some("active") => Ok(Some(State::Open)),
            Some("abandoned") => Ok(Some(State::Closed)),
            Some("completed") => {
                let default = default()?;
                let target = text("/targetRefName")
                    .map(|name| name.strip_prefix("refs/heads/").unwrap_or(name));
                merged_into(target, &default).map(Some)
            }
            Some("notSet") => Ok(None),
            other => Err(format!("holds status {other:?}")),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn github_states() {
        let pr = |state: &str, merged: bool, base: &str| {
            json!({"number": 41, "state": state, "merged": merged,
                   "base": {"ref": base, "repo": {"default_branch": "main"}}})
        };
        let ask = |answer: &Value| state_of(Forge::GitHub, answer, 41, Some("main"));
        assert_eq!(ask(&pr("open", false, "main")), Ok(Some(State::Open)));
        assert_eq!(ask(&pr("closed", false, "main")), Ok(Some(State::Closed)));
        assert_eq!(ask(&pr("closed", true, "main")), Ok(Some(State::Merged)));
        assert_eq!(
            ask(&pr("closed", true, "feat/base")),
            Ok(Some(State::Closed))
        );
        // The default branch is opentide's, never the answer's own.
        assert_eq!(
            state_of(
                Forge::GitHub,
                &pr("closed", true, "main"),
                41,
                Some("trunk")
            ),
            Ok(Some(State::Closed))
        );
        let at = json!({"number": 41, "state": "closed", "merged_at": "2026-12-22T00:00:00Z",
                        "base": {"ref": "main", "repo": {"default_branch": "main"}}});
        assert_eq!(ask(&at), Ok(Some(State::Merged)));
        assert!(ask(&json!({"number": 41, "state": "draft"})).is_err());
        assert!(state_of(Forge::GitHub, &pr("closed", true, "main"), 41, None).is_err());
        assert!(state_of(Forge::GitHub, &pr("open", false, "main"), 42, None).is_err());
    }

    #[test]
    fn gitlab_states() {
        let mr =
            |state: &str, target: &str| json!({"iid": 7, "state": state, "target_branch": target});
        let ask = |answer: &Value| state_of(Forge::GitLab, answer, 7, Some("main"));
        assert_eq!(ask(&mr("opened", "main")), Ok(Some(State::Open)));
        assert_eq!(ask(&mr("closed", "main")), Ok(Some(State::Closed)));
        assert_eq!(ask(&mr("merged", "main")), Ok(Some(State::Merged)));
        assert_eq!(ask(&mr("merged", "stacked")), Ok(Some(State::Closed)));
        assert_eq!(ask(&mr("locked", "main")), Ok(None));
        assert!(state_of(Forge::GitLab, &mr("merged", "main"), 7, None).is_err());
        assert!(ask(&json!({"iid": "7", "state": "opened"})).is_err());
    }

    #[test]
    fn azure_states() {
        let pr = |status: &str, target: &str| json!({"pullRequestId": 12, "status": status, "targetRefName": target});
        let ask = |answer: &Value| state_of(Forge::Azure, answer, 12, Some("main"));
        assert_eq!(ask(&pr("active", "refs/heads/main")), Ok(Some(State::Open)));
        assert_eq!(
            ask(&pr("abandoned", "refs/heads/main")),
            Ok(Some(State::Closed))
        );
        assert_eq!(
            ask(&pr("completed", "refs/heads/main")),
            Ok(Some(State::Merged))
        );
        assert_eq!(
            ask(&pr("completed", "refs/heads/release")),
            Ok(Some(State::Closed))
        );
        assert_eq!(ask(&pr("notSet", "refs/heads/main")), Ok(None));
        assert!(
            ask(&pr("completed", "refs/heads/mainline")).is_ok_and(|s| s == Some(State::Closed))
        );
    }

    /// The guard that keeps a live change's copies: a state the command
    /// does not know, or none, is a fault, never `closed`.
    #[test]
    fn an_unknown_or_missing_state_is_never_closed() {
        let cases = [
            (Forge::GitHub, json!({"number": 1, "state": "reopened"})),
            (Forge::GitHub, json!({"number": 1, "merged": false})),
            (Forge::GitHub, json!({"number": 1, "state": 7})),
            (Forge::GitLab, json!({"iid": 1, "state": "draft"})),
            (Forge::GitLab, json!({"iid": 1, "target_branch": "main"})),
            (
                Forge::Azure,
                json!({"pullRequestId": 1, "status": "suspended"}),
            ),
            (
                Forge::Azure,
                json!({"pullRequestId": 1, "targetRefName": "refs/heads/main"}),
            ),
        ];
        for (forge, answer) in cases {
            assert!(
                state_of(forge, &answer, 1, Some("main")).is_err(),
                "{forge:?} {answer}"
            );
        }
    }

    #[test]
    fn a_change_a_record_marks_merged_is_not_asked() {
        let root = tempfile::tempdir().expect("tempdir");
        let dir = root.path().join(RECORDS);
        std::fs::create_dir_all(&dir).expect("dir");
        let record = json!({"changes": {"splunk": {
            "a": [{"platform": "github", "number": 40, "merged": true},
                  {"platform": "github", "number": 41, "merged": false}],
            "b": [{"platform": "github", "number": 40, "merged": true}],
            "c": [{"platform": "github", "number": 42, "merged": true},
                  {"platform": "github", "number": 42, "merged": false}]
        }}});
        std::fs::write(dir.join("r.json"), record.to_string()).expect("write");
        let numbers = recorded_changes(root.path(), Forge::GitHub).expect("read");
        // 42 is merged in one entry only: the fold may have guessed it.
        assert_eq!(numbers.keys().copied().collect::<Vec<_>>(), vec![41, 42]);
    }

    #[test]
    fn an_output_under_opentide_is_recognised() {
        let root = Path::new("/nowhere/w");
        let under = |path: &str| under_opentide(Path::new(path), root);
        assert!(under("/nowhere/w/.opentide/inflight/deployment/x.json"));
        assert!(under("/nowhere/w/out/../.opentide/x.json"));
        assert!(under("/nowhere/w/.OpenTide/x.json"));
        assert!(!under("/nowhere/w/.opentide/../out.json"));
        assert!(!under("/nowhere/w/.git/opentide-change-states.json"));
        // A workspace inside a folder named `.opentide` is not refused.
        let nested = Path::new("/nowhere/.opentide/w");
        assert!(!under_opentide(
            Path::new("/nowhere/.opentide/w/out.json"),
            nested
        ));
    }

    #[cfg(unix)]
    #[test]
    fn a_link_into_opentide_is_recognised() {
        let root = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(root.path().join(".opentide/inflight")).expect("dir");
        std::os::unix::fs::symlink(
            root.path().join(".opentide/inflight"),
            root.path().join("out"),
        )
        .expect("link");
        assert!(under_opentide(&root.path().join("out/x.json"), root.path()));
    }

    #[test]
    fn records_name_each_forge_change_once() {
        let root = tempfile::tempdir().expect("tempdir");
        let write = |dir: &str, name: &str, value: &Value| {
            let dir = root.path().join(dir);
            std::fs::create_dir_all(&dir).expect("dir");
            std::fs::write(dir.join(name), value.to_string()).expect("write");
        };
        write(
            RECORDS,
            "a.json",
            &json!({"changes": {"sentinel_one": {"s1": [
                {"platform": "github", "number": 41},
                {"platform": "gitlab", "number": 7}
            ]}}}),
        );
        write(
            FALCO_RECORDS,
            "t.json",
            &json!({"entries": [{"changes": [{"platform": "github", "number": 3},
                                            {"platform": "github", "number": 41}]}]}),
        );
        write(
            RECORDS,
            "notes.txt",
            &json!({"changes": [{"platform": "github", "number": 9}]}),
        );
        let numbers = recorded_changes(root.path(), Forge::GitHub).expect("read");
        assert_eq!(numbers.keys().copied().collect::<Vec<_>>(), vec![3, 41]);
        // Each number with the first record, in name order, that names it.
        assert_eq!(numbers[&41], format!("{RECORDS}/a.json"));
        assert_eq!(numbers[&3], format!("{FALCO_RECORDS}/t.json"));
        let numbers = recorded_changes(root.path(), Forge::GitLab).expect("read");
        assert_eq!(numbers.keys().copied().collect::<Vec<_>>(), vec![7]);
        assert!(
            recorded_changes(root.path(), Forge::Azure)
                .expect("read")
                .is_empty()
        );
    }

    #[test]
    fn a_number_that_is_not_digits_refuses_the_record() {
        for number in [
            json!("41/../1"),
            json!(-1),
            json!(0),
            json!(4.5),
            Value::Null,
        ] {
            let root = tempfile::tempdir().expect("tempdir");
            let dir = root.path().join(MACROS_RECORDS);
            std::fs::create_dir_all(&dir).expect("dir");
            let record =
                json!({"entries": [{"changes": [{"platform": "gitlab", "number": number}]}]});
            std::fs::write(dir.join("m.json"), record.to_string()).expect("write");
            assert!(
                recorded_changes(root.path(), Forge::GitLab).is_err(),
                "{number}"
            );
            // Another forge's change is not asked, so not checked.
            assert!(recorded_changes(root.path(), Forge::GitHub).is_ok());
        }
    }

    #[test]
    fn a_path_that_does_not_exist_is_folded_without_reading_the_disk() {
        assert_eq!(lexical(Path::new("./a/b/../c")), Path::new("a/c"));
        assert_eq!(lexical(Path::new("/w/x/../y")), Path::new("/w/y"));
    }

    #[test]
    fn a_changes_item_that_is_no_object_names_no_change() {
        let root = tempfile::tempdir().expect("tempdir");
        let dir = root.path().join(RECORDS);
        std::fs::create_dir_all(&dir).expect("dir");
        let record = json!({"changes": [41, "x", {"platform": "github", "number": 42}]});
        std::fs::write(dir.join("r.json"), record.to_string()).expect("write");
        let numbers = recorded_changes(root.path(), Forge::GitHub).expect("read");
        assert_eq!(numbers.keys().copied().collect::<Vec<_>>(), vec![42]);
    }

    #[test]
    fn the_file_is_what_change_states_reads() {
        let states = BTreeMap::from([(2, State::Open), (10, State::Closed), (1, State::Merged)]);
        let text = render(Forge::GitLab, &states);
        assert_eq!(
            text,
            "{\n  \"gitlab\": {\n    \"1\": \"merged\",\n    \"10\": \"closed\",\n    \"2\": \"open\"\n  }\n}\n"
        );
        assert!(ChangeStates::parse(&text).is_ok());
        assert_eq!(
            render(Forge::Azure, &BTreeMap::new()),
            "{\n  \"azure\": {}\n}\n"
        );
    }
}
