//! The pipeline: the jobs `opentide setup ci github` writes, run with the
//! real commands and the real connectors.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};

use opentide_cli::commands::deploy_retire_staging as retire_staging;
use opentide_cli::commands::deploy_send::{self, Lines, Pace};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::{Json, document_text};
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::transport::{Installed, install};
use serde_json::{Value, json};

use super::isolate;
use super::platforms::{Platform, registry};
use super::repository::{RECORDS, Repository, SHARDS, write_rules, write_settings};
use super::rules::{Files, Letter, Rule};
use super::vendors::Remote;
use super::wire::{Exchange, Factory, Trouble, Wire};

/// Which tenants the platform's file configures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// `staging` takes `PREVIEW` runs and `production` `RELEASE` runs.
    Separate,
    /// One tenant, `shared`, takes both.
    Shared,
    /// `staging` and `production` are two entries for one tenant, each with
    /// its own runs.
    TwoNames,
}

/// A tenant, which holds rules, under each name the platform's file gives it.
#[derive(Clone, Copy, Debug)]
pub struct Tenant {
    /// Its host is `<host>.invalid`.
    pub host: &'static str,
    /// The entries for it: a `name` and its `strategies`.
    entries: &'static [(&'static str, &'static [&'static str])],
}

impl Tenant {
    /// Its names in the platform's file.
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        self.entries.iter().map(|(name, _)| *name)
    }

    /// Its names only pull requests' runs deploy to: their state is the
    /// inflight record.
    pub fn staging_names(self) -> impl Iterator<Item = &'static str> {
        let staging = self.entries.iter();
        let staging = staging.filter(|(_, strategies)| !strategies.contains(&"RELEASE"));
        staging.map(|(name, _)| *name)
    }

    /// Whether it accepts `RELEASE` runs.
    pub fn takes_releases(self) -> bool {
        self.takes("RELEASE")
    }

    /// Whether it accepts pull requests' runs.
    pub fn takes_previews(self) -> bool {
        self.takes("PREVIEW")
    }

    fn takes(self, strategy: &str) -> bool {
        let mut strategies = self.entries.iter().flat_map(|(_, strategies)| *strategies);
        strategies.any(|taken| *taken == strategy)
    }
}

impl Layout {
    /// Every layout.
    pub const ALL: [Self; 3] = [Self::Separate, Self::Shared, Self::TwoNames];

    /// Its tenants.
    pub fn tenants(self) -> &'static [Tenant] {
        match self {
            Self::Separate => &[
                Tenant {
                    host: "staging",
                    entries: &[("staging", &["PREVIEW"])],
                },
                Tenant {
                    host: "production",
                    entries: &[("production", &["RELEASE"])],
                },
            ],
            Self::Shared => &[Tenant {
                host: "shared",
                entries: &[("shared", &["PREVIEW", "RELEASE"])],
            }],
            Self::TwoNames => &[Tenant {
                host: "shared",
                entries: &[("staging", &["PREVIEW"]), ("production", &["RELEASE"])],
            }],
        }
    }
}

/// The platform file of *platform* with *tenants*.
pub fn settings(platform: &Platform, tenants: &[Tenant]) -> String {
    let mut text = "[platform]\nenabled = true\nname = \"In memory\"\n".to_owned();
    for tenant in tenants {
        let setup = (platform.setup)(&format!("{}.invalid", tenant.host));
        for (name, strategies) in tenant.entries {
            text.push_str(&format!(
                "\n[[tenants]]\nname = \"{name}\"\nstrategies = {strategies:?}\n\
                 [tenants.setup]\n{setup}"
            ));
        }
    }
    text
}

/// One run of a job.
#[derive(Clone, Debug)]
pub enum Job {
    /// `deploy --strategy PREVIEW`, for a push to the pull request *number*.
    Staging {
        number: u64,
        commit: String,
        letters: Vec<Letter>,
    },
    /// `deploy --strategy RELEASE --prune`, for a push to the default branch
    /// that changed *letters*.
    Production {
        before: String,
        commit: String,
        letters: Vec<Letter>,
    },
    /// `deploy retire-staging --closed-unmerged`, for the pull request
    /// *number*, closed without merging.
    ClosedCleanup { number: u64 },
    /// `deploy retire-staging --change-states`: the daily cleanup.
    DailyCleanup,
}

impl std::fmt::Display for Job {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Staging { number, .. } => write!(f, "staging job of pull request #{number}"),
            Self::Production { .. } => write!(f, "production job"),
            Self::ClosedCleanup { number } => write!(f, "cleanup of closed pull request #{number}"),
            Self::DailyCleanup => write!(f, "daily cleanup"),
        }
    }
}

/// What a job's report says of one rule on one tenant.
#[derive(Clone, Debug)]
pub struct Row {
    /// The rule.
    pub letter: Letter,
    /// The tenant.
    pub tenant: String,
    /// What was done: a deploy's `action` (`create`, `update`…), a cleanup's
    /// `outcome` (`deleted`, `left`, `failed`).
    pub action: String,
    /// `deployed`, `failed`, `skipped` or `not_attempted`; a cleanup's
    /// outcome again.
    pub status: String,
    /// The id it names.
    pub id: Option<String>,
    /// Whether the rule was found by its marker.
    pub adopted: bool,
    /// Copies under a former name that a Splunk deploy deleted.
    pub removed: Vec<String>,
    /// Its error, or its reason.
    pub why: String,
}

impl std::fmt::Display for Row {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (letter, tenant) = (self.letter, &self.tenant);
        write!(
            f,
            "rule {letter} on {tenant}: {} ({})",
            self.action, self.status
        )?;
        if let Some(id) = &self.id {
            write!(f, ", id {id}")?;
        }
        if !self.removed.is_empty() {
            write!(f, ", removed {:?}", self.removed)?;
        }
        if self.adopted {
            f.write_str(", adopted")?;
        }
        if !self.why.is_empty() {
            write!(f, ", {}", self.why)?;
        }
        Ok(())
    }
}

/// What each tenant holds, by its host.
pub type Holdings = BTreeMap<&'static str, Vec<Remote>>;

/// A job that ran, and what it did to the tenants.
#[derive(Debug)]
pub struct Ran {
    /// The job.
    pub job: Job,
    /// Whether it exited `0`.
    pub succeeded: bool,
    /// Its report.
    pub rows: Vec<Row>,
    /// Its message, what it wrote on stderr, and its log lines.
    pub text: String,
    /// What it sent.
    pub exchanges: Vec<Exchange>,
    /// The trouble it met.
    pub met: Option<Trouble>,
    /// The deployment state the default branch holds after it.
    pub state: Vec<Value>,
    /// What the tenants held before it.
    pub before: Holdings,
    /// What the tenants held after it.
    pub after: Holdings,
    /// Whether it is the job before it, which succeeded, run again with
    /// nothing changed in between.
    pub again: bool,
}

impl Ran {
    /// What the tenant at *host* held after each write of the job.
    pub fn moments(&self, host: &str) -> impl Iterator<Item = &[Remote]> {
        let sent = self.exchanges.iter().filter(move |sent| sent.host == host);
        sent.filter_map(|sent| sent.left.as_deref())
    }
}

impl std::fmt::Display for Ran {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "{}:", self.job)?;
        for sent in &self.exchanges {
            let status = sent.status.map(|status| status.to_string());
            let status = status.unwrap_or_else(|| "no answer".to_owned());
            writeln!(f, "  {} {} -> {status}", sent.host, sent.asked)?;
        }
        for row in &self.rows {
            writeln!(f, "  {row}")?;
        }
        for line in self.text.lines().filter(|line| !line.is_empty()) {
            writeln!(f, "  | {line}")?;
        }
        for record in &self.state {
            writeln!(f, "  state: {record}")?;
        }
        Ok(())
    }
}

/// Runs the jobs of one repository against its tenants. One at a time in a
/// process: its wire is every connector's.
pub struct Pipeline {
    /// The platform of every rule.
    pub platform: &'static Platform,
    /// Its tenants.
    pub tenants: &'static [Tenant],
    /// The repository.
    pub repository: Repository,
    /// The tenants' network.
    pub wire: Arc<Wire>,
    /// What the forge says of each pull request, by its number.
    pub forge: BTreeMap<u64, &'static str>,
    /// The trouble the next job meets.
    pub trouble: Option<(usize, Trouble)>,
    hours: i64,
    _installed: Installed,
}

/// What a command said of itself.
struct Said {
    succeeded: bool,
    rows: Vec<Row>,
    text: String,
}

impl Pipeline {
    /// An empty repository of *platform*, and *tenants* that hold nothing.
    pub fn new(platform: &'static Platform, tenants: &'static [Tenant]) -> Self {
        let repository = Repository::new(platform.id, &settings(platform, tenants));
        let vendors = tenants
            .iter()
            .map(|tenant| (tenant.host, (platform.empty)()))
            .collect();
        let wire = Wire::new(vendors, repository.job(), repository.kept());
        let installed = install(Arc::new(Factory(Arc::clone(&wire))));
        Self {
            platform,
            tenants,
            repository,
            wire,
            forge: BTreeMap::new(),
            trouble: None,
            hours: 0,
            _installed: installed,
        }
    }

    /// What each tenant holds.
    pub fn holdings(&self) -> Holdings {
        let tenants = self.tenants.iter();
        tenants
            .map(|tenant| (tenant.host, self.wire.rules(tenant.host)))
            .collect()
    }

    /// Runs *job*, and publishes what it wrote as its publishing step does.
    pub fn run(&mut self, job: Job) -> Ran {
        self.hours += 1;
        let before = self.holdings();
        self.wire.start(self.trouble.take());
        let said = match &job {
            Job::Staging { number, commit, .. } => {
                self.repository.check_out(commit);
                self.deploy("PREVIEW", self.pull_request(*number, commit), None)
            }
            Job::Production {
                before: base,
                commit,
                ..
            } => {
                self.repository.check_out(commit);
                let event = json!({"before": base, "repository": {"default_branch": "main"}});
                let push = vec![
                    ("GITHUB_EVENT_NAME", "push".to_owned()),
                    ("GITHUB_REF", "refs/heads/main".to_owned()),
                    ("GITHUB_SHA", commit.clone()),
                    ("GITHUB_EVENT_PATH", self.repository.event(&event)),
                ];
                self.deploy("RELEASE", push, Some(self.change_states()))
            }
            Job::ClosedCleanup { number } => self.retire_staging(vec![*number], None),
            Job::DailyCleanup => self.retire_staging(Vec::new(), Some(self.change_states())),
        };
        let (exchanges, met) = self.wire.finish();
        self.publish(&job, met);
        Ran {
            job,
            succeeded: said.succeeded,
            rows: said.rows,
            text: said.text,
            exchanges,
            met,
            state: [SHARDS, RECORDS]
                .iter()
                .flat_map(|folder| self.repository.records(folder))
                .collect(),
            before,
            after: self.holdings(),
            again: false,
        }
    }

    /// The step after the command: the deployment state goes to the default
    /// branch, and the statuses a production job promoted.
    fn publish(&self, job: &Job, met: Option<Trouble>) {
        match met {
            Some(Trouble::MachineLost) => return,
            Some(Trouble::Killed) => self.repository.back_to_the_kill(),
            _ => {}
        }
        if matches!(job, Job::Production { .. }) {
            self.repository.take_job_rules();
        }
        self.repository.publish_state(&format!("ci: {job}"));
    }

    /// The variables of a run for the pull request *number* at *commit*.
    fn pull_request(&self, number: u64, commit: &str) -> Vec<(&'static str, String)> {
        let event = json!({"pull_request": {
            "number": number,
            "html_url": format!("https://github.com/acme/detections/pull/{number}"),
        }});
        vec![
            ("GITHUB_EVENT_NAME", "pull_request".to_owned()),
            ("GITHUB_HEAD_REF", branch(number)),
            ("GITHUB_BASE_REF", "main".to_owned()),
            ("GITHUB_SHA", commit.to_owned()),
            ("GITHUB_EVENT_PATH", self.repository.event(&event)),
        ]
    }

    /// The file `opentide deploy change-states` writes: what the forge says
    /// of each pull request.
    fn change_states(&self) -> String {
        let github: serde_json::Map<String, Value> = self
            .forge
            .iter()
            .map(|(number, state)| (number.to_string(), Value::from(*state)))
            .collect();
        self.repository.change_states(&json!({"github": github}))
    }

    /// A job's environment: GitHub's variables, *own* and the credentials.
    fn env(&self, checkout: &Path, own: Vec<(&'static str, String)>) -> Env {
        let workspace = checkout.to_str().unwrap().to_owned();
        let common = [
            ("CI", "true".to_owned()),
            ("GITHUB_ACTIONS", "true".to_owned()),
            ("GITHUB_WORKSPACE", workspace),
            ("OPENTIDE_DEFAULT_BRANCH", "main".to_owned()),
        ];
        let secrets = self.platform.secrets.iter();
        let secrets = secrets.map(|(name, value)| ((*name).to_owned(), (*value).to_owned()));
        let given = common.into_iter().chain(own);
        let given = given.map(|(name, value)| (name.to_owned(), value));
        Env::from_pairs(given.chain(secrets).chain(isolate::env()))
    }

    fn now(&self) -> jiff::Timestamp {
        let start: jiff::Timestamp = "2026-12-01T08:00:00Z".parse().unwrap();
        start + jiff::SignedDuration::from_hours(self.hours)
    }

    fn deploy(
        &self,
        strategy: &str,
        own: Vec<(&'static str, String)>,
        change_states: Option<String>,
    ) -> Said {
        let job = self.repository.job();
        let args = deploy_send::Args {
            strategies: vec![strategy.to_owned()],
            prune: strategy == "RELEASE",
            skip_unconfigured: true,
            change_states,
            ..deploy_send::Args::default()
        };
        let stop = || self.wire.stopped();
        deploy(
            self.platform,
            &job,
            &args,
            &self.env(&job, own),
            self.now(),
            &stop,
        )
    }

    fn retire_staging(&self, closed: Vec<u64>, change_states: Option<String>) -> Said {
        // The cleanup runs on the fetched tip, whose state is the newest.
        self.repository.check_out("refs/remotes/origin/main");
        let job = self.repository.job();
        let env = self.env(&job, Vec::new());
        let report = retire_staging::report(
            &retire_staging::Args {
                closed_unmerged: closed,
                forge: Some("github".to_owned()),
                change_states,
            },
            &retire_staging::Context {
                repo: Some(job.to_str().unwrap()),
                env: &env,
                cwd: &job,
                proxy: None,
                interrupted: &|| self.wire.stopped(),
                registry: &registry(
                    self.platform,
                    &opentide_connectors::Environment::from_pairs(env.iter()),
                ),
                now: self.now(),
            },
        );
        let of = |key: &str| report.outcome.data.get(key).map(value).unwrap_or_default();
        let rows = ["staging_retired", "staging_retire_failed"]
            .iter()
            .flat_map(|key| rows(&of(key)))
            .collect();
        Said {
            succeeded: report.outcome.exit_code == ExitCode::Success,
            rows,
            text: format!("{}\n{}", report.outcome.message, report.warnings.join("\n")),
        }
    }
}

/// The name of the branch of the pull request *number*.
pub fn branch(number: u64) -> String {
    format!("pull-{number}")
}

/// What a run writes on stderr.
#[derive(Clone, Default)]
struct Stderr(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Stderr {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Runs `opentide deploy` with *args* in *workspace* at *now*, verifying what
/// it wrote without a wait, until *stop* says it was killed.
fn deploy(
    platform: &Platform,
    workspace: &Path,
    args: &deploy_send::Args,
    env: &Env,
    now: jiff::Timestamp,
    stop: &(dyn Fn() -> bool + Sync),
) -> Said {
    let stderr = Stderr::default();
    let args = deploy_send::Args {
        verify: true,
        pace: Pace::new(|_| {}),
        ..args.clone()
    };
    let logged = Stderr::default();
    let layer = opentide_cli::logging::LogLayer::new(
        opentide_cli::logging::Config {
            debug: false,
            quiet: false,
            json_lines: true,
            colour: Colour::None,
        },
        Arc::new(Mutex::new(logged.clone())),
        opentide_cli::redact::Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let _logging = tracing::subscriber::set_default(opentide_cli::logging::subscriber(layer));
    let sent = deploy_send::run(
        &args,
        &deploy_send::Context {
            repo: Some(workspace.to_str().unwrap()),
            env,
            cwd: workspace,
            proxy: None,
            interrupted: stop,
            now,
            registry: &registry(
                platform,
                &opentide_connectors::Environment::from_pairs(env.iter()),
            ),
            lines: Lines {
                sink: Arc::new(Mutex::new(stderr.clone())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: false,
                quiet: false,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
    );
    let document = value(&sent.result_json());
    let [written, logged] = [&stderr, &logged]
        .map(|told| String::from_utf8_lossy(&told.0.lock().unwrap()).into_owned());
    Said {
        succeeded: sent.result.exit == ExitCode::Success,
        rows: rows(&document["results"]),
        text: format!(
            "{}\n{written}\n{}\n{logged}",
            document["message"], document["warnings"]
        ),
    }
}

/// The copy an empty *tenant* holds of *rule* once a run of *strategy* has
/// deployed it there, with no deployment state: `deploy --all --strategy`,
/// by hand. `None` when such a run leaves none.
///
/// # Panics
///
/// The run fails, or what it leaves has not the name and the query of *rule*.
pub fn deployed_afresh(
    pipeline: &Pipeline,
    tenant: Tenant,
    strategy: &str,
    rule: &Rule,
) -> Option<Remote> {
    // No tenant is told the version, so that rules that differ in it alone
    // are deployed once.
    let rule = Rule {
        version: 1,
        ..rule.clone()
    };
    let platform = pipeline.platform;
    let settings = settings(platform, &[tenant]);
    let asked = format!("{strategy}\n{settings}\n{}", platform.yaml(&rule));
    static ANSWERED: Mutex<BTreeMap<String, Option<Remote>>> = Mutex::new(BTreeMap::new());
    let mut answered = ANSWERED.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(copy) = answered.get(&asked) {
        return copy.clone();
    }
    let workspace = tempfile::tempdir().unwrap();
    let workspace = workspace.path();
    write_settings(workspace, platform.id, &settings);
    let letter = rule.letter;
    let files = Files::from([(letter, rule)]);
    write_rules(workspace, &files, &|rule| platform.yaml(rule));
    let vendors = vec![(tenant.host, (platform.empty)())];
    let wire = Wire::new(vendors, workspace.to_owned(), workspace.join("kept"));
    let theirs = wire.rules(tenant.host);
    let _installed = install(Arc::new(Factory(Arc::clone(&wire))));
    let args = deploy_send::Args {
        strategies: vec![strategy.to_owned()],
        all: true,
        ..deploy_send::Args::default()
    };
    let secrets = platform.secrets.iter();
    let secrets = secrets.map(|(name, value)| ((*name).to_owned(), (*value).to_owned()));
    let env = Env::from_pairs(secrets.chain(isolate::env()));
    let said = deploy(platform, workspace, &args, &env, pipeline.now(), &|| false);
    assert!(said.succeeded, "a first deploy failed: {}", said.text);
    let mut copies = wire.rules(tenant.host);
    copies.retain(|copy| !theirs.contains(copy));
    let copy = copies.pop();
    assert!(copies.is_empty(), "a first deploy made several: {copies:?}");
    // The laws compare a copy with this one: it is held to the file itself.
    let says = |text: String| Value::from(text).to_string();
    let query = says((platform.query)(files[&letter].query));
    assert!(
        copy.as_ref().is_none_or(|copy| {
            copy.name == (platform.name)(&files[&letter])
                && copy.body.to_string().contains(query.trim_matches('"'))
        }),
        "a first deploy left another rule than its file's: {copy:?}"
    );
    answered.insert(asked, copy.clone());
    copy
}

fn value(json: &Json) -> Value {
    serde_json::from_str(&document_text(json, false)).unwrap()
}

/// The rows of a report: a deploy's `results`, or a cleanup's lists.
fn rows(entries: &Value) -> Vec<Row> {
    let text = |entry: &Value, keys: &[&str]| {
        keys.iter()
            .find_map(|key| entry[*key].as_str())
            .map(str::to_owned)
    };
    let entries = entries.as_array().into_iter().flatten();
    entries
        .filter_map(|entry| {
            let uuid = text(entry, &["object_uuid", "id"])?;
            let cleanup = entry["outcome"].is_string();
            let id = if cleanup { "id" } else { "external_id" };
            let removed = entry["removed"].as_array().into_iter().flatten();
            Some(Row {
                letter: Letter::of(&uuid)?,
                tenant: text(entry, &["tenant"])?,
                action: text(entry, &["outcome", "action"])?,
                status: text(entry, &["outcome", "status"])?,
                id: text(entry, &[id]),
                adopted: entry["adopted"] == Value::Bool(true),
                removed: removed
                    .filter_map(|id| Some(id.as_str()?.to_owned()))
                    .collect(),
                why: text(entry, &["error", "message", "reason"]).unwrap_or_default(),
            })
        })
        .collect()
}
