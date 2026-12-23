//! The CI pipelines `opentide setup ci` writes (`ci/`, UC-3.2c #916): a
//! GitHub Actions workflow, a GitLab CI pipeline or an Azure Pipelines
//! definition that validates the catalogue (SARIF for code scanning, a Code
//! Quality report for GitLab, each job's summary), generates, deploys to
//! staging from a pull request and to production from the default branch,
//! writes back what the production deploy recorded, keeps the inflight
//! preview shards, and shares and documents on request.
//!
//! Each pipeline is a minijinja template (`templates/`), the shell its jobs
//! run macros of `scripts.sh.j2`; [`render`] fills it from [`Options`]. A
//! value is `[[ value ]]` in a template, since GitHub Actions writes its own
//! expressions `${{ }}`. The commands and conditions the jobs share are
//! built here once, so every provider runs the same ones.

mod exclusions;
pub use exclusions::{
    EXCLUSIONS_BRANCH, EXCLUSIONS_CRON, EXCLUSIONS_LABEL, EXCLUSIONS_MARKDOWN, EXCLUSIONS_PR_TITLE,
    EXCLUSIONS_TITLE, ExclusionsOptions, exclusions, exclusions_flags, exclusions_options,
};

use std::sync::LazyLock;

use indexmap::IndexMap;
use minijinja::syntax::SyntaxConfig;
use minijinja::{Environment, Value, context};
use opentide_core::text::shell_word;

/// A CI provider (`setup ci <provider>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Provider {
    /// GitHub Actions.
    GitHub,
    /// GitLab CI.
    GitLab,
    /// Azure Pipelines.
    Azure,
}

impl Provider {
    /// The provider by its command-line name.
    pub fn from_name(name: &str) -> Option<Self> {
        match name.to_ascii_lowercase().as_str() {
            "github" => Some(Self::GitHub),
            "gitlab" => Some(Self::GitLab),
            "azure" => Some(Self::Azure),
            _ => None,
        }
    }

    /// Its command-line name.
    pub fn name(self) -> &'static str {
        match self {
            Self::GitHub => "github",
            Self::GitLab => "gitlab",
            Self::Azure => "azure",
        }
    }

    /// The file it reads, from the repository.
    pub fn path(self) -> &'static str {
        match self {
            Self::GitHub => ".github/workflows/opentide.yml",
            Self::GitLab => ".gitlab-ci.yml",
            Self::Azure => "azure-pipelines.yml",
        }
    }

    /// What the file is, as `setup` lists what it wrote.
    pub fn label(self) -> &'static str {
        match self {
            Self::GitHub => "GitHub Actions pipeline",
            Self::GitLab => "GitLab CI pipeline",
            Self::Azure => "Azure Pipelines pipeline",
        }
    }

    /// The file of the nightly drift pipeline (`--drift`), when it is a
    /// file of its own: GitLab's drift job is in `.gitlab-ci.yml`.
    pub fn drift_path(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some(".github/workflows/opentide-drift.yml"),
            Self::GitLab => None,
            Self::Azure => Some("opentide-drift.yml"),
        }
    }

    /// The file of the staging cleanup (`staging_cleanup`, deployment-state
    /// CI requirement 10), when it is a file of its own: its triggers (a
    /// closed pull request, a schedule) never start the deploy pipeline's
    /// jobs. GitLab's job is in `.gitlab-ci.yml`, behind its own schedule.
    pub fn cleanup_path(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some(".github/workflows/opentide-staging-cleanup.yml"),
            Self::GitLab => None,
            Self::Azure => Some("opentide-staging-cleanup.yml"),
        }
    }

    fn cleanup_template(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some("cleanup-github.yml.j2"),
            Self::GitLab => None,
            Self::Azure => Some("cleanup-azure.yml.j2"),
        }
    }

    fn drift_template(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some("drift-github.yml.j2"),
            Self::GitLab => None,
            Self::Azure => Some("drift-azure.yml.j2"),
        }
    }

    fn template(self) -> &'static str {
        match self {
            Self::GitHub => "github.yml.j2",
            Self::GitLab => "gitlab-ci.yml.j2",
            Self::Azure => "azure-pipelines.yml.j2",
        }
    }
}

/// The platforms whose queries a pipeline checks on a live tenant
/// (`QUERY_VALIDATION_PLATFORMS`), in the platform table's order.
pub fn query_validation_platforms() -> Vec<&'static str> {
    use opentide_schema::platforms::ids_where;
    ids_where(|platform| platform.live_check)
}

/// The commands of the catalogue gate, which write findings reports.
pub const GATE_COMMANDS: [&str; 2] = ["validate", "lint"];

/// The staging job's dry run: what the pull request would change on its
/// staging tenants.
const STAGING_DRY_RUN: &str = "opentide deploy --dry-run --strategy PREVIEW";

/// The staging job's deploy; its inflight records are then published to the
/// default branch (deployment-state CI requirement 9).
const STAGING_DEPLOY: &str = "opentide deploy --strategy PREVIEW --skip-unconfigured";

/// The staging cleanup's schedule (UTC): once a day, outside the hours most
/// pipelines start at.
pub const STAGING_CLEANUP_CRON: &str = "37 4 * * *";

/// The staging cleanup's retire (deployment-state CI requirement 10): on a
/// schedule it takes no change, and deletes every `displaced` and
/// `duplicates` id and the copies of a change gone stale
/// (`inflight_max_age`). It reads the forge's answers (`ask_forge` in
/// `scripts.sh.j2`) when they were written: an open change is never retired.
const STAGING_RETIRE: &str =
    "opentide deploy retire-staging${change_states:+ --change-states \"$change_states\"}";

/// The production job's preview of its deploy: a RELEASE plan that shows
/// the rules whose file the push deleted retired (`--prune`, #1713).
pub const RELEASE_DRY_RUN: &str = "opentide deploy --dry-run --strategy RELEASE --prune${change_states:+ --change-states \"$change_states\"}";

/// The production job's deploy: RELEASE, retiring the rules whose file the
/// push deleted (`--prune`, #1713); a workspace with no tenants skips. Its
/// fold reads the forge's answers (`ask_forge` in `scripts.sh.j2`, #4438)
/// when they were written: a change the forge says closed unmerged is never
/// folded as merged, whatever the rule versions say.
pub const RELEASE_DEPLOY: &str = "opentide deploy --strategy RELEASE --prune --skip-unconfigured${change_states:+ --change-states \"$change_states\"}";

/// [`RELEASE_DRY_RUN`] of a pipeline written with `--no-prune`: the deleted
/// rule files are only warned about.
pub const RELEASE_DRY_RUN_WARN: &str = "opentide deploy --dry-run --strategy RELEASE${change_states:+ --change-states \"$change_states\"}";

/// [`RELEASE_DEPLOY`] of a pipeline written with `--no-prune`.
pub const RELEASE_DEPLOY_WARN: &str = "opentide deploy --strategy RELEASE --skip-unconfigured${change_states:+ --change-states \"$change_states\"}";

/// Where the gate commands write their reports.
pub const REPORTS_DIR: &str = "opentide-reports";

/// The rules folder when the workspace names none (`DEFAULT_RULES_FOLDER`).
pub const DEFAULT_RULES_FOLDER: &str = "objects/rules";

/// What a pipeline is rendered from.
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the switches of `setup ci`, one field each"
)]
pub struct Options {
    /// The provider whose template renders the pipeline.
    pub provider: Provider,
    /// The platforms the repository enables, as `configurations` keys.
    pub platforms: Vec<String>,
    /// Deploy to staging tenants from pull requests.
    pub staging: bool,
    /// Keep the inflight preview shards.
    pub inflight: bool,
    /// Share changed objects from the default branch.
    pub sharing: bool,
    /// Gate `lint` on the changed object files only.
    pub lint_changed: bool,
    /// Build and publish the explorer (GitHub Pages).
    pub explorer_pages: bool,
    /// The Python the jobs install opentide with.
    pub python_version: String,
    /// The opentide release every job installs.
    pub opentide_version: String,
    /// The branch that deploys (`$CI_DEFAULT_BRANCH` for GitLab).
    pub default_branch: String,
    /// The folder the documentation job writes (`docs`).
    pub docs_output: String,
    /// The workspace's rules folder, from the repository root.
    pub rules_folder: String,
    /// For each enabled platform that has tenants configured, the variables
    /// those tenants' credentials name in the repository's platform file
    /// ([`tenant_variables`]; a platform without tenants has no entry): the
    /// jobs that reach a tenant map them from the CI secret store
    /// ([`secret_names`]), and a query-checked platform's live check is
    /// skipped when one is unset.
    pub credentials: IndexMap<String, Vec<String>>,
    /// The variables `sharing.toml`'s destinations name ([`env_references`]):
    /// the share job maps them.
    pub sharing_credentials: Vec<String>,
    /// Azure Library variable groups the pipeline links (`--variable-group`):
    /// each is a `- group:` entry, which makes `variables:` a list. Empty on
    /// the other providers.
    pub variable_groups: Vec<String>,
    /// GitHub: the production job checks out and pushes its write-backs with a
    /// GitHub App token (`--app-token`) instead of `GITHUB_TOKEN`. `false`
    /// on the other providers.
    pub app_token: bool,
    /// The production job's RELEASE preview and deploy pass `--prune`,
    /// retiring the rules whose file the push deleted (#1713); `false`
    /// (`--no-prune`, recorded in the header) only warns about them.
    pub prune: bool,
    /// The nightly drift run (`--drift`): a scheduled pipeline that runs
    /// `opentide drift` and keeps one issue open while a tenant is out of
    /// step ([`render_drift`]; on GitLab, a job of the pipeline that only
    /// a schedule setting `OPENTIDE_DRIFT` starts, every other job kept
    /// out of scheduled pipelines). Recorded in the header.
    pub drift: bool,
    /// What the nightly drift run compares and when it runs
    /// (`--drift-strategy`, `--drift-platform`, `--drift-schedule`,
    /// `--drift-issue`, `--drift-fix-pr`); read only with [`Self::drift`].
    /// Each non-default value is recorded in the header.
    pub drift_options: DriftOptions,
    /// The nightly exclusions job (`--exclusions`, [`render_exclusions`]; on
    /// GitLab, a job of the pipeline that only a schedule setting
    /// `OPENTIDE_EXCLUSIONS` starts).
    pub exclusions: bool,
    /// What the exclusions job does and when (`--exclusions-*`); read only
    /// with [`Self::exclusions`].
    pub exclusions_options: ExclusionsOptions,
    /// The backtest step (`--backtest`): one step per platform of
    /// [`Options::backtest_platforms`] that the repository enables, which
    /// runs `opentide backtest --changed` on pull requests ([`backtest_command`]).
    /// Recorded in the header once a step is written.
    pub backtest: bool,
    /// The platforms whose `backtest` capability is `Available`
    /// ([`backtest_platforms`]; callers pass that, tests inject a set). A
    /// platform outside it gets no step, so with none the pipeline is the
    /// one written before the step existed.
    pub backtest_platforms: Vec<String>,
    /// For each enabled platform that has tenants, the variables a backtest
    /// of those tenants needs: each tenant's `[tenants.backtest]` credential
    /// where it has one, else its `setup`'s (the connectors' `backtest_setup`
    /// merge), so the backtest step maps a read-only credential and not the
    /// deploy one. A platform with no entry uses [`Options::credentials`].
    pub backtest_credentials: IndexMap<String, Vec<String>>,
    /// The tenants that accept both `PREVIEW` and `RELEASE`, as
    /// `<platform>/<tenant>` ([`tenants_accepting_both`]): the staging and the
    /// production deploy both write them (#3680). GitLab's deploy jobs then
    /// share one lock ([`Self::shared_lock`]); GitHub and Azure cannot, and
    /// `setup ci` warns ([`shared_tenants_warning`]).
    pub shared_tenants: Vec<String>,
    /// What sits between the markers of the pipeline's user-owned region
    /// ([`USER_BEGIN`], [`USER_END`]), as [`user_region`] read it from the
    /// file being replaced; `None` for an empty region.
    pub user_region: Option<String>,
}

impl Options {
    /// Whether a tenant is written by two deploy jobs, or read by the drift
    /// job while the other strategy's deploy writes it: a tenant accepts both
    /// strategies, and the pull-request deploy is generated (`--staging`) or
    /// the drift run reads `PREVIEW` tenants beside the production deploy.
    /// Without either, every tenant has one writer and every lock is its own.
    pub fn shared_lock(&self) -> bool {
        !self.shared_tenants.is_empty()
            && (self.staging
                || (self.drift && self.drift_options.strategy == DriftStrategy::Preview))
    }
}

/// The resource group GitLab's deploy jobs and drift job share when
/// [`Options::shared_lock`] holds.
pub const SHARED_RESOURCE_GROUP: &str = "opentide-deploy";

/// Why a pipeline could not be rendered: a template that does not render,
/// which is a bug.
#[derive(Debug, thiserror::Error)]
#[error("the {provider} pipeline template does not render: {source}")]
pub struct RenderError {
    provider: &'static str,
    #[source]
    source: minijinja::Error,
}

/// The opentidehq/explorer release `--explorer-pages` builds the site from:
/// the one that reads the bundle this opentide's `generate explorer` writes
/// (#1693). The job checks out [`EXPLORER_COMMIT`], the tag's commit, so a
/// later push to the explorer, or a moved tag, never changes a user's pages.
/// Bump both together when an explorer release reads a new bundle.
pub const EXPLORER_RELEASE: &str = "v0.6.0";

/// The commit [`EXPLORER_RELEASE`] tags.
pub const EXPLORER_COMMIT: &str = "7a34f7bcb0bfc24f40d222298d5fca9f30e00e3e";

/// When the nightly drift run starts: 03:17 UTC, off the hour so it does
/// not queue behind every other scheduled pipeline.
pub const DRIFT_CRON: &str = "17 3 * * *";

/// The label of the issue the drift run keeps open while a tenant is out
/// of step.
pub const DRIFT_LABEL: &str = "opentide-drift";

/// The title of that issue.
pub const DRIFT_TITLE: &str = "opentide drift: tenants out of step with the repository";

/// How long the GitHub drift job waits for a deploy of the generated
/// workflow to finish before it fails, in seconds: half an hour.
pub const DRIFT_WAIT_SECONDS: u32 = 1800;

/// Where the drift run writes its Markdown report.
pub const DRIFT_MARKDOWN: &str = "opentide-reports/drift.md";

/// The tenants a drift run compares (`--drift-strategy`): the strategies of
/// the tenants in scope. One job holds one environment's credentials and one
/// deploy lock, so there is no `all`: the strategy is fixed when the file is
/// generated ([drift](https://github.com/opentidehq/specifications/blob/main/specs/drift.md)).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DriftStrategy {
    /// `RELEASE`: production tenants only.
    #[default]
    Release,
    /// `PREVIEW`: staging tenants, which hold the inflight shards.
    Preview,
}

impl DriftStrategy {
    /// The word the command line and the header spell it with.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Release => "RELEASE",
            Self::Preview => "PREVIEW",
        }
    }

    /// The strategy `name` spells, exactly as [`Self::name`] does.
    pub fn parse(name: &str) -> Option<Self> {
        [Self::Release, Self::Preview]
            .into_iter()
            .find(|strategy| strategy.name() == name)
    }
}

/// What `--drift-strategy`, `--drift-platform`, `--drift-schedule`,
/// `--drift-issue` and `--drift-fix-pr` set on the nightly drift run.
/// [`Default`] is the run `--drift` alone writes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DriftOptions {
    /// The tenants compared; a manual run can still pick another.
    pub strategy: DriftStrategy,
    /// The platforms read, as `configurations` keys, in the order given;
    /// empty for every enabled platform. Also limits the credentials the
    /// job maps.
    pub platforms: Vec<String>,
    /// The cron the schedule runs on, UTC ([`validate_cron`] has checked it).
    pub schedule: String,
    /// Open, update and close the issue; off, the run only fails and keeps
    /// its reports.
    pub issue: bool,
    /// Write the findings whose drift policy says `repository` back on a
    /// branch and open a pull request (`opentide drift fix`, which an
    /// opentide without it answers with a usage error).
    pub fix_pr: bool,
}

impl Default for DriftOptions {
    fn default() -> Self {
        Self {
            strategy: DriftStrategy::default(),
            platforms: Vec::new(),
            schedule: DRIFT_CRON.to_owned(),
            issue: true,
            fix_pr: false,
        }
    }
}

/// Why a `--drift-schedule` is not a cron the providers accept.
///
/// # Errors
///
/// The reason, naming the field.
pub fn validate_cron(cron: &str) -> Result<String, String> {
    const MONTHS: [&str; 12] = [
        "JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC",
    ];
    const DAYS: [&str; 7] = ["SUN", "MON", "TUE", "WED", "THU", "FRI", "SAT"];
    // (name, lowest, highest, the names a value may be spelled with, and
    // the number the first of them stands for)
    let fields: [(&str, u32, u32, &[&str], u32); 5] = [
        ("minute", 0, 59, &[], 0),
        ("hour", 0, 23, &[], 0),
        ("day of month", 1, 31, &[], 0),
        ("month", 1, 12, &MONTHS, 1),
        ("day of week", 0, 6, &DAYS, 0),
    ];
    let words: Vec<&str> = cron.split_whitespace().collect();
    if words.len() != fields.len() {
        return Err(format!(
            "a cron has five fields (minute hour day-of-month month day-of-week), not {}",
            words.len()
        ));
    }
    for (word, (field, low, high, names, first)) in words.iter().zip(fields) {
        let value = |text: &str| -> Option<u32> {
            text.parse::<u32>().ok().or_else(|| {
                names
                    .iter()
                    .position(|name| name.eq_ignore_ascii_case(text))
                    .and_then(|at| u32::try_from(at).ok())
                    .map(|at| at + first)
            })
        };
        for part in word.split(',') {
            let (range, step) = match part.split_once('/') {
                Some((range, step)) => (range, Some(step)),
                None => (part, None),
            };
            if let Some(step) = step
                && !step
                    .parse::<u32>()
                    .is_ok_and(|step| (1..=high).contains(&step))
            {
                return Err(format!(
                    "the {field} field has the step `{step}`: a step is a number from 1 to {high}"
                ));
            }
            let bounds = if range == "*" {
                Some((low, high))
            } else if let Some((from, to)) = range.split_once('-') {
                value(from).zip(value(to))
            } else {
                value(range).map(|at| (at, at))
            };
            let Some((from, to)) = bounds else {
                return Err(format!(
                    "the {field} field has `{part}`: expected `*`, a number or name, a range `a-b`, each with an optional `/step`, joined by commas"
                ));
            };
            if from < low || to > high || from > to {
                return Err(format!(
                    "the {field} field has `{part}`, outside {low} to {high}"
                ));
            }
        }
    }
    Ok(words.join(" "))
}

/// Every character a platform id may hold, for a shell bracket expression:
/// listed, never a range, which some shells match by the locale's collation.
const PLATFORM_ID_CHARACTERS: &str = "abcdefghijklmnopqrstuvwxyz0123456789_";

/// The shell that turns the drift run's scope into `"$@"`, the arguments
/// `opentide drift` and `opentide drift fix` share: the strategy the pipeline
/// was written with (fixed at generation: the job's environment and lock follow
/// it), the platforms (`$OPENTIDE_DRIFT_PLATFORM` for one or several, split on
/// white space with no globbing and each checked to be a platform id; none
/// named, one
/// `--platform` per `--drift-platform`, else every enabled platform) and
/// optionally one tenant (`$OPENTIDE_DRIFT_TENANT`), each passed as one
/// argument.
///
/// The check lists the characters of a platform id one by one
/// (`PLATFORM_ID_CHARACTERS`): a range such as `[a-z]` follows the
/// runner's collation in some shells (macOS's `/bin/sh`, bash 3.2, under
/// `en_US.UTF-8` takes `S` for one of `a-z`), so `Splunk` would pass it.
pub fn drift_scope(options: &Options) -> String {
    let drift = &options.drift_options;
    let mut shell = format!(
        "set -- --strategy {}
if [ -n \"${{OPENTIDE_DRIFT_PLATFORM:-}}\" ]; then
  set -f
  for platform in $OPENTIDE_DRIFT_PLATFORM; do
    case \"$platform\" in *[!{PLATFORM_ID_CHARACTERS}]*) echo \"not a platform id: $platform\" >&2; exit 2 ;; esac
    set -- \"$@\" --platform \"$platform\"
  done
  set +f
fi",
        drift.strategy.name()
    );
    if !drift.platforms.is_empty() {
        // A value of white space only names no platform: the generated ones
        // stand (the strategy is the two arguments so far).
        let names: Vec<String> = drift
            .platforms
            .iter()
            .map(|name| shell_word(name).into_owned())
            .collect();
        shell.push_str(&format!(
            "
if [ \"$#\" -eq 2 ]; then for platform in {}; do set -- \"$@\" --platform \"$platform\"; done; fi",
            names.join(" ")
        ));
    }
    shell.push_str(
        "
if [ -n \"${OPENTIDE_DRIFT_TENANT:-}\" ]; then set -- \"$@\" --tenant \"$OPENTIDE_DRIFT_TENANT\"; fi",
    );
    shell
}

/// The shell every provider's drift run starts with: [`drift_scope`], then
/// the comparison. In `PREVIEW` scope it first prunes the inflight shards the
/// default branch already holds, in its own workspace and without committing.
/// The report is written as Markdown and as the `--json` document, and the
/// exit code is left in `$code` (0: in sync, or nothing could be compared; 1:
/// a finished comparison that found drift or could not read a tenant; 2: the
/// run could not be made). Exit 1 always means a finished comparison, so its
/// report exists; the status (`passed`, `skipped`, `issues`, `failed`) is in
/// `drift.json`.
pub fn drift_run(options: &Options) -> String {
    let prune = if options.drift_options.strategy == DriftStrategy::Preview {
        "opentide generate inflight prune || exit $?\n"
    } else {
        ""
    };
    format!(
        "mkdir -p opentide-reports
set +e
{}
{prune}opentide --json drift \"$@\" --format markdown --output opentide-reports/drift.md > opentide-reports/drift.json
code=$?
set -e",
        drift_scope(options),
    )
}

/// The label of the pull request `--drift-fix-pr` opens.
pub const DRIFT_FIX_LABEL: &str = "opentide-drift-fix";

/// The branch prefix of that pull request: the branch is
/// `opentide/drift-fix-<date>`, and never the default branch.
pub const DRIFT_FIX_BRANCH: &str = "opentide/drift-fix-";

/// The title of that pull request.
pub const DRIFT_FIX_TITLE: &str = "opentide drift fix: write back what the tenants changed";

/// `--drift-fix-pr`: the shell after [`drift_run`] (the scope in `"$@"`, the
/// exit code in `$code`) that writes the findings whose drift policy says
/// `repository` back and pushes them to a branch, never the default one.
/// `opentide drift fix --only repository --yes` writes only the repository
/// (the other findings are listed as `excluded` and stay in the issue), and its
/// exit 1, `drift_unresolved`, keeps the pull request; any other failure fails
/// the job. It leaves `$branch` set, and `$fixed` set to `true` when a commit
/// was pushed; the provider opens or updates the pull request (`$branch`
/// names the branch of the open one, when there is one, so one pull request
/// is kept). Needs an opentide that has `drift fix`.
fn drift_fix(push: &str) -> String {
    format!(
        "# opentide drift fix needs an opentide release that has it.
mkdir -p opentide-reports
set +e
opentide --json drift fix --only repository --yes \"$@\" > opentide-reports/drift-fix.json
fix=$?
set -e
if [ \"$fix\" -gt 1 ]; then echo \"opentide drift fix failed (exit $fix)\" >&2; exit \"$fix\"; fi
# What the inflight prune removed is not a write-back.
git checkout -- .opentide/inflight 2>/dev/null || true
fixed=false
if git diff --quiet; then
  echo \"drift fix: no finding is written back to the repository\"
else
  branch=\"${{branch:-{DRIFT_FIX_BRANCH}$(date -u +%F)}}\"
  git config user.name \"opentide drift\"
  git config user.email \"opentide-drift@users.noreply.invalid\"
  git switch -C \"$branch\"
  git add -u
  git commit -q -m \"fix(drift): write back what the tenants changed\"
  {push}
  fixed=true
fi"
    )
}

/// GitLab: opens, updates or closes the drift issue through the issues API
/// with `$OPENTIDE_DRIFT_TOKEN` (a project access token with the `api`
/// scope; the job token cannot write issues), after [`drift_run`]. It uses
/// the standard library of `python3` only: the job's image has nothing else.
pub const GITLAB_DRIFT_ISSUE: &str = r#"if [ -z "${OPENTIDE_DRIFT_TOKEN:-}" ]; then
  echo "OPENTIDE_DRIFT_TOKEN is not set: no issue is opened or closed" >&2
elif [ "$code" -le 1 ]; then
  DRIFT_EXIT="$code" python3 - <<'PY'
import json, os, urllib.parse, urllib.request
api = f"{os.environ['CI_API_V4_URL']}/projects/{os.environ['CI_PROJECT_ID']}"
label, run = "opentide-drift", os.environ.get("CI_PIPELINE_URL", "")
def call(method, path, data=None):
    body = urllib.parse.urlencode(data).encode() if data else None
    request = urllib.request.Request(api + path, data=body, method=method, headers={"PRIVATE-TOKEN": os.environ["OPENTIDE_DRIFT_TOKEN"]})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
# Exit 1 with no report is no finished comparison: leave the issue alone.
# Exit 0 closes it only when every object was compared and in sync (`passed`),
# never when nothing could be compared (`skipped`).
try:
    with open("opentide-reports/drift.json", encoding="utf-8") as document:
        status = json.load(document).get("status")
except (OSError, ValueError):
    status = None
exit_code = os.environ["DRIFT_EXIT"]
if exit_code == "1" and not os.path.exists("opentide-reports/drift.md"):
    raise SystemExit(0)
if exit_code == "0" and status != "passed":
    raise SystemExit(0)
found = call("GET", "/issues?" + urllib.parse.urlencode({"labels": label, "state": "opened", "per_page": 1}))
issue = found[0]["iid"] if found else None
if exit_code == "1":
    with open("opentide-reports/drift.md", encoding="utf-8") as report:
        text = report.read()
    if issue:
        call("PUT", f"/issues/{issue}", {"description": text})
        call("POST", f"/issues/{issue}/notes", {"body": f"Still out of step: {run}"})
    else:
        call("POST", "/issues", {"title": "opentide drift: tenants out of step with the repository", "labels": label, "description": text})
elif issue:
    call("POST", f"/issues/{issue}/notes", {"body": f"Every tenant in sync: {run}"})
    call("PUT", f"/issues/{issue}", {"state_event": "close"})
PY
fi"#;

/// What the fix pull request says about the findings it leaves out: they stay
/// in the drift issue only when there is one.
fn fix_body(issue: bool) -> &'static str {
    if issue {
        "opentide drift fix wrote back, on this branch, the findings whose drift policy says repository. The others stay in the drift issue. Review the diff and merge it."
    } else {
        "opentide drift fix wrote back, on this branch, the findings whose drift policy says repository. The others are not written back; they are in the run's report. Review the diff and merge it."
    }
}

/// GitHub, `--drift-fix-pr`: [`drift_scope`], then [`drift_fix`] pushing the
/// branch, then the pull request: the open one labelled
/// [`DRIFT_FIX_LABEL`] on a branch of [`DRIFT_FIX_BRANCH`] is updated
/// (its branch replaced), else one is opened. `$RUN_URL` names the run.
fn github_drift_fix(options: &Options) -> String {
    format!(
        "{scope}
label=\"{DRIFT_FIX_LABEL}\"
gh label create \"$label\" --color 0E8A16 --description \"Findings of opentide drift written back to the repository\" 2>/dev/null || true
existing=\"$(gh pr list --label \"$label\" --state open --json number,headRefName --jq '[.[] | select(.headRefName | startswith(\"{DRIFT_FIX_BRANCH}\"))][0] // empty | \"\\(.number) \\(.headRefName)\"')\"
pr=\"\"
branch=\"\"
if [ -n \"$existing\" ]; then pr=\"${{existing% *}}\"; branch=\"${{existing#* }}\"; fi
{fix}
if [ \"$fixed\" = true ]; then
  if [ -n \"$pr\" ]; then
    gh pr comment \"$pr\" --body \"Updated by $RUN_URL\"
  else
    gh pr create --base {base} --head \"$branch\" --title \"{DRIFT_FIX_TITLE}\" --label \"$label\" --body \"{body} Run: $RUN_URL\"
  fi
fi",
        scope = drift_scope(options),
        fix = drift_fix("git push --force origin \"HEAD:refs/heads/$branch\""),
        base = shell_word(&options.default_branch),
        body = fix_body(options.drift_options.issue),
    )
}

/// The Python the GitLab and Azure drift runs ask their API for the open
/// pull request of `--drift-fix-pr` with (`find`: print the branch of the
/// open one, if any) and open one with (`open BRANCH`). Standard library only.
fn gitlab_drift_pr_script(issue: bool) -> String {
    let body = fix_body(issue);
    format!(
        r#"helper="$(cat <<'PY'
import json, os, sys, urllib.parse, urllib.request
api = f"{{os.environ['CI_API_V4_URL']}}/projects/{{os.environ['CI_PROJECT_ID']}}"
def call(method, path, data=None):
    body = urllib.parse.urlencode(data).encode() if data else None
    request = urllib.request.Request(api + path, data=body, method=method, headers={{"PRIVATE-TOKEN": os.environ["OPENTIDE_DRIFT_TOKEN"]}})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
open_ones = call("GET", "/merge_requests?" + urllib.parse.urlencode({{"labels": "{DRIFT_FIX_LABEL}", "state": "opened", "per_page": 20}}))
mine = [mr for mr in open_ones if mr["source_branch"].startswith("{DRIFT_FIX_BRANCH}")]
if sys.argv[1] == "find":
    print(mine[0]["source_branch"] if mine else "")
elif mine:
    call("POST", f"/merge_requests/{{mine[0]['iid']}}/notes", {{"body": f"Updated by {{os.environ.get('CI_PIPELINE_URL', '')}}"}})
else:
    call("POST", "/merge_requests", {{"source_branch": sys.argv[2], "target_branch": os.environ["CI_DEFAULT_BRANCH"], "title": "{DRIFT_FIX_TITLE}", "labels": "{DRIFT_FIX_LABEL}", "remove_source_branch": "true", "description": "{body} Run: " + os.environ.get("CI_PIPELINE_URL", "")}})
PY
)""#
    )
}

/// GitLab, `--drift-fix-pr`, after the issue: with `$OPENTIDE_DRIFT_TOKEN`
/// (it pushes the branch and opens the merge request; the job token can do
/// neither) and a finished comparison that found drift.
fn gitlab_drift_fix(options: &Options) -> String {
    format!(
        r#"if [ -z "${{OPENTIDE_DRIFT_TOKEN:-}}" ]; then
  echo "OPENTIDE_DRIFT_TOKEN is not set: no merge request is opened" >&2
elif [ "$code" -eq 1 ] && [ -f opentide-reports/drift.md ]; then
{scope}
  branch="$(python3 -c "$helper" find)"
{fix}
  if [ "$fixed" = true ]; then python3 -c "$helper" open "$branch"; fi
fi"#,
        scope = indent_lines(&drift_scope(options), 2),
        fix = indent_lines(
            &drift_fix(
                "git -c \"http.extraHeader=Authorization: Basic $(printf 'oauth2:%s' \"$OPENTIDE_DRIFT_TOKEN\" | base64 | tr -d '\\n')\" push --force \"${CI_SERVER_PROTOCOL:-https}://${CI_SERVER_FQDN}/${CI_PROJECT_PATH}.git\" \"HEAD:refs/heads/$branch\""
            ),
            2
        ),
    )
}

/// The GitLab drift job's script: the run, the issue (`--drift-issue`), the
/// merge request (`--drift-fix-pr`), then the run's exit code.
fn gitlab_drift_script(options: &Options) -> String {
    let mut script = drift_run(options);
    script.push('\n');
    if options.drift_options.issue {
        script.push_str(GITLAB_DRIFT_ISSUE);
        script.push('\n');
    }
    if options.drift_options.fix_pr {
        // The helper is written at the margin: a heredoc's terminator and a
        // Python body cannot be indented with the `if` that runs it.
        script.push_str(&gitlab_drift_pr_script(options.drift_options.issue));
        script.push('\n');
        script.push_str(&gitlab_drift_fix(options));
        script.push('\n');
    }
    script.push_str("exit \"$code\"\n");
    script
}

/// Azure Pipelines, `--drift-fix-pr`: the same, through the Azure DevOps
/// pull request API with the build's `$SYSTEM_ACCESSTOKEN`.
fn azure_drift_fix(options: &Options) -> String {
    let body = fix_body(false);
    format!(
        r#"helper="$(cat <<'PY'
import json, os, sys, urllib.parse, urllib.request
api = f"{{os.environ['SYSTEM_COLLECTIONURI']}}{{urllib.parse.quote(os.environ['SYSTEM_TEAMPROJECT'])}}/_apis/git/repositories/{{os.environ['BUILD_REPOSITORY_ID']}}/pullrequests"
def call(method, query, data=None):
    body = json.dumps(data).encode() if data else None
    request = urllib.request.Request(api + query, data=body, method=method, headers={{"Authorization": "Bearer " + os.environ["SYSTEM_ACCESSTOKEN"], "Content-Type": "application/json"}})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
active = call("GET", "?api-version=7.1&searchCriteria.status=active&$top=100")["value"]
mine = [pr for pr in active if pr["sourceRefName"].startswith("refs/heads/{DRIFT_FIX_BRANCH}") and any(label["name"] == "{DRIFT_FIX_LABEL}" for label in pr.get("labels", []))]
if sys.argv[1] == "find":
    print(mine[0]["sourceRefName"].removeprefix("refs/heads/") if mine else "")
elif not mine:
    call("POST", "?api-version=7.1", {{"sourceRefName": "refs/heads/" + sys.argv[2], "targetRefName": "refs/heads/" + sys.argv[3], "title": "{DRIFT_FIX_TITLE}", "labels": [{{"name": "{DRIFT_FIX_LABEL}"}}], "description": "{body}"}})
PY
)"
if [ "$code" -eq 1 ] && [ -f opentide-reports/drift.md ]; then
{scope}
  branch="$(python3 -c "$helper" find)"
{fix}
  if [ "$fixed" = true ]; then python3 -c "$helper" open "$branch" {base}; fi
fi"#,
        scope = indent_lines(&drift_scope(options), 2),
        fix = indent_lines(
            &drift_fix("git push --force origin \"HEAD:refs/heads/$branch\""),
            2
        ),
        base = shell_word(&options.default_branch),
    )
}

/// `text` with every non-empty line `by` spaces further in.
fn indent_lines(text: &str, by: usize) -> String {
    let pad = " ".repeat(by);
    text.lines()
        .map(|line| {
            if line.is_empty() {
                String::new()
            } else {
                format!("{pad}{line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The exclusions pipeline's file, when `options` ask for it
/// (`--exclusions`) and the provider keeps it in a file of its own: its path
/// and its text. `None` without `--exclusions`, and on GitLab, whose job is
/// in the pipeline [`render`] writes.
///
/// # Errors
///
/// A template that does not render.
pub fn render_exclusions(options: &Options) -> Result<Option<(&'static str, String)>, RenderError> {
    let (Some(path), Some(template)) = (
        options.provider.exclusions_path(),
        options.provider.exclusions_template(),
    ) else {
        return Ok(None);
    };
    if !options.exclusions {
        return Ok(None);
    }
    let env = environment_from(&SOURCES);
    let fail = |source| RenderError {
        provider: options.provider.name(),
        source,
    };
    let text = env
        .get_template(template)
        .map_err(fail)?
        .render(values(options))
        .map_err(fail)?;
    Ok(Some((path, format!("{}\n", text.trim_end_matches('\n')))))
}

/// The nightly drift pipeline's file, when `options` ask for it
/// (`--drift`) and the provider keeps it in a file of its own: its path and
/// its text. `None` without `--drift`, and on GitLab, whose drift job is
/// in the pipeline [`render`] writes.
///
/// # Errors
///
/// A template that does not render.
pub fn render_drift(options: &Options) -> Result<Option<(&'static str, String)>, RenderError> {
    let (Some(path), Some(template)) = (
        options.provider.drift_path(),
        options.provider.drift_template(),
    ) else {
        return Ok(None);
    };
    if !options.drift {
        return Ok(None);
    }
    let env = environment_from(&SOURCES);
    let fail = |source| RenderError {
        provider: options.provider.name(),
        source,
    };
    let text = env
        .get_template(template)
        .map_err(fail)?
        .render(values(options))
        .map_err(fail)?;
    Ok(Some((path, format!("{}\n", text.trim_end_matches('\n')))))
}

/// The staging cleanup's file, when the pipeline has the staging job and
/// the provider keeps the cleanup in a file of its own: its path and its
/// text. `None` without `--staging`, and on GitLab, whose `staging_cleanup`
/// job is in the pipeline [`render`] writes.
///
/// # Errors
///
/// A template that does not render.
pub fn render_cleanup(options: &Options) -> Result<Option<(&'static str, String)>, RenderError> {
    let (Some(path), Some(template)) = (
        options.provider.cleanup_path(),
        options.provider.cleanup_template(),
    ) else {
        return Ok(None);
    };
    if !options.staging {
        return Ok(None);
    }
    let env = environment_from(&SOURCES);
    let fail = |source| RenderError {
        provider: options.provider.name(),
        source,
    };
    let text = env
        .get_template(template)
        .map_err(fail)?
        .render(values(options))
        .map_err(fail)?;
    Ok(Some((path, format!("{}\n", text.trim_end_matches('\n')))))
}

/// The pipeline `options` describe, as its file holds it.
///
/// # Errors
///
/// A template that does not render.
pub fn render(options: &Options) -> Result<String, RenderError> {
    render_in(&environment_from(&SOURCES), options)
}

/// [`render`] with the templates of `env`.
fn render_in(env: &Environment<'_>, options: &Options) -> Result<String, RenderError> {
    let provider = options.provider;
    let fail = |source| RenderError {
        provider: provider.name(),
        source,
    };
    let template = env.get_template(provider.template()).map_err(fail)?;
    let text = template.render(values(options)).map_err(fail)?;
    Ok(format!("{}\n", text.trim_end_matches('\n')))
}

/// The templates, each with LF line endings whatever the checkout wrote: the
/// pipeline is a file the user commits, so it is the same bytes on every OS
/// (a Windows checkout with `core.autocrlf` would otherwise compile CRLF
/// templates in, and the filters join their lines with LF).
static SOURCES: LazyLock<Vec<(&'static str, String)>> = LazyLock::new(|| lf_sources(&TEMPLATES));

/// `templates` with every CRLF line ending as LF.
fn lf_sources(templates: &[(&'static str, &str)]) -> Vec<(&'static str, String)> {
    templates
        .iter()
        // Only CRLF: not `opentide_core::text::universal_newlines` (a lone `\r` is kept).
        .map(|(name, source)| (*name, source.replace("\r\n", "\n")))
        .collect()
}

fn environment_from(sources: &'static [(&'static str, String)]) -> Environment<'static> {
    let mut env = Environment::new();
    if let Ok(syntax) = SyntaxConfig::builder()
        .variable_delimiters("[[", "]]")
        .build()
    {
        env.set_syntax(syntax);
    }
    env.set_trim_blocks(true);
    env.set_lstrip_blocks(true);
    env.set_keep_trailing_newline(true);
    env.set_auto_escape_callback(|_| minijinja::AutoEscape::None);
    env.add_filter("scalar", scalar);
    env.add_filter("items", |items: Vec<String>, pad: usize| -> String {
        items
            .into_iter()
            .map(|item| format!("{}- {}", " ".repeat(pad), scalar(item, pad + 2)))
            .collect::<Vec<_>>()
            .join("\n")
    });
    env.add_filter("lines", |text: String| -> Vec<String> {
        text.lines().map(str::to_owned).collect()
    });
    for (name, source) in sources {
        // A template that does not parse fails every render, which the
        // tests of each provider catch.
        let _ = env.add_template(name, source.as_str());
    }
    env
}

const TEMPLATES: [(&str, &str); 10] = [
    (
        "exclusions-github.yml.j2",
        include_str!("templates/exclusions-github.yml.j2"),
    ),
    (
        "exclusions-azure.yml.j2",
        include_str!("templates/exclusions-azure.yml.j2"),
    ),
    (
        "cleanup-github.yml.j2",
        include_str!("templates/cleanup-github.yml.j2"),
    ),
    (
        "cleanup-azure.yml.j2",
        include_str!("templates/cleanup-azure.yml.j2"),
    ),
    (
        "drift-github.yml.j2",
        include_str!("templates/drift-github.yml.j2"),
    ),
    (
        "drift-azure.yml.j2",
        include_str!("templates/drift-azure.yml.j2"),
    ),
    ("scripts.sh.j2", include_str!("templates/scripts.sh.j2")),
    ("github.yml.j2", include_str!("templates/github.yml.j2")),
    (
        "gitlab-ci.yml.j2",
        include_str!("templates/gitlab-ci.yml.j2"),
    ),
    (
        "azure-pipelines.yml.j2",
        include_str!("templates/azure-pipelines.yml.j2"),
    ),
];

/// `text` as a YAML scalar in a block at `indent` spaces: a literal block
/// when it spans lines, plain when YAML reads it back as the same string,
/// double quoted otherwise.
///
/// The block's chomping indicator keeps the text's trailing newlines: `|-`
/// for none, `|` for one, `|+` for more (the extra ones written as blank
/// lines). Text a block cannot hold is double quoted: one that is nothing but
/// newlines, whose first line that is not empty starts with a space or a tab (a block
/// reads its indentation from that line), or that has a control character
/// but a tab (a carriage return is read as a line break).
fn scalar(text: String, indent: usize) -> String {
    if text.contains('\n') {
        let first = text.split('\n').find(|line| !line.is_empty());
        if first.is_none_or(|line| line.starts_with([' ', '\t']))
            || text
                .chars()
                .any(|c| c.is_control() && c != '\n' && c != '\t')
        {
            return serde_json::to_string(&text).unwrap_or(text);
        }
        let content = text.trim_end_matches('\n');
        let newlines = text.len() - content.len();
        let indicator = match newlines {
            0 => "|-",
            1 => "|",
            _ => "|+",
        };
        let pad = " ".repeat(indent);
        let body: Vec<String> = content
            .split('\n')
            .map(|line| {
                if line.is_empty() {
                    String::new()
                } else {
                    format!("{pad}{line}")
                }
            })
            .collect();
        let blank_lines = "\n".repeat(newlines.saturating_sub(1));
        return format!("{indicator}\n{}{blank_lines}", body.join("\n"));
    }
    let plain = opentide_schema::node::load(&format!("k: {text}\n"))
        .ok()
        .and_then(|document| {
            document
                .root_node()
                .and_then(|root| root.get("k"))
                .and_then(|value| value.as_str().map(str::to_owned))
        })
        .is_some_and(|read| read == text);
    if plain && !text.is_empty() {
        text
    } else {
        serde_json::to_string(&text).unwrap_or(text)
    }
}

/// `pip install "opentide==$OPENTIDE_VERSION"`: every job installs the
/// release the pipeline's variable pins.
const PIP_INSTALL: &str = "pip install \"opentide==$OPENTIDE_VERSION\"";

/// `[skip deploy]` or the `skip-deploy` label leaves out the jobs that reach
/// a tenant, on GitHub.
const GITHUB_NOT_SKIPPED: &str = "!contains(github.event.head_commit.message, '[skip deploy]') && !contains(github.event.pull_request.title, '[skip deploy]') && !contains(github.event.pull_request.labels.*.name, 'skip-deploy')";

/// Exits a job's script when its commit asks to skip deploys, on Azure.
const AZURE_SKIP_GUARD: &str = "commit=\"${SYSTEM_PULLREQUEST_SOURCECOMMITID:-${BUILD_SOURCEVERSION:-}}\"; if [ -n \"$commit\" ] && git log -1 --format=%B \"$commit\" 2>/dev/null | grep -qF '[skip deploy]'; then echo \"[skip deploy] or the skip-deploy label: no live query check, deploy or share in this pipeline.\"; exit 0; fi";

/// Replace the workspace's configuration with the default branch's, before
/// anything sends a credential.
fn trusted_config(branch: &str) -> Vec<String> {
    vec![
        "rm -rf -- .opentide/configurations".to_owned(),
        format!(
            "if [ \"$(git rev-parse --is-shallow-repository)\" = true ]; then git fetch --depth=1 origin {branch}; else git fetch origin {branch}; fi"
        ),
        "if ! git cat-file -e FETCH_HEAD:.opentide/configurations 2>/dev/null; then echo \"The default branch has no .opentide/configurations yet, so no tenant is reviewed. Skipped without using platform credentials.\"; exit 0; fi".to_owned(),
        "git checkout FETCH_HEAD -- .opentide/configurations".to_owned(),
    ]
}

/// Where the backtest step of `platform` writes its report.
pub fn backtest_report(platform: &str) -> String {
    format!("{REPORTS_DIR}/backtest-{platform}.md")
}

/// The backtest command of one platform: the rules the run changed, replayed
/// on the tenants they deploy to, the report written as Markdown.
pub fn backtest_command(platform: &str) -> String {
    format!(
        "opentide backtest --changed --platform {platform} --format markdown --output {}",
        backtest_report(platform)
    )
}

/// The platforms whose `backtest` capability is `Available`, in the platform
/// table's order: the registry's, with no list of names here. A platform with
/// no backtest (HarfangLab, Sysdig, Bitdefender) gets no step.
pub fn backtest_platforms() -> Vec<&'static str> {
    opentide_schema::platforms::PLATFORMS
        .iter()
        .filter(|platform| platform.backtest.is_available())
        .map(|platform| platform.id)
        .collect()
}

/// The `opentide backtest` step, in a script that keeps its exit code: the
/// report is handed to the provider (`publish`, run only when the report
/// exists, whatever the code), then the script exits with the command's
/// code. There is no credential guard: a tenant whose variables are unset is
/// `unreachable` in the report, and fails the step only once the gate is on.
fn backtest_script(platform: &str, publish: &str) -> String {
    let report = backtest_report(platform);
    format!(
        "code=0\n{} || code=$?\nif [ -f {report} ]; then\n{publish}\nfi\nexit \"$code\"",
        backtest_command(platform)
    )
}

/// Azure: the report becomes a build summary.
fn azure_backtest_script(platform: &str) -> String {
    backtest_script(
        platform,
        &format!(
            "  echo \"##vso[task.uploadsummary]$PWD/{}\"",
            backtest_report(platform)
        ),
    )
}

/// GitLab: the report is posted as a merge-request note through the notes
/// API with `$OPENTIDE_BACKTEST_TOKEN` (a project access token with the `api`
/// scope; the job token cannot write notes), as the drift job's issue script
/// is ([`GITLAB_DRIFT_ISSUE`]). A note this job posted before (it starts with
/// a marker naming the platform) is updated, so a pipeline run adds none.
/// Without the token the job says so and posts nothing. It uses the standard
/// library of `python3` only: the job's image has nothing else.
fn gitlab_backtest_script(platform: &str) -> String {
    let publish = format!(
        r#"  if [ -z "${{OPENTIDE_BACKTEST_TOKEN:-}}" ]; then
    echo "OPENTIDE_BACKTEST_TOKEN is not set: no merge request note is posted" >&2
  else
    python3 - <<'PY' || echo "opentide: could not post the backtest report as a merge request note" >&2
import json, os, urllib.parse, urllib.request
api = f"{{os.environ['CI_API_V4_URL']}}/projects/{{os.environ['CI_PROJECT_ID']}}/merge_requests/{{os.environ['CI_MERGE_REQUEST_IID']}}/notes"
marker = "<!-- opentide-backtest:{platform} -->"
def call(method, url, data=None):
    body = urllib.parse.urlencode(data).encode() if data else None
    request = urllib.request.Request(url, data=body, method=method, headers={{"PRIVATE-TOKEN": os.environ["OPENTIDE_BACKTEST_TOKEN"]}})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
with open("{report}", encoding="utf-8") as report:
    text = marker + "\n" + report.read()
page = 1
while True:
    notes = call("GET", api + "?" + urllib.parse.urlencode({{"per_page": 100, "page": page}}))
    mine = [note["id"] for note in notes if note.get("body", "").startswith(marker)]
    if mine:
        call("PUT", f"{{api}}/{{mine[0]}}", {{"body": text}})
        break
    if len(notes) < 100:
        call("POST", api, {{"body": text}})
        break
    page += 1
PY
  fi"#,
        report = backtest_report(platform)
    );
    backtest_script(platform, &publish)
}

/// The live check of the rules a run changed, skipped (exit 2) when a
/// variable the tenants name is unset.
fn query_check(platform: &str, variables: &[String]) -> String {
    let live = format!("opentide validate query --platform {platform} --live --changed");
    if variables.is_empty() {
        return live;
    }
    let clauses: Vec<String> = variables
        .iter()
        .map(|name| format!("[ -z \"${name}\" ]"))
        .collect();
    format!(
        "if {}; then echo skip {platform} live query validation {}; exit 2; else {live}; fi",
        clauses.join(" || "),
        variables.join(" ")
    )
}

/// [`query_check`] when the default branch's platform file declares a
/// tenant, else a note.
fn reviewed_query_check(platform: &str, variables: &[String]) -> String {
    let config = shell_word(&format!(
        ".opentide/configurations/platforms/{platform}.toml"
    ))
    .into_owned();
    format!(
        "if grep -qs '^[^#]*tenants' {config}; then {}; else echo \"The default branch has no {platform} tenant yet, so no tenant is reviewed. Skipped {platform} live query validation without using platform credentials.\"; fi",
        query_check(platform, variables)
    )
}

/// The catalogue gate, each command writing its report in `format`.
fn gate(format: &str, lint_changed: bool) -> Vec<String> {
    GATE_COMMANDS
        .iter()
        .map(|command| {
            let changed = if lint_changed && *command == "lint" {
                " --changed"
            } else {
                ""
            };
            let suffix = if format == "sarif" {
                ".sarif".to_owned()
            } else {
                format!(".{format}.json")
            };
            format!(
                "opentide {command} --strict{changed} --format {format} --output {REPORTS_DIR}/{command}{suffix}"
            )
        })
        .collect()
}

/// The Code Quality merge GitLab's validate job runs in `after_script`:
/// GitLab Runner uploads one `codequality` report file, so the gate
/// commands' reports become `opentide-reports/codequality.json`. It runs on
/// the job's Python image, the release installs no module for it (#1656). A
/// report that is missing, empty or not a JSON array (its command never ran
/// or crashed) is skipped with a note, so the merged file is always a report,
/// `[]` at worst; an issue whose `fingerprint` is already in is kept once.
fn codequality_merge() -> String {
    let inputs: Vec<String> = GATE_COMMANDS
        .iter()
        .map(|command| format!("{REPORTS_DIR}/{command}.codequality.json"))
        .collect();
    format!(
        "python3 - {REPORTS_DIR}/codequality.json {} <<'PY'\n{CODEQUALITY_MERGE}PY\n",
        inputs.join(" ")
    )
}

/// [`codequality_merge`]'s Python: the output, then the reports to merge.
const CODEQUALITY_MERGE: &str = r#"import json, os, sys
output, *reports = sys.argv[1:]
issues, seen = [], set()
for path in reports:
    try:
        with open(path, encoding="utf-8") as stream:
            document = json.load(stream)
    except (OSError, ValueError) as error:
        print(f"opentide codequality: {path} skipped ({error})", file=sys.stderr)
        continue
    if not isinstance(document, list):
        print(f"opentide codequality: {path} is not a Code Quality report; skipped", file=sys.stderr)
        continue
    for issue in (item for item in document if isinstance(item, dict)):
        fingerprint = issue.get("fingerprint")
        if isinstance(fingerprint, str):
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
        issues.append(issue)
os.makedirs(os.path.dirname(output), exist_ok=True)
with open(output, "w", encoding="utf-8") as stream:
    json.dump(issues, stream, indent=2, ensure_ascii=False)
    stream.write("\n")
"#;

/// The variables a step that reaches `platform`'s tenants maps from the CI
/// secret store, sorted: exactly the `$NAME`s the repository's tenants of
/// that platform name in their `setup` values ([`Options::credentials`];
/// `opentide doctor`'s credentials check reads the same `$NAME` values, from
/// the merged configuration), so a tenant gets
/// its credential in CI as it does locally and no name that no tenant uses
/// is asked for. Only a platform with no tenants configured (no entry in
/// `credentials`) falls back to the names its bundled platform file
/// references. No other platform's variable is in it (#1689). A name the CI
/// runner sets itself ([`runner_owned`]) is left out: mapping it from the
/// secret store would replace the runner's own value.
pub fn platform_secret_names(options: &Options, platform: &str) -> Vec<String> {
    if let Some(tenant_names) = options.credentials.get(platform) {
        return mappable(tenant_names.clone());
    }
    let bundled = format!("platforms/{platform}.toml");
    mappable(
        opentide_schema::configuration::bundled::FILES
            .iter()
            .filter(|(path, _)| *path == bundled)
            .flat_map(|(_, text)| references(text()))
            .collect(),
    )
}

/// The variables the backtest step of `platform` maps, sorted: the tenants'
/// backtest credentials ([`Options::backtest_credentials`]), else
/// [`platform_secret_names`]. Deploy and query steps keep the `setup`'s.
pub fn backtest_secret_names(options: &Options, platform: &str) -> Vec<String> {
    match options.backtest_credentials.get(platform) {
        Some(names) => mappable(names.clone()),
        None => platform_secret_names(options, platform),
    }
}

/// Every variable the pipeline's header lists: [`secret_names`] and the
/// backtest steps' ([`backtest_secret_names`]) of the platforms that get one.
pub fn header_secret_names(options: &Options) -> Vec<String> {
    let mut names = secret_names(options);
    for platform in backtest_steps(options) {
        names.extend(backtest_secret_names(options, platform));
    }
    names.sort();
    names.dedup();
    names
}

/// The variables the deploy steps map, sorted: [`platform_secret_names`] of
/// every platform the repository enables, as a deploy reaches each of them.
/// A platform it does not enable contributes nothing.
pub fn secret_names(options: &Options) -> Vec<String> {
    let mut names: Vec<String> = options
        .platforms
        .iter()
        .chain(options.credentials.keys())
        .flat_map(|platform| platform_secret_names(options, platform))
        .collect();
    names.sort();
    names.dedup();
    names
}

/// The variables the drift job maps: [`secret_names`], limited to the
/// platforms `--drift-platform` names when it names any.
pub fn drift_secret_names(options: &Options) -> Vec<String> {
    let platforms = &options.drift_options.platforms;
    if platforms.is_empty() {
        return secret_names(options);
    }
    let mut names: Vec<String> = platforms
        .iter()
        .flat_map(|platform| platform_secret_names(options, platform))
        .collect();
    names.sort();
    names.dedup();
    names
}

/// The variables the share job maps: `sharing.toml`'s, as [`secret_names`].
pub fn sharing_names(options: &Options) -> Vec<String> {
    mappable(options.sharing_credentials.clone())
}

fn mappable(mut names: Vec<String>) -> Vec<String> {
    names.retain(|name| !runner_owned(name));
    names.sort();
    names.dedup();
    names
}

/// Whether the CI runner or the job itself sets `name` (`PATH`, `HOME`,
/// `CI`, `GITHUB_*`, `RUNNER_*`, Azure's `BUILD_*` and `SYSTEM_*`, GitLab's
/// `CI_*`, the pipeline's own `OPENTIDE_*`, ...), in any case: a pipeline
/// never maps it from the secret store, and `setup ci` warns a tenant that
/// names one.
pub fn runner_owned(name: &str) -> bool {
    const NAMES: [&str; 25] = [
        "PATH",
        "HOME",
        "SHELL",
        "USER",
        "LOGNAME",
        "PWD",
        "OLDPWD",
        "TMPDIR",
        "TEMP",
        "TMP",
        "LANG",
        "HOSTNAME",
        "TERM",
        "IFS",
        "CI",
        "TF_BUILD",
        "AZURE_HTTP_USER_AGENT",
        "VIRTUAL_ENV",
        "PYTHONPATH",
        "PYTHONHOME",
        "GIT_DIR",
        "SSL_CERT_FILE",
        // Set in the `env:` of a generated step that also maps the tenants'
        // names: a second key of the same name is not valid YAML.
        "GH_TOKEN",
        "RUN_URL",
        "CLOSED_UNMERGED",
    ];
    const PREFIXES: [&str; 14] = [
        "GITHUB_",
        "RUNNER_",
        "ACTIONS_",
        "CI_",
        "GITLAB_",
        "FF_",
        "AGENT_",
        "BUILD_",
        "SYSTEM_",
        "PIPELINE_",
        "RELEASE_",
        "OPENTIDE_",
        "LD_",
        "PIP_",
    ];
    let upper = name.to_ascii_uppercase();
    NAMES.contains(&upper.as_str()) || PREFIXES.iter().any(|prefix| upper.starts_with(prefix))
}

/// Whether `name` is one of the two variables a GitHub Actions job with
/// `id-token: write` gets from the runner, which a tenant that signs in with
/// an OpenID Connect token (`auth = "oidc"`) names on purpose
/// (`ACTIONS_ID_TOKEN_REQUEST_URL` and `ACTIONS_ID_TOKEN_REQUEST_TOKEN`). They
/// stay [`runner_owned`], so a pipeline never maps them from the secret
/// store, but a tenant naming them is not a mistake to warn about.
pub fn identity_token_request(name: &str) -> bool {
    let upper = name.to_ascii_uppercase();
    upper == "ACTIONS_ID_TOKEN_REQUEST_URL" || upper == "ACTIONS_ID_TOKEN_REQUEST_TOKEN"
}

/// The variables a configuration file's string values name as a whole
/// (`$NAME` or `${NAME}`), anywhere in it, sorted: what `sharing.toml`'s
/// destinations read from the environment. A file that is not TOML names
/// none.
pub fn env_references(text: &str) -> Vec<String> {
    fn walk(value: &toml::Value, found: &mut Vec<String>) {
        match value {
            toml::Value::String(text) => {
                if let Some(name) = crate::plan::env_reference(text) {
                    found.push(name.to_owned());
                }
            }
            toml::Value::Array(items) => items.iter().for_each(|item| walk(item, found)),
            toml::Value::Table(table) => table.values().for_each(|item| walk(item, found)),
            _ => {}
        }
    }
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let Ok(document) = text.parse::<toml::Table>() else {
        return Vec::new();
    };
    let mut found = Vec::new();
    document.values().for_each(|value| walk(value, &mut found));
    found.sort();
    found.dedup();
    found
}

/// `$NAME` references in `text`, an upper-case letter then upper-case
/// letters, digits and `_`.
fn references(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some((_, after)) = rest.split_once('$') {
        rest = after;
        let name: String = rest
            .chars()
            .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == '_')
            .collect();
        if name.starts_with(|c: char| c.is_ascii_uppercase()) {
            found.push(name);
        }
    }
    found
}

/// The tenants a platform file configures, as written. A file that is not
/// TOML has none.
pub fn tenants_of(text: &str) -> Vec<toml::Value> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let Ok(document) = text.parse::<toml::Table>() else {
        return Vec::new();
    };
    match document.get("tenants") {
        Some(toml::Value::Array(items)) => items.clone(),
        Some(table @ toml::Value::Table(_)) => vec![table.clone()],
        _ => Vec::new(),
    }
}

/// Whether a tenant, as a platform file writes it, accepts both `PREVIEW` and
/// `RELEASE`: no `strategies` (the default), or a list, or one string, that
/// names both, trimmed and in any case, as `opentide deploy` reads them
/// (`plan::Tenant::from_config`). A `strategies` that is neither a list nor a
/// string names none.
pub fn accepts_both(tenant: &toml::Value) -> bool {
    let named: Vec<&str> = match tenant.get("strategies") {
        None => return true,
        Some(toml::Value::String(text)) => vec![text.as_str()],
        Some(toml::Value::Array(items)) => items.iter().filter_map(toml::Value::as_str).collect(),
        Some(_) => return false,
    };
    crate::strategy::DEPLOYABLE.into_iter().all(|strategy| {
        named
            .iter()
            .any(|text| text.trim().eq_ignore_ascii_case(strategy.name()))
    })
}

/// The tenants of `platform`'s file that accept both strategies, as
/// `<platform>/<tenant>`, in file order.
pub fn tenants_accepting_both(platform: &str, text: &str) -> Vec<String> {
    tenants_of(text)
        .iter()
        .filter(|tenant| accepts_both(tenant))
        .map(|tenant| {
            let name = tenant
                .get("name")
                .and_then(toml::Value::as_str)
                .unwrap_or("(unnamed)");
            format!("{platform}/{name}")
        })
        .collect()
}

/// What `setup ci` says when a GitHub or Azure pipeline has two jobs that
/// write a tenant under no lock in common ([`Options::shared_lock`]): the
/// tenants, the race, and the fix. `None` on GitLab, where the jobs share
/// one lock, and when no tenant is shared.
pub fn shared_tenants_warning(options: &Options) -> Option<String> {
    if options.provider == Provider::GitLab || !options.shared_lock() {
        return None;
    }
    let (provider, why) = match options.provider {
        Provider::GitHub => (
            "GitHub Actions",
            "the staging and production deploy jobs each hold a concurrency group of their own, so neither waits for the other",
        ),
        _ => (
            "Azure Pipelines",
            "the staging and production environments each hold their own Exclusive Lock check, which YAML cannot share",
        ),
    };
    let race = if options.staging {
        "the pull-request deploy and the production deploy can write them at the same time, and the last write wins"
    } else {
        "the production deploy can write them while the PREVIEW drift run reads them, and the run can report drift that is not"
    };
    Some(format!(
        "{} accept both PREVIEW and RELEASE, so {race}: on {provider} {why}. List one strategy in each tenant's `strategies` (PREVIEW for a staging tenant, RELEASE for a production one) and give each strategy its own tenant",
        options.shared_tenants.join(", "),
    ))
}

/// Whether a platform file configures at least one tenant: then its
/// [`tenant_variables`], even none, are the credentials its jobs map.
pub fn has_tenants(text: &str) -> bool {
    !tenants_of(text).is_empty()
}

/// The variables a platform file's tenants name in their `setup` values: each value that is
/// `$NAME` or `${NAME}`
/// as a whole, sorted. A file that is not TOML names none.
pub fn tenant_variables(text: &str) -> Vec<String> {
    let mut names: Vec<String> = tenants_of(text)
        .iter()
        .filter_map(|tenant| tenant.get("setup").and_then(toml::Value::as_table))
        .flat_map(|setup| setup.values())
        .filter_map(|value| value.as_str().and_then(crate::plan::env_reference))
        .map(str::to_owned)
        .collect();
    names.sort();
    names.dedup();
    names
}

/// Whether a platform file enables its platform: an `enabled = true` line
/// in its `[platform]` table. Another table's `enabled` (a Sysdig
/// `[[macros]]` or `[[lists]]` entry's, #3560) is not the platform's.
pub fn enables(text: &str) -> bool {
    let mut in_platform = false;
    text.lines().any(|line| {
        if line.starts_with('[') {
            in_platform = line.trim_end() == "[platform]";
            return false;
        }
        let Some((key, value)) = line.split_once('=') else {
            return false;
        };
        in_platform
            && key.trim_end().eq_ignore_ascii_case("enabled")
            && !key.starts_with(char::is_whitespace)
            && value.trim().eq_ignore_ascii_case("true")
    })
}

/// One job-like entry of a pipeline: what it is, where it sits and its name.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Entry {
    /// The Azure stage it sits in; `None` where there is no stage.
    stage: Option<String>,
    /// `job`, `deployment` or `template`.
    kind: &'static str,
    name: String,
}

/// The pipeline's stages (Azure only) and its job-like entries, as `provider`
/// names them: a GitHub workflow's `jobs:` keys, a GitLab pipeline's
/// top-level job keys (hidden `.templates` and the reserved keywords left
/// out), an Azure pipeline's stages and, in each, its `job:`, `deployment:`
/// and `template:` entries. Both empty when `text` is not YAML.
fn pipeline_entries(provider: Provider, text: &str) -> (Vec<String>, Vec<Entry>) {
    use crate::Json;
    let Some(root) = opentide_schema::node::load(text)
        .ok()
        .and_then(|document| document.root_node().map(Json::from_node))
    else {
        return (Vec::new(), Vec::new());
    };
    let (mut stages, mut entries) = (Vec::new(), Vec::new());
    let plain = |name: &String| Entry {
        stage: None,
        kind: "job",
        name: name.clone(),
    };
    match provider {
        Provider::GitHub => {
            if let Some(jobs) = root.get("jobs").and_then(Json::as_object) {
                entries.extend(jobs.iter().map(|(name, _)| plain(name)));
            }
        }
        Provider::GitLab => {
            const RESERVED: [&str; 11] = [
                "stages",
                "variables",
                "default",
                "workflow",
                "include",
                "image",
                "services",
                "cache",
                "before_script",
                "after_script",
                "spec",
            ];
            if let Some(top) = root.as_object() {
                entries.extend(
                    top.iter()
                        .filter(|(name, value)| {
                            !name.starts_with('.')
                                && !RESERVED.contains(&name.as_str())
                                && value.as_object().is_some()
                        })
                        .map(|(name, _)| plain(name)),
                );
            }
        }
        Provider::Azure => {
            const KINDS: [&str; 3] = ["job", "deployment", "template"];
            let entries_of = |list: Option<&Json>, stage: Option<&str>| -> Vec<Entry> {
                list.and_then(Json::as_array)
                    .into_iter()
                    .flatten()
                    .filter_map(|item| {
                        KINDS.iter().find_map(|kind| {
                            item.get(kind).and_then(Json::as_str).map(|name| Entry {
                                stage: stage.map(str::to_owned),
                                kind,
                                name: name.to_owned(),
                            })
                        })
                    })
                    .collect()
            };
            for item in root
                .get("stages")
                .and_then(Json::as_array)
                .into_iter()
                .flatten()
            {
                match item.get("stage").and_then(Json::as_str) {
                    Some(stage) => {
                        stages.push(stage.to_owned());
                        entries.extend(entries_of(item.get("jobs"), Some(stage)));
                    }
                    // A `- template:` stage list: no stage to name.
                    None => {
                        entries.extend(entries_of(Some(&Json::Array(vec![item.clone()])), None));
                    }
                }
            }
            entries.extend(entries_of(root.get("jobs"), None));
        }
    }
    (stages, entries)
}

/// What `before` holds that `after` does not, in `before`'s order, each as
/// the pipeline's own words: `job intel_sources` (GitHub, GitLab),
/// `stage Intel (job intel_sources)` for a stage that is gone with what it
/// held, `job Deploy/approve_prod` or `deployment Deploy/approve_prod` for an
/// entry of a stage that is kept. Jobs are compared as (stage, name) pairs.
/// What a regenerate removes from a pipeline someone added to.
pub fn dropped_jobs(provider: Provider, before: &str, after: &str) -> Vec<String> {
    let (kept_stages, kept) = pipeline_entries(provider, after);
    let (stages, entries) = pipeline_entries(provider, before);
    let describe = |entry: &Entry| match &entry.stage {
        Some(stage) => format!("{} {stage}/{}", entry.kind, entry.name),
        None => format!("{} {}", entry.kind, entry.name),
    };
    let mut dropped = Vec::new();
    for stage in stages.iter().filter(|stage| !kept_stages.contains(stage)) {
        let inside: Vec<String> = entries
            .iter()
            .filter(|entry| entry.stage.as_deref() == Some(stage))
            .map(|entry| format!("{} {}", entry.kind, entry.name))
            .collect();
        dropped.push(if inside.is_empty() {
            format!("stage {stage}")
        } else {
            format!("stage {stage} ({})", inside.join(", "))
        });
    }
    dropped.extend(
        entries
            .iter()
            .filter(|entry| {
                // A `job:` that the new pipeline writes as a `deployment:` of
                // the same name (the deploy jobs, #2297) is kept, not dropped.
                let same = |other: &&Entry| {
                    other.stage == entry.stage
                        && other.name == entry.name
                        && (other.kind == entry.kind
                            || (other.kind != "template" && entry.kind != "template"))
                };
                !kept.iter().any(|other| same(&other))
                    && entry
                        .stage
                        .as_ref()
                        .is_none_or(|stage| kept_stages.contains(stage))
            })
            .map(describe),
    );
    dropped
}

/// The Library variable groups the Azure pipeline `text` links: the
/// `- group:` entries of its top-level `variables:` list, in order.
pub fn variable_groups(text: &str) -> Vec<String> {
    use crate::Json;
    opentide_schema::node::load(text)
        .ok()
        .and_then(|document| document.root_node().map(Json::from_node))
        .and_then(|root| root.get("variables").and_then(Json::as_array).cloned())
        .into_iter()
        .flatten()
        .filter_map(|item| item.get("group").and_then(Json::as_str).map(str::to_owned))
        .collect()
}

/// The line that opens a pipeline's user-owned region.
pub const USER_BEGIN: &str = "# opentide:user-begin";

/// The line that closes a pipeline's user-owned region.
pub const USER_END: &str = "# opentide:user-end";

/// The variable of the GitHub App's client id `--app-token` reads.
pub const APP_CLIENT_ID_VARIABLE: &str = "OPENTIDE_APP_CLIENT_ID";

/// The secret of the GitHub App's private key `--app-token` reads.
pub const APP_KEY_SECRET: &str = "OPENTIDE_APP_PRIVATE_KEY";

/// A user-owned region whose markers cannot be read ([`user_region`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum RegionError {
    /// A [`USER_END`] line before any [`USER_BEGIN`].
    #[error("`{USER_END}` has no `{USER_BEGIN}` before it")]
    EndWithoutBegin,
    /// A [`USER_BEGIN`] line with no [`USER_END`] after it.
    #[error("`{USER_BEGIN}` has no `{USER_END}` after it")]
    BeginWithoutEnd,
    /// A second region.
    #[error("it has more than one region (`{USER_BEGIN}` and `{USER_END}` must each appear once)")]
    MoreThanOne,
}

/// What `text` holds between its [`USER_BEGIN`] and [`USER_END`] lines,
/// verbatim, without the final line break; `None` when the region is empty
/// or `text` has none.
///
/// # Errors
///
/// A marker without its partner, or a second region: which of them, so the
/// caller can say the region was not kept.
pub fn user_region(text: &str) -> Result<Option<String>, RegionError> {
    let (mut begins, mut ends) = (0, 0);
    let mut lines: Vec<&str> = Vec::new();
    for line in text.lines() {
        match line.trim() {
            USER_BEGIN => begins += 1,
            USER_END if begins == 0 => {
                return Err(RegionError::EndWithoutBegin);
            }
            USER_END => ends += 1,
            _ if begins == 1 && ends == 0 => lines.push(line),
            _ => {}
        }
    }
    match (begins, ends) {
        (0, 0) => Ok(None),
        (1, 1) => Ok(lines
            .iter()
            .any(|line| !line.trim().is_empty())
            .then(|| lines.join("\n"))),
        (1, 0) => Err(RegionError::BeginWithoutEnd),
        _ => Err(RegionError::MoreThanOne),
    }
}

/// Whether the pipeline `text` was written with `--app-token`: its header's
/// `regenerate with` line records the flag.
pub fn app_token(text: &str) -> bool {
    records(text, "--app-token")
}

/// Whether the pipeline `text` was written with `--no-prune`: its header's
/// `regenerate with` line records the flag.
pub fn no_prune(text: &str) -> bool {
    records(text, "--no-prune")
}

/// Whether the pipeline `text` was written with `--drift`: its header's
/// `regenerate with` line records the flag.
pub fn drift(text: &str) -> bool {
    records(text, "--drift")
}

/// The flags of `drift` that the header records: each one that is not the
/// default, so that a regenerate keeps it.
pub fn drift_flags(drift: &DriftOptions) -> String {
    let mut flags = String::new();
    if drift.strategy != DriftStrategy::default() {
        flags.push_str(&format!(" --drift-strategy {}", drift.strategy.name()));
    }
    for platform in &drift.platforms {
        flags.push_str(&format!(" --drift-platform {}", shell_word(platform)));
    }
    if drift.schedule != DRIFT_CRON {
        flags.push_str(&format!(
            " --drift-schedule {}",
            shell_word(&drift.schedule)
        ));
    }
    if !drift.issue {
        flags.push_str(" --no-drift-issue");
    }
    if drift.fix_pr {
        flags.push_str(" --drift-fix-pr");
    }
    flags
}

/// The words of the command the header's first line gives to run again: what
/// is between its backticks, split as a shell does for single quotes.
fn header_words(text: &str) -> Vec<String> {
    let line = text
        .trim_start_matches('\u{feff}')
        .lines()
        .next()
        .unwrap_or_default();
    let Some((_, rest)) = line.split_once('`') else {
        return Vec::new();
    };
    let command = rest.rsplit_once('`').map_or(rest, |(command, _)| command);
    let (mut words, mut word) = (Vec::new(), None::<String>);
    let (mut quoted, mut escaped) = (false, false);
    for character in command.chars() {
        match character {
            _ if escaped => {
                word.get_or_insert_with(String::new).push(character);
                escaped = false;
            }
            '\\' if !quoted => escaped = true,
            '\'' => {
                quoted = !quoted;
                word.get_or_insert_with(String::new);
            }
            _ if character.is_whitespace() && !quoted => words.extend(word.take()),
            _ => word.get_or_insert_with(String::new).push(character),
        }
    }
    words.extend(word);
    words
}

/// Whether the header of `text` records `--drift-strategy all`, which a
/// build before the first release wrote and no release accepts.
pub fn records_drift_strategy_all(text: &str) -> bool {
    header_words(text)
        .windows(2)
        .any(|pair| pair[0] == "--drift-strategy" && pair[1] == "all")
}

/// The drift options the pipeline `text` was written with: its header's
/// `regenerate with` line records each one that is not the default. A value
/// that is no longer valid is left out.
pub fn drift_options(text: &str) -> DriftOptions {
    let words = header_words(text);
    let mut options = DriftOptions::default();
    let mut words = words.iter().map(String::as_str);
    while let Some(word) = words.next() {
        match word {
            "--drift-strategy" => {
                if let Some(strategy) = words.next().and_then(DriftStrategy::parse) {
                    options.strategy = strategy;
                }
            }
            "--drift-platform" => {
                if let Some(platform) = words.next()
                    && is_platform_id(platform)
                    && !options.platforms.iter().any(|kept| kept == platform)
                {
                    options.platforms.push(platform.to_owned());
                }
            }
            "--drift-schedule" => {
                if let Some(cron) = words.next().and_then(|cron| validate_cron(cron).ok()) {
                    options.schedule = cron;
                }
            }
            "--no-drift-issue" => options.issue = false,
            "--drift-fix-pr" => options.fix_pr = true,
            _ => {}
        }
    }
    options
}

/// Whether `name` is spelled as a platform id (`microsoft_defender`).
fn is_platform_id(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

/// Whether the pipeline `text` was written with `--backtest`: its header's
/// `regenerate with` line records the flag (once the pipeline has a backtest
/// step; [`Options::backtest_platforms`]).
pub fn backtest(text: &str) -> bool {
    records(text, "--backtest")
}

/// The platforms that get a backtest step: those the repository enables
/// that [`Options::backtest_platforms`] lists, in the repository's order,
/// none without `--backtest`.
fn backtest_steps(options: &Options) -> Vec<&String> {
    if !options.backtest {
        return Vec::new();
    }
    options
        .platforms
        .iter()
        .filter(|platform| options.backtest_platforms.contains(platform))
        .collect()
}

/// The first lines of the drift pipeline's own file: how to regenerate
/// it, what it needs, and the variables it maps.
fn drift_header(options: &Options, names: &[String]) -> String {
    let mut header = header(options, names);
    let provider = match options.provider {
        Provider::GitHub if options.drift_options.issue => {
            "It opens one issue labelled opentide-drift while a tenant is out of step, updates it every night, and closes it once every tenant is in sync.\n"
        }
        Provider::GitHub => {
            "A run that finds drift fails, with the report as its summary and an artifact: it opens no issue (--no-drift-issue).\n"
        }
        Provider::Azure => {
            "Create a pipeline from this file in Azure DevOps. A run that finds drift fails, with the report as its summary.\n"
        }
        Provider::GitLab => "",
    };
    header.push_str("# The nightly drift run: opentide drift reads every rule back from its tenant and compares it with the default branch. Nothing is written to a tenant.\n# ");
    header.push_str(provider);
    header
}

/// The first lines of the staging cleanup's own file: how to regenerate it,
/// what it does, and the variables it maps.
fn cleanup_header(options: &Options, names: &[String]) -> String {
    // The cleanup maps the staging deploy's credentials only, never the
    // share job's.
    let without_sharing = Options {
        sharing_credentials: Vec::new(),
        ..options.clone()
    };
    let mut header = header(&without_sharing, names);
    header.push_str(
        "# The staging cleanup: opentide deploy retire-staging deletes the staging copies of a pull request that closed without merging (on a schedule, once the change is stale: inflight_max_age, 14 days by default), then publishes the inflight records it changed to the default branch. Regenerated with the pipeline; --no-staging removes it.\n",
    );
    if options.provider == Provider::Azure {
        header.push_str(&format!(
            "# Create a pipeline from this file in Azure DevOps. It runs on the schedule {STAGING_CLEANUP_CRON} (UTC).\n"
        ));
    }
    header
}

/// The first lines of the exclusions pipeline's own file.
fn exclusions_header(options: &Options, names: &[String]) -> String {
    let without_sharing = Options {
        sharing_credentials: Vec::new(),
        ..options.clone()
    };
    let mut header = header(&without_sharing, names);
    header.push_str(&exclusions::header_notes(options));
    header
}

/// Whether the header's `regenerate with` line of `text` holds `flag`.
fn records(text: &str, flag: &str) -> bool {
    text.trim_start_matches('\u{feff}')
        .lines()
        .next()
        .is_some_and(|line| {
            line.split_whitespace()
                .any(|word| word.trim_matches('`') == flag)
        })
}

/// The user-owned region at the end of the pipeline's jobs, `pad` spaces in:
/// the note, the markers and what `kept` holds between them.
fn user_block(options: &Options) -> String {
    let (pad, what) = match options.provider {
        Provider::GitHub => (2, "jobs"),
        Provider::GitLab => (0, "jobs"),
        Provider::Azure => (2, "stages"),
    };
    let pad = " ".repeat(pad);
    let mut block = format!(
        "{pad}# Your own {what} between the markers below survive `opentide setup ci {} --yes`;\n{pad}# opentide replaces everything else in this file.\n{pad}{USER_BEGIN}\n",
        options.provider.name()
    );
    if let Some(kept) = &options.user_region {
        block.push_str(kept);
        block.push('\n');
    }
    block.push_str(&format!("{pad}{USER_END}"));
    block
}

/// The file's first lines: how to regenerate it, and every variable the jobs
/// map from the CI secret store (`names`, then the share job's).
fn header(options: &Options, names: &[String]) -> String {
    let mut listed = names.to_vec();
    listed.extend(sharing_names(options));
    let listed = mappable(listed);
    let mut header = format!(
        "# Generated by opentide — regenerate with `opentide setup ci {}`\n",
        options.provider.name()
    );
    let backtests = !backtest_steps(options).is_empty();
    if !options.variable_groups.is_empty()
        || options.app_token
        || !options.prune
        || options.drift
        || options.exclusions
        || backtests
    {
        // Keep the flags through a regenerate: the line is what people run.
        header.truncate(header.len() - "`\n".len());
        for group in &options.variable_groups {
            header.push_str(&format!(" --variable-group {}", shell_word(group)));
        }
        if options.app_token {
            header.push_str(" --app-token");
        }
        if !options.prune {
            header.push_str(" --no-prune");
        }
        if options.drift {
            header.push_str(" --drift");
            header.push_str(&drift_flags(&options.drift_options));
        }
        if options.exclusions {
            header.push_str(" --exclusions");
            header.push_str(&exclusions::exclusions_flags(&options.exclusions_options));
        }
        if backtests {
            header.push_str(" --backtest");
        }
        header.push_str("`\n");
    }
    if options.drift && options.provider == Provider::GitLab {
        let drift = &options.drift_options;
        header.push_str(&format!(
            "# --drift: create a pipeline schedule on the default branch (CI/CD > Schedules) with the cron {} (UTC) and the variable OPENTIDE_DRIFT=true; any other schedule{} starts nothing.\n",
            shell_word(&drift.schedule),
            match (options.staging, options.exclusions) {
                (true, true) => " but the staging cleanup's and the exclusions job's",
                (true, false) => " but the staging cleanup's",
                (false, true) => " but the exclusions job's",
                (false, false) => "",
            }
        ));
        if drift.issue || drift.fix_pr {
            header.push_str(&format!(
                "#   OPENTIDE_DRIFT_TOKEN (masked variable: a project access token with the {}, {})\n",
                if drift.fix_pr {
                    "api and write_repository scopes"
                } else {
                    "api scope"
                },
                match (drift.issue, drift.fix_pr) {
                    (true, true) => {
                        "which opens, updates and closes the drift issue and the merge request of --drift-fix-pr"
                    }
                    (true, false) => "which opens, updates and closes the drift issue",
                    _ => "which pushes the branch and opens the merge request of --drift-fix-pr",
                }
            ));
        }
    }
    if options.exclusions && options.provider == Provider::GitLab {
        header.push_str(&exclusions::header_notes(options));
    }
    if options.staging && options.provider == Provider::GitLab {
        header.push_str(&format!(
            "# Staging cleanup: create a pipeline schedule on the default branch (CI/CD > Schedules), for example with the cron '{STAGING_CLEANUP_CRON}' (UTC), and the variable OPENTIDE_STAGING_CLEANUP=true; it deletes the staging copies of merge requests that closed without merging once they are stale (inflight_max_age, 14 days by default).\n"
        ));
    }
    if backtests && options.provider == Provider::GitLab {
        header.push_str(
            "# --backtest: the report of each backtest job is posted on the merge request as a note.\n#   OPENTIDE_BACKTEST_TOKEN (masked variable: a project access token with the api scope; without it the report is a job artifact only)\n",
        );
    }
    if options.app_token {
        header.push_str(&format!(
            "# --app-token: the jobs that push to the default branch use a GitHub App token. Set the repository variable and secret:\n#   {APP_CLIENT_ID_VARIABLE} (variable)\n#   {APP_KEY_SECRET} (secret)\n"
        ));
    }
    // A pipeline that maps no variable asks for none (#1689).
    if !listed.is_empty() {
        header.push_str(
            "# Platform credentials are read from the environment. Set these in the CI secret store:\n",
        );
    }
    for name in listed {
        header.push_str(&format!("#   {name}\n"));
    }
    header
}

/// The template's `backtests`: one entry per platform that gets a step.
fn backtest_values(options: &Options) -> Vec<Value> {
    backtest_steps(options)
        .into_iter()
        .map(|platform| {
            context! {
                platform => platform,
                id => platform.replace('_', "-"),
                command => backtest_command(platform),
                report => backtest_report(platform),
                gitlab_script => gitlab_backtest_script(platform),
                azure_script => azure_backtest_script(platform),
                secrets => backtest_secret_names(options, platform),
            }
        })
        .collect()
}

/// The template's values.
#[expect(
    clippy::too_many_lines,
    reason = "one context entry per template variable of every provider"
)]
fn values(options: &Options) -> Value {
    let branch = options.default_branch.as_str();
    let quoted_branch = shell_word(branch).into_owned();
    let header_names = header_secret_names(options);
    let deploy_names = secret_names(options);
    let drift_names = drift_secret_names(options);
    let cleanup_header = cleanup_header(options, &deploy_names);
    let header = header(options, &header_names);
    let restore = match options.provider {
        Provider::GitLab => trusted_config("\"$CI_DEFAULT_BRANCH\""),
        _ => trusted_config(&quoted_branch),
    };
    let none = Vec::new();
    let queries: Vec<Value> = options
        .platforms
        .iter()
        .filter(|platform| query_validation_platforms().contains(&platform.as_str()))
        .map(|platform| {
            let variables = options.credentials.get(platform).unwrap_or(&none);
            context! {
                platform => platform,
                id => platform.replace('_', "-"),
                command => reviewed_query_check(platform, variables),
                secrets => platform_secret_names(options, platform),
            }
        })
        .collect();
    let backtests = backtest_values(options);
    let docs = vec![format!(
        "opentide generate docs --output {}",
        shell_word(&options.docs_output)
    )];
    let exclusions_header = exclusions_header(options, &deploy_names);
    context! {
        exclusions_header => exclusions_header,
        ex => exclusions::values(options),
        identity => "git config user.name \"github-actions[bot]\"\ngit config user.email \"github-actions[bot]@users.noreply.github.com\"",
        header => header,
        credentials => deploy_names,
        sharing_credentials => sharing_names(options),
        branch => branch,
        quoted_branch => quoted_branch,
        python => options.python_version,
        version => options.opentide_version,
        variable_groups => options.variable_groups,
        app_token => options.app_token,
        drift => options.drift,
        drift_header => drift_header(options, &drift_names),
        cleanup_header => cleanup_header,
        cleanup_cron => STAGING_CLEANUP_CRON,
        staging_retire => STAGING_RETIRE,
        drift_run => drift_run(options),
        drift_credentials => drift_names,
        drift_strategy => options.drift_options.strategy.name(),
        drift_platforms => options.drift_options.platforms,
        drift_issue => options.drift_options.issue,
        drift_fix_pr => options.drift_options.fix_pr,
        github_drift_fix => github_drift_fix(options),
        gitlab_drift_fix => gitlab_drift_fix(options),
        azure_drift_fix => azure_drift_fix(options),
        drift_site => if options.drift_options.strategy == DriftStrategy::Preview { "staging" } else { "production" },
        drift_preview_only => options.drift_options.strategy == DriftStrategy::Preview,
        drift_resource_group => if options.shared_lock() { SHARED_RESOURCE_GROUP } else if options.drift_options.strategy == DriftStrategy::Preview { "opentide-staging" } else { "opentide-production" },
        staging_resource_group => if options.shared_lock() { SHARED_RESOURCE_GROUP } else { "opentide-staging" },
        production_resource_group => if options.shared_lock() { SHARED_RESOURCE_GROUP } else { "opentide-production" },
        drift_environment => if options.drift_options.strategy == DriftStrategy::Preview { "staging/drift" } else { "production" },
        gitlab_drift_script => gitlab_drift_script(options),
        deploy_workflow => Provider::GitHub.path().rsplit('/').next().unwrap_or_default(),
        drift_wait_seconds => DRIFT_WAIT_SECONDS,
        drift_markdown => DRIFT_MARKDOWN,
        drift_label => DRIFT_LABEL,
        drift_title => DRIFT_TITLE,
        drift_cron => options.drift_options.schedule.clone(),
        gitlab_issue => GITLAB_DRIFT_ISSUE,
        user_region => user_block(options),
        version_json => serde_json::to_string(&options.opentide_version).unwrap_or_default(),
        version_entry => format!(
            "OPENTIDE_VERSION: {}",
            serde_json::to_string(&options.opentide_version).unwrap_or_default()
        ),
        pip => PIP_INSTALL,
        restore => restore,
        queries => queries,
        backtests => backtests,
        lint_changed => options.lint_changed,
        validate_sarif => gate("sarif", options.lint_changed),
        validate_codequality => gate("codequality", options.lint_changed),
        codequality_merge => codequality_merge(),
        gate_commands => GATE_COMMANDS,
        not_skipped => GITHUB_NOT_SKIPPED,
        skip_guard => AZURE_SKIP_GUARD,
        premerge => match options.provider {
            Provider::Azure => format!(
                "and(eq(variables['Build.Reason'], 'PullRequest'), eq(variables['System.PullRequest.TargetBranch'], 'refs/heads/{branch}'))"
            ),
            _ => format!(
                "github.event_name == 'pull_request' && github.base_ref == '{branch}'"
            ),
        },
        production => format!(
            "github.event_name == 'push' && github.ref == 'refs/heads/{branch}'"
        ),
        on_default_branch => format!("eq(variables['Build.SourceBranch'], 'refs/heads/{branch}')"),
        staging => options.staging,
        staging_dry_run => STAGING_DRY_RUN,
        staging_deploy => STAGING_DEPLOY,
        inflight => options.inflight,
        sharing => options.sharing,
        explorer_pages => options.explorer_pages,
        explorer_release => EXPLORER_RELEASE,
        explorer_commit => EXPLORER_COMMIT,
        docs => docs,
        docs_output => options.docs_output,
        docs_path => serde_json::to_string(&format!("{}/", options.docs_output)).unwrap_or_default(),
        docs_publish_path => serde_json::to_string(&format!("$(Build.SourcesDirectory)/{}", options.docs_output)).unwrap_or_default(),
        // `--prune`: the production deploy retires the rules whose file
        // the push deleted (#1713); only a RELEASE run takes it.
        dry_run => if options.prune { RELEASE_DRY_RUN } else { RELEASE_DRY_RUN_WARN },
        deploy => if options.prune { RELEASE_DEPLOY } else { RELEASE_DEPLOY_WARN },
        rules => shell_word(&options.rules_folder).into_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The drift run's platform check lists its characters: every registry
    /// id is made of them, and they are exactly the lower-case ASCII letters,
    /// the digits and `_`, with no range a shell could widen by its locale.
    #[test]
    fn the_platform_check_lists_the_characters_of_every_platform_id() {
        let expected: String = ('a'..='z').chain('0'..='9').chain(['_']).collect();
        assert_eq!(PLATFORM_ID_CHARACTERS, expected);
        for platform in opentide_schema::platforms::PLATFORMS {
            assert!(
                platform
                    .id
                    .chars()
                    .all(|c| PLATFORM_ID_CHARACTERS.contains(c)),
                "{}",
                platform.id
            );
        }
    }

    #[test]
    fn words_are_quoted_as_the_shell_reads_them() {
        assert_eq!(shell_word("main"), "main");
        assert_eq!(shell_word("release/v1.2"), "release/v1.2");
        assert_eq!(
            shell_word("Objects/Detection Rules"),
            "'Objects/Detection Rules'"
        );
        assert_eq!(shell_word("docs"), "docs");
    }

    #[test]
    fn scalars_are_plain_unless_yaml_reads_them_otherwise() {
        assert_eq!(scalar("0.23.0".into(), 4), "0.23.0");
        assert_eq!(scalar("1.0".into(), 4), "\"1.0\"");
        assert_eq!(scalar("0".into(), 4), "\"0\"");
        assert_eq!(scalar("a: b".into(), 4), "\"a: b\"");
        assert_eq!(scalar("x\ny\n".into(), 4), "|\n    x\n    y");
        assert_eq!(scalar("x\n\ny".into(), 2), "|-\n  x\n\n  y");
        // A tab-led first line is no block for libyaml (GitLab's reader).
        assert_eq!(scalar("\ta\nb".into(), 4), "\"\\ta\\nb\"");
    }

    /// The text a mapping value and a sequence item read back as, in a
    /// document whose key follows the scalar (so a chomped newline shows).
    fn read_back(text: &str) -> (Option<String>, Option<String>) {
        let rendered = scalar(text.to_owned(), 4);
        let document =
            format!("env:\n  one: {rendered}\n  two: end\nlist:\n  - {rendered}\n  - end\n");
        let Ok(loaded) = opentide_schema::node::load(&document) else {
            return (None, None);
        };
        let Some(root) = loaded.root_node() else {
            return (None, None);
        };
        let one = root
            .get("env")
            .and_then(|env| env.get("one"))
            .and_then(|one| one.as_str().map(str::to_owned));
        let item = root
            .get("list")
            .and_then(|list| list.items())
            .and_then(|items| items.get(0))
            .and_then(|item| item.as_str().map(str::to_owned));
        (one, item)
    }

    /// #2953: the text read back is the text written, for every text of
    /// spaces, newlines and a letter up to six characters, and for the
    /// shapes the review named.
    #[test]
    fn block_scalars_read_back_as_written() {
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..6 {
            last = last
                .iter()
                .flat_map(|text| ["a", " ", "\n"].map(|c| format!("{text}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        texts.extend(
            [
                "x\ny\n\n",
                "x\n\n\n\n",
                "  x\ny",
                " x\ny\n",
                "\n  x\ny",
                "a\r\nb",
                "a\tb\n\tc\n",
                "\ta\n",
                "\n\tx",
                "\t\n",
                "a\n\u{7}b",
            ]
            .map(str::to_owned),
        );
        for text in texts {
            let (one, item) = read_back(&text);
            assert_eq!(
                one.as_deref(),
                Some(text.as_str()),
                "mapping value {text:?}"
            );
            assert_eq!(
                item.as_deref(),
                Some(text.as_str()),
                "sequence item {text:?}"
            );
        }
    }

    #[test]
    fn platform_files_enable_and_name_variables() {
        assert!(enables("[platform]\nenabled = true\n"));
        assert!(enables("[platform]  \nENABLED=True\n"));
        assert!(!enables("[platform]\nenabled = false\n"));
        assert!(!enables("enabled = true\n"));
        assert!(!enables("[platform]\n  enabled = true\n"));
        // An entry's `enabled` is not the platform's (#3560).
        assert!(!enables(
            "[platform]\nenabled = false\n[[macros]]\nname = \"m\"\nenabled = true\n"
        ));
        assert!(!enables(
            "[[lists]]\nenabled = true\n[platform]\nname = \"x\"\n"
        ));
        assert!(enables(
            "[[lists]]\nenabled = false\n[platform]\nname = \"x\"\nenabled = true\n[[tenants]]\n"
        ));
        assert_eq!(
            tenant_variables(
                "[[tenants]]\n[tenants.setup]\na = \"$B_ONE\"\nb = \"${A_TWO}\"\nc = \"$not-a-var!\"\nd = \"$B_ONE\"\n"
            ),
            ["A_TWO", "B_ONE"]
        );
        assert_eq!(tenant_variables("[tenants.setup]\nx = \"$X\"\n"), ["X"]);
        assert!(tenant_variables("not toml [").is_empty());
        assert_eq!(references("a $AB_1 $x ${Y} $9"), ["AB_1"]);
    }

    fn options(provider: Provider) -> Options {
        Options {
            provider,
            platforms: vec!["sentinel".into(), "splunk".into()],
            staging: true,
            inflight: true,
            sharing: true,
            lint_changed: true,
            explorer_pages: true,
            python_version: "3.12".into(),
            opentide_version: "0.23.0".into(),
            default_branch: "main".into(),
            docs_output: "docs".into(),
            rules_folder: "Objects/Detection Rules".into(),
            credentials: IndexMap::from([(
                "sentinel".to_owned(),
                vec!["AZURE_CLIENT_ID".to_owned()],
            )]),
            sharing_credentials: Vec::new(),
            variable_groups: Vec::new(),
            app_token: false,
            prune: true,
            drift: false,
            drift_options: DriftOptions::default(),
            exclusions: false,
            exclusions_options: ExclusionsOptions::default(),
            backtest: false,
            backtest_platforms: Vec::new(),
            backtest_credentials: IndexMap::new(),
            shared_tenants: Vec::new(),
            user_region: None,
        }
    }

    /// The deploy jobs run one at a time per environment and never drop a
    /// queued run: GitHub queues them in a concurrency group with
    /// `queue: max` (without it a third run would cancel the pending one,
    /// whose diff would then never deploy), GitLab in a resource group.
    #[test]
    fn deploy_jobs_queue_one_environment_at_a_time() {
        // The job's header: everything before its steps (GitHub) or script
        // (GitLab).
        let header = |written: &str, job: &str, end: &str| -> String {
            let from = written
                .find(job)
                .unwrap_or_else(|| panic!("{job}: {written}"));
            let rest = written.get(from..).unwrap();
            rest.split(end).next().unwrap().to_owned()
        };
        let written = render(&options(Provider::GitHub)).unwrap();
        for (job, group) in [
            ("\n  deploy_staging:\n", "opentide-deploy-staging"),
            ("\n  deploy_production:\n", "opentide-deploy-production"),
        ] {
            let header = header(&written, job, "    steps:");
            let want = format!(
                "    concurrency:\n      group: {group}\n      cancel-in-progress: false\n      queue: max\n"
            );
            assert!(header.contains(&want), "{header}");
        }
        // Never on the workflow, where it would hold the gate jobs too.
        assert!(!written.contains("\nconcurrency:"), "{written}");

        let written = render(&options(Provider::GitLab)).unwrap();
        for (job, group) in [
            ("\ndeploy_staging:\n", "opentide-staging"),
            ("\ndeploy_production:\n", "opentide-production"),
        ] {
            let header = header(&written, job, "  script:");
            assert!(
                header.contains(&format!("  resource_group: {group}\n")),
                "{header}"
            );
        }
    }

    /// A tenant accepts both strategies when it names none, or both, as
    /// `opentide deploy` reads the names (trimmed, any case, a list or one
    /// string); one name, an empty list, or a value of another type does not.
    #[test]
    fn a_tenant_accepts_both_strategies_by_default_or_by_naming_both() {
        let tenant = |line: &str| {
            toml::Value::Table(
                format!("name = \"t\"\n{line}")
                    .parse::<toml::Table>()
                    .unwrap(),
            )
        };
        for (line, both) in [
            ("", true),
            ("strategies = [\"PREVIEW\", \"RELEASE\"]", true),
            ("strategies = [\"release\", \" Preview \"]", true),
            ("strategies = [\"RELEASE\", \"PREVIEW\", \"RELEASE\"]", true),
            ("strategies = [\"PREVIEW\"]", false),
            ("strategies = [\"RELEASE\"]", false),
            ("strategies = \" preview \"", false),
            ("strategies = \"PREVIEW, RELEASE\"", false),
            ("strategies = []", false),
            ("strategies = 2", false),
            ("strategies = [\"PREVIEW\", 2]", false),
        ] {
            assert_eq!(accepts_both(&tenant(line)), both, "{line:?}");
        }
    }

    /// Each such tenant is named `<platform>/<tenant>`, in file order, and
    /// only those; a file that is not TOML names none.
    #[test]
    fn the_tenants_accepting_both_are_named_with_their_platform() {
        let file = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\nstrategies = [\"RELEASE\"]\n\n[[tenants]]\nname = \"lab\"\n\n[[tenants]]\nname = \"both\"\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n\n[[tenants]]\nstrategies = [\"PREVIEW\", \"RELEASE\"]\n";
        assert_eq!(
            tenants_accepting_both("sentinel", file),
            ["sentinel/lab", "sentinel/both", "sentinel/(unnamed)"]
        );
        assert!(tenants_accepting_both("sentinel", "not toml [").is_empty());
        assert!(tenants_accepting_both("sentinel", "[platform]\nenabled = true\n").is_empty());
    }

    /// The lock is shared only where two jobs write or read a shared tenant:
    /// the pull-request deploy is generated, or the drift run reads
    /// `PREVIEW` tenants (either scope of drift races with the staging
    /// deploy, but then `staging` already holds).
    #[test]
    fn the_lock_is_shared_only_where_two_jobs_reach_a_shared_tenant() {
        let mut options = options(Provider::GitLab);
        options.shared_tenants = vec!["sentinel/lab".into()];
        for (staging, drift, strategy, shared) in [
            (true, false, DriftStrategy::Release, true),
            (true, true, DriftStrategy::Release, true),
            (true, true, DriftStrategy::Preview, true),
            (false, true, DriftStrategy::Preview, true),
            (false, true, DriftStrategy::Release, false),
            (false, false, DriftStrategy::Preview, false),
            (false, false, DriftStrategy::Release, false),
        ] {
            options.staging = staging;
            options.drift = drift;
            options.drift_options.strategy = strategy;
            assert_eq!(
                options.shared_lock(),
                shared,
                "staging {staging}, drift {drift}, {strategy:?}"
            );
            options.shared_tenants.clear();
            assert!(!options.shared_lock(), "no shared tenant");
            options.shared_tenants = vec!["sentinel/lab".into()];
        }
    }

    /// GitLab's staging and production deploy jobs hold one group when a
    /// tenant accepts both strategies (#3680), and their own otherwise.
    #[test]
    fn gitlab_deploy_jobs_share_one_resource_group_for_a_shared_tenant() {
        let group_of = |written: &str, job: &str| -> String {
            let (_, rest) = written.split_once(job).unwrap();
            let line = rest
                .lines()
                .find(|line| line.starts_with("  resource_group: "))
                .unwrap();
            line.trim_start_matches("  resource_group: ").to_owned()
        };
        let mut gitlab = options(Provider::GitLab);
        let own = render(&gitlab).unwrap();
        assert_eq!(group_of(&own, "\ndeploy_staging:\n"), "opentide-staging");
        assert_eq!(
            group_of(&own, "\ndeploy_production:\n"),
            "opentide-production"
        );
        assert!(!own.contains("resource_group: opentide-deploy\n"), "{own}");

        gitlab.shared_tenants = vec!["sentinel/lab".into()];
        let shared = render(&gitlab).unwrap();
        assert_eq!(group_of(&shared, "\ndeploy_staging:\n"), "opentide-deploy");
        assert_eq!(
            group_of(&shared, "\ndeploy_production:\n"),
            "opentide-deploy"
        );
        assert!(!shared.contains("opentide-staging"), "{shared}");
        assert!(!shared.contains("opentide-production"), "{shared}");

        // Without the staging job nothing else writes the tenant.
        gitlab.staging = false;
        let alone = render(&gitlab).unwrap();
        assert_eq!(
            group_of(&alone, "\ndeploy_production:\n"),
            "opentide-production"
        );
    }

    /// GitHub and Azure keep their locks whatever the tenants accept: the
    /// production job in no concurrency group (specifications#43), the
    /// pipeline byte for byte the one without a shared tenant.
    #[test]
    fn github_and_azure_pipelines_do_not_change_for_a_shared_tenant() {
        for provider in [Provider::GitHub, Provider::Azure] {
            let plain = options(provider);
            let mut shared = plain.clone();
            shared.shared_tenants = vec!["sentinel/lab".into()];
            assert_eq!(
                render(&plain).unwrap(),
                render(&shared).unwrap(),
                "{provider:?}"
            );
            assert!(!render(&shared).unwrap().contains("resource_group"));
        }
    }

    /// GitHub and Azure warn, once, naming each tenant, the race and the
    /// fix; GitLab does not, since its jobs share a lock; nor does a
    /// workspace without a shared tenant or without a second writer.
    #[test]
    fn github_and_azure_warn_for_a_shared_tenant_and_gitlab_does_not() {
        let mut github = options(Provider::GitHub);
        assert_eq!(shared_tenants_warning(&github), None);
        github.shared_tenants = vec!["sentinel/lab".into(), "splunk/main".into()];
        let message = shared_tenants_warning(&github).unwrap();
        assert!(
            message.starts_with("sentinel/lab, splunk/main accept both PREVIEW and RELEASE, so the pull-request deploy and the production deploy can write them at the same time, and the last write wins: on GitHub Actions the staging and production deploy jobs each hold a concurrency group of their own"),
            "{message}"
        );
        assert!(
            message.ends_with("List one strategy in each tenant's `strategies` (PREVIEW for a staging tenant, RELEASE for a production one) and give each strategy its own tenant"),
            "{message}"
        );

        let mut azure = options(Provider::Azure);
        azure.shared_tenants = vec!["sentinel/lab".into()];
        let message = shared_tenants_warning(&azure).unwrap();
        assert!(message.contains("on Azure Pipelines the staging and production environments each hold their own Exclusive Lock check"), "{message}");

        let mut gitlab = options(Provider::GitLab);
        gitlab.shared_tenants = vec!["sentinel/lab".into()];
        assert_eq!(shared_tenants_warning(&gitlab), None);

        // Production alone, with a RELEASE drift run: one writer.
        azure.staging = false;
        assert_eq!(shared_tenants_warning(&azure), None);
        // Production beside a PREVIEW drift run: the drift run is the second.
        azure.drift = true;
        azure.drift_options.strategy = DriftStrategy::Preview;
        let message = shared_tenants_warning(&azure).unwrap();
        assert!(
            message.contains(
                "so the production deploy can write them while the PREVIEW drift run reads them"
            ),
            "{message}"
        );
    }

    /// A Library variable group makes Azure's `variables:` a list, since a
    /// map cannot hold a `- group:` entry (#1790); without one it stays a map.
    #[test]
    fn variable_groups_make_azure_variables_a_list() {
        let mut azure = options(Provider::Azure);
        let plain = render(&azure).unwrap();
        assert!(plain.contains("variables:\n  OPENTIDE_REPO_ROOT: $(Build.SourcesDirectory)\n  OPENTIDE_DEFAULT_BRANCH: main\n  OPENTIDE_VERSION: \"0.23.0\"\n"), "{plain}");
        assert!(!plain.contains("- group:"), "{plain}");

        azure.variable_groups = vec!["tenants".to_owned(), "Shared secrets".to_owned()];
        let written = render(&azure).unwrap();
        let list = "variables:\n  - group: tenants\n  - group: Shared secrets\n  - name: OPENTIDE_REPO_ROOT\n    value: $(Build.SourcesDirectory)\n  - name: OPENTIDE_DEFAULT_BRANCH\n    value: main\n  - name: OPENTIDE_VERSION\n    value: \"0.23.0\"\n";
        assert!(written.contains(list), "{written}");
        assert!(
            written.starts_with("# Generated by opentide — regenerate with `opentide setup ci azure --variable-group tenants --variable-group 'Shared secrets'`\n"),
            "{written}"
        );
    }

    /// Dropped jobs are compared as (stage, name) pairs and named by kind;
    /// a Library group is read from the top-level `variables:` list only.
    #[test]
    fn dropped_jobs_are_named_by_kind_and_stage() {
        let before = "stages:\n  - stage: Deploy\n    jobs:\n      - job: keep\n      - deployment: approve_prod\n      - template: extra.yml\n  - stage: Intel\n    jobs:\n      - job: intel_sources\n";
        let after = "stages:\n  - stage: Deploy\n    jobs:\n      - job: keep\n";
        assert_eq!(
            dropped_jobs(Provider::Azure, before, after),
            [
                "stage Intel (job intel_sources)",
                "deployment Deploy/approve_prod",
                "template Deploy/extra.yml"
            ]
        );
        // The same name in another stage is another job.
        let moved = "stages:\n  - stage: Other\n    jobs:\n      - job: keep\n";
        assert_eq!(
            dropped_jobs(Provider::Azure, after, moved),
            ["stage Deploy (job keep)"]
        );
        assert_eq!(
            dropped_jobs(
                Provider::GitHub,
                "jobs:\n  a: {}\n  b: {}\n",
                "jobs:\n  a: {}\n"
            ),
            ["job b"]
        );
        assert!(dropped_jobs(Provider::GitHub, "not: [yaml", "jobs: {}\n").is_empty());
        // A job the new pipeline writes as a deployment (or the other way
        // round) is the same job, so a regenerate does not report it dropped.
        let job = "stages:\n  - stage: Deploy\n    jobs:\n      - job: deploy_production\n";
        let deployment =
            "stages:\n  - stage: Deploy\n    jobs:\n      - deployment: deploy_production\n";
        assert!(dropped_jobs(Provider::Azure, job, deployment).is_empty());
        assert!(dropped_jobs(Provider::Azure, deployment, job).is_empty());

        let groups = "variables:\n  - group: a\n  - name: X\n    value: y\n  - group: b c\n";
        assert_eq!(variable_groups(groups), ["a", "b c"]);
        assert!(variable_groups("variables:\n  X: y\n").is_empty());
        // Only the top-level list counts, and only plain `- group: <name>`.
        assert!(
            variable_groups("stages:\n  - stage: A\n    variables:\n      - group: x\n").is_empty()
        );
        assert!(
            variable_groups("variables:\n  - ${{ if eq(1, 1) }}:\n    - group: x\n  - template: t.yml\n  - group: [a]\n")
                .is_empty()
        );
    }

    /// A tenant that names its own variable gets it in CI (#1655): every step
    /// that reaches a tenant maps it in its `env:`, on GitHub from `secrets`,
    /// on Azure from the pipeline's variables.
    #[test]
    fn the_tenants_own_variables_reach_the_jobs() {
        let mut github = options(Provider::GitHub);
        github
            .credentials
            .insert("crowdstrike".to_owned(), vec!["FALCON_SECRET".to_owned()]);
        let written = render(&github).unwrap();
        assert!(written.contains("#   FALCON_SECRET\n"), "{written}");
        let mapped = "      FALCON_SECRET: ${{ secrets.FALCON_SECRET }}\n";
        // The staging deploy, the production dry run and the production
        // deploy: CrowdStrike has no live query check, so no validate step
        // maps it (#1689).
        assert_eq!(written.matches(mapped).count(), 3, "{written}");

        let mut azure = options(Provider::Azure);
        azure.credentials = github.credentials.clone();
        let written = render(&azure).unwrap();
        assert!(written.contains("#   FALCON_SECRET\n"), "{written}");
        let mapped = "            FALCON_SECRET: $(FALCON_SECRET)\n";
        // deploy_staging and deploy_production: neither query check is
        // CrowdStrike's (#1689).
        assert_eq!(written.matches(mapped).count(), 2, "{written}");
        // The sentinel query check and the two deploys.
        assert_eq!(
            written
                .matches("AZURE_CLIENT_ID: $(AZURE_CLIENT_ID)")
                .count(),
            3
        );
        // A variable the pipeline does not define is left unset, not `$(NAME)`:
        // the query check, the two deploys, and the four steps that push
        // (`OPENTIDE_PUSH_URL`, #2300; the staging job publishes its records
        // in a step of its own).
        let unset = "for name; do if [ \"$(printenv \"$name\")\" = \"\\$($name)\" ]; then unset \"$name\"; fi; done";
        assert_eq!(written.matches(unset).count(), 8, "{written}");
        assert!(written.contains("set -- AZURE_CLIENT_ID "), "{written}");
    }

    /// `has_tenants` tells a configured tenant from a commented-out example:
    /// the `[[tenants]]` block `setup` writes is a comment, `tenants = []`
    /// holds none, and a single `[tenants]` table is one.
    #[test]
    fn has_tenants_reads_configured_tenants_only() {
        assert!(!has_tenants(
            "[platform]\nenabled = true\n\n# [[tenants]]\n# name = \"x\"\n"
        ));
        assert!(!has_tenants("tenants = []\n"));
        assert!(!has_tenants("not toml ["));
        assert!(has_tenants("[[tenants]]\nname = \"a\"\n"));
        assert!(has_tenants("[tenants]\nname = \"a\"\n"));
        assert!(has_tenants("\u{feff}[[tenants]]\nname = \"a\"\n"));
    }

    /// A platform whose tenants name their variables is asked for exactly
    /// those: no name only the bundled platform file references (the
    /// Sentinel file's `AZURE_SUBSCRIPTION_ID`, the Defender file's
    /// `MDE_*`) reaches the header or any job. A platform with no tenants
    /// configured keeps the bundled names.
    #[test]
    fn tenants_name_the_secrets_not_the_bundled_file() {
        let bundled = |platform: &str| {
            platform_secret_names(
                &Options {
                    credentials: IndexMap::new(),
                    ..options(Provider::GitHub)
                },
                platform,
            )
        };
        assert!(bundled("sentinel").contains(&"AZURE_SUBSCRIPTION_ID".to_owned()));
        assert!(bundled("microsoft_defender").contains(&"MDE_CLIENT_ID".to_owned()));

        for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
            let mut options = options(provider);
            options.platforms = vec!["sentinel".into(), "microsoft_defender".into()];
            options.credentials = IndexMap::from([
                (
                    "sentinel".to_owned(),
                    vec![
                        "AZURE_CLIENT_ID".to_owned(),
                        "RETAIL_AZURE_TENANT_ID".to_owned(),
                    ],
                ),
                // Tenants whose values are all literals name no variable.
                ("microsoft_defender".to_owned(), Vec::new()),
            ]);
            assert_eq!(
                secret_names(&options),
                ["AZURE_CLIENT_ID", "RETAIL_AZURE_TENANT_ID"]
            );
            let written = render(&options).unwrap();
            for name in [
                "AZURE_SUBSCRIPTION_ID",
                "AZURE_WORKSPACE_ID",
                "AZURE_CLIENT_SECRET",
                "MDE_CLIENT_ID",
                "MDE_CLIENT_SECRET",
                "MDE_TENANT_ID",
            ] {
                assert!(!written.contains(name), "{name} in {written}");
            }
            assert!(written.contains("RETAIL_AZURE_TENANT_ID"), "{written}");
        }

        // No tenants configured: the bundled names are what the platform needs.
        let mut options = options(Provider::GitHub);
        options.credentials.clear();
        assert!(secret_names(&options).contains(&"AZURE_SUBSCRIPTION_ID".to_owned()));
    }

    /// #1689: a live query check maps only its own platform's variables, the
    /// gate maps none, and a deploy maps only the enabled platforms'.
    #[test]
    fn each_step_maps_only_the_variables_its_platforms_name() {
        let mut options = options(Provider::GitHub);
        options.credentials = IndexMap::from([
            ("sentinel".to_owned(), vec!["MY_SENTINEL_SECRET".to_owned()]),
            ("splunk".to_owned(), vec!["MY_SPLUNK_TOKEN".to_owned()]),
        ]);
        options.sharing_credentials = vec!["MISP_API_KEY".to_owned()];
        // The text of the job or step that starts at `start`, up to `end`.
        let part = |written: &str, start: &str, end: &str| -> String {
            let from = written
                .find(start)
                .unwrap_or_else(|| panic!("{start}: {written}"));
            let rest = written.get(from + start.len()..).unwrap();
            rest.split(end).next().unwrap().to_owned()
        };
        // Each platform has tenants, so only the names they use are mapped,
        // not the bundled files' (`AZURE_CLIENT_SECRET`, `SPLUNK_TOKEN`).
        let sentinel = ["MY_SENTINEL_SECRET"];
        let splunk = ["MY_SPLUNK_TOKEN"];

        let written = render(&options).unwrap();
        // Elastic is not enabled: its bundled variables are neither mapped
        // nor listed.
        assert!(!written.contains("ELASTIC_PROD_API_KEY"), "{written}");
        assert!(!written.contains("AZURE_CLIENT_SECRET"), "{written}");
        assert!(!written.contains("#   SPLUNK_TOKEN\n"), "{written}");
        assert!(!written.contains("secrets.SPLUNK_TOKEN"), "{written}");
        let gate = part(&written, "\n  validate:\n", "- name: Validate sentinel");
        assert!(!gate.contains("secrets."), "{gate}");
        let checks = [
            ("- name: Validate sentinel queries", sentinel, splunk),
            ("- name: Validate splunk queries", splunk, sentinel),
        ];
        for (start, own, other) in checks {
            let step = part(&written, start, "\n      - ");
            for name in own {
                assert!(
                    step.contains(&format!("{name}: ${{{{ secrets.{name} }}}}")),
                    "{step}"
                );
            }
            for name in other.iter().chain(&["MISP_API_KEY"]) {
                assert!(!step.contains(name), "{name} in {step}");
            }
        }
        let deploy = part(&written, "\n      - name: Deploy\n", "        run:");
        for name in sentinel.iter().chain(&splunk) {
            assert!(deploy.contains(name), "{name}: {deploy}");
        }
        assert!(!deploy.contains("MISP_API_KEY"), "{deploy}");
        let share = part(&written, "\n  share:\n", "\n  document:");
        assert!(share.contains("MISP_API_KEY"), "{share}");
        assert!(
            !share.contains("AZURE_") && !share.contains("SPLUNK_"),
            "{share}"
        );

        options.provider = Provider::Azure;
        let written = render(&options).unwrap();
        assert!(!written.contains("ELASTIC_PROD_API_KEY"), "{written}");
        let checks = [
            ("- job: validate_query_sentinel\n", sentinel, splunk),
            ("- job: validate_query_splunk\n", splunk, sentinel),
        ];
        for (start, own, other) in checks {
            let job = part(&written, start, "- job:");
            for name in own {
                assert!(job.contains(&format!("{name}: $({name})")), "{job}");
            }
            for name in other.iter().chain(&["MISP_API_KEY"]) {
                assert!(!job.contains(name), "{name} in {job}");
            }
        }
        let deploy = part(&written, "- deployment: deploy_production\n", "- stage:");
        for name in sentinel.iter().chain(&splunk) {
            assert!(
                deploy.contains(&format!("{name}: $({name})")),
                "{name}: {deploy}"
            );
        }

        // With no platform enabled, a deploy maps nothing, and GitHub writes
        // no empty `env:`, which Actions refuses.
        options.provider = Provider::GitHub;
        options.platforms.clear();
        options.credentials.clear();
        options.sharing_credentials.clear();
        let written = render(&options).unwrap();
        assert!(!written.contains("secrets.AZURE_"), "{written}");
        assert!(!written.contains("env:\n    steps:"), "{written}");
        // Nor does its header ask for secrets it does not name.
        assert!(
            !written.contains("Set these in the CI secret store"),
            "{written}"
        );
    }

    /// #1693: the explorer site is built from the explorer release this
    /// opentide records, at its commit, never from a branch.
    #[test]
    fn the_explorer_checkout_is_pinned() {
        let written = render(&options(Provider::GitHub)).unwrap();
        let checkout = written
            .split("- name: Checkout explorer\n")
            .nth(1)
            .and_then(|rest| rest.split("\n\n").next())
            .unwrap_or_default();
        assert!(
            checkout.contains("repository: opentidehq/explorer"),
            "{checkout}"
        );
        let reference = checkout
            .lines()
            .find_map(|line| line.trim().strip_prefix("ref: "))
            .unwrap_or_default();
        // A commit, which no push can move, not a branch such as `main`.
        assert_eq!(reference, EXPLORER_COMMIT, "{checkout}");
        assert_eq!(reference.len(), 40, "{checkout}");
        assert!(
            reference.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "{checkout}"
        );
    }

    /// The share job maps the variables `sharing.toml` names; a name the
    /// runner sets itself is never mapped; a name YAML would read as another
    /// value is quoted as a key.
    #[test]
    fn sharing_runner_and_yaml_names() {
        assert_eq!(
            env_references(
                "[[misp]]\napi_key = \"${MISP_API_KEY}\"\nurl = \"$MISP_URL\"\n[[misp]]\napi_key = \"literal\"\nnested = { key = \"$OTHER\" }\n"
            ),
            ["MISP_API_KEY", "MISP_URL", "OTHER"]
        );
        assert!(env_references("not toml [").is_empty());
        // A tenant's OpenID Connect token request is the runner's, named on purpose.
        for request in [
            "ACTIONS_ID_TOKEN_REQUEST_URL",
            "actions_id_token_request_token",
        ] {
            assert!(
                runner_owned(request) && identity_token_request(request),
                "{request}"
            );
        }
        assert!(!identity_token_request("ACTIONS_RUNTIME_TOKEN"));
        for owned in [
            "PATH",
            "home",
            "CI",
            "GITHUB_TOKEN",
            "RUNNER_TEMP",
            "AZURE_HTTP_USER_AGENT",
            "BUILD_SOURCEVERSION",
            "CI_JOB_TOKEN",
            "OPENTIDE_VERSION",
        ] {
            assert!(runner_owned(owned), "{owned}");
        }
        for free in [
            "AZURE_CLIENT_SECRET",
            "ELASTIC_API_KEY",
            "MISP_API_KEY",
            "CIRCL_KEY",
            "PATHFINDER",
        ] {
            assert!(!runner_owned(free), "{free}");
        }

        for provider in [Provider::GitHub, Provider::Azure] {
            let mut options = options(provider);
            options.credentials.insert(
                "elastic".to_owned(),
                vec!["PATH".to_owned(), "NULL".to_owned()],
            );
            options.sharing_credentials = vec!["MISP_API_KEY".to_owned(), "HOME".to_owned()];
            let written = render(&options).unwrap();
            assert!(!written.contains(" PATH:"), "{written}");
            assert!(!written.contains(" HOME:"), "{written}");
            assert!(!written.contains("#   PATH\n"), "{written}");
            assert!(written.contains("#   MISP_API_KEY\n"), "{written}");
            assert!(written.contains("\"NULL\": $"), "{written}");
            let (job, mapped) = match provider {
                Provider::GitHub => ("\n  share:\n", "MISP_API_KEY: ${{ secrets.MISP_API_KEY }}"),
                _ => ("- job: share\n", "MISP_API_KEY: $(MISP_API_KEY)"),
            };
            let share = written.get(written.find(job).unwrap()..).unwrap();
            assert_eq!(written.matches(mapped).count(), 1, "{written}");
            assert!(share.contains(mapped), "{share}");
        }
    }

    /// Every job runs what the pinned release has (#1656): GitLab merges its
    /// Code Quality reports on the job's Python, not with a module the
    /// package no longer ships, and the explorer job installs the release,
    /// not opentide's source.
    #[test]
    fn jobs_run_only_what_the_release_installs() {
        let gitlab = render(&options(Provider::GitLab)).unwrap();
        assert!(!gitlab.contains("opentide.ci"), "{gitlab}");
        assert!(
            gitlab.contains(
                "python3 - opentide-reports/codequality.json opentide-reports/validate.codequality.json opentide-reports/lint.codequality.json <<'PY'"
            ),
            "{gitlab}"
        );
        assert!(gitlab.contains("codequality: opentide-reports/codequality.json"));

        let github = render(&options(Provider::GitHub)).unwrap();
        let explorer = github.get(github.find("  explorer:").unwrap()..).unwrap();
        for gone in [
            "pip install -e",
            "opentidehq/opentide\n",
            "GH_APP",
            "OPENTIDE_REPO_TOKEN",
        ] {
            assert!(!explorer.contains(gone), "{gone} in {explorer}");
        }
        assert!(explorer.contains("run: pip install \"opentide==$OPENTIDE_VERSION\""));
    }

    #[test]
    fn crlf_templates_write_lf_pipelines() {
        // A Windows checkout with core.autocrlf compiles CRLF templates in.
        let crlf: Vec<(&'static str, String)> = TEMPLATES
            .iter()
            .map(|(name, source)| (*name, source.replace('\n', "\r\n")))
            .collect();
        assert!(crlf.iter().all(|(_, source)| source.contains("\r\n")));
        let crlf: Vec<(&'static str, &str)> = crlf
            .iter()
            .map(|(name, source)| (*name, source.as_str()))
            .collect();
        let crlf = environment_from(Box::leak(lf_sources(&crlf).into_boxed_slice()));
        assert!(SOURCES.iter().all(|(_, source)| !source.contains('\r')));
        let lf = environment_from(&SOURCES);
        for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
            let options = options(provider);
            let written = render_in(&crlf, &options).unwrap();
            assert!(
                !written.contains('\r'),
                "{}: CR in the pipeline",
                provider.name()
            );
            assert_eq!(written, render_in(&lf, &options).unwrap());
            assert_eq!(written, render(&options).unwrap());
        }
    }

    #[test]
    fn references_around_multi_byte_characters() {
        // #1946: the scan never slices inside a character.
        assert_eq!(references("é$AB 😀$C_1$é $😀"), ["AB", "C_1"]);
    }

    /// The `--drift` note about a pipeline schedule is GitLab's alone: a
    /// GitHub or Azure pipeline carries its schedule in its own file.
    #[test]
    fn the_gitlab_schedule_note_is_only_in_a_gitlab_header() {
        for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
            let mut drifting = options(provider);
            drifting.drift = true;
            let text = render(&drifting).unwrap();
            let note = text
                .lines()
                .any(|line| line.starts_with("# --drift: create a pipeline schedule"));
            assert_eq!(note, provider == Provider::GitLab, "{provider:?}: {text}");
        }
        let plain = render(&options(Provider::GitLab)).unwrap();
        assert!(!plain.contains("# --drift: create a pipeline schedule"));
    }

    /// The `--backtest` note about the merge-request token is GitLab's alone.
    #[test]
    fn the_gitlab_backtest_note_is_only_in_a_gitlab_header() {
        for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
            let mut testing = options(provider);
            testing.backtest = true;
            testing.backtest_platforms = vec!["sentinel".into()];
            let text = render(&testing).unwrap();
            let note = text
                .lines()
                .any(|line| line.starts_with("# --backtest: the report of each backtest job"));
            assert_eq!(note, provider == Provider::GitLab, "{provider:?}: {text}");
        }
    }
}
