//! The nightly exclusions job `setup ci --exclusions` writes (exclusions 1.0,
//! "The hygiene job"; workspace 1.0, "Exclusions hygiene job"): its options,
//! how the generated header records them, and the shell its steps run.
//!
//! The job runs `opentide exclusions hygiene`; the issue and the pull request
//! are the pipeline's, with the forge's own token, as the drift job's are.
//!
//! Verus: out of scope (rule 3): writes shell text from a handful of switches

use minijinja::{Value, context};
use opentide_schema::configuration::backtest::Window;

use super::{Options, Provider, header_words, indent_lines, records, shell_word, validate_cron};

/// When the job starts, unless `--exclusions-schedule` says (UTC).
pub const EXCLUSIONS_CRON: &str = "30 0 * * *";
/// The label of the job's issue and pull request.
pub const EXCLUSIONS_LABEL: &str = "opentide-exclusions";
/// The issue's title.
pub const EXCLUSIONS_TITLE: &str = "opentide exclusions: expiring, too long-lived or not re-armed";
/// The first line of the report the job's issue is written from. The issue the
/// job edits and closes is the one whose text starts with it: the label alone
/// is one a person may put on an issue of their own.
pub const EXCLUSIONS_MARKER: &str = "<!-- opentide-exclusions -->";
/// The branch of the clean-up pull request.
pub const EXCLUSIONS_BRANCH: &str = "opentide/exclusions-expired";
/// The pull request's title and commit message.
pub const EXCLUSIONS_PR_TITLE: &str = "chore(exclusions): remove expired exclusions";
/// Where the job writes its Markdown report.
pub const EXCLUSIONS_MARKDOWN: &str = "opentide-reports/exclusions.md";

/// The trailer of the clean-up job's commits. With [`EXCLUSIONS_COMMITTER`] as
/// their committer it is how a later run knows them from a person's.
const EXCLUSIONS_TRAILER: &str = "Opentide-Exclusions-Hygiene";
/// The committer of the clean-up job's commits.
const EXCLUSIONS_COMMITTER: &str = "opentide-exclusions@users.noreply.invalid";

const PR_BODY: &str = "opentide exclusions hygiene removed the expired entries from the rules and exclusions.toml. Merge it, or renew an entry instead, on this branch or the default one: the job does not rewrite a branch that holds commits it did not make.";

/// What `--exclusions-schedule`, `--exclusions-rearm`, `--exclusions-pr`,
/// `--exclusions-issue` and `--exclusions-unused` set. [`Default`] is the job `--exclusions` alone
/// writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExclusionsOptions {
    /// The five-field cron, in UTC.
    pub schedule: String,
    /// Deploy the stale targets (`--rearm`).
    pub rearm: bool,
    /// Open the clean-up pull request.
    pub pr: bool,
    /// Keep the issue open while something needs a person.
    pub issue: bool,
    /// List the entries that removed nothing over this window (`--unused`),
    /// which backtests the deployed rules with the job's credentials.
    pub unused: Option<String>,
}

impl Default for ExclusionsOptions {
    fn default() -> Self {
        Self {
            schedule: EXCLUSIONS_CRON.to_owned(),
            rearm: true,
            pr: true,
            issue: true,
            unused: None,
        }
    }
}

impl Provider {
    /// The file of the exclusions pipeline, when it is a file of its own:
    /// GitLab's job is in `.gitlab-ci.yml`.
    pub fn exclusions_path(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some(".github/workflows/opentide-exclusions.yml"),
            Self::GitLab => None,
            Self::Azure => Some("opentide-exclusions.yml"),
        }
    }

    pub(super) fn exclusions_template(self) -> Option<&'static str> {
        match self {
            Self::GitHub => Some("exclusions-github.yml.j2"),
            Self::GitLab => None,
            Self::Azure => Some("exclusions-azure.yml.j2"),
        }
    }
}

/// Whether the pipeline `text` was written with `--exclusions`.
pub fn exclusions(text: &str) -> bool {
    records(text, "--exclusions")
}

/// The flags the header records: each one that is not the default.
pub fn exclusions_flags(options: &ExclusionsOptions) -> String {
    let mut flags = String::new();
    if options.schedule != EXCLUSIONS_CRON {
        flags.push_str(&format!(
            " --exclusions-schedule {}",
            shell_word(&options.schedule)
        ));
    }
    for (kept, flag) in [
        (options.rearm, " --no-exclusions-rearm"),
        (options.pr, " --no-exclusions-pr"),
        (options.issue, " --no-exclusions-issue"),
    ] {
        if !kept {
            flags.push_str(flag);
        }
    }
    if let Some(window) = &options.unused {
        flags.push_str(&format!(" --exclusions-unused {}", shell_word(window)));
    }
    flags
}

/// The options the pipeline `text` was written with, from its header.
pub fn exclusions_options(text: &str) -> ExclusionsOptions {
    let words = header_words(text);
    let mut options = ExclusionsOptions::default();
    let mut words = words.iter().map(String::as_str);
    while let Some(word) = words.next() {
        match word {
            "--exclusions-schedule" => {
                if let Some(cron) = words.next().and_then(|cron| validate_cron(cron).ok()) {
                    options.schedule = cron;
                }
            }
            "--exclusions-unused" => {
                options.unused = words
                    .next()
                    .filter(|window| Window::parse(window).is_some())
                    .map(str::to_owned);
            }
            "--no-exclusions-rearm" => options.rearm = false,
            "--no-exclusions-pr" => options.pr = false,
            "--no-exclusions-issue" => options.issue = false,
            _ => {}
        }
    }
    options
}

/// The lines the header of the job's file, or of `.gitlab-ci.yml`, adds.
pub(super) fn header_notes(options: &Options) -> String {
    let job = &options.exclusions_options;
    let mut notes = String::new();
    if options.provider == Provider::GitLab {
        notes.push_str(&format!(
            "# --exclusions: create a pipeline schedule on the default branch (CI/CD > Schedules) with the cron {} (UTC) and the variable OPENTIDE_EXCLUSIONS=true.\n",
            shell_word(&job.schedule)
        ));
        if job.issue || job.pr {
            notes.push_str(&format!(
                "#   OPENTIDE_EXCLUSIONS_TOKEN (masked variable: a project access token with the {}; it keeps the exclusions issue and merge request)\n",
                if job.pr {
                    "api and write_repository scopes"
                } else {
                    "api scope"
                }
            ));
        }
    } else {
        notes.push_str(
            "# The nightly exclusions job: opentide exclusions hygiene, on the default branch. Regenerated with the pipeline; --no-exclusions removes it.\n",
        );
        if options.provider == Provider::Azure {
            notes.push_str("# Create a pipeline from this file in Azure DevOps.\n");
        }
    }
    if let Some(window) = &job.unused {
        notes.push_str(&format!(
            "# It also backtests every deployed rule over {window} and lists the exclusions that removed nothing. The run holds the production deploy's lock meanwhile, at most [backtest] timeout of backtest.toml.\n"
        ));
    }
    if job.rearm {
        notes.push_str(
            "# It deploys with the production credentials: a required reviewer on the production environment makes a person approve each run, and an expired exclusion keeps applying until they do.\n",
        );
    }
    notes
}

/// The run: the report's Markdown and `--json` documents, its exit code in
/// `$code`.
fn run(job: &ExclusionsOptions) -> String {
    let rearm = if job.rearm { " --rearm" } else { "" };
    let unused = job.unused.as_ref().map_or_else(String::new, |window| {
        format!(" --unused {}", shell_word(window))
    });
    format!(
        "mkdir -p opentide-reports
code=0
opentide --json exclusions hygiene{rearm}{unused} --format markdown --output {EXCLUSIONS_MARKDOWN} > opentide-reports/exclusions.json || code=$?"
    )
}

/// `--remove-expired` in a clean checkout of the default branch's tip
/// (`FETCH_HEAD`), committed and pushed with `push` to the clean-up branch,
/// which is read from `origin` first: a branch with a commit the job did not
/// make is left as it is, and the push is leased on the head that was read.
/// Sets `$removed` (pushed), `$expired`, and `$held` with its `$note` (the
/// commits that hold the branch).
fn clean_up(push: &str) -> String {
    format!(
        r#"base="$(git rev-parse FETCH_HEAD)"
tree="$(mktemp -d)/tree"
git worktree add -q --detach "$tree" "$base"
cleanup=0
OPENTIDE_REPO_ROOT="$tree" opentide --repo "$tree" --json exclusions hygiene --remove-expired > opentide-reports/exclusions-cleanup.json || cleanup=$?
if [ "$cleanup" -ge 2 ]; then echo "opentide exclusions hygiene --remove-expired failed (exit $cleanup)" >&2; exit "$cleanup"; fi
expired="$(python3 -c 'import json, sys; print(len(json.load(open(sys.argv[1], encoding="utf-8"))["expired"]))' opentide-reports/exclusions-cleanup.json)"
refs="$(git ls-remote origin refs/heads/{EXCLUSIONS_BRANCH})"
head="${{refs%%[[:space:]]*}}"
held=""
if [ -n "$head" ]; then
  git fetch -q origin refs/heads/{EXCLUSIONS_BRANCH}
  head="$(git rev-parse FETCH_HEAD)"
  commits="$(git log --format='%H %ce %(trailers:key={EXCLUSIONS_TRAILER},valueonly,separator=%x2C)' "$base..$head")"
  held="$(printf '%s\n' "$commits" | awk 'NF && ($2 != "{EXCLUSIONS_COMMITTER}" || $3 != "clean-up") {{ printf "%s ", substr($1, 1, 12) }}')"
fi
note="{EXCLUSIONS_BRANCH} holds commits the clean-up job did not make ($held), so the job leaves it as it is. Merge them, or delete the branch to have it written again."
removed=false
if git -C "$tree" diff --quiet; then
  echo "No expired exclusion was removed"
elif [ -z "$held" ]; then
  GIT_COMMITTER_NAME="opentide exclusions" GIT_COMMITTER_EMAIL="{EXCLUSIONS_COMMITTER}" git -C "$tree" -c user.name="opentide exclusions" -c user.email="{EXCLUSIONS_COMMITTER}" commit -q -a -m "{EXCLUSIONS_PR_TITLE}" -m "{EXCLUSIONS_TRAILER}: clean-up"
  git -C "$tree" {push} --force-with-lease="refs/heads/{EXCLUSIONS_BRANCH}:$head" "HEAD:refs/heads/{EXCLUSIONS_BRANCH}"
  removed=true
fi"#
    )
}

/// The `gh` command that prints the number of the job's own open issue under
/// `label`, or nothing: the first whose body starts with [`EXCLUSIONS_MARKER`].
fn github_issue(label: &str) -> String {
    format!(
        r#"gh issue list --label {label} --state open --limit 1000 --json number,body --jq '[.[] | select(.body | startswith("{EXCLUSIONS_MARKER}"))][0].number // empty'"#
    )
}

/// GitHub: the clean-up, then the one pull request of its branch, opened,
/// updated or, once nothing is expired, closed. `$RUN_URL` names the run.
fn github_pr(options: &Options) -> String {
    let branch = shell_word(&options.default_branch);
    // Without a pull request, the note goes to the issue, when the job keeps one.
    let issue_note = if options.exclusions_options.issue {
        format!(
            r#"
  elif [ "$expired" != 0 ]; then
    issue="$({find})"
    if [ -n "$issue" ]; then gh issue comment "$issue" --body "$note Run: $RUN_URL"; fi"#,
            find = github_issue(EXCLUSIONS_LABEL),
        )
    } else {
        String::new()
    };
    format!(
        r#"git fetch origin {branch}
{clean_up}
pr="$(gh pr list --head {EXCLUSIONS_BRANCH} --state open --json number --jq '.[0].number // empty')"
if [ -n "$held" ]; then
  echo "::warning::$note"
  if [ -n "$pr" ]; then
    gh pr comment "$pr" --body "$note Run: $RUN_URL"{issue_note}
  fi
elif [ "$removed" = true ]; then
  gh label create {EXCLUSIONS_LABEL} --color 5319E7 --description "Exclusions to renew or remove (opentide)" 2>/dev/null || true
  if [ -n "$pr" ]; then
    gh pr comment "$pr" --body "Updated by $RUN_URL"
  else
    gh pr create --base {branch} --head {EXCLUSIONS_BRANCH} --title "{EXCLUSIONS_PR_TITLE}" --label {EXCLUSIONS_LABEL} --body "{PR_BODY} Run: $RUN_URL"
  fi
elif [ "$expired" = 0 ] && [ -n "$pr" ]; then
  gh pr close "$pr" --comment "No exclusion is expired on the default branch: $RUN_URL"
fi"#,
        clean_up = clean_up("push -q origin"),
    )
}

/// The Python GitLab and Azure ask their API with: `issue` keeps the issue
/// from the report, `open` and `close` the clean-up request. Standard library
/// only.
fn gitlab_helper() -> String {
    format!(
        r#"helper="$(cat <<'PY'
import json, os, sys, urllib.parse, urllib.request
api = f"{{os.environ['CI_API_V4_URL']}}/projects/{{os.environ['CI_PROJECT_ID']}}"
label, run = "{EXCLUSIONS_LABEL}", os.environ.get("CI_PIPELINE_URL", "")
def call(method, path, data=None):
    body = urllib.parse.urlencode(data).encode() if data else None
    request = urllib.request.Request(api + path, data=body, method=method, headers={{"PRIVATE-TOKEN": os.environ["OPENTIDE_EXCLUSIONS_TOKEN"]}})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
def first(path, **query):
    found = call("GET", path + "?" + urllib.parse.urlencode({{"state": "opened", "per_page": 1, **query}}))
    return found[0]["iid"] if found else None
def own_issue():
    page = 1
    while found := call("GET", "/issues?" + urllib.parse.urlencode({{"state": "opened", "labels": label, "per_page": 100, "page": page}})):
        for issue in found:
            if (issue.get("description") or "").startswith("{EXCLUSIONS_MARKER}"):
                return issue["iid"]
        page += 1
if sys.argv[1] == "issue":
    with open("opentide-reports/exclusions.json", encoding="utf-8") as document:
        wanted = json.load(document)["open_issue"]
    issue = own_issue()
    if wanted:
        with open("{EXCLUSIONS_MARKDOWN}", encoding="utf-8") as report:
            text = report.read()
        if issue:
            call("PUT", f"/issues/{{issue}}", {{"description": text}})
        else:
            call("POST", "/issues", {{"title": "{EXCLUSIONS_TITLE}", "labels": label, "description": text}})
    elif issue:
        call("POST", f"/issues/{{issue}}/notes", {{"body": f"Nothing is left: {{run}}"}})
        call("PUT", f"/issues/{{issue}}", {{"state_event": "close"}})
else:
    request = first("/merge_requests", source_branch="{EXCLUSIONS_BRANCH}")
    if sys.argv[1] == "held":
        text = {{"body": f"{{sys.argv[2]}} Run: {{run}}"}}
        if request:
            call("POST", f"/merge_requests/{{request}}/notes", text)
        elif sys.argv[3] != "0" and (issue := own_issue()):
            call("POST", f"/issues/{{issue}}/notes", text)
    elif sys.argv[1] == "close" and request:
        call("PUT", f"/merge_requests/{{request}}", {{"state_event": "close"}})
    elif sys.argv[1] == "open" and request:
        call("POST", f"/merge_requests/{{request}}/notes", {{"body": f"Updated by {{run}}"}})
    elif sys.argv[1] == "open":
        call("POST", "/merge_requests", {{"source_branch": "{EXCLUSIONS_BRANCH}", "target_branch": os.environ["CI_DEFAULT_BRANCH"], "title": "{EXCLUSIONS_PR_TITLE}", "labels": label, "remove_source_branch": "true", "description": "{PR_BODY} Run: " + run}})
PY
)""#
    )
}

/// GitLab: the issue (`--exclusions-issue`) and the merge request
/// (`--exclusions-pr`).
fn gitlab_after(options: &Options) -> String {
    let job = &options.exclusions_options;
    let mut script = String::new();
    if job.issue || job.pr {
        script.push_str(&gitlab_helper());
        script.push('\n');
        script.push_str("if [ -z \"${OPENTIDE_EXCLUSIONS_TOKEN:-}\" ]; then\n  echo \"OPENTIDE_EXCLUSIONS_TOKEN is not set: no issue or merge request is kept\" >&2\nelse\n");
        if job.issue {
            script.push_str("  python3 -c \"$helper\" issue\n");
        }
        if job.pr {
            let push = "-c \"http.extraHeader=Authorization: Basic $(printf 'oauth2:%s' \"$OPENTIDE_EXCLUSIONS_TOKEN\" | base64 | tr -d '\\n')\" push -q \"${CI_SERVER_PROTOCOL:-https}://${CI_SERVER_FQDN}/${CI_PROJECT_PATH}.git\"";
            script.push_str("  git fetch origin \"$CI_DEFAULT_BRANCH\"\n");
            script.push_str(&indent_lines(&clean_up(push), 2));
            script.push_str("\n  if [ -n \"$held\" ]; then\n    echo \"WARNING: $note\" >&2\n    python3 -c \"$helper\" held \"$note\" \"$expired\"\n  elif [ \"$removed\" = true ]; then\n    python3 -c \"$helper\" open\n  elif [ \"$expired\" = 0 ]; then\n    python3 -c \"$helper\" close\n  fi\n");
        }
        script.push_str("fi\n");
    }
    script
}

/// GitLab: the run, after the overlay. A run that could not judge ends the job.
fn gitlab_run(job: &ExclusionsOptions) -> String {
    format!(
        "{}\nif [ \"$code\" -ge 2 ]; then exit \"$code\"; fi",
        run(job)
    )
}

/// GitLab: what follows the write-back: the issue, the merge request, then
/// the run's exit code, or the write-back's.
fn gitlab_end(options: &Options) -> String {
    let mut script = gitlab_after(options);
    if options.exclusions_options.rearm {
        script.push_str("if [ \"$writeback_exit\" -ne 0 ]; then exit \"$writeback_exit\"; fi\n");
    }
    script.push_str("exit \"$code\"\n");
    script
}

/// Azure Pipelines: the clean-up and its pull request, through the Azure
/// DevOps API with the build's `$SYSTEM_ACCESSTOKEN`.
fn azure_pr(options: &Options) -> String {
    let branch = shell_word(&options.default_branch);
    let target = &options.default_branch;
    format!(
        r###"helper="$(cat <<'PY'
import json, os, sys, urllib.parse, urllib.request
api = f"{{os.environ['SYSTEM_COLLECTIONURI']}}{{urllib.parse.quote(os.environ['SYSTEM_TEAMPROJECT'])}}/_apis/git/repositories/{{os.environ['BUILD_REPOSITORY_ID']}}/pullrequests"
def call(method, path, data=None):
    body = json.dumps(data).encode() if data else None
    request = urllib.request.Request(api + path, data=body, method=method, headers={{"Authorization": "Bearer " + os.environ["SYSTEM_ACCESSTOKEN"], "Content-Type": "application/json"}})
    with urllib.request.urlopen(request, timeout=30) as answer:
        return json.load(answer)
query = urllib.parse.urlencode({{"api-version": "7.1", "searchCriteria.status": "active", "searchCriteria.sourceRefName": "refs/heads/{EXCLUSIONS_BRANCH}"}})
active = call("GET", "?" + query)["value"]
if sys.argv[1] == "close" and active:
    call("PATCH", f"/{{active[0]['pullRequestId']}}?api-version=7.1", {{"status": "abandoned"}})
elif sys.argv[1] == "held" and active:
    call("POST", f"/{{active[0]['pullRequestId']}}/threads?api-version=7.1", {{"comments": [{{"parentCommentId": 0, "commentType": 1, "content": sys.argv[2]}}], "status": 1}})
elif sys.argv[1] == "open" and not active:
    call("POST", "?api-version=7.1", {{"sourceRefName": "refs/heads/{EXCLUSIONS_BRANCH}", "targetRefName": "refs/heads/" + sys.argv[2], "title": "{EXCLUSIONS_PR_TITLE}", "labels": [{{"name": "{EXCLUSIONS_LABEL}"}}], "description": "{PR_BODY}"}})
PY
)"
git fetch origin {branch}
{clean_up}
if [ -n "$held" ]; then
  echo "##vso[task.logissue type=warning]$note"
  python3 -c "$helper" held "$note"
elif [ "$removed" = true ]; then
  python3 -c "$helper" open {target}
elif [ "$expired" = 0 ]; then
  python3 -c "$helper" close
fi"###,
        clean_up = clean_up("push -q origin"),
        target = shell_word(target),
    )
}

/// The templates' `ex`.
pub(super) fn values(options: &Options) -> Value {
    let job = &options.exclusions_options;
    context! {
        on => options.exclusions,
        cron => job.schedule,
        rearm => job.rearm,
        pr => job.pr,
        issue => job.issue,
        unused => job.unused.is_some(),
        label => EXCLUSIONS_LABEL,
        title => EXCLUSIONS_TITLE,
        markdown => EXCLUSIONS_MARKDOWN,
        run => run(job),
        github_pr => github_pr(options),
        github_issue => github_issue("\"$label\""),
        azure_pr => azure_pr(options),
        gitlab_run => gitlab_run(job),
        gitlab_end => gitlab_end(options),
    }
}
