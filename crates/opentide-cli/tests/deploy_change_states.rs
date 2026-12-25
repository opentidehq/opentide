//! `opentide deploy change-states` end to end: a git workspace with inflight
//! records, and a wiremock stand-in for the forge's API (GitHub, GitLab,
//! Azure DevOps). The command runs in-process; the generated GitLab step that
//! calls it runs under `bash` with the built binary. Every answer is
//! synthetic.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;
use isolate::git;

use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

use opentide_cli::commands::Report;
use opentide_cli::commands::deploy_change_states::{Args, Context, report};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::{Json, Object};
use opentide_workspace::state::fold::ChangeStates;
use serde_json::{Value, json};
use wiremock::matchers::{any, header, header_regex, method, path, query_param};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const UUID: &str = "00000000-0000-4000-8099-000000000301";
const OTHER: &str = "00000000-0000-4000-8099-000000000302";
const REPOSITORY_ID: &str = "0f6d1c7e-0000-4000-8000-000000000001";
/// Where the command is asked to write, against the workspace.
const OUTPUT: &str = "out/change-states.json";
/// The generated GitLab pipeline, whose cleanup step calls the command.
const GITLAB_PIPELINE: &str = include_str!("../../opentide-compile/tests/ci/gitlab-default.yml");

/// A committed workspace, its `origin/main` at `HEAD`, with an empty `out`
/// directory for the command's file.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sentinel_one.toml"),
        "[platform]\nenabled = true\nname = \"Stand-in\"\n",
    )
    .unwrap();
    git(dir.path(), &["init", "-q", "-b", "main"]);
    git(dir.path(), &["add", "-A"]);
    git(dir.path(), &["commit", "-q", "-m", "tip"]);
    git(
        dir.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    std::fs::create_dir_all(dir.path().join("out")).unwrap();
    dir
}

/// A record's `changes` entry: change *number* on *forge*.
fn change(forge: &str, number: impl Into<Value>) -> Value {
    json!({"number": number.into(), "platform": forge,
           "recorded_at": "2026-12-21T10:15:00+00:00",
           "url": "https://forge.invalid/change", "version": 1})
}

fn write_json(ws: &Path, relative: &str, value: &Value) {
    let file = ws.join(relative);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, value.to_string()).unwrap();
}

/// The deployment record of *uuid*, whose SentinelOne binding on `lab` is
/// held by *changes*.
fn write_record(ws: &Path, uuid: &str, changes: &[Value]) {
    write_json(
        ws,
        &format!(".opentide/inflight/deployment/{uuid}.json"),
        &json!({"changes": {"sentinel_one": {"lab": changes}}, "object_uuid": uuid,
                "platforms": {"sentinel_one": {"lab": "1900000000000000301"}},
                "schema": "inflight.deployment::1.0"}),
    );
}

/// A record of one of the other two inflight kinds, *kind* its directory.
fn write_entries_record(ws: &Path, kind: &str, changes: &[Value]) {
    write_json(
        ws,
        &format!(".opentide/inflight/{kind}/lab.json"),
        &json!({"entries": [{"changes": changes}]}),
    );
}

/// A wiremock forge.
struct Stand {
    rt: tokio::runtime::Runtime,
    server: MockServer,
}

impl Stand {
    fn new() -> Self {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(MockServer::start());
        Self { rt, server }
    }

    fn mount(&self, mock: Mock) {
        self.rt.block_on(mock.mount(&self.server));
    }

    /// Answers `GET at` carrying *auth* with *body*, once.
    fn answer(&self, at: &str, auth: (&'static str, &str), body: &Value) {
        self.mount(
            Mock::given(method("GET"))
                .and(path(at))
                .and(header(auth.0, auth.1))
                // GitHub refuses a request without one.
                .and(header_regex("user-agent", r"^opentide/\S+$"))
                .respond_with(ResponseTemplate::new(200).set_body_json(body))
                .expect(1)
                .named(at.to_owned()),
        );
    }

    fn requests(&self) -> Vec<Request> {
        self.rt.block_on(self.server.received_requests()).unwrap()
    }

    /// Fails when a mock's expected count is not met.
    fn verify(&self) {
        self.rt.block_on(self.server.verify());
    }
}

/// Runs `change-states --output OUTPUT` in *ws* with `--forge` *forge* and
/// *env*.
fn ask(ws: &Path, forge: Option<&str>, env: &[(&str, &str)]) -> Report {
    ask_with(ws, forge, env, OUTPUT, &|| false, Duration::from_secs(300))
}

/// [`ask`], writing *output*, interrupted when *interrupted* says so, within
/// *time_limit*.
fn ask_with(
    ws: &Path,
    forge: Option<&str>,
    env: &[(&str, &str)],
    output: &str,
    interrupted: &(dyn Fn() -> bool + Sync),
    time_limit: Duration,
) -> Report {
    let env = Env::from_pairs(
        env.iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    );
    output_schema::checked(report(
        &Args {
            forge: forge.map(str::to_owned),
            output: output.to_owned(),
        },
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted,
            time_limit,
        },
    ))
}

/// The GitHub job's variables, its API at *api*.
fn github_env(api: &str) -> [(&str, &str); 5] {
    [
        ("GITHUB_ACTIONS", "true"),
        ("GITHUB_API_URL", api),
        ("GITHUB_REPOSITORY", "acme/detections"),
        ("GITHUB_TOKEN", "gh-token"),
        ("OPENTIDE_DEFAULT_BRANCH", "main"),
    ]
}

fn github_pr(number: u64, state: &str, merged: bool, base: &str) -> Value {
    json!({"number": number, "state": state, "merged": merged,
           "base": {"ref": base, "repo": {"default_branch": "main"}}})
}

fn merge_request(iid: u64, state: &str) -> Value {
    json!({"iid": iid, "state": state, "target_branch": "main"})
}

/// The file the run wrote, which `--change-states` accepts.
fn written(ws: &Path) -> Value {
    let text = std::fs::read_to_string(ws.join(OUTPUT)).unwrap();
    ChangeStates::parse(&text).unwrap();
    serde_json::from_str(&text).unwrap()
}

/// The report's `states` data.
fn states(pairs: &[(&str, &str)]) -> Json {
    Json::Object(Object::from_iter(
        pairs
            .iter()
            .map(|(number, state)| ((*number).to_owned(), Json::str(*state))),
    ))
}

/// Puts an answer of an earlier run where the command writes.
fn write_stale(ws: &Path) {
    std::fs::write(ws.join(OUTPUT), r#"{"github":{"41":"closed"}}"#).unwrap();
}

/// The run failed with `change_states_unanswered`, and neither a file, a
/// stale one included, nor a partial one is left. Returns the message.
fn assert_no_file<'r>(report: &'r Report, ws: &Path) -> &'r str {
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    let failure = format!("{:?}", report.outcome.failure);
    assert!(failure.contains("change_states_unanswered"), "{failure}");
    let left: Vec<_> = std::fs::read_dir(ws.join("out"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert!(left.is_empty(), "left in out/: {left:?}");
    &report.outcome.message
}

#[test]
fn github_pull_requests_are_written_as_merged_open_or_closed() {
    let ws = workspace();
    write_record(
        ws.path(),
        UUID,
        &[
            change("github", 41),
            change("github", 42),
            change("gitlab", 7),
        ],
    );
    write_record(
        ws.path(),
        OTHER,
        &[change("github", 43), change("github", 41)],
    );
    write_entries_record(ws.path(), "sysdig-falco", &[change("github", 44)]);
    let forge = Stand::new();
    for (number, state, merged, base) in [
        (41, "closed", false, "main"),
        (42, "closed", true, "main"),
        (43, "open", false, "main"),
        (44, "closed", true, "feat/base"),
    ] {
        forge.answer(
            &format!("/repos/acme/detections/pulls/{number}"),
            ("authorization", "Bearer gh-token"),
            &github_pr(number, state, merged, base),
        );
    }

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    forge.verify();
    assert_eq!(forge.requests().len(), 4);
    // 44 merged into a stacked pull request's branch: closed.
    assert_eq!(
        written(ws.path()),
        json!({"github": {"41": "closed", "42": "merged", "43": "open", "44": "closed"}})
    );
    assert_eq!(
        report.outcome.data.get("states"),
        Some(&states(&[
            ("41", "closed"),
            ("42", "merged"),
            ("43", "open"),
            ("44", "closed"),
        ]))
    );
}

#[test]
fn gitlab_asks_with_the_job_token_and_leaves_a_locked_merge_request_out() {
    let ws = workspace();
    write_record(
        ws.path(),
        UUID,
        &[
            change("gitlab", 7),
            change("gitlab", 8),
            change("gitlab", 9),
            change("github", 41),
        ],
    );
    write_entries_record(ws.path(), "splunk-macros", &[change("gitlab", 10)]);
    let forge = Stand::new();
    for (iid, state) in [(7, "merged"), (8, "opened"), (9, "closed"), (10, "locked")] {
        forge.answer(
            &format!("/api/v4/projects/123/merge_requests/{iid}"),
            ("JOB-TOKEN", "job-tok"),
            &merge_request(iid, state),
        );
    }

    let api = format!("{}/api/v4", forge.server.uri());
    // No `--forge`: the CI's.
    let report = ask(
        ws.path(),
        None,
        &[
            ("CI", "true"),
            ("GITLAB_CI", "true"),
            ("CI_API_V4_URL", &api),
            ("CI_PROJECT_ID", "123"),
            ("CI_JOB_TOKEN", "job-tok"),
            ("CI_DEFAULT_BRANCH", "main"),
        ],
    );

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    forge.verify();
    assert_eq!(
        written(ws.path()),
        json!({"gitlab": {"7": "merged", "8": "open", "9": "closed"}})
    );
    assert_eq!(
        report.outcome.data.get("unanswered"),
        Some(&Json::Array(vec![Json::Int(10)]))
    );
    assert_eq!(report.warnings.len(), 1, "{report:?}");
    assert!(
        report.warnings[0].contains("change 10 is in a passing state"),
        "{report:?}"
    );
}

#[test]
fn a_gitlab_read_token_replaces_the_job_token() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("gitlab", 7)]);
    let forge = Stand::new();
    forge.answer(
        "/api/v4/projects/123/merge_requests/7",
        ("PRIVATE-TOKEN", "pat"),
        &merge_request(7, "opened"),
    );

    let api = format!("{}/api/v4", forge.server.uri());
    let report = ask(
        ws.path(),
        Some("gitlab"),
        &[
            ("CI_API_V4_URL", &api),
            ("CI_PROJECT_ID", "123"),
            ("CI_JOB_TOKEN", "job-tok"),
            ("OPENTIDE_FORGE_TOKEN", "pat"),
            ("CI_DEFAULT_BRANCH", "main"),
        ],
    );

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let requests = forge.requests();
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].headers.get("PRIVATE-TOKEN").unwrap(), "pat");
    assert!(requests[0].headers.get("JOB-TOKEN").is_none());
}

#[test]
fn azure_pull_requests_are_read_from_the_percent_encoded_project() {
    let ws = workspace();
    write_record(
        ws.path(),
        UUID,
        &[
            change("azure", 12),
            change("azure", 13),
            change("azure", 14),
            change("azure", 15),
        ],
    );
    let forge = Stand::new();
    let base = format!("/org/My%20Project/_apis/git/repositories/{REPOSITORY_ID}/pullrequests");
    for (number, status, target) in [
        (12, "completed", "refs/heads/main"),
        (13, "abandoned", "refs/heads/main"),
        (14, "active", "refs/heads/main"),
        (15, "completed", "refs/heads/release"),
    ] {
        forge.mount(
            Mock::given(method("GET"))
                .and(path(format!("{base}/{number}")))
                .and(query_param("api-version", "7.1"))
                .and(header("authorization", "Bearer az-tok"))
                .and(header_regex("user-agent", r"^opentide/\S+$"))
                .respond_with(ResponseTemplate::new(200).set_body_json(
                    json!({"pullRequestId": number, "status": status, "targetRefName": target}),
                ))
                .expect(1),
        );
    }

    let collection = format!("{}/org/", forge.server.uri());
    let report = ask(
        ws.path(),
        Some("azure"),
        &[
            ("SYSTEM_COLLECTIONURI", &collection),
            ("SYSTEM_TEAMPROJECT", "My Project"),
            ("BUILD_REPOSITORY_ID", REPOSITORY_ID),
            ("SYSTEM_ACCESSTOKEN", "az-tok"),
            ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ],
    );

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    forge.verify();
    for request in forge.requests() {
        assert!(request.url.path().starts_with(&base), "{}", request.url);
    }
    assert_eq!(
        written(ws.path()),
        json!({"azure": {"12": "merged", "13": "closed", "14": "open", "15": "closed"}})
    );
}

/// The variables of an Azure pipeline that builds a GitHub repository.
fn azure_on_github<'a>(
    api: &'a str,
    repository: &'a str,
    token: &'a str,
) -> [(&'a str, &'a str); 9] {
    [
        ("TF_BUILD", "True"),
        ("BUILD_REPOSITORY_PROVIDER", "GitHub"),
        ("BUILD_REPOSITORY_NAME", repository),
        ("GITHUB_API_URL", api),
        ("OPENTIDE_FORGE_TOKEN", token),
        ("SYSTEM_ACCESSTOKEN", "az-tok"),
        ("SYSTEM_COLLECTIONURI", "https://dev.azure.com/org/"),
        ("SYSTEM_TEAMPROJECT", "Detection"),
        ("OPENTIDE_DEFAULT_BRANCH", "main"),
    ]
}

/// An Azure pipeline that builds a GitHub repository records GitHub's pull
/// requests, so GitHub is asked for them, by default and with its own
/// token: Azure's is never sent there.
#[test]
fn an_azure_pipeline_on_a_github_repository_asks_github() {
    for forge_flag in [None, Some("github")] {
        let ws = workspace();
        write_record(
            ws.path(),
            UUID,
            &[change("github", 41), change("github", 42)],
        );
        let forge = Stand::new();
        for (number, answer) in [
            (41, github_pr(41, "closed", false, "main")),
            (42, github_pr(42, "open", false, "main")),
        ] {
            forge.answer(
                &format!("/repos/acme/detections/pulls/{number}"),
                ("authorization", "Bearer gh-pat"),
                &answer,
            );
        }
        let api = forge.server.uri();

        let report = ask(
            ws.path(),
            forge_flag,
            &azure_on_github(&api, "acme/detections", "gh-pat"),
        );

        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        forge.verify();
        assert_eq!(forge.requests().len(), 2);
        assert_eq!(
            written(ws.path()),
            json!({"github": {"41": "closed", "42": "open"}})
        );
    }
}

/// Without the GitHub token, or with a repository name that is not
/// `owner/name`, nothing is asked and the message names the variable; a
/// token GitHub refuses is named too.
#[test]
fn an_azure_pipeline_that_cannot_ask_github_says_what_it_needs() {
    for (repository, token, expected, asked) in [
        ("acme/detections", "", "OPENTIDE_FORGE_TOKEN is not set", 0),
        (
            "detections",
            "gh-pat",
            "BUILD_REPOSITORY_NAME is \"detections\", not owner/name",
            0,
        ),
        (
            "acme/detections",
            "gh-pat",
            "HTTP 401 for change 41; OPENTIDE_FORGE_TOKEN must be a GitHub token",
            1,
        ),
    ] {
        let ws = workspace();
        write_record(ws.path(), UUID, &[change("github", 41)]);
        write_stale(ws.path());
        let forge = Stand::new();
        forge.mount(Mock::given(method("GET")).respond_with(ResponseTemplate::new(401)));
        let api = forge.server.uri();

        let report = ask(ws.path(), None, &azure_on_github(&api, repository, token));

        let message = assert_no_file(&report, ws.path());
        assert!(message.contains(expected), "{message}");
        assert_eq!(forge.requests().len(), asked, "{message}");
    }
}

/// GitHub is asked with `GITHUB_REPOSITORY` and `GITHUB_TOKEN` in GitHub
/// Actions, and for `--forge github` on a pipeline of an Azure Repos
/// repository; a refused token there names the job's permission.
#[test]
fn github_is_asked_with_its_own_variables_everywhere_else() {
    let on_azure_repos = [
        ("TF_BUILD", "True"),
        ("BUILD_REPOSITORY_PROVIDER", "TfsGit"),
        ("BUILD_REPOSITORY_NAME", "rules"),
        ("OPENTIDE_FORGE_TOKEN", "other"),
    ];
    for (flag, on_azure) in [(None, false), (Some("github"), true)] {
        for (status, expected) in [
            (200, None),
            (403, Some("the job needs pull-requests: read")),
        ] {
            let ws = workspace();
            write_record(ws.path(), UUID, &[change("github", 41)]);
            let forge = Stand::new();
            forge.mount(
                Mock::given(method("GET"))
                    .and(path("/repos/acme/detections/pulls/41"))
                    .and(header("authorization", "Bearer gh-token"))
                    .respond_with(
                        ResponseTemplate::new(status)
                            .set_body_json(github_pr(41, "closed", false, "main")),
                    )
                    .expect(1),
            );
            let api = forge.server.uri();
            let mut env = github_env(&api).to_vec();
            if on_azure {
                env.retain(|(name, _)| *name != "GITHUB_ACTIONS");
                env.extend(on_azure_repos);
            }

            let report = ask(ws.path(), flag, &env);

            forge.verify();
            match expected {
                None => assert_eq!(written(ws.path()), json!({"github": {"41": "closed"}})),
                Some(hint) => {
                    let message = assert_no_file(&report, ws.path());
                    assert!(message.contains(hint), "{message}");
                }
            }
        }
    }
}

#[test]
fn one_failed_request_writes_no_file_and_removes_the_stale_one() {
    let ws = workspace();
    write_record(
        ws.path(),
        UUID,
        &[change("github", 41), change("github", 42)],
    );
    write_stale(ws.path());
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/41",
        ("authorization", "Bearer gh-token"),
        &github_pr(41, "closed", false, "main"),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections/pulls/42"))
            .respond_with(ResponseTemplate::new(500)),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("HTTP 500 for change 42"), "{message}");
    forge.verify();
}

#[test]
fn an_answer_naming_another_pull_request_writes_no_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/41",
        ("authorization", "Bearer gh-token"),
        &github_pr(99, "closed", false, "main"),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("names another change"), "{message}");
}

#[test]
fn a_change_number_that_is_text_sends_no_request() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 40)]);
    write_record(ws.path(), OTHER, &[change("github", "41/../../x")]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.mount(
        Mock::given(any())
            .respond_with(ResponseTemplate::new(200))
            .expect(0),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("not a whole number from 1"), "{message}");
    forge.verify();
}

#[test]
fn a_missing_token_sends_no_request() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let forge = Stand::new();

    let api = forge.server.uri();
    let report = ask(
        ws.path(),
        Some("github"),
        &[
            ("GITHUB_API_URL", &api),
            ("GITHUB_REPOSITORY", "acme/detections"),
            ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ],
    );

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("GITHUB_TOKEN is not set"), "{message}");
    assert!(forge.requests().is_empty());
}

#[test]
fn a_token_is_not_sent_over_plain_http_to_another_machine() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());

    let report = ask(
        ws.path(),
        Some("github"),
        &github_env("http://example.invalid"),
    );

    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("not sending the token to example.invalid over http")
            && message.contains("https"),
        "{message}"
    );
}

#[test]
fn no_recorded_change_writes_an_empty_object_for_the_forge() {
    let ws = workspace();
    let forge = Stand::new();

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(written(ws.path()), json!({"github": {}}));
    assert!(forge.requests().is_empty());
}

/// With no recorded change there is nothing to ask, so no token is needed:
/// an Azure pipeline on GitHub without `OPENTIDE_FORGE_TOKEN`, or a job
/// without its token, writes the empty answer and succeeds.
#[test]
fn no_recorded_change_needs_no_token() {
    let forge = Stand::new();
    let api = forge.server.uri();
    for (name, env) in [
        (
            "azure on github",
            azure_on_github(&api, "acme/detections", "").to_vec(),
        ),
        (
            "github",
            vec![
                ("GITHUB_API_URL", api.as_str()),
                ("GITHUB_REPOSITORY", "acme/detections"),
                ("OPENTIDE_DEFAULT_BRANCH", "main"),
            ],
        ),
    ] {
        let ws = workspace();
        let forge_flag = if name == "github" {
            Some("github")
        } else {
            None
        };

        let report = ask(ws.path(), forge_flag, &env);

        assert_eq!(
            report.outcome.exit_code,
            ExitCode::Success,
            "{name}: {report:?}"
        );
        assert_eq!(written(ws.path()), json!({"github": {}}), "{name}");
    }
    assert!(forge.requests().is_empty());
}

/// The generated pipeline's `- |` script item that calls the command,
/// de-indented.
fn generated_step() -> String {
    let lines: Vec<&str> = GITLAB_PIPELINE.lines().collect();
    let call = lines
        .iter()
        .position(|line| line.contains("opentide deploy change-states"))
        .unwrap();
    let start = lines[..call]
        .iter()
        .rposition(|line| *line == "    - |")
        .unwrap();
    lines[start + 1..]
        .iter()
        .map_while(|line| line.strip_prefix("      "))
        .fold(String::new(), |step, line| step + line + "\n")
}

/// Runs the generated step in *ws* under `bash -e`, the built binary as
/// `opentide`, then writes what it left in `$change_states` to `result.txt`.
fn run_step(ws: &Path, api: &str) -> Output {
    let bin = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_opentide-cli"),
        bin.path().join("opentide"),
    )
    .unwrap();
    let search = std::env::join_paths(
        std::iter::once(bin.path().to_path_buf())
            .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    let script = format!(
        "{}printf '%s' \"$change_states\" > result.txt",
        generated_step()
    );
    let mut bash = Command::new("bash");
    // Nothing of this process's CI or git variables reaches the step.
    bash.args(["-e", "-c", &script])
        .current_dir(ws)
        .env_clear()
        .env("PATH", search)
        .env("HOME", bin.path())
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("CI", "true")
        .env("GITLAB_CI", "true")
        .env("CI_API_V4_URL", api)
        .env("CI_PROJECT_ID", "123")
        .env("CI_JOB_TOKEN", "job-tok")
        .env("CI_DEFAULT_BRANCH", "main");
    if let Some(profile) = std::env::var_os("LLVM_PROFILE_FILE") {
        bash.env("LLVM_PROFILE_FILE", profile);
    }
    bash.output().unwrap()
}

#[test]
fn the_generated_step_hands_retire_staging_the_file_of_answers() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("gitlab", 7), change("gitlab", 9)]);
    let forge = Stand::new();
    for (iid, state) in [(7, "merged"), (9, "closed")] {
        forge.answer(
            &format!("/api/v4/projects/123/merge_requests/{iid}"),
            ("JOB-TOKEN", "job-tok"),
            &merge_request(iid, state),
        );
    }

    let output = run_step(ws.path(), &format!("{}/api/v4", forge.server.uri()));

    assert!(output.status.success(), "{output:?}");
    forge.verify();
    let handed = std::fs::read_to_string(ws.path().join("result.txt")).unwrap();
    assert!(!handed.is_empty(), "{output:?}");
    let text = std::fs::read_to_string(ws.path().join(&handed)).unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(&text).unwrap(),
        json!({"gitlab": {"7": "merged", "9": "closed"}})
    );
}

#[test]
fn the_generated_step_goes_on_without_a_file_when_the_forge_fails() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("gitlab", 7)]);
    let stale = ws.path().join(".git/opentide-change-states.json");
    std::fs::write(&stale, r#"{"gitlab":{"7":"closed"}}"#).unwrap();
    let forge = Stand::new();
    forge.mount(Mock::given(method("GET")).respond_with(ResponseTemplate::new(500)));

    let output = run_step(ws.path(), &format!("{}/api/v4", forge.server.uri()));

    assert!(output.status.success(), "{output:?}");
    assert!(!forge.requests().is_empty(), "{output:?}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join("result.txt")).unwrap(),
        ""
    );
    let left: Vec<_> = std::fs::read_dir(ws.path().join(".git"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with("opentide-change-states"))
        .collect();
    assert!(left.is_empty(), "left under .git/: {left:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("change_states_unanswered: the forge was not asked"),
        "{stderr}"
    );
}

/// Without `OPENTIDE_DEFAULT_BRANCH` or the CI's own, the default branch is
/// the one `origin/HEAD` names, as `retire-staging` takes it; the answer's
/// own `default_branch` is never read.
#[test]
fn the_default_branch_is_the_one_retire_staging_reads() {
    let ws = workspace();
    git(
        ws.path(),
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/main",
        ],
    );
    write_record(
        ws.path(),
        UUID,
        &[change("github", 42), change("github", 44)],
    );
    let forge = Stand::new();
    for (number, base) in [(42, "main"), (44, "trunk")] {
        forge.answer(
            &format!("/repos/acme/detections/pulls/{number}"),
            ("authorization", "Bearer gh-token"),
            // The answer claims `trunk` is the default branch.
            &json!({"number": number, "state": "closed", "merged": true,
                    "merged_at": "2026-12-22T00:00:00Z",
                    "base": {"ref": base, "repo": {"default_branch": "trunk"}}}),
        );
    }

    let api = forge.server.uri();
    let env = github_env(&api);
    let report = ask(ws.path(), Some("github"), &env[..4]);

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(
        written(ws.path()),
        json!({"github": {"42": "merged", "44": "closed"}})
    );
}

/// A merged change whose default branch nothing names writes no file: it
/// is never guessed from the answer.
#[test]
fn a_merge_into_an_unknown_default_branch_writes_no_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 42)]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/42",
        ("authorization", "Bearer gh-token"),
        &github_pr(42, "closed", true, "main"),
    );

    let api = forge.server.uri();
    let env = github_env(&api);
    let report = ask(ws.path(), Some("github"), &env[..4]);

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("default branch is not known"), "{message}");
}

/// A 503, then a 429 that asks for a second's wait, are sent again: the
/// third answer is read.
#[test]
fn a_busy_forge_is_asked_again() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    let forge = Stand::new();
    let at = "/repos/acme/detections/pulls/41";
    forge.mount(
        Mock::given(method("GET"))
            .and(path(at))
            .respond_with(ResponseTemplate::new(503))
            .up_to_n_times(1)
            .with_priority(1),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path(at))
            .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "1"))
            .up_to_n_times(1)
            .with_priority(2),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path(at))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(github_pr(41, "closed", false, "main")),
            )
            .with_priority(3),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(forge.requests().len(), 3);
    assert_eq!(written(ws.path()), json!({"github": {"41": "closed"}}));
}

/// The questions stop at the time limit, mid-request included, and no file
/// is written.
#[test]
fn the_time_limit_stops_the_questions() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.mount(
        Mock::given(method("GET")).respond_with(
            ResponseTemplate::new(200)
                .set_body_json(github_pr(41, "closed", false, "main"))
                .set_delay(Duration::from_secs(5)),
        ),
    );

    let api = forge.server.uri();
    let started = std::time::Instant::now();
    let report = ask_with(
        ws.path(),
        Some("github"),
        &github_env(&api),
        OUTPUT,
        &|| false,
        Duration::from_secs(1),
    );

    assert!(
        started.elapsed() < Duration::from_secs(4),
        "{:?}",
        started.elapsed()
    );
    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("not done answering after 1 seconds"),
        "{message}"
    );
}

/// A change the forge does not know is left out, named with its record;
/// the others are written.
#[test]
fn a_change_the_forge_does_not_know_is_left_out() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_record(ws.path(), OTHER, &[change("github", 42)]);
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/41",
        ("authorization", "Bearer gh-token"),
        &github_pr(41, "closed", false, "main"),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections/pulls/42"))
            .respond_with(ResponseTemplate::new(404))
            .expect(1),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    forge.verify();
    assert_eq!(written(ws.path()), json!({"github": {"41": "closed"}}));
    let record = format!(".opentide/inflight/deployment/{OTHER}.json");
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.starts_with("change_not_found:")
                && warning.contains("change 42")
                && warning.contains(&record)),
        "{report:?}"
    );
}

/// `--output` under `.opentide/` is refused before anything is asked, and
/// the file it names is left as it is.
#[test]
fn an_output_under_opentide_is_refused_and_left() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    let record = format!(".opentide/inflight/deployment/{UUID}.json");
    let before = std::fs::read_to_string(ws.path().join(&record)).unwrap();
    let forge = Stand::new();
    forge.mount(
        Mock::given(any())
            .respond_with(ResponseTemplate::new(500))
            .expect(0),
    );

    let api = forge.server.uri();
    for output in [record.clone(), format!("out/../{record}")] {
        let report = ask_with(
            ws.path(),
            Some("github"),
            &github_env(&api),
            &output,
            &|| false,
            Duration::from_secs(300),
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
        let failure = format!("{:?}", report.outcome.failure);
        assert!(
            failure.contains("change_states_output_refused"),
            "{failure}"
        );
    }
    forge.verify();
    assert_eq!(
        std::fs::read_to_string(ws.path().join(&record)).unwrap(),
        before
    );
}

/// A run that fails removes only a change-states file: anything else at
/// `--output` was never the command's.
#[test]
fn a_failed_run_leaves_a_file_that_is_not_change_states() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    std::fs::write(ws.path().join(OUTPUT), "keep me\n").unwrap();

    let report = ask(
        ws.path(),
        Some("github"),
        &[("GITHUB_REPOSITORY", "acme/detections")],
    );

    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(
        report.outcome.message.contains("not a change-states file"),
        "{report:?}"
    );
    assert_eq!(
        std::fs::read_to_string(ws.path().join(OUTPUT)).unwrap(),
        "keep me\n"
    );
}

/// Ctrl-C before the forge is asked: no request, and the earlier answer is
/// removed.
#[test]
fn an_interrupted_run_asks_nothing_and_removes_the_stale_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.mount(
        Mock::given(any())
            .respond_with(ResponseTemplate::new(500))
            .expect(0),
    );

    let api = forge.server.uri();
    let report = ask_with(
        ws.path(),
        Some("github"),
        &github_env(&api),
        OUTPUT,
        &|| true,
        Duration::from_secs(300),
    );

    let message = assert_no_file(&report, ws.path());
    assert!(message.contains("interrupted"), "{message}");
    forge.verify();
}

/// Every change answering 404 asks the repository itself: a token that may
/// not see it fails the run with no file, never an empty success.
#[test]
fn every_change_unknown_and_an_unreadable_repository_writes_no_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let forge = Stand::new();
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections/pulls/41"))
            .respond_with(ResponseTemplate::new(404))
            .expect(1),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections"))
            .and(header("authorization", "Bearer gh-token"))
            .respond_with(ResponseTemplate::new(404))
            .expect(1),
    );

    let api = forge.server.uri();
    let report = ask(ws.path(), Some("github"), &github_env(&api));

    let message = assert_no_file(&report, ws.path());
    forge.verify();
    assert!(
        message.contains("HTTP 404 for the repository itself")
            && message.contains("pull-requests: read"),
        "{message}"
    );
}

/// On GitLab the hint names the read_api token; a readable project keeps
/// the run's answer: the changes are gone, the file is written empty.
#[test]
fn every_change_unknown_on_gitlab_asks_the_project() {
    for (status, written_ok) in [(403, false), (200, true)] {
        let ws = workspace();
        write_record(ws.path(), UUID, &[change("gitlab", 7)]);
        let forge = Stand::new();
        forge.mount(
            Mock::given(method("GET"))
                .and(path("/api/v4/projects/42/merge_requests/7"))
                .respond_with(ResponseTemplate::new(404)),
        );
        forge.mount(
            Mock::given(method("GET"))
                .and(path("/api/v4/projects/42"))
                .and(header("job-token", "job-tok"))
                .and(header_regex("user-agent", r"^opentide/\S+$"))
                .respond_with(ResponseTemplate::new(status).set_body_json(json!({"id": 42})))
                .expect(1),
        );
        let api = format!("{}/api/v4", forge.server.uri());
        let report = ask(
            ws.path(),
            Some("gitlab"),
            &[
                ("CI_API_V4_URL", api.as_str()),
                ("CI_PROJECT_ID", "42"),
                ("CI_JOB_TOKEN", "job-tok"),
                ("OPENTIDE_DEFAULT_BRANCH", "main"),
            ],
        );
        forge.verify();
        if written_ok {
            assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
            assert_eq!(written(ws.path()), json!({"gitlab": {}}));
        } else {
            let message = assert_no_file(&report, ws.path());
            assert!(message.contains("OPENTIDE_FORGE_TOKEN"), "{message}");
        }
    }
}

/// Ctrl-C while the last answer comes in: the answers are not written.
#[test]
fn ctrl_c_after_the_last_answer_writes_no_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/41",
        ("authorization", "Bearer gh-token"),
        &github_pr(41, "closed", false, "main"),
    );
    // Asked before the run, before the change, and before the write.
    let calls = std::sync::atomic::AtomicUsize::new(0);
    let interrupted = || calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= 2;

    let api = forge.server.uri();
    let report = ask_with(
        ws.path(),
        Some("github"),
        &github_env(&api),
        OUTPUT,
        &interrupted,
        Duration::from_secs(300),
    );

    assert_eq!(forge.requests().len(), 1);
    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("before the answers were written"),
        "{message}"
    );
}

/// The command line, Ctrl-C already pressed: it exits 130, asks nothing,
/// and removes the earlier answer so the cleanup cannot read it.
#[test]
fn the_command_line_interrupted_removes_the_stale_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    write_stale(ws.path());
    let interrupt = opentide_cli::app::Interrupt::default();
    interrupt.request();
    let ran = Cli::at(ws.path())
        .env("HOME", ws.path().display().to_string())
        .interrupt(&interrupt)
        .run(&[
            "deploy",
            "change-states",
            "--forge",
            "github",
            "--output",
            OUTPUT,
        ]);

    assert_eq!(ran.code, 130, "{}", ran.stderr);
    assert!(!ws.path().join(OUTPUT).exists());
}

/// The command's code and message.
fn failure(report: &Report) -> (&str, &str) {
    let failure = report.outcome.failure.as_ref().unwrap();
    (failure.code.as_str(), failure.message.as_str())
}

/// `--forge` names one of three forges: another is refused by name, and no
/// file is written.
#[test]
fn an_unknown_forge_is_refused_by_name() {
    let ws = workspace();
    let report = ask(ws.path(), Some("bitbucket"), &[]);
    assert_eq!(
        failure(&report),
        (
            "change_forge_unknown",
            "--forge bitbucket: not github, gitlab or azure"
        )
    );
    assert!(!ws.path().join(OUTPUT).exists());
}

/// A failed run removes the earlier answer; when what is at `--output` does
/// not read, it says so too and leaves it.
#[test]
fn a_failed_run_says_when_the_output_cannot_be_read() {
    let ws = workspace();
    std::fs::create_dir_all(ws.path().join(OUTPUT).join("held")).unwrap();
    let report = ask(ws.path(), Some("bitbucket"), &[]);
    let (_, message) = failure(&report);
    assert!(
        message.starts_with("--forge bitbucket: not github, gitlab or azure; ")
            && message.contains("change-states.json could not be read ("),
        "{message}"
    );
    assert!(ws.path().join(OUTPUT).join("held").is_dir());
}

/// The file is written beside `--output` and renamed over it: a rename that
/// fails is reported, and the partial file is removed.
#[test]
fn an_output_that_cannot_be_replaced_leaves_no_partial_file() {
    let ws = workspace();
    std::fs::create_dir_all(ws.path().join(OUTPUT).join("held")).unwrap();
    let report = ask(ws.path(), Some("github"), &[]);
    let (code, message) = failure(&report);
    assert_eq!(code, "change_states_unanswered");
    assert!(
        message.contains("change-states.json could not be written ("),
        "{message}"
    );
    let left: Vec<_> = std::fs::read_dir(ws.path().join("out"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert_eq!(left, ["change-states.json"]);
}

/// Records that cannot be listed are not "no change to ask about": the run
/// fails.
#[test]
fn a_records_folder_that_cannot_be_listed_writes_no_file() {
    let ws = workspace();
    std::fs::create_dir_all(ws.path().join(".opentide/inflight")).unwrap();
    std::fs::write(ws.path().join(".opentide/inflight/deployment"), "x").unwrap();
    write_stale(ws.path());
    let report = ask(ws.path(), Some("github"), &[]);
    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("deployment could not be read ("),
        "{message}"
    );
}

/// Ctrl-C between two questions: no further request is sent and no file is
/// written.
#[test]
fn ctrl_c_between_two_changes_asks_no_more() {
    let ws = workspace();
    write_record(
        ws.path(),
        UUID,
        &[change("github", 41), change("github", 42)],
    );
    let forge = Stand::new();
    forge.answer(
        "/repos/acme/detections/pulls/41",
        ("authorization", "Bearer gh-token"),
        &github_pr(41, "closed", false, "main"),
    );
    // Asked before the run, then before each change.
    let calls = std::sync::atomic::AtomicUsize::new(0);
    let interrupted = || calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= 2;

    let api = forge.server.uri();
    let report = ask_with(
        ws.path(),
        Some("github"),
        &github_env(&api),
        OUTPUT,
        &interrupted,
        Duration::from_secs(300),
    );

    assert_eq!(forge.requests().len(), 1);
    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("interrupted before every change was asked"),
        "{message}"
    );
}

/// The check of the repository, asked when every change is unknown, stops at
/// the time limit too.
#[test]
fn a_repository_that_does_not_answer_in_time_writes_no_file() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    let forge = Stand::new();
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections/pulls/41"))
            .respond_with(ResponseTemplate::new(404)),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path("/repos/acme/detections"))
            .respond_with(ResponseTemplate::new(200).set_delay(Duration::from_secs(5))),
    );

    let api = forge.server.uri();
    let report = ask_with(
        ws.path(),
        Some("github"),
        &github_env(&api),
        OUTPUT,
        &|| false,
        Duration::from_secs(1),
    );

    let message = assert_no_file(&report, ws.path());
    assert!(
        message.contains("not done answering after 1 seconds"),
        "{message}"
    );
}

/// On Azure DevOps a repository the token may not read is said in Azure's
/// words.
#[test]
fn every_change_unknown_on_azure_names_the_build_services_access() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("azure", 12)]);
    let forge = Stand::new();
    let repository = format!("/org/project/_apis/git/repositories/{REPOSITORY_ID}");
    forge.mount(
        Mock::given(method("GET"))
            .and(path(format!("{repository}/pullrequests/12")))
            .respond_with(ResponseTemplate::new(404)),
    );
    forge.mount(
        Mock::given(method("GET"))
            .and(path(repository))
            .respond_with(ResponseTemplate::new(401))
            .expect(1),
    );

    let collection = format!("{}/org/", forge.server.uri());
    let report = ask(
        ws.path(),
        Some("azure"),
        &[
            ("SYSTEM_COLLECTIONURI", &collection),
            ("SYSTEM_TEAMPROJECT", "project"),
            ("BUILD_REPOSITORY_ID", REPOSITORY_ID),
            ("SYSTEM_ACCESSTOKEN", "az-tok"),
            ("OPENTIDE_DEFAULT_BRANCH", "main"),
        ],
    );

    forge.verify();
    let message = assert_no_file(&report, ws.path());
    assert!(
        message.ends_with(
            "HTTP 401 for the repository itself: the token may not read it; the build service \
             account needs read access to the repository"
        ),
        "{message}"
    );
}

/// A request made from a thread that drives async work is refused by the
/// runtime: an error, never an empty answer.
#[test]
fn a_question_the_runtime_refuses_says_the_request_stopped() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    let forge = Stand::new();
    let api = forge.server.uri();

    let report = opentide_connectors::runtime::block_on(async {
        ask(ws.path(), Some("github"), &github_env(&api))
    })
    .unwrap();

    assert!(forge.requests().is_empty());
    let message = assert_no_file(&report, ws.path());
    assert_eq!(
        message,
        "the request for github change 41 stopped unexpectedly"
    );
}

/// GitLab's project id is a number; anything else is refused before the
/// token is sent.
#[test]
fn a_gitlab_project_that_is_no_id_sends_no_request() {
    let ws = workspace();
    write_record(ws.path(), UUID, &[change("gitlab", 7)]);
    let forge = Stand::new();
    let api = format!("{}/api/v4", forge.server.uri());
    let report = ask(
        ws.path(),
        Some("gitlab"),
        &[
            ("CI_API_V4_URL", api.as_str()),
            ("CI_PROJECT_ID", "acme/detections"),
            ("CI_JOB_TOKEN", "job-tok"),
        ],
    );

    assert!(forge.requests().is_empty());
    let message = assert_no_file(&report, ws.path());
    assert_eq!(
        message,
        "CI_PROJECT_ID is \"acme/detections\", not a project id"
    );
}

/// A forge on another machine is asked through `--proxy`.
#[test]
fn a_forge_elsewhere_is_asked_through_the_proxy() {
    use std::io::{BufRead as _, Write as _};

    let ws = workspace();
    write_record(ws.path(), UUID, &[change("github", 41)]);
    // A proxy that notes what it is asked to reach, and refuses it.
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let proxy = format!("http://{}", listener.local_addr().unwrap());
    let (seen, asked) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let mut line = String::new();
            std::io::BufReader::new(&stream)
                .read_line(&mut line)
                .unwrap();
            let _ = seen.send(line);
            let _ = stream.write_all(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n");
        }
    });
    let env = Env::from_pairs(
        github_env("https://forge.example.invalid")
            .map(|(name, value)| (name.to_owned(), value.to_owned())),
    );

    let report = report(
        &Args {
            forge: Some("github".to_owned()),
            output: OUTPUT.to_owned(),
        },
        &Context {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: Some(&proxy),
            interrupted: &|| false,
            time_limit: Duration::from_secs(1),
        },
    );

    assert_eq!(
        asked.recv_timeout(Duration::from_secs(1)).ok().as_deref(),
        Some("CONNECT forge.example.invalid:443 HTTP/1.1\r\n")
    );
    assert_no_file(&report, ws.path());
}
