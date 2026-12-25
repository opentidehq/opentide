//! `setup ci --drift` (#drift): the nightly drift pipeline each
//! provider gets, and, on GitLab, that a scheduled pipeline runs the drift
//! job alone, never a deploy.

// Most of these tests run the generated shell (sh, bash, git, jq).
#![cfg(unix)]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

#[path = "../../testdata/git.rs"]
mod git;

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{
    DRIFT_MARKER, DriftOptions, DriftStrategy, Options, Provider, drift, drift_options, drift_run,
    records_drift_strategy_all, render, render_drift, validate_cron,
};

fn options(provider: Provider, drift: bool) -> Options {
    let mut credentials = IndexMap::new();
    credentials.insert(
        "sentinel".to_owned(),
        vec!["AZURE_CLIENT_SECRET".to_owned()],
    );
    Options {
        provider,
        platforms: vec!["sentinel".into()],
        staging: true,
        inflight: true,
        sharing: true,
        lint_changed: false,
        explorer_pages: false,
        python_version: "3.12".into(),
        opentide_version: "1.0.0".into(),
        default_branch: "main".into(),
        docs_output: "docs".into(),
        rules_folder: "objects/rules".into(),
        credentials,
        sharing_credentials: Vec::new(),
        variable_groups: Vec::new(),
        app_token: false,
        prune: true,
        drift,
        drift_options: DriftOptions::default(),
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        backtest: false,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: Vec::new(),
        user_region: None,
    }
}

fn data(text: &str) -> Json {
    let document = opentide_schema::node::load(text).unwrap_or_else(|error| {
        panic!("not YAML: {error:?}\n{text}");
    });
    Json::from_node(document.root_node().unwrap())
}

#[test]
fn github_and_azure_get_a_scheduled_pipeline_of_their_own() {
    for (provider, path) in [
        (Provider::GitHub, ".github/workflows/opentide-drift.yml"),
        (Provider::Azure, "opentide-drift.yml"),
    ] {
        let (written, text) = render_drift(&options(provider, true)).unwrap().unwrap();
        assert_eq!(written, path);
        assert!(drift(&text), "{text}");
        assert!(
            text.contains("opentide --json drift \"$@\" --format markdown"),
            "{text}"
        );
        assert!(text.contains("AZURE_CLIENT_SECRET"), "{text}");
        let document = data(&text);
        match provider {
            Provider::GitHub => {
                let on = document.get("on").unwrap();
                assert!(on.get("schedule").is_some(), "{text}");
                assert!(
                    on.get("push").is_none() && on.get("pull_request").is_none(),
                    "{text}"
                );
                let job = document.get("jobs").unwrap().get("drift").unwrap();
                assert_eq!(
                    job.get("environment").and_then(Json::as_str),
                    Some("production")
                );
                assert_eq!(
                    document
                        .get("permissions")
                        .unwrap()
                        .get("issues")
                        .and_then(Json::as_str),
                    Some("write")
                );
            }
            _ => {
                assert_eq!(document.get("trigger").and_then(Json::as_str), Some("none"));
                assert_eq!(document.get("pr").and_then(Json::as_str), Some("none"));
                assert!(document.get("schedules").is_some(), "{text}");
            }
        }
        // The main pipeline records the flag, so a regenerate keeps it.
        assert!(drift(&render(&options(provider, true)).unwrap()));
    }
}

#[test]
fn without_drift_nothing_changes() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        assert!(render_drift(&options(provider, false)).unwrap().is_none());
        let text = render(&options(provider, false)).unwrap();
        assert!(!text.contains("drift"), "{text}");
    }
    // GitLab keeps its job in the main pipeline.
    assert!(
        render_drift(&options(Provider::GitLab, true))
            .unwrap()
            .is_none()
    );
}

/// The rule every GitLab job but drift and the staging cleanup leads with,
/// with `--drift` and the staging job: a schedule, or a pipeline run by hand
/// for either, never runs it.
const NEVER: &str = "$CI_PIPELINE_SOURCE == \"schedule\" || $OPENTIDE_DRIFT == \"true\" || $OPENTIDE_STAGING_CLEANUP == \"true\"";

#[test]
fn a_gitlab_schedule_runs_the_drift_job_alone() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let schedule_never = |rules: &Json| {
        rules.as_array().unwrap().first().is_some_and(|rule| {
            rule.get("if").and_then(Json::as_str) == Some(NEVER)
                && rule.get("when").and_then(Json::as_str) == Some("never")
        })
    };
    let jobs: Vec<(&String, &Json)> = document
        .as_object()
        .unwrap()
        .iter()
        .filter(|(_, value)| value.get("stage").is_some())
        .collect();
    assert!(
        jobs.iter()
            .any(|(name, _)| name.as_str() == "deploy_production")
    );
    for (name, job) in &jobs {
        let rules = job
            .get("rules")
            .unwrap_or_else(|| panic!("{name} has no rules"));
        if name.as_str() == "staging_cleanup" {
            continue;
        }
        if name.as_str() == "drift" {
            let only = rules.as_array().unwrap();
            assert_eq!(only.len(), 1);
            assert_eq!(
                only[0].get("if").and_then(Json::as_str),
                Some(
                    "($CI_PIPELINE_SOURCE == \"schedule\" || $CI_PIPELINE_SOURCE == \"web\") && \
                     $OPENTIDE_DRIFT == \"true\" && $CI_COMMIT_BRANCH == $CI_DEFAULT_BRANCH"
                )
            );
        } else {
            assert!(
                schedule_never(rules),
                "{name} runs in a scheduled pipeline:\n{text}"
            );
        }
    }
    let script = document.get("drift").unwrap().get("script").unwrap();
    let script = script.as_array().unwrap()[0].as_str().unwrap();
    let run = drift_run(&options(Provider::GitLab, true));
    assert!(script.starts_with(&run), "{script}");
    assert!(script.contains("OPENTIDE_DRIFT_TOKEN"), "{script}");
    assert!(script.trim_end().ends_with("exit \"$code\""), "{script}");
    // The workflow admits a drift schedule and a drift pipeline run by hand
    // on the default branch first, and starts nothing for another schedule.
    let workflow = document.get("workflow").unwrap().get("rules").unwrap();
    let workflow = workflow.as_array().unwrap();
    assert_eq!(
        workflow[0].get("if").and_then(Json::as_str),
        Some(
            "($CI_PIPELINE_SOURCE == \"schedule\" || $CI_PIPELINE_SOURCE == \"web\") && \
             $OPENTIDE_DRIFT == \"true\" && $CI_COMMIT_BRANCH == $CI_DEFAULT_BRANCH"
        )
    );
    // Then the staging cleanup's schedule, and any other schedule never.
    assert_eq!(
        workflow[1].get("if").and_then(Json::as_str),
        Some(
            "($CI_PIPELINE_SOURCE == \"schedule\" || $CI_PIPELINE_SOURCE == \"web\") && \
             $OPENTIDE_STAGING_CLEANUP == \"true\" && $CI_COMMIT_BRANCH == $CI_DEFAULT_BRANCH"
        )
    );
    assert_eq!(
        workflow[2].get("if").and_then(Json::as_str),
        Some("$CI_PIPELINE_SOURCE == \"schedule\"")
    );
    assert_eq!(
        workflow[2].get("when").and_then(Json::as_str),
        Some("never")
    );
}

fn github_step<'a>(document: &'a Json, name: &str) -> &'a Json {
    document
        .get("jobs")
        .and_then(|jobs| jobs.get("drift"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .find(|step| step.get("name").and_then(Json::as_str) == Some(name))
        .unwrap_or_else(|| panic!("no step {name}"))
}

/// The issue step runs for drift only when the comparison finished and wrote
/// its report (exit 1, a report), and closes the issue only for `passed`:
/// never for `skipped`, where nothing was compared.
#[test]
fn the_github_issue_is_opened_by_a_finished_comparison_and_closed_only_by_passed() {
    let (_, text) = render_drift(&options(Provider::GitHub, true))
        .unwrap()
        .unwrap();
    let document = data(&text);
    let step = github_step(&document, "Open, update or close the drift issue");
    assert_eq!(
        step.get("if").and_then(Json::as_str),
        Some(
            "${{ (steps.drift.outputs.exit_code == '1' && steps.drift.outputs.report == 'true') \
             || (steps.drift.outputs.exit_code == '0' && steps.drift.outputs.status == 'passed') }}"
        )
    );
    // The status is read from the command's own envelope.
    let compare = github_step(&document, "Compare the tenants with the repository")
        .get("run")
        .and_then(Json::as_str)
        .unwrap();
    assert!(
        compare.contains("jq -r '.status // empty' opentide-reports/drift.json"),
        "{compare}"
    );
    assert!(
        compare.contains("echo \"report=true\" >> \"$GITHUB_OUTPUT\""),
        "{compare}"
    );
    // Exit 2 fails the job, and so does exit 1 with no report.
    assert!(
        compare.contains("if [ \"$code\" -ge 2 ]; then exit \"$code\"; fi"),
        "{compare}"
    );
    assert!(
        compare.contains("if [ \"$code\" -eq 1 ] && [ ! -f \"opentide-reports/drift.md\" ]; then"),
        "{compare}"
    );
    // The close is the exit-0 branch of the issue step; drift is exit 1.
    let issue = step.get("run").and_then(Json::as_str).unwrap();
    assert!(
        issue.contains("if [ \"$DRIFT_EXIT\" = 1 ]; then"),
        "{issue}"
    );
    assert!(issue.contains("gh issue close"), "{issue}");
}

/// The GitLab issue script returns before it touches the issue unless the
/// comparison finished (exit 1 with its report) or passed (exit 0 and status
/// `passed`).
#[test]
fn the_gitlab_issue_script_leaves_the_issue_alone_for_a_skipped_or_broken_run() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let script = data(&text)
        .get("drift")
        .and_then(|job| job.get("script"))
        .and_then(Json::as_array)
        .and_then(|script| script.first())
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    for line in [
        "json.load(document).get(\"status\")",
        "if exit_code == \"1\" and not os.path.exists(\"opentide-reports/drift.md\"):",
        "if exit_code == \"0\" and status != \"passed\":",
        "    raise SystemExit(0)",
    ] {
        assert!(script.contains(line), "{line}\n{script}");
    }
    // Both guards come before the first call of the issues API.
    let guard = script.find("status != \"passed\"").unwrap();
    assert!(guard < script.find("call(\"GET\"").unwrap(), "{script}");
}

/// The job runs in the production environment, so variables scoped to it
/// reach it, and joins the deploy's resource group, so it never reads a
/// tenant halfway through a write (RFC 0024 section 10.1).
#[test]
fn the_gitlab_drift_job_reads_the_production_environment_after_any_deploy() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let job = data(&text);
    let job = job.get("drift").unwrap();
    let environment = job.get("environment").unwrap();
    assert_eq!(
        environment.get("name").and_then(Json::as_str),
        Some("production")
    );
    // `access`: the job reads the environment, and records no deployment.
    assert_eq!(
        environment.get("action").and_then(Json::as_str),
        Some("access")
    );
    assert_eq!(
        job.get("resource_group").and_then(Json::as_str),
        Some("opentide-production")
    );
}

#[test]
fn azure_fails_a_run_that_could_not_compare_and_says_why() {
    let (_, text) = render_drift(&options(Provider::Azure, true))
        .unwrap()
        .unwrap();
    for line in [
        "if [ \"$code\" -eq 1 ] && [ -f \"opentide-reports/drift.md\" ]; then",
        "elif [ \"$code\" -ne 0 ]; then",
        "opentide drift could not compare the tenants (exit $code)",
        "exit \"$code\"",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
}

/// The production deploy is in no concurrency group, so drift asks the
/// Actions API for a queued or running run of the generated deploy workflow on
/// the default branch and waits for it, failing at a timeout.
#[test]
fn the_github_drift_job_waits_for_a_deploy_before_it_reads_a_tenant() {
    let (_, text) = render_drift(&options(Provider::GitHub, true))
        .unwrap()
        .unwrap();
    let document = data(&text);
    assert_eq!(
        document
            .get("permissions")
            .and_then(|permissions| permissions.get("actions"))
            .and_then(Json::as_str),
        Some("read")
    );
    let steps = document
        .get("jobs")
        .and_then(|jobs| jobs.get("drift"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    let position = |name: &str| {
        steps
            .iter()
            .position(|step| step.get("name").and_then(Json::as_str) == Some(name))
            .unwrap_or_else(|| panic!("no step {name}"))
    };
    assert!(
        position("Wait for a deploy in progress")
            < position("Compare the tenants with the repository")
    );
    let wait = steps[position("Wait for a deploy in progress")]
        .get("run")
        .and_then(Json::as_str)
        .unwrap();
    for line in [
        "for state in in_progress queued waiting requested pending; do",
        "gh api -X GET \"repos/$GITHUB_REPOSITORY/actions/workflows/opentide.yml/runs\" -f status=\"$state\" -F per_page=100",
        "gh api -X GET \"repos/$GITHUB_REPOSITORY/actions/runs/$run_id/jobs\" -F per_page=100",
        "deadline=$(( $(date +%s) + 1800 ))",
        "if [ \"$(date +%s)\" -ge \"$deadline\" ]; then",
        "A deploy job of opentide.yml was still queued or running after 1800 seconds",
        "sleep 30",
    ] {
        assert!(wait.contains(line), "{line}\n{wait}");
    }
    // The timeout message is followed by the failure.
    let message = wait.find("was still queued or running").unwrap();
    assert!(
        wait.get(message..).unwrap_or_default().contains("exit 1"),
        "{wait}"
    );
    let env = steps[position("Wait for a deploy in progress")]
        .get("env")
        .unwrap();
    assert_eq!(env.get("BRANCH").and_then(Json::as_str), Some("main"));
}

/// Every provider's run reads the production tenants unless told otherwise,
/// and passes a platform and a tenant, as one quoted argument each.
#[test]
fn the_drift_run_compares_release_tenants_by_default_and_quotes_what_narrows_it() {
    let run = drift_run(&options(Provider::GitHub, true));
    for line in [
        "set -- --strategy RELEASE\n",
        "  for platform in $OPENTIDE_DRIFT_PLATFORM; do",
        "    case \"$platform\" in *[!abcdefghijklmnopqrstuvwxyz0123456789_]*) echo \"not a platform id: $platform\" >&2; exit 2 ;; esac",
        "if [ -n \"${OPENTIDE_DRIFT_TENANT:-}\" ]; then set -- \"$@\" --tenant \"$OPENTIDE_DRIFT_TENANT\"; fi",
        "opentide --json drift \"$@\" --format markdown --output opentide-reports/drift.md > opentide-reports/drift.json",
    ] {
        assert!(run.contains(line), "{line}\n{run}");
    }
}

/// A manual GitHub run takes the strategy, the platform and the tenant as
/// inputs, which reach the script as environment variables, and runs only on
/// the default branch.
#[test]
fn the_github_drift_job_takes_inputs_and_runs_on_the_default_branch_only() {
    let (_, text) = render_drift(&options(Provider::GitHub, true))
        .unwrap()
        .unwrap();
    let document = data(&text);
    let inputs = document
        .get("on")
        .and_then(|on| on.get("workflow_dispatch"))
        .and_then(|dispatch| dispatch.get("inputs"))
        .unwrap();
    assert!(
        inputs.get("strategy").is_none(),
        "the strategy is fixed at generation"
    );
    assert!(inputs.get("platform").is_some() && inputs.get("tenant").is_some());
    let job = document
        .get("jobs")
        .and_then(|jobs| jobs.get("drift"))
        .unwrap();
    assert_eq!(
        job.get("if").and_then(Json::as_str),
        Some(
            "${{ github.ref == format('refs/heads/{0}', github.event.repository.default_branch) }}"
        )
    );
    let step = github_step(&document, "Compare the tenants with the repository");
    let env = step.get("env").unwrap();
    for (name, input) in [
        ("OPENTIDE_DRIFT_PLATFORM", "platform"),
        ("OPENTIDE_DRIFT_TENANT", "tenant"),
    ] {
        assert_eq!(
            env.get(name).and_then(Json::as_str),
            Some(format!("${{{{ inputs.{input} }}}}").as_str())
        );
    }
    // No input is interpolated into the script's text.
    let run = step.get("run").and_then(Json::as_str).unwrap();
    assert!(!run.contains("${{"), "{run}");
}

/// The Azure run is a deployment job on the production environment, so an
/// Exclusive Lock check on it makes the run wait for a deploy in progress.
#[test]
fn the_azure_drift_run_is_a_deployment_job_on_production() {
    let (_, text) = render_drift(&options(Provider::Azure, true))
        .unwrap()
        .unwrap();
    let document = data(&text);
    let job = document
        .get("jobs")
        .and_then(Json::as_array)
        .and_then(|jobs| jobs.first())
        .unwrap();
    assert_eq!(job.get("deployment").and_then(Json::as_str), Some("drift"));
    assert_eq!(
        job.get("environment").and_then(Json::as_str),
        Some("production")
    );
    let steps = job
        .get("strategy")
        .and_then(|s| s.get("runOnce"))
        .and_then(|s| s.get("deploy"))
        .and_then(|s| s.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(
        steps[0].get("checkout").and_then(Json::as_str),
        Some("self")
    );
    let script = steps
        .iter()
        .find_map(|step| {
            step.get("script")
                .and_then(Json::as_str)
                .filter(|s| s.contains("opentide --json drift"))
        })
        .unwrap();
    assert!(script.contains("set -- --strategy RELEASE\n"), "{script}");
    assert!(
        steps
            .iter()
            .any(|step| step.get("task").and_then(Json::as_str) == Some("PublishBuildArtifacts@1"))
    );
}

// ---- the drift options (#3591) ----

fn with(provider: Provider, change: impl FnOnce(&mut DriftOptions)) -> Options {
    let mut options = options(provider, true);
    change(&mut options.drift_options);
    options
}

/// The pipeline file the options write, drift file or main pipeline.
fn text_of(options: &Options) -> String {
    match render_drift(options).unwrap() {
        Some((_, text)) => text,
        None => render(options).unwrap(),
    }
}

/// Runs `script` under `sh` in an empty directory, with an `opentide` on the
/// path that records its arguments, one line per call, and exits with the
/// status in `$STUB_EXIT` (0 for a command other than `drift`).
fn run_with_stub(script: &str, env: &[(&str, &str)]) -> String {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    let stub = bin.join("opentide");
    std::fs::write(
        &stub,
        "#!/bin/sh\necho \"$*\" >> calls.log\ncase \"$*\" in *' drift '*) exit \"${STUB_EXIT:-0}\" ;; esac\n",
    )
    .unwrap();
    std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    let mut command = std::process::Command::new("sh");
    command
        .current_dir(dir.path())
        .env("PATH", path)
        .env_remove("OPENTIDE_DRIFT_STRATEGY")
        .env_remove("OPENTIDE_DRIFT_PLATFORM")
        .env_remove("OPENTIDE_DRIFT_TENANT")
        .arg("-c")
        .arg(format!("set -e\n{script}\n"));
    for (name, value) in env {
        command.env(name, value);
    }
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::read_to_string(dir.path().join("calls.log")).unwrap_or_default()
}

#[test]
fn the_scope_the_job_runs_is_the_one_the_options_name() {
    let run = |options: &Options, env: &[(&str, &str)]| run_with_stub(&drift_run(options), env);
    let plain = options(Provider::GitHub, true);
    assert_eq!(
        run(&plain, &[]),
        "--json drift --strategy RELEASE --format markdown --output opentide-reports/drift.md\n"
    );
    // The staging tenants hold inflight shards, which the run prunes first;
    // the strategy is fixed at generation, and no variable changes it.
    let preview = with(Provider::GitHub, |drift| {
        drift.strategy = DriftStrategy::Preview;
    });
    assert_eq!(
        run(&preview, &[]),
        "generate inflight prune\n--json drift --strategy PREVIEW --format markdown --output opentide-reports/drift.md\n"
    );
    assert_eq!(
        run(&preview, &[("OPENTIDE_DRIFT_STRATEGY", "RELEASE")]),
        "generate inflight prune\n--json drift --strategy PREVIEW --format markdown --output opentide-reports/drift.md\n"
    );
    // The platforms of the options, one flag each; a manual platform replaces them.
    let platforms = with(Provider::GitHub, |drift| {
        drift.platforms = vec!["sentinel".into(), "splunk".into()];
    });
    assert_eq!(
        run(&platforms, &[("OPENTIDE_DRIFT_TENANT", "prod one")]),
        "--json drift --strategy RELEASE --platform sentinel --platform splunk --tenant prod one --format markdown --output opentide-reports/drift.md\n"
    );
    assert_eq!(
        run(&platforms, &[("OPENTIDE_DRIFT_PLATFORM", "elastic")]),
        "--json drift --strategy RELEASE --platform elastic --format markdown --output opentide-reports/drift.md\n"
    );
}

#[test]
fn a_schedule_is_a_cron_the_providers_read() {
    for valid in [
        "17 3 * * *",
        "0 */6 * * *",
        "5,35 0-5 1,15 * MON-FRI",
        "0 4 1 jan,JUL sun",
        "59 23 31 12 6",
        "  30   2 * *   1  ",
    ] {
        assert!(validate_cron(valid).is_ok(), "{valid}");
    }
    assert_eq!(validate_cron("  30   2 * *   1  ").unwrap(), "30 2 * * 1");
    for (invalid, reason) in [
        ("", "not 0"),
        ("* * * *", "not 4"),
        ("* * * * * *", "not 6"),
        ("60 * * * *", "minute field has `60`"),
        ("* 24 * * *", "hour field has `24`"),
        ("* * 0 * *", "day of month field has `0`"),
        ("* * 32 * *", "day of month field has `32`"),
        ("* * * 13 *", "month field has `13`"),
        ("* * * * 7", "day of week field has `7`"),
        ("5-1 * * * *", "minute field has `5-1`"),
        ("*/0 * * * *", "step `0`"),
        ("*/60 * * * *", "step `60`"),
        ("*/x * * * *", "step `x`"),
        ("a * * * *", "minute field has `a`"),
        ("1,,2 * * * *", "minute field has ``"),
        ("* * * foo *", "month field has `foo`"),
        ("@daily * * * *", "minute field has `@daily`"),
        ("0 0 ? * *", "day of month field has `?`"),
        ("1-2-3 * * * *", "minute field has `1-2-3`"),
        ("0 0 * * *'; rm -rf /", "not 8"),
    ] {
        let error = validate_cron(invalid).unwrap_err();
        assert!(error.contains(reason), "{invalid:?}: {error}");
    }
}

#[test]
fn every_option_is_recorded_and_read_back_from_the_header() {
    let all = |provider| {
        with(provider, |drift| {
            drift.strategy = DriftStrategy::Preview;
            drift.platforms = vec!["sentinel".into(), "splunk".into()];
            drift.schedule = "0 4 * * 1".into();
            drift.issue = false;
            drift.fix_pr = true;
        })
    };
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let options = all(provider);
        let text = text_of(&options);
        let first = text.lines().next().unwrap();
        assert!(
            first.ends_with(
                "`opentide setup ci {} --drift --drift-strategy PREVIEW --drift-platform sentinel --drift-platform splunk --drift-schedule '0 4 * * 1' --no-drift-issue --drift-fix-pr`"
                    .replace("{}", provider.name())
                    .as_str()
            ),
            "{first}"
        );
        assert_eq!(drift_options(&text), options.drift_options, "{first}");
        assert!(drift(&text));
    }
    // What is the default is not recorded: the line stays what `--drift`
    // alone writes.
    let text = text_of(&options(Provider::GitHub, true));
    assert!(
        text.lines()
            .next()
            .unwrap()
            .ends_with("setup ci github --drift`"),
        "{text}"
    );
    assert_eq!(drift_options(&text), DriftOptions::default());
    // One option at a time, each read back alone.
    for change in [
        (|drift: &mut DriftOptions| drift.strategy = DriftStrategy::Preview) as fn(&mut _),
        |drift| drift.platforms = vec!["elastic".into()],
        |drift| drift.schedule = "*/15 * * * *".into(),
        |drift| drift.issue = false,
        |drift| drift.fix_pr = true,
    ] {
        let mut expected = DriftOptions::default();
        change(&mut expected);
        let options = with(Provider::GitHub, change);
        assert_eq!(drift_options(&text_of(&options)), expected);
    }
}

#[test]
fn a_header_value_that_is_no_longer_valid_is_left_out() {
    let read = |line: &str| {
        drift_options(&format!(
            "# Generated by opentide — regenerate with `opentide setup ci github --drift {line}`\n"
        ))
    };
    let defaults = DriftOptions::default();
    assert_eq!(read("--drift-strategy preview"), defaults);
    assert_eq!(read("--drift-strategy"), defaults);
    assert_eq!(read("--drift-platform 'bad name'"), defaults);
    assert_eq!(read("--drift-platform"), defaults);
    assert_eq!(read("--drift-schedule '61 * * * *'"), defaults);
    assert_eq!(read("--drift-schedule"), defaults);
    assert_eq!(
        read("--drift-platform sentinel --drift-platform sentinel").platforms,
        ["sentinel"]
    );
    // Only the first line is the header's, and a file without backticks has none.
    assert_eq!(drift_options("# no flags\n# `--drift-fix-pr`\n"), defaults);
    assert_eq!(drift_options("name: x\n"), defaults);
}

#[test]
fn the_schedule_is_written_where_each_provider_keeps_it() {
    let github = text_of(&with(Provider::GitHub, |drift| {
        drift.schedule = "0 4 * * 1".into();
    }));
    assert!(github.contains("- cron: \"0 4 * * 1\""), "{github}");
    assert!(!github.contains("17 3"), "{github}");
    let azure = text_of(&with(Provider::Azure, |drift| {
        drift.schedule = "0 4 * * 1".into();
    }));
    assert!(azure.contains("- cron: \"0 4 * * 1\""), "{azure}");
    // GitLab keeps it in the pipeline schedule: the file says which.
    let gitlab = text_of(&with(Provider::GitLab, |drift| {
        drift.schedule = "0 4 * * 1".into();
    }));
    assert!(
        gitlab.contains("with the cron '0 4 * * 1' (UTC)"),
        "{gitlab}"
    );
    assert!(!gitlab.contains("- cron:"), "{gitlab}");
}

#[test]
fn the_platforms_limit_the_credentials_the_job_maps() {
    let mut credentials = IndexMap::new();
    credentials.insert("sentinel".to_owned(), vec!["SENTINEL_SECRET".to_owned()]);
    credentials.insert("splunk".to_owned(), vec!["SPLUNK_TOKEN".to_owned()]);
    for provider in [Provider::GitHub, Provider::Azure] {
        let mut options = options(provider, true);
        options.platforms = vec!["sentinel".into(), "splunk".into()];
        options.credentials = credentials.clone();
        let every = text_of(&options);
        assert!(
            every.contains("SENTINEL_SECRET") && every.contains("SPLUNK_TOKEN"),
            "{every}"
        );
        options.drift_options.platforms = vec!["splunk".into()];
        let one = text_of(&options);
        assert!(one.contains("SPLUNK_TOKEN"), "{one}");
        assert!(!one.contains("SENTINEL_SECRET"), "{one}");
        assert!(one.contains("for platform in splunk; do"), "{one}");
        // The deploy pipeline maps them all still.
        assert!(render(&options).unwrap().contains("SENTINEL_SECRET"));
    }
}

/// The strategy is fixed at generation: the job's environment and lock follow
/// it, so there is no input, parameter or variable to change it.
#[test]
fn the_strategy_is_fixed_at_generation_and_no_input_changes_it() {
    for strategy in [DriftStrategy::Release, DriftStrategy::Preview] {
        let github = text_of(&with(Provider::GitHub, |drift| drift.strategy = strategy));
        let inputs = data(&github)
            .get("on")
            .unwrap()
            .get("workflow_dispatch")
            .unwrap()
            .get("inputs")
            .unwrap()
            .clone();
        assert!(inputs.get("strategy").is_none(), "{github}");
        assert!(inputs.get("platform").is_some() && inputs.get("tenant").is_some());
        for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
            let text = text_of(&with(provider, |drift| drift.strategy = strategy));
            assert!(!text.contains("OPENTIDE_DRIFT_STRATEGY"), "{text}");
            assert!(
                text.contains(&format!("set -- --strategy {}\n", strategy.name())),
                "{text}"
            );
        }
    }
}

/// One job holds one environment's credentials and one deploy lock: GitHub and
/// Azure take the environment of the strategy, and GitHub waits for deploys on
/// the default branch in `RELEASE` scope and on any branch in `PREVIEW` scope.
#[test]
fn github_and_azure_take_the_environment_of_the_strategy() {
    for (strategy, site) in [
        (DriftStrategy::Release, "production"),
        (DriftStrategy::Preview, "staging"),
    ] {
        let github = text_of(&with(Provider::GitHub, |drift| drift.strategy = strategy));
        let job = data(&github)
            .get("jobs")
            .unwrap()
            .get("drift")
            .unwrap()
            .clone();
        assert_eq!(job.get("environment").and_then(Json::as_str), Some(site));
        let azure = text_of(&with(Provider::Azure, |drift| drift.strategy = strategy));
        let job = data(&azure).get("jobs").and_then(Json::as_array).unwrap()[0].clone();
        assert_eq!(job.get("environment").and_then(Json::as_str), Some(site));
        assert!(
            azure.contains(&format!("Environments, {site}, Approvals and checks")),
            "{azure}"
        );
    }
}

#[test]
fn without_an_issue_the_github_run_only_fails_and_keeps_its_reports() {
    let text = text_of(&with(Provider::GitHub, |drift| drift.issue = false));
    let document = data(&text);
    let permissions = document.get("permissions").unwrap();
    assert!(permissions.get("issues").is_none(), "{text}");
    assert_eq!(
        permissions.get("contents").and_then(Json::as_str),
        Some("read")
    );
    assert!(!text.contains("gh issue"), "{text}");
    let steps = document
        .get("jobs")
        .unwrap()
        .get("drift")
        .unwrap()
        .get("steps")
        .and_then(Json::as_array)
        .unwrap();
    let last = steps.last().unwrap();
    assert_eq!(
        last.get("name").and_then(Json::as_str),
        Some("Fail when a tenant is out of step")
    );
    assert_eq!(last.get("run").and_then(Json::as_str), Some("exit 1"));
    let condition = last.get("if").and_then(Json::as_str).unwrap();
    assert!(
        condition.contains("exit_code == '1'") && condition.contains("report == 'true'"),
        "{condition}"
    );
    assert!(
        steps
            .iter()
            .any(|step| step.get("uses").and_then(Json::as_str)
                == Some("actions/upload-artifact@v7"))
    );
    // With the issue (the default) there is no such step and the permission stays.
    let text = text_of(&options(Provider::GitHub, true));
    assert!(!text.contains("Fail when a tenant"), "{text}");
    assert_eq!(
        data(&text)
            .get("permissions")
            .unwrap()
            .get("issues")
            .and_then(Json::as_str),
        Some("write")
    );
    // GitLab and Azure: no issue script, and the run still fails on the code.
    let gitlab = text_of(&with(Provider::GitLab, |drift| drift.issue = false));
    assert!(
        !gitlab.contains("urllib.request") && !gitlab.contains("OPENTIDE_DRIFT_TOKEN is not set"),
        "{gitlab}"
    );
    assert!(gitlab.contains("exit \"$code\""), "{gitlab}");
    assert!(!gitlab.contains("OPENTIDE_DRIFT_TOKEN"), "{gitlab}");
}

#[test]
fn gitlab_holds_the_resource_group_and_environment_of_the_tenants_in_scope() {
    for (strategy, group, environment) in [
        (DriftStrategy::Release, "opentide-production", "production"),
        (DriftStrategy::Preview, "opentide-staging", "staging/drift"),
    ] {
        let text = text_of(&with(Provider::GitLab, |drift| drift.strategy = strategy));
        let job = data(&text).get("drift").unwrap().clone();
        assert_eq!(
            job.get("resource_group").and_then(Json::as_str),
            Some(group),
            "{strategy:?}"
        );
        let name = job
            .get("environment")
            .unwrap()
            .get("name")
            .and_then(Json::as_str);
        assert_eq!(name, Some(environment), "{strategy:?}");
    }
}

/// A tenant that accepts both strategies is written by the staging and the
/// production deploy: GitLab's drift job holds their one group, in either
/// scope, so it never reads the tenant halfway through a write (#3680).
#[test]
fn gitlab_drift_holds_the_shared_deploy_group_for_a_tenant_that_accepts_both() {
    for strategy in [DriftStrategy::Release, DriftStrategy::Preview] {
        let mut options = with(Provider::GitLab, |drift| drift.strategy = strategy);
        options.shared_tenants = vec!["sentinel/lab".to_owned()];
        let text = text_of(&options);
        let document = data(&text);
        let group = |job: &str| {
            document
                .get(job)
                .and_then(|job| job.get("resource_group"))
                .and_then(Json::as_str)
                .map(str::to_owned)
        };
        for job in ["drift", "deploy_staging", "deploy_production"] {
            assert_eq!(
                group(job).as_deref(),
                Some("opentide-deploy"),
                "{job} {strategy:?}"
            );
        }
        // The environment follows the scope as before.
        let environment = document
            .get("drift")
            .and_then(|job| job.get("environment"))
            .and_then(|environment| environment.get("name"))
            .and_then(Json::as_str);
        let want = if strategy == DriftStrategy::Preview {
            "staging/drift"
        } else {
            "production"
        };
        assert_eq!(environment, Some(want), "{strategy:?}");
    }

    // With no staging deploy, only a `PREVIEW` drift run is a second job on
    // the tenant: a `RELEASE` run keeps the production group of its own.
    for (strategy, drift_group, production_group) in [
        (DriftStrategy::Preview, "opentide-deploy", "opentide-deploy"),
        (
            DriftStrategy::Release,
            "opentide-production",
            "opentide-production",
        ),
    ] {
        let mut options = with(Provider::GitLab, |drift| drift.strategy = strategy);
        options.staging = false;
        options.shared_tenants = vec!["sentinel/lab".to_owned()];
        let document = data(&text_of(&options));
        let group = |job: &str| {
            document
                .get(job)
                .and_then(|job| job.get("resource_group"))
                .and_then(Json::as_str)
                .map(str::to_owned)
        };
        assert_eq!(group("drift").as_deref(), Some(drift_group), "{strategy:?}");
        assert_eq!(
            group("deploy_production").as_deref(),
            Some(production_group),
            "{strategy:?}"
        );
    }
}

#[test]
fn the_fix_pull_request_is_off_unless_asked_for() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let text = text_of(&options(provider, true));
        assert!(!text.contains("drift fix"), "{text}");
        assert!(!text.contains("opentide-drift-fix"), "{text}");
    }
    let text = text_of(&options(Provider::GitHub, true));
    assert_eq!(
        data(&text)
            .get("permissions")
            .unwrap()
            .get("contents")
            .and_then(Json::as_str),
        Some("read")
    );
}

#[test]
fn the_github_fix_step_writes_back_on_a_branch_and_opens_a_pull_request() {
    let text = text_of(&with(Provider::GitHub, |drift| drift.fix_pr = true));
    let document = data(&text);
    let permissions = document.get("permissions").unwrap();
    assert_eq!(
        permissions.get("contents").and_then(Json::as_str),
        Some("write")
    );
    assert_eq!(
        permissions.get("pull-requests").and_then(Json::as_str),
        Some("write")
    );
    assert_eq!(
        permissions.get("issues").and_then(Json::as_str),
        Some("write")
    );
    let step = github_step(
        &document,
        "Write the repository findings back in a pull request",
    );
    let condition = step.get("if").and_then(Json::as_str).unwrap();
    assert!(
        condition.contains("exit_code == '1'") && condition.contains("report == 'true'"),
        "{condition}"
    );
    let script = step.get("run").and_then(Json::as_str).unwrap();
    for line in [
        "opentide --json drift fix --only repository --yes \"$@\" > opentide-reports/drift-fix.json",
        "if [ \"$fix\" -gt 1 ]; then",
        "branch=\"${branch:-opentide/drift-fix-$(date -u +%F)}\"",
        "git add -u",
        "git push --force origin \"HEAD:refs/heads/$branch\"",
        "label=\"opentide-drift-fix\"",
        "gh pr create --base main --head \"$branch\"",
        "gh pr comment \"$pr\"",
    ] {
        assert!(script.contains(line), "{line}\n{script}");
    }
    // It never pushes to the default branch, and runs on the scope of the compare.
    assert!(
        !script.contains("HEAD:main") && !script.contains("origin main"),
        "{script}"
    );
    assert!(script.contains("set -- --strategy RELEASE\n"), "{script}");
    // The issue step still runs when the fix step failed, and is gated on the same finding.
    let issue = github_step(&document, "Open, update or close the drift issue");
    let condition = issue.get("if").and_then(Json::as_str).unwrap();
    assert!(
        condition.starts_with("${{ !cancelled() && ("),
        "{condition}"
    );
    // The header says what it needs.
    assert!(text.contains("opentide release that has it"), "{text}");
}

/// A clone of a bare `remote.git` holding `rule.yaml` on `main`, and a `bin`
/// with a stub `opentide` (a `drift` run writes its report and exits with
/// `$STUB_EXIT`; `drift fix` edits `rule.yaml` and exits with `$FIX_EXIT`), a
/// `gh` and a `python3`, each logging its calls to `$LOG`.
struct FixWorkspace {
    dir: tempfile::TempDir,
}

impl FixWorkspace {
    fn new() -> Self {
        use std::os::unix::fs::PermissionsExt;
        let this = Self {
            dir: tempfile::tempdir().unwrap(),
        };
        let root = this.dir.path();
        this.git(&["init", "-q", "--bare", "-b", "main", "remote.git"], root);
        this.git(&["clone", "-q", "remote.git", "work"], root);
        let work = this.work();
        this.git(&["config", "user.name", "t"], &work);
        this.git(&["config", "user.email", "t@t"], &work);
        std::fs::write(work.join("rule.yaml"), "a: 1\n").unwrap();
        std::fs::create_dir_all(work.join(".opentide/inflight")).unwrap();
        std::fs::write(work.join(".opentide/inflight/shard.json"), "{}\n").unwrap();
        std::fs::write(work.join(".opentide/inflight/other.json"), "{}\n").unwrap();
        this.git(&["add", "."], &work);
        this.git(&["commit", "-q", "-m", "init"], &work);
        this.git(&["push", "-q", "origin", "HEAD:main"], &work);
        std::fs::create_dir(root.join("bin")).unwrap();
        for (name, body) in [
            (
                "opentide",
                "#!/bin/sh\necho \"$*\" >> \"$LOG\"\ncase \"$*\" in\n  'generate inflight prune') rm -f .opentide/inflight/shard.json; echo changed > .opentide/inflight/other.json; echo new > .opentide/inflight/new.json ;;\n  *'drift fix'*) if [ -z \"$FIX_NOOP\" ]; then echo 'a: 2' > rule.yaml; fi; exit \"${FIX_EXIT:-0}\" ;;\n  *' drift '*) echo report > opentide-reports/drift.md; exit \"${STUB_EXIT:-0}\" ;;\nesac\n",
            ),
            ("gh", "#!/bin/sh\necho \"gh $*\" >> \"$LOG\"\n"),
            (
                "python3",
                "#!/bin/sh\nif [ \"$1\" = -c ]; then printf '%s\\n' \"$2\" > helper.txt; shift 2; fi\necho \"python3 -c helper $*\" >> \"$LOG\"\ncat > /dev/null < /dev/null\n",
            ),
        ] {
            let path = root.join("bin").join(name);
            std::fs::write(&path, body).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        this
    }

    fn work(&self) -> std::path::PathBuf {
        self.dir.path().join("work")
    }

    /// `git <args>` in `at`: its stdout to the last newline, as a file's text
    /// is compared.
    fn git(&self, args: &[&str], at: &std::path::Path) -> String {
        let output = git::git_output(at, args, None);
        assert!(output.status.success(), "git {args:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    }

    /// Runs `script` with `shell -e` in the clone: its exit code, the calls
    /// the stubs logged, and what it wrote to stderr.
    fn run(&self, shell: &str, script: &str, env: &[(&str, &str)]) -> (i32, String, String) {
        let log = self.dir.path().join("log");
        let _ = std::fs::remove_file(&log);
        let work = self.work();
        std::fs::create_dir_all(work.join("opentide-reports")).unwrap();
        let mut command = std::process::Command::new(shell);
        git::command(&mut command)
            .current_dir(&work)
            .env(
                "PATH",
                format!(
                    "{}:{}",
                    self.dir.path().join("bin").display(),
                    std::env::var("PATH").unwrap()
                ),
            )
            .env("LOG", &log)
            .env("RUN_URL", "https://example.test/run/1")
            .args(["-e", "-c", script]);
        for (name, value) in env {
            command.env(name, value);
        }
        let output = command.output().unwrap();
        (
            output.status.code().unwrap(),
            std::fs::read_to_string(&log).unwrap_or_default(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    }

    /// The branches the remote holds, and the text of `rule.yaml` on `main`.
    fn remote(&self) -> (String, String) {
        let remote = self.dir.path().join("remote.git");
        (
            self.git(&["branch", "--list"], &remote),
            self.git(&["show", "main:rule.yaml"], &remote),
        )
    }

    /// Resets the clone to what the remote's `main` holds.
    fn reset(&self) {
        let work = self.work();
        self.git(&["checkout", "-q", "."], &work);
        self.git(&["switch", "-q", "main"], &work);
    }
}

#[test]
fn a_github_fix_run_tolerates_unresolved_findings_and_pushes_only_a_branch() {
    let workspace = FixWorkspace::new();
    let text = text_of(&with(Provider::GitHub, |drift| drift.fix_pr = true));
    let document = data(&text);
    let script = github_step(
        &document,
        "Write the repository findings back in a pull request",
    )
    .get("run")
    .and_then(Json::as_str)
    .unwrap()
    .to_owned();
    // Exit 1 (`drift_unresolved`) keeps the write-back.
    let (code, log, stderr) = workspace.run("bash", &script, &[("FIX_EXIT", "1")]);
    assert_eq!(code, 0, "{stderr}\n{log}");
    assert!(
        log.contains("drift fix --only repository --yes --strategy RELEASE"),
        "{log}"
    );
    assert!(
        log.contains("gh pr create --base main --head opentide/drift-fix-"),
        "{log}"
    );
    assert!(!log.contains("gh pr comment"), "{log}");
    let (branches, main) = workspace.remote();
    assert!(branches.contains("opentide/drift-fix-"), "{branches}");
    assert_eq!(main, "a: 1\n", "main is untouched");
    // Any other exit of `drift fix` fails the job.
    workspace.reset();
    let (code, _, stderr) = workspace.run("bash", &script, &[("FIX_EXIT", "2")]);
    assert_eq!(code, 2, "{stderr}");
    assert!(
        stderr.contains("opentide drift fix failed (exit 2)"),
        "{stderr}"
    );
    // Nothing written back: no branch, no pull request.
    workspace.reset();
    std::fs::write(workspace.work().join("opentide-reports/untracked"), "x").unwrap();
    let quiet = script.replace("echo 'a: 2' > rule.yaml", "true");
    let (code, log, _) = workspace.run(
        "bash",
        &quiet.replace("opentide --json drift fix", "true --json drift fix"),
        &[],
    );
    assert_eq!(code, 0);
    assert!(!log.contains("gh pr create"), "{log}");
}

#[test]
fn a_github_fix_run_updates_the_open_pull_request_instead_of_opening_another() {
    let workspace = FixWorkspace::new();
    let text = text_of(&with(Provider::GitHub, |drift| drift.fix_pr = true));
    let document = data(&text);
    let script = github_step(
        &document,
        "Write the repository findings back in a pull request",
    )
    .get("run")
    .and_then(Json::as_str)
    .unwrap()
    .to_owned();
    // A `gh` that lists one open pull request on an earlier day's branch.
    let gh = workspace.dir.path().join("bin/gh");
    std::fs::write(
        &gh,
        "#!/bin/sh\necho \"gh $*\" >> \"$LOG\"\ncase \"$*\" in 'pr list'*) echo '7 opentide/drift-fix-2026-01-01' ;; esac\n",
    )
    .unwrap();
    let (code, log, stderr) = workspace.run("bash", &script, &[]);
    assert_eq!(code, 0, "{stderr}\n{log}");
    assert!(
        log.contains("gh pr comment 7 --body Updated by https://example.test/run/1"),
        "{log}"
    );
    assert!(!log.contains("gh pr create"), "{log}");
    let (branches, _) = workspace.remote();
    assert!(
        branches.contains("opentide/drift-fix-2026-01-01"),
        "{branches}"
    );
}

/// That the Python `file`, which a script wrote in the clone, parses.
fn parses(workspace: &FixWorkspace, file: &str) {
    let output = std::process::Command::new("python3")
        .args([
            "-c",
            "import ast, sys; ast.parse(open(sys.argv[1]).read())",
            file,
        ])
        .current_dir(workspace.work())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{file}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The merge request script of GitLab runs under `sh`, writes a Python helper
/// that parses, pushes a branch and calls the helper to open the request.
#[test]
fn the_gitlab_fix_script_runs_and_writes_a_helper_that_parses() {
    // GitLab: `sh`, the token, and a push to a URL the clone maps to the remote.
    let workspace = FixWorkspace::new();
    let gitlab = text_of(&with(Provider::GitLab, |drift| drift.fix_pr = true));
    let script = data(&gitlab)
        .get("drift")
        .unwrap()
        .get("script")
        .and_then(Json::as_array)
        .unwrap()[0]
        .as_str()
        .unwrap()
        .to_owned();
    let remote = workspace.dir.path().join("remote.git");
    workspace.git(
        &[
            "config",
            &format!("url.{}.insteadOf", remote.display()),
            "https://example.test/g/p.git",
        ],
        &workspace.work(),
    );
    let env = [
        ("STUB_EXIT", "1"),
        ("OPENTIDE_DRIFT_TOKEN", "tok"),
        ("CI_SERVER_FQDN", "example.test"),
        ("CI_PROJECT_PATH", "g/p"),
    ];
    let (code, log, stderr) = workspace.run("sh", &script, &env);
    assert_eq!(code, 1, "{stderr}\n{log}");
    assert!(log.contains("python3 -c helper find"), "{log}");
    assert!(
        log.contains("python3 -c helper open opentide/drift-fix-"),
        "{log}"
    );
    assert!(
        workspace.remote().0.contains("opentide/drift-fix-"),
        "{}",
        workspace.remote().0
    );
    assert_eq!(workspace.remote().1, "a: 1\n");
    parses(&workspace, "helper.txt");
    // Without the token it writes nothing back and says so; a run that found
    // nothing opens nothing.
    workspace.reset();
    let (code, log, stderr) = workspace.run("sh", &script, &[("STUB_EXIT", "1")]);
    assert_eq!(code, 1, "{stderr}");
    assert!(
        stderr.contains("OPENTIDE_DRIFT_TOKEN is not set: no merge request is opened"),
        "{stderr}"
    );
    assert!(!log.contains("drift fix"), "{log}");
    let (code, log, _) = workspace.run(
        "sh",
        &script,
        &[("STUB_EXIT", "0"), ("OPENTIDE_DRIFT_TOKEN", "tok")],
    );
    assert_eq!(code, 0);
    assert!(!log.contains("drift fix"), "{log}");
}

/// The same for Azure Pipelines, under `bash`, with `origin` the remote.
#[test]
fn the_azure_fix_script_runs_and_writes_a_helper_that_parses() {
    let workspace = FixWorkspace::new();
    let azure = text_of(&with(Provider::Azure, |drift| drift.fix_pr = true));
    let document = data(&azure);
    let script = document
        .get("jobs")
        .and_then(Json::as_array)
        .and_then(|jobs| jobs.first())
        .and_then(|job| job.get("strategy"))
        .and_then(|s| s.get("runOnce"))
        .and_then(|s| s.get("deploy"))
        .and_then(|s| s.get("steps"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .find_map(|step| {
            step.get("script")
                .and_then(Json::as_str)
                .filter(|s| s.contains("drift fix"))
        })
        .unwrap()
        .replace("$(Build.SourcesDirectory)", ".");
    let (code, log, stderr) = workspace.run("bash", &script, &[("STUB_EXIT", "1")]);
    assert_eq!(code, 1, "{stderr}\n{log}");
    assert!(
        log.contains("python3 -c helper open opentide/drift-fix-"),
        "{log}"
    );
    assert!(log.contains(" main"), "{log}");
    assert!(workspace.remote().0.contains("opentide/drift-fix-"));
    assert_eq!(workspace.remote().1, "a: 1\n");
    parses(&workspace, "helper.txt");
}

#[test]
fn the_gitlab_and_azure_fix_scripts_open_a_merge_or_pull_request_with_the_api() {
    let gitlab = text_of(&with(Provider::GitLab, |drift| drift.fix_pr = true));
    let script = data(&gitlab)
        .get("drift")
        .unwrap()
        .get("script")
        .and_then(Json::as_array)
        .unwrap()[0]
        .as_str()
        .unwrap()
        .to_owned();
    for line in [
        "elif [ \"$code\" -eq 1 ] && [ -f opentide-reports/drift.md ]; then",
        "opentide --json drift fix --only repository --yes \"$@\"",
        "push --force \"${CI_SERVER_PROTOCOL:-https}://${CI_SERVER_FQDN}/${CI_PROJECT_PATH}.git\" \"HEAD:refs/heads/$branch\"",
        "git -c \"http.extraHeader=Authorization: Basic $(printf 'oauth2:%s' \"$OPENTIDE_DRIFT_TOKEN\" | base64 | tr -d '\\n')\"",
        "python3 -c \"$helper\" open \"$branch\"",
        "\"labels\": \"opentide-drift-fix\"",
        "\"target_branch\": os.environ[\"CI_DEFAULT_BRANCH\"]",
    ] {
        assert!(script.contains(line), "{line}\n{script}");
    }
    assert!(!script.contains("HEAD:$CI_DEFAULT_BRANCH"), "{script}");
    assert!(script.trim_end().ends_with("exit \"$code\""), "{script}");
    assert!(
        gitlab.contains("api and write_repository scopes"),
        "{gitlab}"
    );
    let azure = text_of(&with(Provider::Azure, |drift| drift.fix_pr = true));
    let document = data(&azure);
    let steps = document
        .get("jobs")
        .and_then(Json::as_array)
        .and_then(|jobs| jobs.first())
        .and_then(|job| job.get("strategy"))
        .and_then(|s| s.get("runOnce"))
        .and_then(|s| s.get("deploy"))
        .and_then(|s| s.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    assert_eq!(
        steps[0].get("persistCredentials").and_then(Json::as_bool),
        Some(true)
    );
    let run = steps
        .iter()
        .find(|step| {
            step.get("script")
                .and_then(Json::as_str)
                .is_some_and(|s| s.contains("opentide --json drift"))
        })
        .unwrap();
    assert_eq!(
        run.get("env")
            .and_then(|env| env.get("SYSTEM_ACCESSTOKEN"))
            .and_then(Json::as_str),
        Some("$(System.AccessToken)")
    );
    let script = run.get("script").and_then(Json::as_str).unwrap();
    for line in [
        "opentide --json drift fix --only repository --yes \"$@\"",
        "git push --force origin \"HEAD:refs/heads/$branch\"",
        "python3 -c \"$helper\" open \"$branch\" main",
    ] {
        assert!(script.contains(line), "{line}\n{script}");
    }
    // The fix comes before the run's own failure.
    assert!(
        script.find("drift fix").unwrap() < script.find("task.logissue").unwrap(),
        "{script}"
    );
    // Without it, neither the persisted credentials nor the token.
    let plain = text_of(&options(Provider::Azure, true));
    assert!(
        !plain.contains("persistCredentials") && !plain.contains("SYSTEM_ACCESSTOKEN"),
        "{plain}"
    );
}

/// The header's words are read as a shell reads them: a backslash outside
/// quotes escapes the next character, inside single quotes it is literal.
#[test]
fn the_header_is_split_as_a_shell_splits_it() {
    let read = |line: &str| {
        drift_options(&format!(
            "# Generated by opentide — regenerate with `opentide setup ci github --drift {line}`\n"
        ))
    };
    // Escaped spaces keep one word together.
    assert_eq!(
        read(r"--drift-schedule 0\ 4\ \*\ \*\ 1").schedule,
        "0 4 * * 1"
    );
    // Quoted, the same words need no escape...
    assert_eq!(read("--drift-schedule '0 4 * * 1'").schedule, "0 4 * * 1");
    // ... and a backslash inside quotes is a character of the word: the
    // schedule it makes is no cron, and is left out.
    assert_eq!(
        read(r"--drift-schedule '0\ 4 * * 1'").schedule,
        DriftOptions::default().schedule
    );
    // A platform id is lower-case letters, digits and underscores.
    assert_eq!(
        read("--drift-platform microsoft_defender --drift-platform s1 --drift-platform Bad-1")
            .platforms,
        ["microsoft_defender", "s1"]
    );
}

/// What the drift file's header says about the issue follows `--drift-issue`.
#[test]
fn the_github_header_says_whether_it_opens_an_issue() {
    let on = text_of(&options(Provider::GitHub, true));
    assert!(
        on.contains("It opens one issue labelled opentide-drift"),
        "{on}"
    );
    let off = text_of(&with(Provider::GitHub, |drift| drift.issue = false));
    assert!(
        off.contains("it opens no issue (--no-drift-issue)"),
        "{off}"
    );
    assert!(!off.contains("It opens one issue"), "{off}");
}

/// Every switch alone puts its flag in the header of the pipeline.
#[test]
fn each_switch_alone_is_recorded_in_the_header() {
    let first = |change: &dyn Fn(&mut Options)| {
        let mut options = options(Provider::Azure, false);
        change(&mut options);
        render(&options).unwrap().lines().next().unwrap().to_owned()
    };
    assert!(
        first(&|o| o.variable_groups = vec!["tenants".into()])
            .ends_with("--variable-group tenants`")
    );
    assert!(first(&|o| o.app_token = true).ends_with("setup ci azure --app-token`"));
    assert!(first(&|o| o.prune = false).ends_with("setup ci azure --no-prune`"));
    assert!(first(&|o| o.drift = true).ends_with("setup ci azure --drift`"));
    assert!(first(&|_| ()).ends_with("setup ci azure`"));
}

/// The GitLab header asks for the token when the issue or the fix needs it,
/// and says which scopes, and asks for none when neither is on.
#[test]
fn the_gitlab_header_asks_for_the_token_only_when_something_needs_it() {
    let header = |issue: bool, fix_pr: bool| {
        text_of(&with(Provider::GitLab, |drift| {
            drift.issue = issue;
            drift.fix_pr = fix_pr;
        }))
    };
    let only_issue = header(true, false);
    assert!(
        only_issue.contains("with the api scope, which opens, updates and closes the drift issue)"),
        "{only_issue}"
    );
    let only_fix = header(false, true);
    assert!(
        only_fix.contains(
            "api and write_repository scopes, which pushes the branch and opens the merge request"
        ),
        "{only_fix}"
    );
    let both = header(true, true);
    assert!(
        both.contains("drift issue and the merge request of --drift-fix-pr"),
        "{both}"
    );
    assert!(!header(false, false).contains("#   OPENTIDE_DRIFT_TOKEN"));
}

/// In `PREVIEW` scope the run prunes the inflight shards in the checkout;
/// that deletion is no write-back: a `drift fix` that writes nothing opens no
/// pull request and commits nothing, and one that writes keeps only its own
/// change.
#[test]
fn what_the_inflight_prune_removed_never_reaches_the_fix_pull_request() {
    let preview = |provider| {
        text_of(&with(provider, |drift| {
            drift.strategy = DriftStrategy::Preview;
            drift.fix_pr = true;
        }))
    };
    let github = preview(Provider::GitHub);
    let document = data(&github);
    let compare = github_step(&document, "Compare the tenants with the repository")
        .get("run")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    let fix = github_step(
        &document,
        "Write the repository findings back in a pull request",
    )
    .get("run")
    .and_then(Json::as_str)
    .unwrap()
    .to_owned();
    let workspace = FixWorkspace::new();
    let (code, log, stderr) = workspace.run(
        "bash",
        &compare,
        &[
            ("STUB_EXIT", "1"),
            ("GITHUB_OUTPUT", "/dev/null"),
            ("GITHUB_STEP_SUMMARY", "/dev/null"),
        ],
    );
    assert_eq!(code, 0, "{stderr}");
    assert!(log.starts_with("generate inflight prune\n"), "{log}");
    assert!(
        !workspace
            .work()
            .join(".opentide/inflight/shard.json")
            .exists()
    );
    // Nothing written back: no branch, no pull request, the shard restored.
    let (code, log, stderr) = workspace.run("bash", &fix, &[("FIX_NOOP", "1")]);
    assert_eq!(code, 0, "{stderr}\n{log}");
    assert!(!log.contains("gh pr create"), "{log}");
    assert!(!workspace.remote().0.contains("opentide/drift-fix-"));
    assert!(
        workspace
            .work()
            .join(".opentide/inflight/shard.json")
            .exists()
    );
    // A write-back is committed alone: the pruned shard is not part of it.
    let (code, _, stderr) = workspace.run(
        "bash",
        &compare,
        &[
            ("STUB_EXIT", "1"),
            ("GITHUB_OUTPUT", "/dev/null"),
            ("GITHUB_STEP_SUMMARY", "/dev/null"),
        ],
    );
    assert_eq!(code, 0, "{stderr}");
    let (code, log, stderr) = workspace.run("bash", &fix, &[]);
    assert_eq!(code, 0, "{stderr}\n{log}");
    let remote = workspace.dir.path().join("remote.git");
    let branch = workspace.remote().0;
    let branch = branch
        .lines()
        .find(|line| line.contains("opentide/drift-fix-"))
        .unwrap()
        .trim()
        .to_owned();
    let changed = workspace.git(&["diff", "--name-only", "main", &branch], &remote);
    assert_eq!(changed.trim(), "rule.yaml");
}

/// The same on GitLab, the whole job in one script.
#[test]
fn what_the_inflight_prune_removed_never_reaches_the_gitlab_merge_request() {
    let preview = |provider| {
        text_of(&with(provider, |drift| {
            drift.strategy = DriftStrategy::Preview;
            drift.fix_pr = true;
        }))
    };
    let workspace = FixWorkspace::new();
    let gitlab = preview(Provider::GitLab);
    let script = data(&gitlab)
        .get("drift")
        .unwrap()
        .get("script")
        .and_then(Json::as_array)
        .unwrap()[0]
        .as_str()
        .unwrap()
        .to_owned();
    let remote = workspace.dir.path().join("remote.git");
    workspace.git(
        &[
            "config",
            &format!("url.{}.insteadOf", remote.display()),
            "https://example.test/g/p.git",
        ],
        &workspace.work(),
    );
    let env = [
        ("STUB_EXIT", "1"),
        ("FIX_NOOP", "1"),
        ("OPENTIDE_DRIFT_TOKEN", "tok"),
        ("CI_SERVER_FQDN", "example.test"),
        ("CI_PROJECT_PATH", "g/p"),
    ];
    let (code, log, stderr) = workspace.run("sh", &script, &env);
    assert_eq!(code, 1, "{stderr}\n{log}");
    assert!(!log.contains("helper open"), "{log}");
    assert!(!workspace.remote().0.contains("opentide/drift-fix-"));
}

/// The fix pull request says where the findings it leaves out stay.
#[test]
fn the_fix_pull_request_says_where_the_other_findings_stay() {
    let body = |provider, issue| {
        text_of(&with(provider, |drift| {
            drift.fix_pr = true;
            drift.issue = issue;
        }))
    };
    for provider in [Provider::GitHub, Provider::GitLab] {
        let with_issue = body(provider, true);
        assert!(
            with_issue.contains("The others stay in the drift issue."),
            "{with_issue}"
        );
        let without = body(provider, false);
        assert!(!without.contains("stay in the drift issue"), "{without}");
        assert!(
            without.contains("The others are not written back; they are in the run's report."),
            "{without}"
        );
    }
    // Azure never files an issue.
    let azure = body(Provider::Azure, true);
    assert!(!azure.contains("stay in the drift issue"), "{azure}");
    assert!(azure.contains("they are in the run's report"), "{azure}");
}

/// A header from a build that recorded `--drift-strategy all` names it.
#[test]
fn a_recorded_strategy_all_is_found_in_the_header() {
    let line = |flags: &str| {
        format!(
            "# Generated by opentide — regenerate with `opentide setup ci github --drift {flags}`\n"
        )
    };
    assert!(records_drift_strategy_all(&line("--drift-strategy all")));
    assert!(records_drift_strategy_all(&line(
        "--drift-platform x --drift-strategy all --drift-fix-pr"
    )));
    assert!(!records_drift_strategy_all(&line(
        "--drift-strategy PREVIEW"
    )));
    assert!(!records_drift_strategy_all(&line("--drift-platform all")));
    assert!(!records_drift_strategy_all(&line("")));
    assert_eq!(
        drift_options(&line("--drift-strategy all")),
        DriftOptions::default()
    );
}

/// The GitHub wait script of `strategy`.
fn wait_script(strategy: DriftStrategy) -> String {
    let text = text_of(&with(Provider::GitHub, |drift| drift.strategy = strategy));
    let document = data(&text);
    github_step(&document, "Wait for a deploy in progress")
        .get("run")
        .and_then(Json::as_str)
        .unwrap()
        .to_owned()
}

/// Runs the wait with a `gh` that answers from `$STATE_DIR` (what the jobs API
/// would say), a `sleep` that moves to the next state, and the real `jq` for
/// the filters; returns the exit code and what it printed.
fn run_wait(script: &str, runs: &[&str], jobs: &[(&str, &str)]) -> (i32, String) {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    // The runs listing is a JSON document per state; the jobs one per run id.
    let listing = |ids: &[&str]| {
        let items: Vec<String> = ids
            .iter()
            .map(|id| {
                let (id, branch) = id.split_once(':').unwrap();
                format!("{{\"id\":{id},\"head_branch\":\"{branch}\"}}")
            })
            .collect();
        format!("{{\"workflow_runs\":[{}]}}", items.join(","))
    };
    std::fs::write(dir.path().join("in_progress.json"), listing(runs)).unwrap();
    std::fs::write(dir.path().join("queued.json"), listing(&[])).unwrap();
    for (id, names) in jobs {
        let items: Vec<String> = names
            .split(',')
            .filter(|name| !name.is_empty())
            .map(|name| {
                let (name, status) = name.split_once('=').unwrap();
                format!("{{\"name\":\"{name}\",\"status\":\"{status}\"}}")
            })
            .collect();
        std::fs::write(
            dir.path().join(format!("jobs-{id}.json")),
            format!("{{\"jobs\":[{}]}}", items.join(",")),
        )
        .unwrap();
    }
    let gh = "#!/bin/bash\nurl=\"\"; state=\"\"; filter=\"\"\nwhile [ $# -gt 0 ]; do case \"$1\" in api|-X|GET|-F|per_page=100) ;; -f) shift; state=\"${1#status=}\" ;; --jq) shift; filter=\"$1\" ;; repos/*) url=\"$1\" ;; esac; shift; done\ncase \"$url\" in */runs) file=\"$STATE_DIR/$state.json\" ;; */jobs) id=\"${url%/jobs}\"; file=\"$STATE_DIR/jobs-${id##*/}.json\" ;; esac\nif [ -f \"$file\" ]; then jq -r \"$filter\" \"$file\"; fi\n";
    for (name, body) in [
        ("gh", gh),
        ("sleep", "#!/bin/sh\nrm -f \"$STATE_DIR\"/jobs-*.json\n"),
    ] {
        let path = bin.join(name);
        std::fs::write(&path, body).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let output = std::process::Command::new("bash")
        .current_dir(dir.path())
        .env(
            "PATH",
            format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
        )
        .env("STATE_DIR", dir.path())
        .env("GITHUB_REPOSITORY", "o/r")
        .env("BRANCH", "main")
        .args(["-e", "-c", script])
        .output()
        .unwrap();
    (
        output.status.code().unwrap(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

/// In either scope the wait ignores a run whose deploy jobs are done, waits for
/// a `Deploy Production` job on the default branch and for a `Deploy Staging`
/// job on any branch, and ignores the production job of another branch.
#[test]
fn the_github_wait_asks_the_jobs_api_in_either_scope() {
    for strategy in [DriftStrategy::Release, DriftStrategy::Preview] {
        let script = wait_script(strategy);
        // A run in progress whose deploy jobs have all finished: no wait.
        let (code, out) = run_wait(
            &script,
            &["1:main"],
            &[(
                "1",
                "Validate=in_progress,Deploy Production=completed,Deploy Staging=completed",
            )],
        );
        assert_eq!(code, 0, "{strategy:?}: {out}");
        assert!(!out.contains("waiting"), "{out}");
        // A production deploy on the default branch: it waits (the stubbed
        // `sleep` then ends the deploy), and goes on.
        let (code, out) = run_wait(
            &script,
            &["1:main"],
            &[("1", "Deploy Production=in_progress")],
        );
        assert_eq!(code, 0, "{out}");
        assert!(
            out.contains("A deploy job is queued or running (1): waiting"),
            "{out}"
        );
        // A queued staging deploy of a pull request's branch waits too.
        let (code, out) = run_wait(&script, &["2:feature"], &[("2", "Deploy Staging=queued")]);
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("(1): waiting"), "{out}");
        // A production job of another branch is no deploy of the default branch.
        let (code, out) = run_wait(
            &script,
            &["3:feature"],
            &[("3", "Deploy Production=queued")],
        );
        assert_eq!(code, 0, "{out}");
        assert!(!out.contains("waiting"), "{out}");
    }
}

/// A deploy that never ends fails the job at the timeout.
#[test]
fn the_github_wait_fails_at_its_timeout() {
    let script = wait_script(DriftStrategy::Release)
        .replace("deadline=$(( $(date +%s) + 1800 ))", "deadline=$(date +%s)")
        .replace("sleep 30", "true");
    let (code, out) = run_wait(
        &script,
        &["1:main"],
        &[("1", "Deploy Production=in_progress")],
    );
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains(
            "was still queued or running after 1800 seconds: drift did not read the tenants"
        ),
        "{out}"
    );
}

/// With `--drift`, no job but the drift job runs in a scheduled pipeline or in
/// a pipeline run by hand with `OPENTIDE_DRIFT` set: every other job leads
/// with a rule that never runs it.
#[test]
fn no_gitlab_job_but_drift_runs_in_a_drift_pipeline() {
    let mut options = options(Provider::GitLab, true);
    options.sharing = true;
    let text = render(&options).unwrap();
    let document = data(&text);
    let never = NEVER;
    let mut checked = 0;
    for (name, job) in document.as_object().unwrap() {
        let Some(rules) = job.get("rules").and_then(Json::as_array) else {
            continue;
        };
        if name == "drift" || name == "staging_cleanup" || name == "workflow" {
            continue;
        }
        let first = rules.first().unwrap();
        assert_eq!(
            first.get("if").and_then(Json::as_str),
            Some(never),
            "{name}"
        );
        assert_eq!(
            first.get("when").and_then(Json::as_str),
            Some("never"),
            "{name}"
        );
        checked += 1;
    }
    assert!(checked >= 5, "{checked} jobs: {text}");
    // Without --drift nothing changes.
    let plain = render(&self::options(Provider::GitLab, false)).unwrap();
    assert!(!plain.contains("OPENTIDE_DRIFT"), "{plain}");
}

// ---- GitLab rules, evaluated ----

/// The value of a GitLab rule operand: `$NAME` from `vars` (unset is empty),
/// or a quoted literal.
fn operand(text: &str, vars: &[(&str, &str)]) -> String {
    let text = text.trim();
    if let Some(name) = text.strip_prefix('$') {
        vars.iter()
            .find(|(key, _)| *key == name)
            .map_or_else(String::new, |(_, value)| (*value).to_owned())
    } else {
        text.trim_matches('"').to_owned()
    }
}

/// Splits `text` at the top-level (outside parentheses and quotes) `separator`.
fn split_top<'a>(text: &'a str, separator: &str) -> Vec<&'a str> {
    let (mut parts, mut depth, mut quoted, mut start) = (Vec::new(), 0_i32, false, 0);
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'"' => quoted = !quoted,
            b'(' if !quoted => depth += 1,
            b')' if !quoted => depth -= 1,
            _ if !quoted && depth == 0 && text[at..].starts_with(separator) => {
                parts.push(&text[start..at]);
                at += separator.len();
                start = at;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    parts.push(&text[start..]);
    parts
}

/// A GitLab `if:` of the forms the generated pipeline uses: `||`, `&&`,
/// parentheses, `==`, `!=`, and `=~` (a regular expression never matches here).
fn evaluate(expression: &str, vars: &[(&str, &str)]) -> bool {
    let expression = expression.trim();
    let alternatives = split_top(expression, "||");
    if alternatives.len() > 1 {
        return alternatives.iter().any(|part| evaluate(part, vars));
    }
    let conjuncts = split_top(expression, "&&");
    if conjuncts.len() > 1 {
        return conjuncts.iter().all(|part| evaluate(part, vars));
    }
    if let Some(inner) = expression
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    {
        return evaluate(inner, vars);
    }
    if expression.contains("=~") {
        return false;
    }
    if let Some((left, right)) = expression.split_once("==") {
        return operand(left, vars) == operand(right, vars);
    }
    if let Some((left, right)) = expression.split_once("!=") {
        return operand(left, vars) != operand(right, vars);
    }
    panic!("an `if` form the evaluator does not read: {expression}");
}

/// Whether a list of `rules` runs under `vars`: the first rule that matches
/// decides, and `when: never` is no run.
fn runs(rules: &Json, vars: &[(&str, &str)]) -> bool {
    for rule in rules.as_array().unwrap() {
        let matches = rule
            .get("if")
            .and_then(Json::as_str)
            .is_none_or(|expression| evaluate(expression, vars));
        if matches {
            return rule.get("when").and_then(Json::as_str) != Some("never");
        }
    }
    false
}

/// What each kind of pipeline does with a GitLab pipeline written with
/// `--drift`: the drift schedule and a drift pipeline run by hand on the
/// default branch run the drift job and nothing else; a push to the default
/// branch runs the deploy and no drift; another schedule starts no pipeline.
#[test]
fn the_gitlab_rules_send_each_pipeline_to_the_right_jobs() {
    let mut options = options(Provider::GitLab, true);
    options.sharing = true;
    let document = data(&render(&options).unwrap());
    let workflow = document.get("workflow").unwrap().get("rules").unwrap();
    let base = [("CI_DEFAULT_BRANCH", "main"), ("CI_COMMIT_BRANCH", "main")];
    let with_source = |source: &'static str, drift: bool| {
        let mut vars = vec![("CI_PIPELINE_SOURCE", source)];
        vars.extend(base);
        if drift {
            vars.push(("OPENTIDE_DRIFT", "true"));
        }
        vars
    };
    let jobs: Vec<(&String, &Json)> = document
        .as_object()
        .unwrap()
        .iter()
        .filter(|(_, value)| value.get("stage").is_some())
        .collect();
    assert!(jobs.len() >= 6);
    for (label, vars, pipeline, drift_job, others) in [
        (
            "drift schedule",
            with_source("schedule", true),
            true,
            true,
            false,
        ),
        ("drift by hand", with_source("web", true), true, true, false),
        (
            "push to the default branch",
            with_source("push", false),
            true,
            false,
            true,
        ),
        (
            "another schedule",
            with_source("schedule", false),
            false,
            false,
            false,
        ),
    ] {
        assert_eq!(runs(workflow, &vars), pipeline, "{label}: the pipeline");
        if !pipeline {
            continue;
        }
        for (name, job) in &jobs {
            let rules = job
                .get("rules")
                .unwrap_or_else(|| panic!("{name} has no rules"));
            let expected = if name.as_str() == "drift" {
                drift_job
            } else if matches!(name.as_str(), "validate" | "generate" | "deploy_production") {
                others
            } else {
                continue;
            };
            assert_eq!(runs(rules, &vars), expected, "{label}: {name}");
        }
    }
    // The rules the evaluator reads: a merge request pipeline runs none of drift.
    let merge_request = [
        ("CI_PIPELINE_SOURCE", "merge_request_event"),
        ("CI_DEFAULT_BRANCH", "main"),
    ];
    assert!(runs(workflow, &merge_request));
    assert!(!runs(
        document.get("drift").unwrap().get("rules").unwrap(),
        &merge_request
    ));
}

// ---- the GitHub wait and the main workflow ----

/// The job names the drift wait looks for are the `name:` of the deploy
/// workflow's jobs.
#[test]
fn the_github_wait_matches_the_names_of_the_deploy_jobs() {
    let mut options = options(Provider::GitHub, true);
    options.staging = true;
    let main = data(&render(&options).unwrap());
    let jobs = main.get("jobs").unwrap();
    let name = |id: &str| {
        jobs.get(id)
            .and_then(|job| job.get("name"))
            .and_then(Json::as_str)
            .unwrap_or_else(|| panic!("no job {id}"))
            .to_owned()
    };
    let wait = wait_script(DriftStrategy::Release);
    assert!(
        wait.contains(&format!("\"{}\") busy=", name("deploy_staging"))),
        "{wait}"
    );
    assert!(
        wait.contains(&format!("\"{}\") if", name("deploy_production"))),
        "{wait}"
    );
    assert!(
        wait.contains("actions/workflows/opentide.yml/runs"),
        "{wait}"
    );
}

/// A deploy waiting for an approval, or a run with no jobs yet, is busy.
#[test]
fn the_github_wait_counts_waiting_runs_and_runs_with_no_jobs() {
    let script = wait_script(DriftStrategy::Release);
    for status in ["waiting", "requested", "pending"] {
        assert!(script.contains(status), "{script}");
    }
    let (code, out) = run_wait(&script, &["5:main"], &[("5", "")]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("(1): waiting"), "{out}");
}

// ---- Azure's runtime parameters ----

/// A manual Azure run takes a platform and a tenant, passed as environment
/// variables and never expanded into the script's text.
#[test]
fn the_azure_run_takes_a_platform_and_a_tenant_parameter_through_the_environment() {
    let text = text_of(&with(Provider::Azure, |drift| {
        drift.platforms = vec!["sentinel".into()];
    }));
    let document = data(&text);
    let parameters = document.get("parameters").and_then(Json::as_array).unwrap();
    let names: Vec<&str> = parameters
        .iter()
        .filter_map(|parameter| parameter.get("name").and_then(Json::as_str))
        .collect();
    assert_eq!(names, ["platform", "tenant"]);
    for parameter in parameters {
        assert_eq!(parameter.get("type").and_then(Json::as_str), Some("string"));
        assert_eq!(parameter.get("default").and_then(Json::as_str), Some(""));
    }
    let steps = document
        .get("jobs")
        .and_then(Json::as_array)
        .and_then(|jobs| jobs.first())
        .and_then(|job| job.get("strategy"))
        .and_then(|s| s.get("runOnce"))
        .and_then(|s| s.get("deploy"))
        .and_then(|s| s.get("steps"))
        .and_then(Json::as_array)
        .unwrap();
    let step = steps
        .iter()
        .find(|step| {
            step.get("script")
                .and_then(Json::as_str)
                .is_some_and(|s| s.contains("drift"))
        })
        .unwrap();
    let env = step.get("env").unwrap();
    assert_eq!(
        env.get("OPENTIDE_DRIFT_PLATFORM").and_then(Json::as_str),
        Some("${{ parameters.platform }}")
    );
    assert_eq!(
        env.get("OPENTIDE_DRIFT_TENANT").and_then(Json::as_str),
        Some("${{ parameters.tenant }}")
    );
    let script = step.get("script").and_then(Json::as_str).unwrap();
    assert!(!script.contains("parameters."), "{script}");
    let script = script.replace("$(Build.SourcesDirectory)", ".");
    // Several platforms are split on white space, one flag each, never globbed.
    let argv = run_with_stub(
        &script,
        &[
            ("OPENTIDE_DRIFT_PLATFORM", " sentinel   splunk\telastic "),
            ("OPENTIDE_DRIFT_TENANT", "$(id)"),
        ],
    );
    assert_eq!(
        argv,
        "--json drift --strategy RELEASE --platform sentinel --platform splunk --platform elastic --tenant $(id) --format markdown --output opentide-reports/drift.md\n"
    );
}

/// A platform value that is not a list of registry ids stops the run before
/// `opentide` is called: nothing is expanded, globbed or passed on.
#[test]
fn a_manual_platform_that_is_no_registry_id_is_refused_before_anything_runs() {
    let script = drift_run(&options(Provider::Azure, true));
    for hostile in [
        "a; touch pwned",
        "$(touch pwned)",
        "*",
        "sentinel Splunk",
        // Upper case: a range `[a-z]` let these through macOS's `/bin/sh`
        // (bash 3.2) under `en_US.UTF-8`, which collates `S` inside it.
        "Sentinel",
        "SPLUNK",
        "sentinel `id`",
        "../x",
        "a-b",
    ] {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("sentinel"), "").unwrap();
        let output = std::process::Command::new("sh")
            .current_dir(dir.path())
            .env("OPENTIDE_DRIFT_PLATFORM", hostile)
            // A locale that collates upper case inside `a-z` in macOS's
            // `/bin/sh` (bash 3.2): the check must not depend on it, on any
            // runner. Where the locale is missing, the shell keeps C's.
            .env("LC_ALL", "en_US.UTF-8")
            .args(["-e", "-c", &script])
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(2),
            "{hostile}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("not a platform id"), "{hostile}: {stderr}");
        assert!(!dir.path().join("pwned").exists(), "{hostile}");
        assert!(
            !dir.path().join("opentide-reports/drift.json").exists(),
            "{hostile}"
        );
    }
}

/// A manual platform value of white space names no platform, so it narrows
/// nothing: the generated platforms stand (every enabled platform when none
/// were generated), whichever provider's script runs.
#[test]
fn a_blank_manual_platform_leaves_the_generated_scope() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        for blank in [" ", "   ", "\t", "\n", " \t\n \t "] {
            let generated = with(provider, |drift| {
                drift.platforms = vec!["sentinel".into(), "splunk".into()];
            });
            let argv = run_with_stub(
                &drift_run(&generated),
                &[("OPENTIDE_DRIFT_PLATFORM", blank)],
            );
            assert_eq!(
                argv,
                "--json drift --strategy RELEASE --platform sentinel --platform splunk --format markdown --output opentide-reports/drift.md\n",
                "{provider:?} {blank:?}"
            );
            // None generated: the default stands, which is every platform.
            let argv = run_with_stub(
                &drift_run(&options(provider, true)),
                &[("OPENTIDE_DRIFT_PLATFORM", blank)],
            );
            assert_eq!(
                argv,
                "--json drift --strategy RELEASE --format markdown --output opentide-reports/drift.md\n",
                "{provider:?} {blank:?}"
            );
        }
        // A named platform still replaces the generated ones.
        let generated = with(provider, |drift| {
            drift.platforms = vec!["sentinel".into()];
        });
        let argv = run_with_stub(
            &drift_run(&generated),
            &[("OPENTIDE_DRIFT_PLATFORM", " \t elastic \n")],
        );
        assert!(
            argv.contains("--platform elastic ") && !argv.contains("sentinel"),
            "{argv}"
        );
    }
}

/// A GitLab pipeline with both drift and backtest: a drift pipeline, a
/// schedule or one run by hand, never runs a backtest job.
#[test]
fn a_drift_pipeline_never_runs_a_backtest_job() {
    let mut options = options(Provider::GitLab, true);
    options.backtest = true;
    options.backtest_platforms = vec!["sentinel".into()];
    let document = data(&render(&options).unwrap());
    let backtest: Vec<(&String, &Json)> = document
        .as_object()
        .unwrap()
        .iter()
        .filter(|(name, _)| name.contains("backtest"))
        .collect();
    assert!(!backtest.is_empty(), "no backtest job rendered");
    let base = [("CI_DEFAULT_BRANCH", "main"), ("CI_COMMIT_BRANCH", "main")];
    for (name, job) in backtest {
        let rules = job.get("rules").unwrap();
        let first = &rules.as_array().unwrap()[0];
        assert_eq!(
            first.get("if").and_then(Json::as_str),
            Some(NEVER),
            "{name}"
        );
        assert_eq!(
            first.get("when").and_then(Json::as_str),
            Some("never"),
            "{name}"
        );
        for source in ["schedule", "web"] {
            let mut vars = vec![("CI_PIPELINE_SOURCE", source), ("OPENTIDE_DRIFT", "true")];
            vars.extend(base);
            assert!(
                !runs(rules, &vars),
                "{name} runs in a {source} drift pipeline"
            );
        }
    }
}

/// An issue a person filed under the drift label is not the job's to write
/// (#5017).
#[test]
fn a_persons_issue_with_the_label_is_left_alone() {
    let (_, text) = render_drift(&options(Provider::GitHub, true))
        .unwrap()
        .unwrap();
    let script = data(&text)
        .get("jobs")
        .and_then(|jobs| jobs.get("drift"))
        .and_then(|job| job.get("steps"))
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .find(|step| {
            step.get("name").and_then(Json::as_str) == Some("Open, update or close the drift issue")
        })
        .and_then(|step| step.get("run"))
        .and_then(Json::as_str)
        .unwrap()
        .to_owned();
    // Stands in for `gh`: each call is logged, and `issue list` runs the
    // script's filter over `ISSUES`.
    let gh = r#"gh() {
  echo "gh $*" >&2
  if [ "$1 $2" = "issue list" ]; then
    while [ "$1" != --jq ]; do shift; done
    printf '%s' "$ISSUES" | jq -r "$2"
  fi
}
"#;
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("opentide-reports")).unwrap();
    std::fs::write(
        dir.path().join("opentide-reports/drift.md"),
        format!("{DRIFT_MARKER}\nreport\n"),
    )
    .unwrap();
    let run = |exit: &str, issues: &str| {
        let output = std::process::Command::new("bash")
            .args(["-eo", "pipefail", "-c", &format!("{gh}{script}")])
            .current_dir(dir.path())
            .env("ISSUES", issues)
            .env("DRIFT_EXIT", exit)
            .env("RUN_URL", "https://example.test/run")
            .output()
            .unwrap();
        let calls = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), exit.parse().ok(), "{calls}");
        calls
    };
    let theirs = format!(r#"{{"number":5,"body":"See {DRIFT_MARKER}"}}"#);
    let own = format!(r#"{{"number":3,"body":"{DRIFT_MARKER}\nreport"}}"#);
    let calls = run("1", &format!("[{theirs}]"));
    assert!(calls.contains("gh issue create"), "{calls}");
    assert!(!calls.contains("gh issue edit"), "{calls}");
    let calls = run("0", &format!("[{theirs}]"));
    assert!(!calls.contains("gh issue close"), "{calls}");
    let calls = run("1", &format!("[{theirs},{own}]"));
    assert!(calls.contains("gh issue edit 3"), "{calls}");
    let calls = run("0", &format!("[{theirs},{own}]"));
    assert!(calls.contains("gh issue close 3"), "{calls}");
}

/// The same of GitLab's script, against an API that answers a person's issue
/// on its first page and the job's on its second.
#[test]
fn the_gitlab_drift_script_writes_only_its_own_issue() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let script = document
        .get("drift")
        .and_then(|job| job.get("script"))
        .and_then(Json::as_array)
        .and_then(|script| script.first())
        .and_then(Json::as_str)
        .unwrap();
    let python = script
        .split_once("python3 - <<'PY'\n")
        .and_then(|(_, rest)| rest.split_once("\nPY\n"))
        .unwrap()
        .0;
    assert!(python.contains(&format!("startswith(\"{DRIFT_MARKER}\")")));
    let fake = r#"
import io, json, os, urllib.parse, urllib.request
def urlopen(request, timeout):
    url = urllib.parse.urlparse(request.full_url)
    print(request.get_method(), url.path)
    pages = json.loads(os.environ["PAGES"])
    page = int(urllib.parse.parse_qs(url.query).get("page", ["1"])[0])
    found = pages[page - 1] if request.get_method() == "GET" and page <= len(pages) else []
    return io.BytesIO(json.dumps(found).encode())
urllib.request.urlopen = urlopen
exec(os.environ["SCRIPT"])
"#;
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("opentide-reports")).unwrap();
    std::fs::write(
        dir.path().join("opentide-reports/drift.md"),
        format!("{DRIFT_MARKER}\nreport\n"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("opentide-reports/drift.json"),
        r#"{"status":"passed"}"#,
    )
    .unwrap();
    let run = |exit: &str, pages: &str| {
        let output = std::process::Command::new("python3")
            .args(["-I", "-c", fake])
            .current_dir(dir.path())
            .env("SCRIPT", python)
            .env("PAGES", pages)
            .env("DRIFT_EXIT", exit)
            .env("CI_API_V4_URL", "https://gitlab.invalid/api/v4")
            .env("CI_PROJECT_ID", "1")
            .env("OPENTIDE_DRIFT_TOKEN", "t")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let theirs = r#"{"iid":5,"description":null}"#;
    let own = format!(r#"{{"iid":3,"description":"{DRIFT_MARKER}\nreport"}}"#);
    let calls = run("1", &format!("[[{theirs}]]"));
    assert!(
        calls.contains("POST /api/v4/projects/1/issues\n"),
        "{calls}"
    );
    assert!(!calls.contains("PUT"), "{calls}");
    let calls = run("0", &format!("[[{theirs}]]"));
    assert!(!calls.contains("PUT") && !calls.contains("POST"), "{calls}");
    let calls = run("1", &format!("[[{theirs}],[{own}]]"));
    assert!(
        calls.contains("PUT /api/v4/projects/1/issues/3\n"),
        "{calls}"
    );
    let calls = run("0", &format!("[[{theirs}],[{own}]]"));
    assert!(
        calls.contains("PUT /api/v4/projects/1/issues/3\n"),
        "{calls}"
    );
}
