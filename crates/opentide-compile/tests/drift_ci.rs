//! `setup ci --drift` (#drift): the nightly drift pipeline each
//! provider gets, and, on GitLab, that a scheduled pipeline runs the drift
//! job alone, never a deploy.

#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{DRIFT_RUN, Options, Provider, drift, render, render_drift};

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
        backtest: false,
        backtest_platforms: Vec::new(),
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

#[test]
fn a_gitlab_schedule_runs_the_drift_job_alone() {
    let text = render(&options(Provider::GitLab, true)).unwrap();
    let document = data(&text);
    let schedule_never = |rules: &Json| {
        rules.as_array().unwrap().first().is_some_and(|rule| {
            rule.get("if").and_then(Json::as_str) == Some("$CI_PIPELINE_SOURCE == \"schedule\"")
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
    assert!(script.starts_with(DRIFT_RUN), "{script}");
    assert!(script.contains("OPENTIDE_DRIFT_TOKEN"), "{script}");
    assert!(script.trim_end().ends_with("exit \"$code\""), "{script}");
    // A schedule without the variable starts nothing.
    let workflow = document.get("workflow").unwrap().get("rules").unwrap();
    assert!(schedule_never(&Json::Array(
        workflow.as_array().unwrap()[1..].to_vec()
    )));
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
        "for state in in_progress queued; do",
        "gh api -X GET \"repos/$GITHUB_REPOSITORY/actions/workflows/opentide.yml/runs\" -f branch=\"$BRANCH\" -f status=\"$state\" -F per_page=1 --jq .total_count",
        "deadline=$(( $(date +%s) + 1800 ))",
        "if [ \"$(date +%s)\" -ge \"$deadline\" ]; then",
        "A deploy of opentide.yml was still queued or running after 1800 seconds",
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
    for line in [
        "set -- --strategy \"${OPENTIDE_DRIFT_STRATEGY:-RELEASE}\"",
        "if [ -n \"${OPENTIDE_DRIFT_PLATFORM:-}\" ]; then set -- \"$@\" --platform \"$OPENTIDE_DRIFT_PLATFORM\"; fi",
        "if [ -n \"${OPENTIDE_DRIFT_TENANT:-}\" ]; then set -- \"$@\" --tenant \"$OPENTIDE_DRIFT_TENANT\"; fi",
        "opentide --json drift \"$@\" --format markdown --output opentide-reports/drift.md > opentide-reports/drift.json",
    ] {
        assert!(DRIFT_RUN.contains(line), "{line}\n{DRIFT_RUN}");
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
    let strategy = inputs.get("strategy").unwrap();
    assert_eq!(
        strategy.get("default").and_then(Json::as_str),
        Some("RELEASE")
    );
    assert_eq!(
        strategy.get("options").unwrap(),
        &Json::Array(vec![
            Json::str("RELEASE"),
            Json::str("PREVIEW"),
            Json::str("all")
        ])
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
        ("OPENTIDE_DRIFT_STRATEGY", "strategy"),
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
    assert!(
        script.contains("--strategy \"${OPENTIDE_DRIFT_STRATEGY:-RELEASE}\""),
        "{script}"
    );
    assert!(
        steps
            .iter()
            .any(|step| step.get("task").and_then(Json::as_str) == Some("PublishBuildArtifacts@1"))
    );
}
