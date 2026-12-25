//! `setup ci --backtest`: the backtest step each provider gets, one per
//! platform that can backtest, parsed as YAML. The step has no credential
//! guard; `[skip deploy]` is honoured; the report becomes the run's summary.

#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use std::process::Command;

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{
    Options, Provider, backtest, backtest_command, backtest_platforms, backtest_report,
    backtest_secret_names, header_secret_names, platform_secret_names, render, secret_names,
};

fn options(provider: Provider, platforms: &[&str], available: &[&str]) -> Options {
    let mut credentials = IndexMap::new();
    credentials.insert(
        "sentinel".to_owned(),
        vec!["AZURE_CLIENT_SECRET".to_owned()],
    );
    credentials.insert("splunk".to_owned(), vec!["SPLUNK_TOKEN".to_owned()]);
    Options {
        provider,
        platforms: platforms.iter().map(|name| (*name).to_owned()).collect(),
        staging: true,
        inflight: true,
        sharing: false,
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
        drift: false,
        drift_options: opentide_compile::ci::DriftOptions::default(),
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        backtest: true,
        backtest_platforms: available.iter().map(|name| (*name).to_owned()).collect(),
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

fn render_data(options: &Options) -> (String, Json) {
    let text = render(options).unwrap();
    let document = data(&text);
    (text, document)
}

/// The steps of the GitHub validate job whose name starts with `prefix`.
fn github_steps<'a>(document: &'a Json, prefix: &str) -> Vec<&'a Json> {
    document
        .get("jobs")
        .unwrap()
        .get("validate")
        .unwrap()
        .get("steps")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .filter(|step| {
            step.get("name")
                .and_then(Json::as_str)
                .is_some_and(|name| name.starts_with(prefix))
        })
        .collect()
}

fn names(document: &Json) -> Vec<String> {
    document
        .get("jobs")
        .unwrap()
        .get("validate")
        .unwrap()
        .get("steps")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|step| step.get("name").and_then(Json::as_str).map(str::to_owned))
        .collect()
}

#[test]
fn the_command_and_report_are_the_specs() {
    assert_eq!(
        backtest_command("sentinel"),
        "opentide backtest --changed --platform sentinel --format markdown --output opentide-reports/backtest-sentinel.md"
    );
    assert_eq!(
        backtest_report("microsoft_defender"),
        "opentide-reports/backtest-microsoft_defender.md"
    );
}

/// The platforms that can backtest are the registry's `Available` ones, in
/// the table's order: eleven, and never HarfangLab, Sysdig or Bitdefender.
#[test]
fn the_platforms_that_can_backtest_are_the_registrys_available_ones() {
    let listed = backtest_platforms();
    assert_eq!(
        listed,
        [
            "sentinel",
            "microsoft_defender",
            "splunk",
            "sentinel_one",
            "crowdstrike",
            "carbon_black_cloud",
            "elastic",
            "graylog",
            "exabeam",
            "google_secops",
            "datadog",
        ]
    );
    for none in ["harfanglab", "sysdig", "bitdefender"] {
        assert!(!listed.contains(&none), "{none}");
    }
}

/// With the registry's own list, a pipeline has a step for each enabled
/// platform that can backtest and none for Sysdig, on every provider; the
/// header records the flag; `--no-backtest` writes none and records nothing.
#[test]
fn the_registrys_list_gives_a_step_per_enabled_platform_that_can_backtest() {
    let available = backtest_platforms();
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let platforms = ["sentinel", "sysdig", "elastic"];
        let on = render(&options(provider, &platforms, &available)).unwrap();
        assert!(on.contains(&backtest_command("sentinel")), "{provider:?}");
        assert!(on.contains(&backtest_command("elastic")), "{provider:?}");
        assert!(!on.contains(&backtest_command("sysdig")), "{provider:?}");
        assert!(backtest(&on), "{provider:?}");
        let mut off = options(provider, &platforms, &available);
        off.backtest = false;
        let off = render(&off).unwrap();
        assert!(!off.contains("opentide backtest"), "{provider:?}");
        assert!(!backtest(&off), "{provider:?}");
    }
}

#[test]
fn with_the_toggle_off_nothing_is_written_and_nothing_recorded() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let mut off = options(provider, &["sentinel"], &["sentinel"]);
        off.backtest = false;
        let text = render(&off).unwrap();
        assert!(!text.contains("backtest"), "{text}");
        assert!(!backtest(&text));
    }
}

#[test]
fn a_platform_the_repository_does_not_enable_gets_no_step() {
    let (text, _) = render_data(&options(Provider::GitHub, &["sentinel"], &["splunk"]));
    assert!(!text.contains("backtest"), "{text}");
}

#[test]
fn a_platform_that_cannot_backtest_gets_no_step_beside_one_that_can() {
    let (text, document) = render_data(&options(
        Provider::GitHub,
        &["sentinel", "splunk"],
        &["splunk"],
    ));
    assert_eq!(github_steps(&document, "Backtest ").len(), 1, "{text}");
    assert!(text.contains("--platform splunk"));
    assert!(!text.contains("--platform sentinel --format"), "{text}");
}

#[test]
fn github_writes_one_step_and_one_summary_per_platform_in_order() {
    for (platforms, expected) in [
        (vec![], 0),
        (vec!["sentinel"], 1),
        (vec!["splunk", "elastic", "sentinel"], 3),
    ] {
        let (text, document) = render_data(&options(
            Provider::GitHub,
            &["splunk", "elastic", "sentinel"],
            &platforms,
        ));
        let steps = github_steps(&document, "Backtest ");
        assert_eq!(steps.len(), expected, "{text}");
        assert_eq!(github_steps(&document, "Summarise ").len(), expected);
        let wanted: Vec<String> = ["splunk", "elastic", "sentinel"]
            .iter()
            .filter(|name| platforms.contains(name))
            .map(|name| format!("Backtest {name} rules"))
            .collect();
        let got: Vec<String> = steps
            .iter()
            .map(|step| step.get("name").and_then(Json::as_str).unwrap().to_owned())
            .collect();
        assert_eq!(got, wanted);
    }
}

#[test]
fn the_github_step_restores_the_trusted_configuration_then_runs_the_command() {
    let (text, document) = render_data(&options(Provider::GitHub, &["sentinel"], &["sentinel"]));
    let step = github_steps(&document, "Backtest ")[0];
    let run = step.get("run").and_then(Json::as_str).unwrap();
    let lines: Vec<&str> = run.lines().collect();
    assert_eq!(lines.len(), 5, "{run}");
    assert_eq!(lines[0], "rm -rf -- .opentide/configurations");
    assert_eq!(
        lines[3],
        "git checkout FETCH_HEAD -- .opentide/configurations"
    );
    assert_eq!(lines[4], backtest_command("sentinel"));
    // The step may not deploy: no environment, and the job's permissions.
    assert!(step.get("environment").is_none(), "{text}");
    assert!(
        document
            .get("jobs")
            .unwrap()
            .get("validate")
            .unwrap()
            .get("environment")
            .is_none()
    );
}

#[test]
fn the_github_step_runs_on_pull_requests_unless_the_commit_skips_deploys() {
    let (_, document) = render_data(&options(Provider::GitHub, &["sentinel"], &["sentinel"]));
    let step = github_steps(&document, "Backtest ")[0];
    let condition = step.get("if").and_then(Json::as_str).unwrap();
    assert!(
        condition
            .starts_with("${{ !cancelled() && github.event_name == 'pull_request' && !contains("),
        "{condition}"
    );
    assert!(condition.contains("'[skip deploy]'"), "{condition}");
    assert!(condition.contains("'skip-deploy'"), "{condition}");
}

#[test]
fn the_github_step_maps_its_platforms_secrets_and_no_other() {
    let (_, document) = render_data(&options(
        Provider::GitHub,
        &["sentinel", "splunk"],
        &["sentinel", "splunk"],
    ));
    let steps = github_steps(&document, "Backtest ");
    let env = |step: &Json| -> Vec<String> {
        step.get("env")
            .unwrap()
            .as_object()
            .unwrap()
            .iter()
            .map(|(name, value)| format!("{name}={}", value.as_str().unwrap()))
            .collect()
    };
    assert_eq!(
        env(steps[0]),
        ["AZURE_CLIENT_SECRET=${{ secrets.AZURE_CLIENT_SECRET }}"]
    );
    assert_eq!(env(steps[1]), ["SPLUNK_TOKEN=${{ secrets.SPLUNK_TOKEN }}"]);
}

/// The live query step guards on its variables and exits 2; the backtest step
/// has no guard: unset credentials make a tenant `unreachable`, which fails
/// the step only once the gate is on.
#[test]
fn the_backtest_step_has_no_credential_guard_unlike_the_live_query_step() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let mut options = options(provider, &["sentinel"], &["sentinel"]);
        options.platforms = vec!["sentinel".into()];
        let text = render(&options).unwrap();
        let backtest_run: Vec<&str> = text
            .lines()
            .filter(|line| line.contains("opentide backtest"))
            .collect();
        assert_eq!(backtest_run.len(), 1, "{provider:?}\n{text}");
        assert!(!backtest_run[0].contains("-z "), "{backtest_run:?}");
        assert!(!backtest_run[0].contains("exit 2"), "{backtest_run:?}");
        assert!(!backtest_run[0].starts_with("if"), "{backtest_run:?}");
        // The known-bad beside it: the query step does guard.
        assert!(
            text.contains("[ -z \"$AZURE_CLIENT_SECRET\" ]"),
            "{provider:?}\n{text}"
        );
        assert_eq!(text.matches("exit 2").count(), 1, "{provider:?}\n{text}");
    }
}

#[test]
fn the_github_summary_appends_the_report_even_when_the_step_failed() {
    let (_, document) = render_data(&options(Provider::GitHub, &["sentinel"], &["sentinel"]));
    let summary = github_steps(&document, "Summarise ")[0];
    assert_eq!(
        summary.get("name").and_then(Json::as_str),
        Some("Summarise the sentinel backtest")
    );
    assert_eq!(
        summary.get("if").and_then(Json::as_str),
        Some("${{ !cancelled() && hashFiles('opentide-reports/backtest-sentinel.md') != '' }}")
    );
    assert_eq!(
        summary.get("run").and_then(Json::as_str),
        Some("cat opentide-reports/backtest-sentinel.md >> \"$GITHUB_STEP_SUMMARY\"")
    );
}

#[test]
fn github_steps_follow_the_gate_and_the_live_query_step_and_need_the_full_history() {
    let mut options = options(Provider::GitHub, &["sentinel"], &["sentinel"]);
    let (text, document) = render_data(&options);
    let names = names(&document);
    let position = |name: &str| names.iter().position(|got| got == name).unwrap();
    assert!(
        position("Validate sentinel queries on reviewed tenants")
            < position("Backtest sentinel rules")
    );
    assert!(position("Backtest sentinel rules") < position("Upload opentide reports"));
    let checkout = |document: &Json| -> Option<String> {
        github_steps_all(document)
            .first()
            .and_then(|step| step.get("with"))
            .and_then(|with| with.get("fetch-depth"))
            .map(|depth| format!("{depth:?}"))
    };
    assert!(checkout(&document).is_some(), "{text}");
    // Without a backtest, and with no query platform either, the validate
    // job's checkout is shallow: the history is the step's (`--changed`).
    options.platforms = vec!["crowdstrike".into()];
    options.backtest_platforms = vec!["crowdstrike".into()];
    assert!(checkout(&render_data(&options).1).is_some());
    options.backtest = false;
    assert!(checkout(&render_data(&options).1).is_none());
}

fn github_steps_all(document: &Json) -> &[Json] {
    document
        .get("jobs")
        .unwrap()
        .get("validate")
        .unwrap()
        .get("steps")
        .unwrap()
        .as_array()
        .unwrap()
}

fn gitlab_job<'a>(document: &'a Json, name: &str) -> &'a Json {
    document
        .get(name)
        .unwrap_or_else(|| panic!("no job {name}"))
}

#[test]
fn gitlab_writes_a_merge_request_job_that_posts_a_note() {
    let (text, document) = render_data(&options(
        Provider::GitLab,
        &["sentinel", "splunk"],
        &["sentinel"],
    ));
    assert!(document.get("validate_backtest_splunk").is_none(), "{text}");
    let job = gitlab_job(&document, "validate_backtest_sentinel");
    assert_eq!(job.get("stage").and_then(Json::as_str), Some("validate"));
    assert!(job.get("environment").is_none());
    let rules = job.get("rules").unwrap().as_array().unwrap();
    let last = rules.last().unwrap();
    assert_eq!(
        last.get("if").and_then(Json::as_str),
        Some("$CI_PIPELINE_SOURCE == \"merge_request_event\"")
    );
    assert!(last.get("when").is_none());
    // The staging cleanup's pipeline starts it never (another schedule of
    // the user's still runs it without --drift); the three `[skip deploy]`
    // rules come next, each `never`.
    let skips: Vec<&str> = rules
        .iter()
        .filter(|rule| rule.get("when").and_then(Json::as_str) == Some("never"))
        .filter_map(|rule| rule.get("if").and_then(Json::as_str))
        .collect();
    assert_eq!(skips.len(), 4, "{skips:?}");
    assert_eq!(skips[0], "$OPENTIDE_STAGING_CLEANUP == \"true\"");
    assert!(skips[1..].iter().all(|rule| rule.contains("skip")));
    let script = job.get("script").unwrap().as_array().unwrap();
    assert_eq!(script.len(), 5, "{text}");
    let run = script[4].as_str().unwrap();
    assert!(run.contains(&backtest_command("sentinel")), "{run}");
    assert!(
        run.contains("code=0\n") && run.contains("|| code=$?") && run.ends_with("exit \"$code\""),
        "{run}"
    );
    assert!(run.contains("OPENTIDE_BACKTEST_TOKEN"), "{run}");
    assert!(run.contains("<!-- opentide-backtest:sentinel -->"), "{run}");
    assert!(run.contains("/merge_requests/"), "{run}");
    assert!(run.contains("if [ -f opentide-reports/backtest-sentinel.md ]"));
    assert_eq!(
        job.get("variables")
            .and_then(|variables| variables.get("GIT_DEPTH"))
            .and_then(Json::as_str),
        Some("0")
    );
    let artifacts = job.get("artifacts").unwrap();
    assert_eq!(artifacts.get("when").and_then(Json::as_str), Some("always"));
    assert_eq!(
        artifacts.get("paths").unwrap().as_array().unwrap()[0].as_str(),
        Some("opentide-reports/backtest-sentinel.md")
    );
    // Generate waits for it, optionally, as for a query job.
    let needs = gitlab_job(&document, "generate")
        .get("needs")
        .unwrap()
        .as_array()
        .unwrap();
    assert!(needs.iter().any(|need| {
        need.get("job").and_then(Json::as_str) == Some("validate_backtest_sentinel")
            && need.get("optional").and_then(Json::as_bool) == Some(true)
    }));
}

#[test]
fn a_gitlab_schedule_starts_no_backtest_job() {
    let mut options = options(Provider::GitLab, &["sentinel"], &["sentinel"]);
    options.drift = true;
    let (_, document) = render_data(&options);
    let rules = gitlab_job(&document, "validate_backtest_sentinel")
        .get("rules")
        .unwrap()
        .as_array()
        .unwrap();
    assert_eq!(
        rules[0].get("if").and_then(Json::as_str),
        // Neither a schedule nor a drift or cleanup pipeline run by hand
        // starts it.
        Some(
            "$CI_PIPELINE_SOURCE == \"schedule\" || $OPENTIDE_DRIFT == \"true\" || $OPENTIDE_STAGING_CLEANUP == \"true\""
        )
    );
    assert_eq!(rules[0].get("when").and_then(Json::as_str), Some("never"));
}

#[test]
fn gitlab_names_the_token_it_posts_the_note_with() {
    let (text, _) = render_data(&options(Provider::GitLab, &["sentinel"], &["sentinel"]));
    assert!(
        text.lines()
            .next()
            .unwrap()
            .contains("opentide setup ci gitlab --backtest`"),
        "{text}"
    );
    assert!(
        text.contains("#   OPENTIDE_BACKTEST_TOKEN (masked variable"),
        "{text}"
    );
    // No token is asked for by the other providers.
    for provider in [Provider::GitHub, Provider::Azure] {
        let (text, _) = render_data(&options(provider, &["sentinel"], &["sentinel"]));
        assert!(!text.contains("OPENTIDE_BACKTEST_TOKEN"), "{text}");
    }
}

fn azure_job<'a>(document: &'a Json, id: &str) -> &'a Json {
    document
        .get("stages")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|stage| stage.get("jobs").unwrap().as_array().unwrap())
        .find(|job| job.get("job").and_then(Json::as_str) == Some(id))
        .unwrap_or_else(|| panic!("no job {id}"))
}

#[test]
fn azure_writes_a_pull_request_job_that_uploads_a_build_summary() {
    let (text, document) = render_data(&options(
        Provider::Azure,
        &["sentinel", "microsoft_defender"],
        &["sentinel", "microsoft_defender"],
    ));
    let job = azure_job(&document, "validate_backtest_sentinel");
    assert_eq!(
        job.get("condition").and_then(Json::as_str),
        Some("eq(variables['Build.Reason'], 'PullRequest')")
    );
    assert_eq!(
        job.get("displayName").and_then(Json::as_str),
        Some("Backtest (sentinel)")
    );
    // An underscore in the platform's id is a hyphen in the job's.
    azure_job(&document, "validate_backtest_microsoft-defender");
    let steps = job.get("steps").unwrap().as_array().unwrap();
    let script = steps
        .iter()
        .filter_map(|step| step.get("script").and_then(Json::as_str))
        .find(|script| script.contains("opentide backtest"))
        .unwrap();
    assert!(script.contains("[skip deploy]"), "{script}");
    assert!(script.contains("git checkout FETCH_HEAD -- .opentide/configurations"));
    assert!(script.contains(&backtest_command("sentinel")));
    assert!(
        script.contains(
            "echo \"##vso[task.uploadsummary]$PWD/opentide-reports/backtest-sentinel.md\""
        )
    );
    assert!(script.trim_end().ends_with("exit \"$code\""), "{script}");
    assert!(!script.contains("exit 2"), "{script}");
    assert!(text.contains("AZURE_CLIENT_SECRET: $(AZURE_CLIENT_SECRET)"));
    // The job's checkout has the full history.
    assert!(
        steps
            .iter()
            .any(|step| { step.get("fetchDepth").and_then(Json::as_u64) == Some(0) })
    );
}

#[test]
fn the_header_records_the_toggle_so_a_regenerate_keeps_it() {
    for provider in [Provider::GitHub, Provider::GitLab, Provider::Azure] {
        let text = render(&options(provider, &["sentinel"], &["sentinel"])).unwrap();
        assert!(backtest(&text), "{provider:?}\n{text}");
        let first = text.lines().next().unwrap();
        assert!(first.ends_with(" --backtest`"), "{first}");
    }
    let mut drifting = options(Provider::GitHub, &["sentinel"], &["sentinel"]);
    drifting.drift = true;
    drifting.prune = false;
    let text = render(&drifting).unwrap();
    assert!(
        text.lines()
            .next()
            .unwrap()
            .ends_with(" --no-prune --drift --backtest`"),
        "{text}"
    );
}

#[test]
fn the_reader_finds_the_flag_only_in_the_first_line() {
    assert!(backtest(
        "# Generated by opentide — regenerate with `opentide setup ci github --backtest`\n"
    ));
    assert!(!backtest(
        "# Generated by opentide — regenerate with `opentide setup ci github`\n# --backtest\n"
    ));
    assert!(!backtest(
        "# Generated by opentide — regenerate with `opentide setup ci github --no-backtest`\n"
    ));
}

#[test]
fn three_platforms_are_three_jobs_and_three_summaries_on_every_provider() {
    let all = ["sentinel", "splunk", "elastic"];
    let (_, gitlab) = render_data(&options(Provider::GitLab, &all, &all));
    let (_, azure) = render_data(&options(Provider::Azure, &all, &all));
    for name in all {
        gitlab_job(&gitlab, &format!("validate_backtest_{name}"));
        azure_job(&azure, &format!("validate_backtest_{name}"));
    }
    let (text, _) = render_data(&options(Provider::GitHub, &all, &all));
    assert_eq!(text.matches("opentide backtest").count(), 3);
    assert_eq!(text.matches("$GITHUB_STEP_SUMMARY").count(), 3);
}

/// One platform's failure must not skip another platform's backtest or its
/// summary: every step runs unless the run was cancelled.
#[test]
fn every_github_backtest_step_runs_after_an_earlier_failure() {
    let all = ["sentinel", "splunk", "elastic"];
    let (_, document) = render_data(&options(Provider::GitHub, &all, &all));
    let steps = github_steps(&document, "Backtest ");
    assert_eq!(steps.len(), 3);
    for step in steps {
        let condition = step.get("if").and_then(Json::as_str).unwrap();
        assert!(condition.starts_with("${{ !cancelled() && "), "{condition}");
    }
    // The known-bad beside it: the live query step stops after a failure.
    let query = github_steps(&document, "Validate sentinel queries")[0];
    assert!(
        !query
            .get("if")
            .and_then(Json::as_str)
            .unwrap()
            .contains("!cancelled()")
    );
}

/// `bash` when the environment has one; the test is skipped without it.
fn bash() -> Option<&'static str> {
    Command::new("bash")
        .arg("--version")
        .output()
        .ok()
        .filter(|out| out.status.success())
        .map(|_| "bash")
}

fn syntax_errors(script: &str) -> String {
    let out = Command::new("bash")
        .args(["-n", "-c", script])
        .output()
        .unwrap();
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn gitlab_script(platform: &str) -> String {
    let (_, document) = render_data(&options(Provider::GitLab, &[platform], &[platform]));
    let script = gitlab_job(
        &document,
        &format!("validate_backtest_{}", platform.replace('_', "-")),
    )
    .get("script")
    .unwrap()
    .as_array()
    .unwrap();
    script
        .iter()
        .map(|line| line.as_str().unwrap())
        .collect::<Vec<_>>()
        .join("\n")
}

fn azure_script(platform: &str) -> String {
    let (_, document) = render_data(&options(Provider::Azure, &[platform], &[platform]));
    azure_job(
        &document,
        &format!("validate_backtest_{}", platform.replace('_', "-")),
    )
    .get("steps")
    .unwrap()
    .as_array()
    .unwrap()
    .iter()
    .filter_map(|step| step.get("script").and_then(Json::as_str))
    .find(|script| script.contains("opentide backtest"))
    .unwrap()
    .to_owned()
}

#[test]
fn the_generated_scripts_are_valid_bash() {
    if bash().is_none() {
        return;
    }
    for platform in ["sentinel", "microsoft_defender"] {
        assert_eq!(syntax_errors(&gitlab_script(platform)), "", "{platform}");
        assert_eq!(syntax_errors(&azure_script(platform)), "", "{platform}");
    }
    // The known-bad beside them: the check does see a broken script.
    assert_ne!(syntax_errors("if true; then echo"), "");
}

/// Runs the backtest part of `script` (the restore lines are the trusted
/// configuration's, not this test's) with a stand-in `opentide` that writes
/// the report and exits `opentide_code`, and a `python3` that exits
/// `python_code`, under `set -eo pipefail` as the job's shell runs it: the
/// script's exit code and stderr.
#[cfg(unix)]
fn run_backtest(script: &str, opentide_code: i32, python_code: i32) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).unwrap();
    let fake = |name: &str, body: &str| {
        let path = bin.join(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    };
    fake(
        "opentide",
        &format!(
            "mkdir -p opentide-reports\necho report > opentide-reports/backtest-sentinel.md\nexit {opentide_code}"
        ),
    );
    fake("python3", &format!("cat > /dev/null\nexit {python_code}"));
    let (_, backtest) = script.split_once("code=0\n").unwrap();
    let backtest = format!("code=0\n{backtest}");
    let out = Command::new("bash")
        .args(["-eo", "pipefail", "-c", &backtest])
        .current_dir(dir.path())
        .env(
            "PATH",
            format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
        )
        .env("OPENTIDE_BACKTEST_TOKEN", "token")
        .env("CI_API_V4_URL", "https://gitlab.example/api/v4")
        .env("CI_PROJECT_ID", "1")
        .env("CI_MERGE_REQUEST_IID", "2")
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// A notes API that refuses the token, or times out, must not fail the job:
/// only the backtest's own exit code does.
#[cfg(unix)]
#[test]
fn a_gitlab_note_that_cannot_be_posted_never_fails_the_job() {
    if bash().is_none() {
        return;
    }
    let script = gitlab_script("sentinel");
    let (code, stderr) = run_backtest(&script, 0, 1);
    assert_eq!(code, 0, "{stderr}");
    assert!(
        stderr.contains("could not post the backtest report as a merge request note"),
        "{stderr}"
    );
    // The note posted: nothing is said.
    let (code, stderr) = run_backtest(&script, 0, 0);
    assert_eq!((code, stderr.as_str()), (0, ""));
    // The backtest's own code is the job's, whether or not the note posted.
    for opentide_code in [1, 2] {
        for python_code in [0, 1] {
            let (code, _) = run_backtest(&script, opentide_code, python_code);
            assert_eq!(code, opentide_code, "{opentide_code} {python_code}");
        }
    }
}

/// The backtest step maps the tenants' backtest credential where the platform
/// has one and the `setup`'s where it has none; the deploy keeps the `setup`'s
/// and the header lists both.
#[test]
fn the_backtest_credential_is_the_steps_and_the_header_s_and_not_the_deploys() {
    let mut with = options(
        Provider::GitHub,
        &["sentinel", "splunk"],
        &["sentinel", "splunk"],
    );
    with.backtest_credentials.insert(
        "sentinel".to_owned(),
        vec!["AZURE_RO_SECRET".to_owned(), "AZURE_RO_ID".to_owned()],
    );
    assert_eq!(
        backtest_secret_names(&with, "sentinel"),
        ["AZURE_RO_ID", "AZURE_RO_SECRET"]
    );
    // No entry: the platform's own variables, as the deploy maps them.
    assert_eq!(backtest_secret_names(&with, "splunk"), ["SPLUNK_TOKEN"]);
    assert_eq!(
        backtest_secret_names(&with, "splunk"),
        platform_secret_names(&with, "splunk")
    );
    // The deploy does not map the backtest credential; the header lists it.
    assert_eq!(secret_names(&with), ["AZURE_CLIENT_SECRET", "SPLUNK_TOKEN"]);
    assert_eq!(
        header_secret_names(&with),
        [
            "AZURE_CLIENT_SECRET",
            "AZURE_RO_ID",
            "AZURE_RO_SECRET",
            "SPLUNK_TOKEN"
        ]
    );
    // A platform with no step contributes no backtest variable to the header.
    let mut none = with.clone();
    none.backtest_platforms.clear();
    assert_eq!(header_secret_names(&none), secret_names(&none));
}
