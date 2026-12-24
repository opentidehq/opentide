//! `opentide setup ci` with a provider it does not know (0.24.1, #882): the
//! value and the three providers are named, the closest one is suggested,
//! the run exits 2 and writes nothing. `none` is the wizard's choice
//! (`setup --ci none`), not a provider of this argument (0.28.0's
//! `test_setup_ci_none_is_rejected`).

#![cfg(unix)]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken fixture is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};

/// `opentide <words>` in plain mode from `cwd`: the exit code, stdout and
/// stderr.
fn opentide(cwd: &Path, words: &[&str]) -> (i32, String, String) {
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: Arc::new(Mutex::new(replay::Buffer::default())) as Sink,
        cwd: Some(cwd.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = words.iter().map(|word| (*word).to_owned()).collect();
    let home = cwd.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("HOME".to_owned(), home.display().to_string())]),
    );
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run(&argv, &env, &host, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn tide_corpus() -> (tempfile::TempDir, std::path::PathBuf) {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    replay::fixture("tide-corpus", &ws);
    (scratch, ws)
}

#[test]
fn none_is_not_a_provider() {
    let (_scratch, ws) = tide_corpus();
    let before = replay::files(&ws);
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "none", "--yes"]);
    assert_eq!(code, 2, "{stdout}{stderr}");
    assert!(
        stderr.contains("error: invalid value 'none' for '<ci_platform>'")
            && stderr.contains("[possible values: github, gitlab, azure]"),
        "{stderr}"
    );
    assert_eq!(replay::files(&ws), before, "setup ci wrote a file");
    assert!(!ws.join(".github").exists());
}

#[test]
fn a_misspelled_provider_suggests_the_closest() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "gitlb", "--yes"]);
    assert_eq!(code, 2, "{stdout}{stderr}");
    assert!(
        stderr.contains("error: invalid value 'gitlb' for '<ci_platform>'"),
        "{stderr}"
    );
    assert!(
        stderr.contains("tip: a similar value exists: 'gitlab'"),
        "{stderr}"
    );
    assert!(!ws.join(".gitlab-ci.yml").exists());
}

/// `--python-version` is written into the pipeline as it is (#1656): a value
/// no provider reads as a supported Python exits 2 and writes nothing, from
/// `setup ci` and from `setup --ci`.
#[test]
fn a_python_version_the_pipeline_cannot_hold_is_refused() {
    let (_scratch, ws) = tide_corpus();
    let before = replay::files(&ws);
    for version in ["2.7", "3.10", "abc\"; x", "3.12\nevil: true"] {
        let (code, stdout, stderr) = opentide(
            &ws,
            &[
                "setup",
                "ci",
                "gitlab",
                "--python-version",
                version,
                "--yes",
            ],
        );
        assert_eq!(code, 2, "{version:?}: {stdout}{stderr}");
        assert!(stderr.contains("--python-version"), "{stderr}");
        assert!(stderr.contains("use 3.11 or later"), "{stderr}");
    }
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "--ci",
            "github",
            "--python-version",
            "3.9",
            "--yes",
        ],
    );
    assert_eq!(code, 2, "{stdout}{stderr}");
    assert_eq!(replay::files(&ws), before, "a refused run wrote a file");
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "gitlab",
            "--python-version",
            "3.13.1",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let pipeline = std::fs::read_to_string(ws.join(".gitlab-ci.yml")).unwrap();
    assert!(
        pipeline.contains("image: python:3.13.1-slim\n"),
        "{pipeline}"
    );
    // 3.x, the latest 3, as 0.28.1 took it: setup-python and
    // UsePythonVersion read it; GitLab has no `python:3.x-slim` image.
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "gitlab", "--python-version", "3.x", "--yes"],
    );
    assert_eq!(code, 2, "{stdout}{stderr}");
    assert!(stderr.contains("needs a version, not 3.x"), "{stderr}");
    for provider in ["github", "azure"] {
        let (code, stdout, stderr) = opentide(
            &ws,
            &[
                "setup",
                "ci",
                provider,
                "--default-branch",
                "main",
                "--python-version",
                "3.x",
                "--yes",
            ],
        );
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    }
    let github = std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap();
    assert!(github.contains("python-version: \"3.x\"\n"), "{github}");
}

/// A pipeline an older opentide wrote is regenerated whatever the case of
/// its first line (`# Generated by OpenTide` through 0.16.0), and a file that
/// is not UTF-8 text is kept, by `setup ci` and by `setup --ci`, in a plan
/// and in a run (#1656).
#[test]
fn an_older_pipeline_is_regenerated_and_an_unreadable_one_is_kept() {
    let (_scratch, ws) = tide_corpus();
    let path = ws.join(".gitlab-ci.yml");
    std::fs::write(
        &path,
        "# Generated by OpenTide — regenerate with `opentide setup ci gitlab`\nstages: [old]\n",
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "gitlab", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains(".gitlab-ci.yml differs from what this run generates"),
        "{stderr}"
    );
    let written = std::fs::read_to_string(&path).unwrap();
    assert!(written.starts_with("# Generated by opentide"), "{written}");

    let latin1 = b"# Pipeline de l'\xe9quipe\nstages: [test]\n".to_vec();
    std::fs::write(&path, &latin1).unwrap();
    for words in [
        &["--json", "setup", "ci", "gitlab", "--plan"][..],
        &["--json", "setup", "--ci", "gitlab", "--plan"][..],
    ] {
        let (code, stdout, stderr) = opentide(&ws, words);
        assert_eq!(code, 0, "{words:?}: {stdout}{stderr}");
        let plan: serde_json::Value = serde_json::from_str(&stdout).unwrap();
        let files: Vec<&serde_json::Value> = plan["steps"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|step| step["files"].as_array().unwrap())
            .filter(|file| file["path"] == ".gitlab-ci.yml")
            .collect();
        assert_eq!(files.len(), 1, "{words:?}: {stdout}");
        assert_eq!(files[0]["action"], "skip", "{words:?}: {stdout}");
        assert!(
            stdout.contains(".gitlab-ci.yml is not UTF-8 text, or cannot be read"),
            "{stdout}"
        );
    }
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "gitlab", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("move or delete it and run the command again"),
        "{stderr}"
    );
    assert_eq!(std::fs::read(&path).unwrap(), latin1);
    // `setup ci` and the group's step report the kept file alike.
    let (code, stdout, stderr) = opentide(&ws, &["--json", "setup", "ci", "gitlab", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    let run: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        run["skipped"],
        serde_json::json!([".gitlab-ci.yml"]),
        "{stdout}"
    );
    assert_eq!(run["files"], serde_json::json!([]), "{stdout}");
    let (code, stdout, stderr) = opentide(&ws, &["--json", "setup", "--ci", "gitlab", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stdout.contains("CI pipeline kept: the file there is not opentide's"),
        "{stdout}"
    );
    assert!(
        stdout.contains(".gitlab-ci.yml is not UTF-8 text, or cannot be read"),
        "{stdout}"
    );
    assert_eq!(std::fs::read(&path).unwrap(), latin1);
}

/// `setup ci` never writes over a pipeline it did not write, and says so
/// when it replaces one that was edited (#1656).
#[test]
fn a_pipeline_the_user_wrote_is_kept_and_an_edited_one_is_replaced_with_a_warning() {
    let (_scratch, ws) = tide_corpus();
    let own = "stages: [test]\ntest:\n  script: [make test]\n";
    std::fs::write(ws.join(".gitlab-ci.yml"), own).unwrap();

    let (code, stdout, stderr) = opentide(&ws, &["--json", "setup", "ci", "gitlab", "--plan"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    let plan: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(plan["steps"][0]["files"][0]["action"], "skip", "{stdout}");
    assert!(stdout.contains("was not written by opentide"), "{stdout}");

    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "gitlab", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains(".gitlab-ci.yml was not written by opentide"),
        "{stderr}"
    );
    assert_eq!(
        std::fs::read_to_string(ws.join(".gitlab-ci.yml")).unwrap(),
        own
    );

    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!stderr.contains("is replaced"), "{stderr}");
    let path = ws.join(".github/workflows/opentide.yml");
    let generated = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, format!("{generated}# my custom edit\n")).unwrap();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains(".github/workflows/opentide.yml differs from what this run generates; it is replaced, and any hand edits in it are replaced too"),
        "{stderr}"
    );
    assert_eq!(std::fs::read_to_string(&path).unwrap(), generated);
}

/// Every enabled platform's tenants reach the jobs, not only the platforms
/// with a live query check (#1655): a CrowdStrike tenant's own `$FALCON_SECRET`
/// is listed and mapped into GitHub's deploy jobs and Azure's deploy steps
/// (and, since #1689, into no other platform's step),
/// `sharing.toml`'s `$MISP_API_KEY` into the share job, and `$PATH`, which
/// the runner sets itself, is never mapped but warned about.
#[test]
fn the_tenants_own_variables_are_mapped() {
    let (_scratch, ws) = tide_corpus();
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::write(
        platforms.join("crowdstrike.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"falcon\"\n[tenants.setup]\napi = \"https://api.crowdstrike.invalid\"\ncustomer_id = \"$PATH\"\nclient_id = \"$FALCON_ID\"\nclient_secret = \"$FALCON_SECRET\"\n",
    )
    .unwrap();
    std::fs::write(
        ws.join(".opentide/configurations/sharing.toml"),
        "[[misp]]\nname = \"misp\"\nurl = \"https://misp.invalid\"\napi_key = \"${MISP_API_KEY}\"\n",
    )
    .unwrap();
    let words = ["--default-branch", "main", "--sharing", "--yes"];

    let (code, stdout, stderr) = opentide(&ws, &[&["setup", "ci", "github"][..], &words].concat());
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains(".opentide/configurations/platforms/crowdstrike.toml reads $PATH, a variable the CI runner sets itself"),
        "{stderr}"
    );
    let github = std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap();
    assert!(github.contains("#   FALCON_SECRET\n"), "{github}");
    // The staging deploy, the production dry run and deploy, and the backtest
    // step: CrowdStrike has no live query check, so no validate step maps its
    // variables (#1689).
    for name in ["FALCON_ID", "FALCON_SECRET"] {
        let mapped = format!("      {name}: ${{{{ secrets.{name} }}}}\n");
        assert_eq!(github.matches(&mapped).count(), 4, "{github}");
    }
    let share = &github[github.find("\n  share:\n").unwrap()..];
    assert!(
        share.contains("      MISP_API_KEY: ${{ secrets.MISP_API_KEY }}\n"),
        "{share}"
    );
    assert!(!github.contains(" PATH:"), "{github}");

    let (code, stdout, stderr) = opentide(&ws, &[&["setup", "ci", "azure"][..], &words].concat());
    assert_eq!(code, 0, "{stdout}{stderr}");
    let azure = std::fs::read_to_string(ws.join("azure-pipelines.yml")).unwrap();
    assert!(azure.contains("#   FALCON_SECRET\n"), "{azure}");
    let production = &azure[azure.find("- deployment: deploy_production").unwrap()..];
    assert!(
        production.contains("            FALCON_SECRET: $(FALCON_SECRET)\n"),
        "{production}"
    );
    let share = &azure[azure.find("- job: share").unwrap()..];
    assert!(
        share.contains("            MISP_API_KEY: $(MISP_API_KEY)\n"),
        "{share}"
    );
    assert!(!azure.contains(" PATH:"), "{azure}");
}

/// The pipeline holds a platform's credentials and live query step however
/// TOML writes `enabled = true` (#4685): a comment after it left both out.
#[test]
fn a_platform_is_in_the_pipeline_however_its_file_enables_it() {
    let (_scratch, ws) = tide_corpus();
    let file = ws.join(".opentide/configurations/platforms/sentinel.toml");
    let tenant = "[[tenants]]\nname = \"soc\"\n[tenants.setup]\nclient_secret = \"$SOC_SECRET\"\n";
    let generate = |head: &str| {
        std::fs::write(&file, format!("{head}\n{tenant}")).unwrap();
        let (code, stdout, stderr) = opentide(
            &ws,
            &["setup", "ci", "github", "--default-branch", "main", "--yes"],
        );
        assert_eq!(code, 0, "{stdout}{stderr}");
        std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap()
    };
    let plain = generate("[platform]\nenabled = true");
    assert!(
        plain.contains("SOC_SECRET: ${{ secrets.SOC_SECRET }}"),
        "{plain}"
    );
    for head in [
        "[platform]\nenabled = true # production",
        "[platform] # production\n  enabled = true",
        "platform = { enabled = true }",
    ] {
        assert_eq!(generate(head), plain, "{head}");
    }
    assert!(!generate("[platform]\nenabled = false # true").contains("SOC_SECRET"));
}

/// A configuration file the pipeline is made from that cannot be read stops
/// `setup ci` with the file and the line, and the pipeline there stays: one
/// written without it would drop its credentials (#4685).
#[test]
fn a_configuration_file_that_cannot_be_read_stops_setup_ci() {
    for (name, bytes, code, place) in [
        (
            "platforms/sentinel.toml",
            &b"[platform]\nenabled = True\n"[..],
            "config_parse",
            ".opentide/configurations/platforms/sentinel.toml:2:",
        ),
        (
            "platforms/sentinel.toml",
            &b"[platform]\nenabled = true # \xff\n"[..],
            "config_parse",
            ".opentide/configurations/platforms/sentinel.toml: cannot be read: the file is not UTF-8",
        ),
        (
            "sharing.toml",
            &b"[[misp]\n"[..],
            "config_parse",
            ".opentide/configurations/sharing.toml:1:",
        ),
    ] {
        let (_scratch, ws) = tide_corpus();
        std::fs::write(ws.join(".opentide/configurations").join(name), bytes).unwrap();
        let before = replay::files(&ws);
        let (exit, stdout, stderr) = opentide(
            &ws,
            &["--json", "setup", "ci", "github", "--sharing", "--yes"],
        );
        assert_eq!(exit, 1, "{stdout}{stderr}");
        let report: serde_json::Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(report["failure"]["code"], code, "{stdout}");
        let message = report["failure"]["message"].as_str().unwrap();
        assert!(message.starts_with(place), "{message}");
        assert_eq!(replay::files(&ws), before, "setup ci wrote a file");
    }
}

/// A tenant that accepts both strategies (no `strategies`, or both) is
/// written by the staging and the production deploy (#3680): GitLab's jobs
/// share one resource group and `setup ci` says nothing; GitHub and Azure
/// cannot share a lock, so `setup ci` warns once, naming the tenant. A tenant
/// that names one strategy has one writer: no warning, the groups of old.
#[test]
fn a_tenant_that_accepts_both_strategies_gets_one_gitlab_lock_and_a_warning_elsewhere() {
    let (_scratch, ws) = tide_corpus();
    let file = ws.join(".opentide/configurations/platforms/crowdstrike.toml");
    let tenant = |strategies: &str| {
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"falcon\"\n{strategies}[tenants.setup]\napi = \"https://api.crowdstrike.invalid\"\ncustomer_id = \"$FALCON_CID\"\nclient_id = \"$FALCON_ID\"\nclient_secret = \"$FALCON_SECRET\"\n"
        )
    };
    let words = ["--default-branch", "main", "--yes"];
    let warns =
        |stderr: &str| stderr.contains("crowdstrike/falcon accept both PREVIEW and RELEASE");
    let groups = |ws: &Path| {
        let gitlab = std::fs::read_to_string(ws.join(".gitlab-ci.yml")).unwrap();
        (
            gitlab
                .matches("  resource_group: opentide-deploy\n")
                .count(),
            gitlab
                .matches("  resource_group: opentide-staging\n")
                .count(),
            gitlab
                .matches("  resource_group: opentide-production\n")
                .count(),
        )
    };

    for strategies in ["", "strategies = [\"PREVIEW\", \"RELEASE\"]\n"] {
        std::fs::write(&file, tenant(strategies)).unwrap();
        let (code, stdout, stderr) =
            opentide(&ws, &[&["setup", "ci", "gitlab"][..], &words].concat());
        assert_eq!(code, 0, "{stdout}{stderr}");
        assert!(!warns(&stderr), "{stderr}");
        // deploy_staging, staging_cleanup and deploy_production.
        assert_eq!(groups(&ws), (3, 0, 0), "{strategies:?}");
        for provider in ["github", "azure"] {
            let (code, stdout, stderr) =
                opentide(&ws, &[&["setup", "ci", provider][..], &words].concat());
            assert_eq!(code, 0, "{stdout}{stderr}");
            assert_eq!(
                stderr.matches("crowdstrike/falcon accept both").count(),
                1,
                "{provider} {strategies:?}: {stderr}"
            );
            assert!(
                stderr.contains("List one strategy in each tenant's `strategies`"),
                "{stderr}"
            );
        }
    }

    for strategies in ["strategies = [\"RELEASE\"]\n", "strategies = \"PREVIEW\"\n"] {
        std::fs::write(&file, tenant(strategies)).unwrap();
        for provider in ["gitlab", "github", "azure"] {
            let (code, stdout, stderr) =
                opentide(&ws, &[&["setup", "ci", provider][..], &words].concat());
            assert_eq!(code, 0, "{stdout}{stderr}");
            assert!(!warns(&stderr), "{provider} {strategies:?}: {stderr}");
        }
        // deploy_staging and staging_cleanup share the staging lock.
        assert_eq!(groups(&ws), (0, 2, 1), "{strategies:?}");
    }

    // No pull-request deploy and no drift run: one writer, whatever the
    // tenant accepts.
    std::fs::write(&file, tenant("")).unwrap();
    let (code, stdout, stderr) = opentide(
        &ws,
        &[&["setup", "ci", "github", "--no-staging"][..], &words].concat(),
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!warns(&stderr), "{stderr}");
}

/// A Sentinel tenant that signs in with GitHub's OpenID Connect token names
/// the two `ACTIONS_ID_TOKEN_REQUEST_*` variables the runner gives a job with
/// `id-token: write`: `setup ci` warns about the permission, not "rename it",
/// and still does not map them from the secret store, while the tenant's ids
/// are mapped.
#[test]
fn an_openid_connect_token_request_is_never_mapped_and_warns_about_the_permission() {
    let (_scratch, ws) = tide_corpus();
    std::fs::write(
        ws.join(".opentide/configurations/platforms/sentinel.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"soc\"\n[tenants.setup]\n\
         resource_group = \"rg\"\nworkspace_name = \"w\"\nworkspace_id = \"$SOC_WORKSPACE_ID\"\n\
         azure_tenant_id = \"$SOC_TENANT_ID\"\nazure_subscription_id = \"$SOC_SUBSCRIPTION_ID\"\n\
         azure_client_id = \"$SOC_CLIENT_ID\"\nauth = \"oidc\"\n\
         azure_oidc_request_url = \"$ACTIONS_ID_TOKEN_REQUEST_URL\"\n\
         azure_oidc_request_token = \"$ACTIONS_ID_TOKEN_REQUEST_TOKEN\"\n",
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("$ACTIONS_ID_TOKEN_REQUEST_URL, which GitHub gives only a job with `permissions: id-token: write`"),
        "{stderr}"
    );
    assert!(!stderr.contains("Rename the variable"), "{stderr}");
    let github = std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap();
    assert!(
        github.contains("      SOC_CLIENT_ID: ${{ secrets.SOC_CLIENT_ID }}\n"),
        "{github}"
    );
    assert!(
        !github.contains("ACTIONS_ID_TOKEN_REQUEST_URL:")
            && !github.contains("ACTIONS_ID_TOKEN_REQUEST_TOKEN:"),
        "the runner's own variables are never mapped: {github}"
    );
}

/// `--variable-group` links an Azure Library group, in list-form
/// `variables:`, and the header's regenerate line keeps it; the other
/// providers ignore it with a warning (OT-9).
#[test]
fn a_variable_group_is_linked_on_azure_and_ignored_elsewhere() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "azure",
            "--variable-group",
            "opentide-tenants",
            "--variable-group",
            "Shared secrets",
            "--default-branch",
            "main",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let written = std::fs::read_to_string(ws.join("azure-pipelines.yml")).unwrap();
    assert!(
        written.contains("variables:\n  - group: opentide-tenants\n  - group: Shared secrets\n  - name: OPENTIDE_REPO_ROOT\n"),
        "{written}"
    );
    assert!(
        written.starts_with("# Generated by opentide — regenerate with `opentide setup ci azure --variable-group opentide-tenants --variable-group 'Shared secrets' --backtest`\n"),
        "{written}"
    );
    assert!(!stderr.contains("--variable-group was ignored"), "{stderr}");

    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--variable-group",
            "x",
            "--default-branch",
            "main",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("--variable-group was ignored: only Azure Pipelines links Library variable groups, not github"),
        "{stderr}"
    );
    let github = std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap();
    // No Library variable group: the deploy jobs' `concurrency: group:` is
    // not one.
    assert!(!github.contains("- group:"), "{github}");
    assert!(!github.contains("group: x"), "{github}");

    let (code, _stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "azure", "--variable-group", " ", "--yes"],
    );
    assert_eq!(code, 2, "{stderr}");
}

/// A regenerate names the jobs a hand-edited pipeline holds that the new one
/// lacks, on each provider, in the text and in `--json`.
#[test]
fn a_regenerate_names_the_jobs_it_drops() {
    let (_scratch, ws) = tide_corpus();
    let cases = [
        (
            "azure",
            "azure-pipelines.yml",
            "\n  - stage: Intel\n    jobs:\n      - job: intel_sources\n        steps:\n          - script: echo hi\n",
            "replacing azure-pipelines.yml drops stage Intel (job intel_sources) that this run does not generate",
        ),
        (
            "github",
            ".github/workflows/opentide.yml",
            "  intel_sources:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo hi\n",
            "replacing .github/workflows/opentide.yml drops job intel_sources that this run does not generate",
        ),
        (
            "gitlab",
            ".gitlab-ci.yml",
            "\nintel_sources:\n  script:\n    - echo hi\n",
            "replacing .gitlab-ci.yml drops job intel_sources that this run does not generate",
        ),
    ];
    for (provider, file, extra, warning) in cases {
        let args = ["setup", "ci", provider, "--default-branch", "main", "--yes"];
        let (code, stdout, stderr) = opentide(&ws, &args);
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
        assert!(!stderr.contains("drops job"), "{provider}: {stderr}");
        let path = ws.join(file);
        let generated = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, format!("{generated}{extra}")).unwrap();
        let (code, stdout, stderr) = opentide(&ws, &args);
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
        assert!(stderr.contains(warning), "{provider}: {stderr}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), generated);

        std::fs::write(&path, format!("{generated}{extra}")).unwrap();
        let (code, stdout, stderr) = opentide(
            &ws,
            &[
                "--json",
                "setup",
                "ci",
                provider,
                "--default-branch",
                "main",
                "--yes",
            ],
        );
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
        assert!(stdout.contains(warning), "{provider}: {stdout}");
    }
}

/// The Azure pipeline `ws` holds, regenerated with `words` after the file's
/// text went through `edit`: the exit code, stderr and the file now.
fn regenerate_azure(
    ws: &Path,
    words: &[&str],
    edit: impl FnOnce(&str) -> String,
) -> (i32, String, String) {
    let path = ws.join("azure-pipelines.yml");
    let before = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, edit(&before)).unwrap();
    let mut argv = vec!["setup", "ci", "azure", "--default-branch", "main", "--yes"];
    argv.extend_from_slice(words);
    let (code, stdout, stderr) = opentide(ws, &argv);
    assert_eq!(code, 0, "{stdout}{stderr}");
    (code, stderr, std::fs::read_to_string(&path).unwrap())
}

const MAP_VARIABLES: &str =
    "variables:\n  OPENTIDE_REPO_ROOT: $(Build.SourcesDirectory)\n  OPENTIDE_VERSION: \"0.28.1\"\n";

/// A plain `setup ci azure` keeps the Library groups the old pipeline links,
/// whether someone added them by hand or an earlier run wrote them, and says
/// so; an explicit `--variable-group` replaces them (OT-9).
#[test]
fn a_regenerate_keeps_the_variable_groups_of_an_azure_pipeline() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "azure", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");

    // A group added by hand to the map-form file the previous release wrote.
    let (_, stderr, written) = regenerate_azure(&ws, &[], |text| {
        let at = text.find("variables:\n").unwrap();
        let end = text[at..].find("\n\n").unwrap() + at + 1;
        format!(
            "{}variables:\n  - group: tenants\n  - name: OPENTIDE_REPO_ROOT\n    value: $(Build.SourcesDirectory)\n{}",
            &text[..at],
            &text[end..]
        )
    });
    assert!(
        stderr.contains("keeping variable group tenants from azure-pipelines.yml; pass --variable-group to replace it"),
        "{stderr}"
    );
    assert!(
        written.contains("variables:\n  - group: tenants\n  - name: OPENTIDE_REPO_ROOT\n"),
        "{written}"
    );
    assert!(written.starts_with("# Generated by opentide — regenerate with `opentide setup ci azure --variable-group tenants --backtest`\n"), "{written}");

    // Generated with groups, then regenerated without the flag.
    let (_, stderr, _) = regenerate_azure(
        &ws,
        &["--variable-group", "a", "--variable-group", "b"],
        str::to_owned,
    );
    assert!(!stderr.contains("keeping variable"), "{stderr}");
    let (_, stderr, written) = regenerate_azure(&ws, &[], str::to_owned);
    assert!(stderr.contains("keeping variable groups a, b from azure-pipelines.yml; pass --variable-group to replace them"), "{stderr}");
    assert!(
        written.contains("variables:\n  - group: a\n  - group: b\n  - name:"),
        "{written}"
    );

    // An explicit option replaces them.
    let (_, stderr, written) = regenerate_azure(&ws, &["--variable-group", "c"], str::to_owned);
    assert!(!stderr.contains("keeping variable"), "{stderr}");
    assert!(
        written.contains("variables:\n  - group: c\n  - name:"),
        "{written}"
    );
    assert!(!written.contains("group: a"), "{written}");

    // A file with no group stays in map form.
    let (_, _, written) = regenerate_azure(&ws, &[], |text| {
        let at = text.find("variables:\n").unwrap();
        let end = text[at..].find("\n\n").unwrap() + at + 1;
        format!("{}{MAP_VARIABLES}{}", &text[..at], &text[end..])
    });
    assert!(
        written.contains("variables:\n  OPENTIDE_REPO_ROOT: $(Build.SourcesDirectory)\n"),
        "{written}"
    );
    assert!(!written.contains("- group:"), "{written}");
}

/// Group names are trimmed and each is written once, in the order given.
#[test]
fn variable_group_names_are_trimmed_and_unique() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "azure", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let (_, _, written) = regenerate_azure(
        &ws,
        &[
            "--variable-group",
            " b ",
            "--variable-group",
            "a",
            "--variable-group",
            "b",
        ],
        str::to_owned,
    );
    assert!(
        written.contains("variables:\n  - group: b\n  - group: a\n  - name:"),
        "{written}"
    );
}

/// A stage or job a flag turned off is named without calling it hand-added,
/// and Azure's `deployment:` and `template:` entries are compared as
/// (stage, name) pairs, so a job added to a kept stage is named with it.
#[test]
fn the_drop_warning_names_what_the_run_does_not_generate() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "azure", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let (_, stderr, written) = regenerate_azure(&ws, &["--sharing"], str::to_owned);
    assert!(!stderr.contains("drops"), "{stderr}");
    assert!(written.contains("- stage: Share"), "{written}");

    let (_, stderr, _) = regenerate_azure(&ws, &["--no-sharing"], str::to_owned);
    assert!(
        stderr.contains("drops stage Share (job share) that this run does not generate"),
        "{stderr}"
    );
    assert!(!stderr.contains("opentide does not generate"), "{stderr}");

    let (_, stderr, _) = regenerate_azure(&ws, &[], |text| {
        text.replacen(
            "  - stage: Deploy\n    displayName: Deploy\n    dependsOn: Generate\n    jobs:\n",
            "  - stage: Deploy\n    displayName: Deploy\n    dependsOn: Generate\n    jobs:\n      - deployment: approve_prod\n        environment: prod\n      - template: extra.yml\n",
            1,
        )
    });
    assert!(
        stderr.contains("drops deployment Deploy/approve_prod; template Deploy/extra.yml that this run does not generate"),
        "{stderr}"
    );
}

/// F-06.1: a workspace whose tenants name their own variables (and literal
/// ids) is asked for those variables only: the names the bundled Sentinel and
/// Defender files reference (`AZURE_SUBSCRIPTION_ID`, `MDE_CLIENT_ID`, ...)
/// are in neither the header nor a job when no tenant uses them.
#[test]
fn only_the_names_the_tenants_use_are_mapped() {
    let (_scratch, ws) = tide_corpus();
    let platforms = ws.join(".opentide/configurations/platforms");
    std::fs::write(
        platforms.join("sentinel.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"main\"\n[tenants.setup]\nsubscription_id = \"00000000-0000-0000-0000-000000000001\"\nworkspace_id = \"00000000-0000-0000-0000-000000000002\"\nclient_id = \"$AZURE_CLIENT_ID\"\nclient_secret = \"$AZURE_CLIENT_SECRET\"\ntenant_id = \"$AZURE_TENANT_ID\"\n\n[[tenants]]\nname = \"retail\"\n[tenants.setup]\nsubscription_id = \"00000000-0000-0000-0000-000000000003\"\nworkspace_id = \"00000000-0000-0000-0000-000000000004\"\nclient_id = \"$RETAIL_AZURE_CLIENT_ID\"\nclient_secret = \"$RETAIL_AZURE_CLIENT_SECRET\"\ntenant_id = \"$RETAIL_AZURE_TENANT_ID\"\n",
    )
    .unwrap();
    std::fs::write(
        platforms.join("microsoft_defender.toml"),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"mde\"\n[tenants.setup]\nclient_id = \"$AZURE_CLIENT_ID\"\nclient_secret = \"$AZURE_CLIENT_SECRET\"\ntenant_id = \"$AZURE_TENANT_ID\"\n",
    )
    .unwrap();
    let words = ["--default-branch", "main", "--yes"];
    for (provider, file) in [
        ("github", ".github/workflows/opentide.yml"),
        ("azure", "azure-pipelines.yml"),
        ("gitlab", ".gitlab-ci.yml"),
    ] {
        let (code, stdout, stderr) =
            opentide(&ws, &[&["setup", "ci", provider][..], &words].concat());
        assert_eq!(code, 0, "{stdout}{stderr}");
        let written = std::fs::read_to_string(ws.join(file)).unwrap();
        for name in ["AZURE_CLIENT_ID", "RETAIL_AZURE_TENANT_ID"] {
            assert!(written.contains(name), "{provider}: {name} in {written}");
        }
        for name in [
            "AZURE_SUBSCRIPTION_ID",
            "AZURE_WORKSPACE_ID",
            "MDE_CLIENT_ID",
            "MDE_CLIENT_SECRET",
            "MDE_TENANT_ID",
        ] {
            assert!(!written.contains(name), "{provider}: {name} in {written}");
        }
    }
}

/// `--stdout` prints the pipeline a run would write and writes nothing, over
/// a file of the user's own too; with `--json` it is a usage error.
#[test]
fn stdout_prints_the_pipeline_and_writes_nothing() {
    let (_scratch, ws) = tide_corpus();
    let before = replay::files(&ws);
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--stdout",
            "--default-branch",
            "main",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stdout.starts_with(
            "# Generated by opentide — regenerate with `opentide setup ci github --backtest`\n"
        ),
        "{stdout}"
    );
    assert_eq!(replay::files(&ws), before, "--stdout wrote a file");

    // The same text a write produces.
    let (code, out, err) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{out}{err}");
    let written = std::fs::read_to_string(ws.join(".github/workflows/opentide.yml")).unwrap();
    assert_eq!(stdout, written);

    // A pipeline the user adapted is printed against, not replaced, and no
    // warning says it was kept or replaced.
    let path = ws.join(".github/workflows/opentide.yml");
    std::fs::write(&path, "name: mine\n").unwrap();
    let (code, again, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--stdout",
            "--default-branch",
            "main",
        ],
    );
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(again, written);
    assert!(!stderr.contains("was not written by opentide"), "{stderr}");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "name: mine\n");

    // Warnings go to stderr.
    let (code, out, stderr) = opentide(&ws, &["setup", "ci", "gitlab", "--stdout", "--app-token"]);
    assert_eq!(code, 0, "{stderr}");
    assert!(out.starts_with("# Generated by opentide"), "{out}");
    assert!(stderr.contains("--app-token was ignored"), "{stderr}");
    assert!(!out.contains("--app-token was ignored"), "{out}");

    let (code, out, stderr) = opentide(&ws, &["--json", "setup", "ci", "github", "--stdout"]);
    assert_eq!(code, 2, "{out}{stderr}");
    assert!(
        stderr.contains("--stdout") || out.contains("--stdout"),
        "{out}{stderr}"
    );
    let (code, out, stderr) = opentide(&ws, &["setup", "ci", "github", "--stdout", "--plan"]);
    assert_eq!(code, 2, "{out}{stderr}");
}

/// `--app-token` is GitHub's; a regenerate without it keeps it and says so.
#[test]
fn app_token_is_kept_on_regenerate_and_ignored_elsewhere() {
    let (_scratch, ws) = tide_corpus();
    let path = ws.join(".github/workflows/opentide.yml");
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--app-token",
            "--default-branch",
            "main",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let first = std::fs::read_to_string(&path).unwrap();
    assert!(
        first.contains("actions/create-github-app-token@v3"),
        "{first}"
    );
    assert!(!stderr.contains("--app-token"), "{stderr}");

    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("keeping --app-token from .github/workflows/opentide.yml"),
        "{stderr}"
    );
    assert_eq!(std::fs::read_to_string(&path).unwrap(), first);

    // `--no-app-token` drops it, with no warning.
    let (code, _, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--no-app-token",
            "--default-branch",
            "main",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stderr}");
    assert!(!stderr.contains("keeping --app-token"), "{stderr}");
    let off = std::fs::read_to_string(&path).unwrap();
    assert!(!off.contains("app-token"), "{off}");
    // ... and it stays off on the next regenerate.
    let (code, _, stderr) = opentide(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stderr}");
    assert!(!stderr.contains("keeping --app-token"), "{stderr}");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), off);

    for provider in ["gitlab", "azure"] {
        let (code, stdout, stderr) = opentide(
            &ws,
            &[
                "setup",
                "ci",
                provider,
                "--app-token",
                "--default-branch",
                "main",
                "--yes",
            ],
        );
        assert_eq!(code, 0, "{stdout}{stderr}");
        assert!(
            stderr.contains(&format!(
                "--app-token was ignored: only GitHub Actions creates a GitHub App token, not {provider}"
            )),
            "{stderr}"
        );
    }
}

/// Jobs between the markers survive a regenerate, on each provider, and are
/// not named as dropped.
#[test]
fn the_user_owned_region_survives_a_regenerate() {
    let (_scratch, ws) = tide_corpus();
    let cases = [
        (
            "github",
            ".github/workflows/opentide.yml",
            "  mine:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo mine",
            "  # opentide:user-end",
        ),
        (
            "gitlab",
            ".gitlab-ci.yml",
            "mine:\n  script:\n    - echo mine",
            "# opentide:user-end",
        ),
        (
            "azure",
            "azure-pipelines.yml",
            "  - stage: Mine\n    jobs:\n      - job: mine\n        steps:\n          - script: echo mine",
            "  # opentide:user-end",
        ),
    ];
    for (provider, file, mine, end) in cases {
        let path = ws.join(file);
        let args = ["setup", "ci", provider, "--default-branch", "main", "--yes"];
        let (code, stdout, stderr) = opentide(&ws, &args);
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
        let generated = std::fs::read_to_string(&path).unwrap();
        assert!(generated.contains(&format!("{end}\n")), "{provider}");
        let edited = generated.replacen(end, &format!("{mine}\n{end}"), 1);
        std::fs::write(&path, &edited).unwrap();
        let (code, stdout, stderr) = opentide(&ws, &args);
        assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
        assert!(!stderr.contains("drops"), "{provider}: {stderr}");
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            edited,
            "{provider}"
        );
    }
}

/// A region whose markers cannot be read (an end marker missing, a second
/// region) is not replaced: the file is kept as it is, with a warning, as a
/// file that is not opentide's is; `--plan` shows `skip` and `--stdout` still
/// prints.
#[test]
fn an_unreadable_user_region_keeps_the_file() {
    let (_scratch, ws) = tide_corpus();
    let path = ws.join(".github/workflows/opentide.yml");
    let args = ["setup", "ci", "github", "--default-branch", "main", "--yes"];
    let (code, stdout, stderr) = opentide(&ws, &args);
    assert_eq!(code, 0, "{stdout}{stderr}");
    let generated = std::fs::read_to_string(&path).unwrap();

    let cases = [
        (
            "no end",
            generated.replacen("  # opentide:user-end", "  # (end marker deleted)", 1),
            "`# opentide:user-begin` has no `# opentide:user-end` after it",
        ),
        (
            "two regions",
            format!("{generated}  # opentide:user-begin\n  # opentide:user-end\n"),
            "more than one region",
        ),
    ];
    for (name, edited, why) in cases {
        std::fs::write(&path, &edited).unwrap();
        let (code, stdout, stderr) = opentide(&ws, &args);
        assert_eq!(code, 0, "{name}: {stdout}{stderr}");
        assert!(
            stderr
                .contains("the user-owned region of .github/workflows/opentide.yml cannot be read")
                && stderr.contains(why)
                && stderr.contains("so it was kept as it is"),
            "{name}: {stderr}"
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), edited, "{name}");
        let (code, stdout, _) = opentide(
            &ws,
            &[
                "setup",
                "ci",
                "github",
                "--default-branch",
                "main",
                "--plan",
            ],
        );
        assert_eq!(code, 0, "{name}");
        assert!(stdout.contains("skip"), "{name}: {stdout}");
        let (code, printed, stderr) = opentide(
            &ws,
            &[
                "setup",
                "ci",
                "github",
                "--default-branch",
                "main",
                "--stdout",
            ],
        );
        assert_eq!(code, 0, "{name}: {stderr}");
        assert!(printed.starts_with("# Generated by opentide"), "{name}");
        assert!(
            stderr.contains("so this output has none"),
            "{name}: {stderr}"
        );
    }
}

/// `--no-prune` (#1713): the production job only warns about deleted rule
/// files; the header records it, so a regenerate keeps it and says so, and
/// `--prune` turns it back on. On every provider.
#[test]
fn no_prune_is_recorded_and_kept_on_regenerate() {
    let (_scratch, ws) = tide_corpus();
    for (provider, file) in [
        ("github", ".github/workflows/opentide.yml"),
        ("gitlab", ".gitlab-ci.yml"),
        ("azure", "azure-pipelines.yml"),
    ] {
        let path = ws.join(file);
        let generate = |flag: Option<&str>| {
            let mut args = vec!["setup", "ci", provider, "--default-branch", "main", "--yes"];
            args.extend(flag);
            let (code, stdout, stderr) = opentide(&ws, &args);
            assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
            (std::fs::read_to_string(&path).unwrap(), stderr)
        };
        let (pruned, _) = generate(None);
        assert!(
            pruned.contains("opentide deploy --strategy RELEASE --prune --skip-unconfigured"),
            "{provider}: {pruned}"
        );

        let (off, stderr) = generate(Some("--no-prune"));
        assert!(!off.contains("--prune "), "{provider}: {off}");
        assert!(!off.contains("--prune\n"), "{provider}: {off}");
        let first = off.lines().next().unwrap();
        assert!(
            first.contains(" --no-prune --backtest`"),
            "{provider}: {first}"
        );
        assert!(off.contains("opentide deploy --strategy RELEASE --skip-unconfigured"));
        assert!(!stderr.contains("keeping --no-prune"), "{stderr}");

        // A regenerate without the flag keeps it, and says so.
        let (kept, stderr) = generate(None);
        assert_eq!(kept, off, "{provider}");
        assert!(
            stderr.contains(&format!("keeping --no-prune from {file}")),
            "{provider}: {stderr}"
        );

        // `--prune` turns it back on, and the header forgets it.
        let (on, stderr) = generate(Some("--prune"));
        assert_eq!(on, pruned, "{provider}");
        assert!(!stderr.contains("keeping --no-prune"), "{stderr}");
    }
}

/// The nightly drift pipeline's own file belongs to opentide only while it
/// says so: `--no-drift` removes a generated one, leaves the user's alone, and
/// `--drift` never overwrites a file that does not start with opentide's header.
#[test]
fn no_drift_removes_the_generated_drift_file_and_a_file_that_is_not_ours_is_never_touched() {
    let (_scratch, ws) = tide_corpus();
    let drift_file = ws.join(".github/workflows/opentide-drift.yml");
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(drift_file.exists());
    assert!(
        std::fs::read_to_string(&drift_file)
            .unwrap()
            .starts_with("# Generated by opentide")
    );
    // A plan says it would remove it, and removes nothing.
    let (code, stdout, stderr) = opentide(
        &ws,
        &["--json", "setup", "ci", "github", "--no-drift", "--plan"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(stdout.contains("\"delete\":1"), "{stdout}");
    assert!(drift_file.exists());
    // `--no-drift` removes it, and the main pipeline stays.
    let (code, stdout, stderr) = opentide(
        &ws,
        &["--json", "setup", "ci", "github", "--no-drift", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(stdout.contains("\"removed\""), "{stdout}");
    assert!(!drift_file.exists(), "{stdout}");
    assert!(ws.join(".github/workflows/opentide.yml").exists());
    // A file of the user's at that path is not removed by `--no-drift`...
    std::fs::write(&drift_file, "name: mine\non: push\n").unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--no-drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert_eq!(
        std::fs::read_to_string(&drift_file).unwrap(),
        "name: mine\non: push\n"
    );
    // ... and `--drift` refuses to overwrite it.
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--drift", "--yes"]);
    assert_eq!(code, 1, "{stdout}{stderr}");
    assert!(
        format!("{stdout}{stderr}").contains("was not generated by opentide"),
        "{stdout}{stderr}"
    );
    assert_eq!(
        std::fs::read_to_string(&drift_file).unwrap(),
        "name: mine\non: push\n"
    );
}

/// The first line of a pipeline: its `regenerate with` header.
fn header_of(path: &Path) -> String {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .next()
        .unwrap()
        .to_owned()
}

/// The options of the nightly drift run (#3591) are recorded in the header of
/// each provider's pipeline, and a regenerate keeps them, as `--prune` is kept:
/// a flag given again replaces its value, `--no-drift` then `--drift` starts
/// over, and the files written are the same byte for byte.
#[test]
fn a_regenerate_keeps_the_drift_options_and_a_flag_replaces_one() {
    for (provider, main, drift_file) in [
        (
            "github",
            ".github/workflows/opentide.yml",
            Some(".github/workflows/opentide-drift.yml"),
        ),
        ("gitlab", ".gitlab-ci.yml", None),
        ("azure", "azure-pipelines.yml", Some("opentide-drift.yml")),
    ] {
        keeps_and_replaces(provider, main, drift_file);
    }
}

/// One provider of [`a_regenerate_keeps_the_drift_options_and_a_flag_replaces_one`].
fn keeps_and_replaces(provider: &str, main: &str, drift_file: Option<&str>) {
    let (_scratch, ws) = tide_corpus();
    let first = [
        "--drift",
        "--drift-strategy",
        "PREVIEW",
        "--drift-platform",
        "sentinel",
        "--drift-schedule",
        "0 4 * * 1",
        "--no-drift-issue",
        "--drift-fix-pr",
    ];
    let mut words = vec!["setup", "ci", provider];
    words.extend(first);
    words.push("--yes");
    let (code, stdout, stderr) = opentide(&ws, &words);
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    // Azure never files an issue: the flag warns and is not recorded.
    let issue = if provider == "azure" {
        assert!(
            stderr.contains("--no-drift-issue has no effect on azure"),
            "{stderr}"
        );
        ""
    } else {
        " --no-drift-issue"
    };
    let recorded = format!(
        "--drift --drift-strategy PREVIEW --drift-platform sentinel --drift-schedule '0 4 * * 1'{issue} --drift-fix-pr --backtest`"
    );
    assert!(header_of(&ws.join(main)).ends_with(&recorded), "{provider}");
    let drift_text = drift_file.map(|file| std::fs::read_to_string(ws.join(file)).unwrap());
    let written = std::fs::read_to_string(ws.join(main)).unwrap();
    // Regenerate with nothing about drift: everything is kept, and the
    // warning says so.
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", provider, "--yes"]);
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    assert!(
        stderr.contains(&format!("keeping --drift-strategy PREVIEW --drift-platform sentinel --drift-schedule '0 4 * * 1'{issue} --drift-fix-pr from")),
        "{provider}: {stderr}"
    );
    assert_eq!(
        std::fs::read_to_string(ws.join(main)).unwrap(),
        written,
        "{provider}"
    );
    if let Some(file) = drift_file {
        assert_eq!(
            std::fs::read_to_string(ws.join(file)).ok(),
            drift_text,
            "{provider}"
        );
    }
    // One flag replaces its value and keeps the rest.
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            provider,
            "--drift-strategy",
            "RELEASE",
            "--drift-issue",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    assert!(
        header_of(&ws.join(main)).ends_with(
            "--drift --drift-platform sentinel --drift-schedule '0 4 * * 1' --drift-fix-pr --backtest`"
        ),
        "{provider}: {}",
        header_of(&ws.join(main))
    );
    assert!(
        stderr.contains(
            "keeping --drift-platform sentinel --drift-schedule '0 4 * * 1' --drift-fix-pr from"
        ),
        "{provider}: {stderr}"
    );
    turns_off_and_starts_over(&ws, provider, main);
}

/// The end of [`keeps_and_replaces`]: `--no-drift-fix-pr`, a schedule back to
/// the default, and `--no-drift` then `--drift`.
fn turns_off_and_starts_over(ws: &Path, provider: &str, main: &str) {
    let (code, stdout, stderr) = opentide(
        ws,
        &[
            "setup",
            "ci",
            provider,
            "--no-drift-fix-pr",
            "--drift-schedule",
            "17 3 * * *",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    assert!(
        header_of(&ws.join(main)).ends_with("--drift --drift-platform sentinel --backtest`"),
        "{provider}: {}",
        header_of(&ws.join(main))
    );
    // `--no-drift` and then `--drift` starts over.
    let (code, stdout, stderr) = opentide(ws, &["setup", "ci", provider, "--no-drift", "--yes"]);
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    assert!(!header_of(&ws.join(main)).contains("drift"), "{provider}");
    let (code, stdout, stderr) = opentide(ws, &["setup", "ci", provider, "--drift", "--yes"]);
    assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
    assert!(
        header_of(&ws.join(main)).ends_with(
            "setup ci {provider} --drift --backtest`"
                .replace("{provider}", provider)
                .as_str()
        ),
        "{provider}"
    );
    assert!(!stderr.contains("keeping --drift"), "{provider}: {stderr}");
}

/// Drift options are checked where they are given: a schedule that is no cron
/// and a platform the repository does not enable are usage errors that write
/// nothing; options without `--drift` are ignored with a warning; and a
/// recorded platform the repository no longer enables is dropped with one.
#[test]
fn bad_drift_options_are_refused_and_stale_ones_are_dropped() {
    let (_scratch, ws) = tide_corpus();
    for (flags, message) in [
        (
            &["--drift-schedule", "61 3 * * *"][..],
            "is not a schedule: the minute field has `61`",
        ),
        (&["--drift-schedule", "daily"][..], "a cron has five fields"),
        (
            &["--drift-platform", "datadog"][..],
            "\"datadog\" is not an enabled platform",
        ),
    ] {
        let mut words = vec!["setup", "ci", "github", "--drift"];
        words.extend(flags);
        words.push("--yes");
        let (code, stdout, stderr) = opentide(&ws, &words);
        assert_eq!(code, 2, "{flags:?}: {stdout}{stderr}");
        assert!(
            format!("{stdout}{stderr}").contains(message),
            "{flags:?}: {stdout}{stderr}"
        );
        assert!(!ws.join(".github/workflows").exists(), "{flags:?}");
    }
    // An unknown platform id is clap's own refusal.
    let (code, _, _) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--drift",
            "--drift-platform",
            "nope",
            "--yes",
        ],
    );
    assert_eq!(code, 2);
    // Without --drift, nothing is written for them, and the warning says so.
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--drift-strategy",
            "PREVIEW",
            "--no-drift-issue",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("--drift-strategy, --no-drift-issue were ignored: the nightly drift run is off; pass --drift"),
        "{stderr}"
    );
    assert!(!ws.join(".github/workflows/opentide-drift.yml").exists());
    // A pipeline whose header records a platform this repository does not enable.
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--drift",
            "--drift-platform",
            "sentinel",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let main = ws.join(".github/workflows/opentide.yml");
    let text = std::fs::read_to_string(&main).unwrap();
    std::fs::write(
        &main,
        text.replacen("--drift-platform sentinel", "--drift-platform datadog", 1),
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        stderr.contains("dropping --drift-platform datadog from"),
        "{stderr}"
    );
    assert!(
        header_of(&main).ends_with("setup ci github --drift --backtest`"),
        "{}",
        header_of(&main)
    );
}

/// With the run turned off, its recorded options are dropped, and not checked
/// against the repository: nothing is said of a platform it no longer enables.
#[test]
fn a_regenerate_with_drift_off_drops_the_recorded_options_without_a_word() {
    let (_scratch, ws) = tide_corpus();
    let main = ws.join(".github/workflows/opentide.yml");
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--drift",
            "--drift-platform",
            "sentinel",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let text = std::fs::read_to_string(&main).unwrap();
    std::fs::write(
        &main,
        text.replacen("--drift-platform sentinel", "--drift-platform datadog", 1),
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--no-drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!stderr.contains("dropping --drift-platform"), "{stderr}");
    assert!(!header_of(&main).contains("drift"), "{}", header_of(&main));
}

/// The `setup` group takes the same options and hands them to its CI step.
#[test]
fn the_setup_group_passes_the_drift_options_to_its_ci_step() {
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "--ci",
            "github",
            "--drift",
            "--drift-strategy",
            "PREVIEW",
            "--drift-fix-pr",
            "--drift-platform",
            "sentinel",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        header_of(&ws.join(".github/workflows/opentide.yml")).ends_with(
            "--drift --drift-strategy PREVIEW --drift-platform sentinel --drift-fix-pr --backtest`"
        ),
        "{}",
        header_of(&ws.join(".github/workflows/opentide.yml"))
    );
    // Without a pipeline to write, they are ignored with the group's warning.
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "--drift-strategy",
            "PREVIEW",
            "--drift-fix-pr",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        format!("{stdout}{stderr}").contains("CI flags --drift-strategy, --drift-fix-pr were ignored because no CI platform was selected"),
        "{stdout}{stderr}"
    );
}

/// One job holds one environment's credentials and one deploy lock, so
/// `--drift-strategy all` is a usage error on every provider and in the group,
/// with or without `--drift`, and a header that recorded it names the flag.
#[test]
fn drift_strategy_all_is_refused_and_says_why() {
    let (_scratch, ws) = tide_corpus();
    for words in [
        &[
            "setup",
            "ci",
            "github",
            "--drift",
            "--drift-strategy",
            "all",
            "--yes",
        ][..],
        &[
            "setup",
            "ci",
            "gitlab",
            "--drift",
            "--drift-strategy",
            "all",
            "--yes",
        ],
        &[
            "setup",
            "ci",
            "azure",
            "--drift",
            "--drift-strategy",
            "all",
            "--yes",
        ],
        &["setup", "ci", "github", "--drift-strategy", "all", "--yes"],
        &[
            "setup",
            "--ci",
            "github",
            "--drift",
            "--drift-strategy",
            "all",
            "--yes",
        ],
    ] {
        let (code, stdout, stderr) = opentide(&ws, words);
        let both = format!("{stdout}{stderr}");
        assert_eq!(code, 2, "{words:?}: {both}");
        assert!(
            both.contains("one job holds one environment's credentials and one deploy lock"),
            "{words:?}: {both}"
        );
        assert!(
            !ws.join(".github/workflows").exists() && !ws.join(".gitlab-ci.yml").exists(),
            "{words:?}"
        );
    }
    // Regenerating a pipeline whose header records it (an unreleased build
    // wrote that) is the same error, naming the flag; giving a strategy fixes it.
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    let main = ws.join(".github/workflows/opentide.yml");
    let text = std::fs::read_to_string(&main).unwrap();
    std::fs::write(
        &main,
        text.replacen("--drift", "--drift --drift-strategy all", 1),
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--yes"]);
    assert_eq!(code, 2, "{stdout}{stderr}");
    assert!(
        format!("{stdout}{stderr}").contains("records --drift-strategy all"),
        "{stdout}{stderr}"
    );
    let (code, stdout, stderr) = opentide(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--drift-strategy",
            "RELEASE",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(
        header_of(&main).ends_with("setup ci github --drift --backtest`"),
        "{}",
        header_of(&main)
    );
    // Turning drift off drops the recorded options, which are not validated.
    let text = std::fs::read_to_string(&main).unwrap();
    std::fs::write(
        &main,
        text.replacen("--drift", "--drift --drift-strategy all", 1),
    )
    .unwrap();
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--no-drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!header_of(&main).contains("drift"), "{}", header_of(&main));
}

/// The lines of the `run: |` block of the step named `step` in a workflow, as
/// the shell reads them.
fn step_script(workflow: &str, step: &str) -> String {
    let lines: Vec<&str> = workflow.lines().collect();
    let at = lines
        .iter()
        .position(|line| line.trim_start().starts_with(&format!("- name: {step}")))
        .unwrap_or_else(|| panic!("no step {step}"));
    let run = at
        + lines[at..]
            .iter()
            .position(|line| line.trim_start() == "run: |")
            .unwrap();
    let indent = lines[run + 1].len() - lines[run + 1].trim_start().len();
    lines[run + 1..]
        .iter()
        .take_while(|line| line.trim().is_empty() || line.len() - line.trim_start().len() >= indent)
        .map(|line| line.get(indent..).unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n")
}

/// What the generated drift job passes to `opentide` is what the real command
/// line accepts: every argv the job runs (the comparison and `drift fix`) is
/// parsed by the real `Cli`, so a flag or a repeat the command refuses fails
/// here, not in a nightly run.
fn check_drift_argv(cases: &[(&str, &[&str], &str)]) {
    use clap::Parser;
    use std::os::unix::fs::PermissionsExt;
    for &(strategy, platforms, manual) in cases {
        let (_scratch, ws) = tide_corpus();
        let mut words = vec![
            "setup",
            "ci",
            "github",
            "--drift",
            "--drift-strategy",
            strategy,
            "--drift-fix-pr",
        ];
        for platform in platforms {
            words.extend(["--drift-platform", platform]);
        }
        words.push("--yes");
        let (code, stdout, stderr) = opentide(&ws, &words);
        assert_eq!(code, 0, "{stdout}{stderr}");
        let workflow =
            std::fs::read_to_string(ws.join(".github/workflows/opentide-drift.yml")).unwrap();
        let work = ws.join("run");
        std::fs::create_dir_all(work.join("opentide-reports")).unwrap();
        let bin = ws.join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        for (name, body) in [
            ("opentide", "#!/bin/sh\necho \"$*\" >> \"$LOG\"\nexit 0\n"),
            ("gh", "#!/bin/sh\nexit 0\n"),
        ] {
            let path = bin.join(name);
            std::fs::write(&path, body).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        for args in [
            &["init", "-q"][..],
            &["commit", "-q", "--allow-empty", "-m", "x"],
        ] {
            let status = std::process::Command::new("git")
                .args(["-c", "user.name=t", "-c", "user.email=t@t"])
                .args(args)
                .current_dir(&work)
                .status()
                .unwrap();
            assert!(status.success());
        }
        let log = ws.join("argv.log");
        for step in [
            "Compare the tenants with the repository",
            "Write the repository findings back in a pull request",
        ] {
            let script = step_script(&workflow, step);
            let output = std::process::Command::new("bash")
                .current_dir(&work)
                .env(
                    "PATH",
                    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap()),
                )
                .env("LOG", &log)
                .env("GITHUB_OUTPUT", "/dev/null")
                .env("GITHUB_STEP_SUMMARY", "/dev/null")
                .env("RUN_URL", "u")
                .env("OPENTIDE_DRIFT_PLATFORM", manual)
                .args(["-e", "-c", &script])
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{step}: {stderr}");
        }
        let calls = std::fs::read_to_string(&log).unwrap();
        let drift_calls: Vec<&str> = calls
            .lines()
            .filter(|line| line.contains("drift"))
            .collect();
        assert_eq!(drift_calls.len(), 2, "{calls}");
        for line in drift_calls {
            let mut argv = vec!["opentide"];
            argv.extend(line.split_whitespace());
            if let Err(error) = opentide_cli::tree::Cli::try_parse_from(&argv) {
                panic!("the real command line refuses `{line}`: {error}");
            }
            let expected: Vec<&str> = if manual.is_empty() {
                platforms.to_vec()
            } else {
                manual.split_whitespace().collect()
            };
            for platform in &expected {
                assert!(line.contains(&format!("--platform {platform}")), "{line}");
            }
            assert_eq!(line.matches("--platform").count(), expected.len(), "{line}");
            assert!(line.contains(&format!("--strategy {strategy}")), "{line}");
        }
    }
}

#[test]
fn the_argv_the_drift_job_runs_is_one_the_real_command_line_parses() {
    check_drift_argv(&[
        ("RELEASE", &["sentinel"], ""),
        ("PREVIEW", &[], ""),
        ("RELEASE", &[], ""),
        // A manual run's platforms replace the generated ones.
        ("RELEASE", &["splunk"], "sentinel elastic"),
    ]);
}

/// `--drift-platform` is repeatable: one `--platform` each. `opentide drift`
/// and `opentide drift fix` take `--platform` once until drift 1.8 makes it
/// repeatable, so this fails until that change is in this branch.
#[test]
fn several_drift_platforms_are_several_platform_flags_of_the_real_command_line() {
    check_drift_argv(&[("PREVIEW", &["sentinel", "elastic"], "")]);
}

/// The default and `--backtest` write the same pipeline, with a backtest step
/// for each enabled platform that can backtest (the corpus enables Sentinel)
/// and the flag in the header; `--no-backtest` writes none and records nothing.
#[test]
fn the_backtest_toggle_writes_a_step_per_enabled_platform_that_can_backtest() {
    for provider in ["github", "gitlab", "azure"] {
        let mut written = Vec::new();
        for flag in [None, Some("--backtest"), Some("--no-backtest")] {
            let (_scratch, ws) = tide_corpus();
            let mut words = vec!["setup", "ci", provider, "--yes"];
            words.extend(flag);
            let (code, stdout, stderr) = opentide(&ws, &words);
            assert_eq!(code, 0, "{provider} {flag:?}\n{stdout}{stderr}");
            let path = match provider {
                "github" => ".github/workflows/opentide.yml",
                "gitlab" => ".gitlab-ci.yml",
                _ => "azure-pipelines.yml",
            };
            written.push(std::fs::read_to_string(ws.join(path)).unwrap());
        }
        let step = "opentide backtest --changed --platform sentinel --format markdown --output opentide-reports/backtest-sentinel.md";
        assert!(written[0].contains(step), "{provider}\n{}", written[0]);
        assert_eq!(written[0], written[1], "{provider}");
        assert!(
            written[0]
                .lines()
                .take(3)
                .any(|line| line.contains("--backtest")),
            "{provider}: the header records the flag"
        );
        assert!(!written[2].contains("opentide backtest"), "{provider}");
        assert!(!written[2].contains("--backtest"), "{provider}");
    }
}

/// `--no-backtest` on a pipeline that is not opentide's leaves it as it is.
#[test]
fn no_backtest_leaves_a_pipeline_opentide_did_not_write_untouched() {
    let (_scratch, ws) = tide_corpus();
    let path = ws.join(".github/workflows/opentide.yml");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, "name: mine\non: push\n").unwrap();
    let (code, stdout, stderr) =
        opentide(&ws, &["setup", "ci", "github", "--no-backtest", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        "name: mine\non: push\n",
        "{stdout}{stderr}"
    );
}

/// `--stdout` prints the pipeline and writes nothing, so it removes nothing
/// either: a generated drift file survives `--no-drift --stdout`.
#[test]
fn no_drift_with_stdout_removes_nothing() {
    let (_scratch, ws) = tide_corpus();
    let drift_file = ws.join(".github/workflows/opentide-drift.yml");
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(drift_file.exists());
    let (code, stdout, stderr) =
        opentide(&ws, &["setup", "ci", "github", "--no-drift", "--stdout"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(drift_file.exists(), "{stdout}");
    assert!(!stdout.contains("Removed"), "{stdout}");
}

/// A run whose only change is the removal of the drift file says `Removed
/// <path>`, not "Nothing written"; and the summary names what each written
/// file is for.
#[test]
fn a_run_that_only_removes_the_drift_file_says_so() {
    let (_scratch, ws) = tide_corpus();
    let drift_file = ws.join(".github/workflows/opentide-drift.yml");
    let main = ws.join(".github/workflows/opentide.yml");
    let (code, stdout, stderr) = opentide(&ws, &["setup", "ci", "github", "--drift", "--yes"]);
    assert_eq!(code, 0, "{stdout}{stderr}");
    // The summary lists each file with its purpose.
    assert!(
        stdout.contains(".github/workflows/opentide.yml")
            && stdout.contains("GitHub Actions pipeline"),
        "{stdout}"
    );
    assert!(
        stdout.contains("GitHub Actions nightly drift run"),
        "{stdout}"
    );
    // The main pipeline becomes the user's own: kept, so nothing is written
    // but the removal.
    std::fs::write(&main, "name: mine\non: push\n").unwrap();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["--json", "setup", "ci", "github", "--no-drift", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!drift_file.exists(), "{stdout}");
    assert!(
        stdout.contains("\"message\":\"Removed .github/workflows/opentide-drift.yml\""),
        "{stdout}"
    );
}

/// The text of `text` from the first `start` to the next `end` after it.
fn between<'a>(text: &'a str, start: &str, end: &str) -> &'a str {
    let from = text
        .find(start)
        .unwrap_or_else(|| panic!("{start}\n{text}"));
    let rest = &text[from..];
    &rest[..rest[start.len()..]
        .find(end)
        .map_or(rest.len(), |at| at + start.len())]
}

/// The lines of the job that starts at the line `header`, up to the next line
/// indented as little as it is.
fn job_of<'a>(text: &'a str, header: &str) -> &'a str {
    let from = text
        .find(header)
        .unwrap_or_else(|| panic!("{header}\n{text}"));
    let indent = header.len() - header.trim_start().len();
    let rest = &text[from..];
    let mut end = rest.len();
    let mut offset = 0;
    for (number, line) in rest.split_inclusive('\n').enumerate() {
        let leading = line.len() - line.trim_start().len();
        if number > 0 && !line.trim().is_empty() && leading <= indent {
            end = offset;
            break;
        }
        offset += line.len();
    }
    &rest[..end]
}

/// The CrowdStrike tenant `falcon`, with `table` after its `setup`.
fn falcon_workspace(table: &str) -> (tempfile::TempDir, std::path::PathBuf) {
    let (scratch, ws) = tide_corpus();
    std::fs::write(
        ws.join(".opentide/configurations/platforms/crowdstrike.toml"),
        format!("[platform]\nenabled = true\n\n[[tenants]]\nname = \"falcon\"\n[tenants.setup]\napi = \"https://api.crowdstrike.invalid\"\ncustomer_id = \"cid\"\nclient_id = \"$FALCON_ID\"\nclient_secret = \"$FALCON_SECRET\"\n{table}"),
    )
    .unwrap();
    (scratch, ws)
}

/// A tenant's `[tenants.backtest]` credential is the one the backtest step
/// maps and the header lists; the deploy steps keep the `setup`'s, and a
/// tenant with no table falls back to its `setup`'s, on every provider.
#[test]
fn the_backtest_step_maps_the_tenants_backtest_credential() {
    let table = "[tenants.backtest]\nclient_id = \"$FALCON_RO_ID\"\nclient_secret = \"$FALCON_RO_SECRET\"\n";
    for (with_table, step_names, other_names) in [
        (
            true,
            ["FALCON_RO_ID", "FALCON_RO_SECRET"],
            ["FALCON_ID", "FALCON_SECRET"],
        ),
        (
            false,
            ["FALCON_ID", "FALCON_SECRET"],
            ["FALCON_RO_ID", "FALCON_RO_SECRET"],
        ),
    ] {
        let (_scratch, ws) = falcon_workspace(if with_table { table } else { "" });
        for provider in ["github", "gitlab", "azure"] {
            let words = ["setup", "ci", provider, "--default-branch", "main", "--yes"];
            let (code, stdout, stderr) = opentide(&ws, &words);
            assert_eq!(code, 0, "{provider}: {stdout}{stderr}");
            let path = match provider {
                "github" => ".github/workflows/opentide.yml",
                "gitlab" => ".gitlab-ci.yml",
                _ => "azure-pipelines.yml",
            };
            let text = std::fs::read_to_string(ws.join(path)).unwrap();
            // The header lists the backtest credential, and the deploy
            // credential the deploy steps still map.
            for name in ["FALCON_ID", "FALCON_SECRET"] {
                assert!(text.contains(&format!("#   {name}\n")), "{provider} {name}");
            }
            assert_eq!(
                text.contains("#   FALCON_RO_ID\n"),
                with_table,
                "{provider}"
            );
            let step = match provider {
                "github" => between(
                    &text,
                    "- name: Backtest crowdstrike rules",
                    "- name: Summarise",
                ),
                "gitlab" => between(&text, "\nvalidate_backtest_crowdstrike:", "\n\n"),
                _ => between(&text, "- job: validate_backtest_crowdstrike", "- job:"),
            };
            let deploy = match provider {
                "github" => job_of(&text, "  deploy_production:"),
                "gitlab" => "",
                _ => job_of(&text, "      - deployment: deploy_production"),
            };
            if provider == "gitlab" {
                // GitLab maps no variable: its CI/CD variables are the
                // environment, and the header tells which to set.
                assert!(!step.contains("FALCON"), "{step}");
                continue;
            }
            for name in step_names {
                assert!(step.contains(name), "{provider} {name}\n{step}");
            }
            for name in other_names {
                assert!(!step.contains(name), "{provider} {name}\n{step}");
            }
            // The deploy keeps the `setup`'s credential, table or not.
            assert!(deploy.contains("FALCON_SECRET"), "{provider}");
            assert!(!deploy.contains("FALCON_RO_SECRET"), "{provider}");
        }
    }
}

/// The staging cleanup (deployment-state CI requirement 10) is a file of its
/// own on GitHub and Azure, written with the staging job and removed by
/// `--no-staging`; a file there that opentide did not write refuses the run
/// and is never removed. GitLab's job is in `.gitlab-ci.yml`.
#[test]
fn the_staging_cleanup_file_follows_the_staging_job() {
    for (provider, path) in [
        ("github", ".github/workflows/opentide-staging-cleanup.yml"),
        ("azure", "opentide-staging-cleanup.yml"),
    ] {
        let (_scratch, ws) = tide_corpus();
        let cleanup = ws.join(path);
        let words = ["--default-branch", "main", "--yes"];
        let (code, stdout, stderr) =
            opentide(&ws, &[&["setup", "ci", provider][..], &words].concat());
        assert_eq!(code, 0, "{stdout}{stderr}");
        let text = std::fs::read_to_string(&cleanup).unwrap();
        assert!(text.starts_with("# Generated by opentide"), "{text}");
        assert!(text.contains("opentide deploy retire-staging"), "{text}");
        assert!(stdout.contains("staging cleanup"), "{stdout}");

        let (code, stdout, stderr) = opentide(
            &ws,
            &[&["setup", "ci", provider, "--no-staging"][..], &words].concat(),
        );
        assert_eq!(code, 0, "{stdout}{stderr}");
        assert!(!cleanup.exists(), "{provider}: {stdout}");

        std::fs::write(&cleanup, "name: mine\n").unwrap();
        let (code, stdout, stderr) =
            opentide(&ws, &[&["setup", "ci", provider][..], &words].concat());
        assert_ne!(code, 0, "{provider}: {stdout}{stderr}");
        assert!(
            format!("{stdout}{stderr}").contains("was not generated by opentide"),
            "{stdout}{stderr}"
        );
        assert_eq!(std::fs::read_to_string(&cleanup).unwrap(), "name: mine\n");
        let (code, stdout, stderr) = opentide(
            &ws,
            &[&["setup", "ci", provider, "--no-staging"][..], &words].concat(),
        );
        assert_eq!(code, 0, "{stdout}{stderr}");
        assert!(cleanup.exists(), "{provider}: the user's file is kept");
    }
    let (_scratch, ws) = tide_corpus();
    let (code, stdout, stderr) = opentide(
        &ws,
        &["setup", "ci", "gitlab", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}{stderr}");
    let gitlab = std::fs::read_to_string(ws.join(".gitlab-ci.yml")).unwrap();
    assert!(gitlab.contains("\nstaging_cleanup:\n"), "{gitlab}");
}
