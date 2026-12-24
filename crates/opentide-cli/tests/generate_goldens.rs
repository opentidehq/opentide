//! Behaviour of `generate` and `setup ci` (UC-3.2, #824; UC-3.2c, #916)
//! beyond what the snapshot suite (`cli_snapshots.rs`) records: runs in
//! process through [`opentide_cli::run`] on a copy of a fixture, for the
//! cases that need their own setup (a failure part-way, a branch, a renamed
//! rule, a refused configuration).

#![cfg(unix)]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken recording is a failure"
)]

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/replay.rs"]
mod replay;
use replay::{Buffer, fixture};

/// A phase that fails writes nothing: a threat without `metadata.version`
/// fails the objects table after the Navigator layer rendered, and neither
/// export is written (opentide 0.23.0 wrote them one after another, leaving the
/// layer of a run that failed for CI to publish).
#[test]
fn exports_are_not_written_when_one_fails() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let threat = ws.join("objects/threats/threat-0001-simulated-actor.yaml");
    let text = std::fs::read_to_string(&threat).unwrap();
    assert!(text.contains("  version: 1\n"));
    std::fs::write(&threat, text.replace("  version: 1\n", "")).unwrap();
    let sink: Sink = Arc::new(Mutex::new(Buffer::default()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.clone()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = ["--json", "generate", "exports"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("HOME".to_owned(), home.display().to_string())]),
    );
    let (mut out, mut err) = (Vec::new(), Buffer::default());
    let exit_code = run(&argv, &env, &host, &mut out, &mut err);
    let stdout = String::from_utf8(out).unwrap();
    assert_eq!(exit_code, 1, "{stdout}");
    assert!(
        stdout.contains(r#""message":"exports: missing key `version` while rendering 00000000-0000-4000-8001-000000000001""#),
        "{stdout}"
    );
    let exports = ws.join(".opentide/exports");
    assert!(!exports.join("attack-navigator.json").exists());
    assert!(!exports.join("objects.export.json").exists());
    assert!(!exports.join("revisions.export.json").exists());
}

/// Runs `args` in `ws` in json mode; the exit code and stdout.
fn run_json(ws: &Path, words: &[&str]) -> (i32, String) {
    run_json_with(ws, words, &[])
}

/// [`run_json`] with `extra` added to the environment.
fn run_json_with(ws: &Path, words: &[&str], extra: &[(&str, &str)]) -> (i32, String) {
    let sink: Sink = Arc::new(Mutex::new(Buffer::default()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = std::iter::once("--json")
        .chain(words.iter().copied())
        .map(str::to_owned)
        .collect();
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([
                ("HOME".to_owned(), home.display().to_string()),
                ("PATH".to_owned(), std::env::var("PATH").unwrap_or_default()),
            ])
            .chain(
                extra
                    .iter()
                    .map(|(key, value)| ((*key).to_owned(), (*value).to_owned())),
            ),
    );
    let (mut out, mut err) = (Vec::new(), Buffer::default());
    let exit_code = run(&argv, &env, &host, &mut out, &mut err);
    (exit_code, String::from_utf8(out).unwrap())
}

/// The visibility export is written only when asked for, and a run without
/// it removes the one an earlier run wrote; an inflight shard of an open pull
/// request is previewed in the bundle, a newer version replacing the
/// committed object.
#[test]
fn the_explorer_publishes_only_what_this_run_chose() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let exports = ws.join(".opentide/exports");
    let visibility = exports.join("explorer.visibility.json");
    let (code, stdout) = run_json(
        &ws,
        &[
            "generate",
            "explorer",
            "--include-visibility",
            "--visibility-tlp",
            "GREEN ",
        ],
    );
    assert_eq!(code, 0, "{stdout}");
    let written: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&visibility).unwrap()).unwrap();
    assert_eq!(written["tlp"], "green");
    // A newer version of the rule that passes its model check.
    let mut previewed = object_json(&ws.join("objects/rules/rule-0001-sentinel-kql.yaml"));
    previewed["name"] = "Previewed".into();
    previewed["metadata"]["version"] = 2.into();
    previewed["configurations"]["sentinel"]["status"] = "PRODUCTION".into();
    std::fs::write(
        ws.join(".opentide/inflight/00000000-0000-4000-8003-000000000001.json"),
        serde_json::json!({"schema": "inflight.shard::1.0", "object": previewed}).to_string(),
    )
    .unwrap();
    let (code, stdout) = run_json(&ws, &["generate", "explorer"]);
    assert_eq!(code, 0, "{stdout}");
    assert!(!visibility.exists());
    let bundle: serde_json::Value =
        serde_json::from_slice(&std::fs::read(exports.join("explorer.bundle.json")).unwrap())
            .unwrap();
    let rule = &bundle["models"]["rule"]["00000000-0000-4000-8003-000000000001"];
    assert_eq!(rule["name"], "Previewed");
    assert_eq!(
        bundle["stagingIndex"]["productionObjects"],
        serde_json::json!(["00000000-0000-4000-8003-000000000001"])
    );
}

/// An object file as JSON.
fn object_json(path: &Path) -> serde_json::Value {
    let text = std::fs::read_to_string(path).unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let json = opentide_compile::json::Json::from_node(document.root_node().unwrap());
    serde_json::from_str(&json.to_compact()).unwrap()
}

/// Every file under `dir`, by its path from `dir`, with its bytes.
fn files_under(dir: &Path) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let mut found = std::collections::BTreeMap::new();
    let mut folders = vec![dir.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
            } else {
                let bytes = std::fs::read(&path).unwrap();
                found.insert(path.strip_prefix(dir).unwrap().to_path_buf(), bytes);
            }
        }
    }
    found
}

/// One open pull request's preview whose object fails its model check (a
/// typo'd date, as RE-02 found on a real main) is left out with a warning
/// naming its shard, object and pull request: `generate docs` and `generate
/// explorer` exit 0, the committed object's page is the one written, a new
/// object's page is not, and every other page is as without the shard.
#[test]
fn an_invalid_inflight_preview_is_left_out_with_a_warning() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let docs = ws.join("docs");
    let before = files_under(&docs);
    let (code, stdout) = run_json(&ws, &["generate", "explorer"]);
    assert_eq!(code, 0, "{stdout}");
    let bundle_path = ws.join(".opentide/exports/explorer.bundle.json");
    let bundle = || -> serde_json::Value {
        serde_json::from_slice(&std::fs::read(&bundle_path).unwrap()).unwrap()
    };
    let models_before = bundle()["models"].clone();
    let rule = object_json(&ws.join("objects/rules/rule-0002-defender-kql.yaml"));
    let mut newer = rule.clone();
    newer["name"] = "Typo Rule".into();
    newer["metadata"]["version"] = 2.into();
    newer["metadata"]["created"] = "20256-11-06".into();
    let mut added = rule;
    added["name"] = "New Typo Rule".into();
    added["metadata"]["uuid"] = "00000000-0000-4000-8003-00000000aaaa".into();
    added["metadata"]["modified"] = "2026-11-24S".into();
    let inflight = ws.join(".opentide/inflight");
    std::fs::create_dir_all(&inflight).unwrap();
    let shard = |object: serde_json::Value, change: serde_json::Value| {
        serde_json::json!({"schema": "inflight.shard::1.0", "object": object, "change": change})
            .to_string()
    };
    std::fs::write(
        inflight.join("00000000-0000-4000-8003-000000000002.json"),
        shard(
            newer,
            serde_json::json!({"platform": "github", "number": 12}),
        ),
    )
    .unwrap();
    std::fs::write(
        inflight.join("00000000-0000-4000-8003-00000000aaaa.json"),
        shard(
            added,
            serde_json::json!({"platform": "gitlab", "number": 7, "url": "https://g/p/-/merge_requests/7"}),
        ),
    )
    .unwrap();
    let warned = |stdout: &str| {
        let document: serde_json::Value = serde_json::from_str(stdout).unwrap();
        let warnings: Vec<String> = document["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|warning| warning.as_str().unwrap().to_owned())
            .collect();
        assert_eq!(warnings.len(), 2, "{stdout}");
        assert!(
            warnings[0].starts_with(
                "inflight preview .opentide/inflight/00000000-0000-4000-8003-000000000002.json \
                 skipped: 00000000-0000-4000-8003-000000000002 \"Typo Rule\" from PR #12: "
            ) && warnings[0].contains("metadata.created"),
            "{warnings:?}"
        );
        assert!(
            warnings[1].contains(
                "00000000-0000-4000-8003-00000000aaaa \"New Typo Rule\" from MR !7 \
                 (https://g/p/-/merge_requests/7): "
            ) && warnings[1].contains("metadata.modified"),
            "{warnings:?}"
        );
    };
    for words in [
        &["--json", "generate", "docs"][..],
        &["--json", "generate", "docs", "rules"],
        &["--json", "generate"],
    ] {
        let (code, stdout) = run_at(&ws, words);
        assert_eq!(code, 0, "{words:?}: {stdout}");
        warned(&stdout);
        assert_eq!(files_under(&docs), before, "{words:?}");
    }
    let (code, stdout) = run_json(&ws, &["generate", "explorer"]);
    assert_eq!(code, 0, "{stdout}");
    warned(&stdout);
    assert_eq!(bundle()["models"], models_before);
}

/// A case root for the `tide-corpus-folders` fixture: on a case-sensitive
/// volume (`OPENTIDE_CASE_ROOT` on macOS, whose default volume folds case), as
/// the snapshot cases need too.
fn folders_root() -> tempfile::TempDir {
    let root = replay::case_root();
    replay::assert_case_sensitive(root.path());
    root
}

/// `generate inflight` refuses an object that fails its model check: the run,
/// its own pull request's, exits 1 naming the file and the error, and writes
/// no shard for the default branch's docs to trip on.
#[test]
fn inflight_shards_refuse_an_invalid_object() {
    if !has_git() {
        return;
    }
    let scratch = folders_root();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus-folders", &ws);
    git(&ws, &["init", "-q", "-b", "main"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "catalogue"]);
    git(&ws, &["checkout", "-q", "-b", "feature"]);
    let rule = std::fs::read_dir(ws.join("objects/rules"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "yaml"))
        .min()
        .unwrap();
    let text = std::fs::read_to_string(&rule).unwrap();
    let created = text
        .lines()
        .find(|line| line.trim_start().starts_with("created:"))
        .unwrap()
        .to_owned();
    let typo = format!(
        "{}created: 20256-11-06",
        &created[..created.find("created").unwrap()]
    );
    std::fs::write(&rule, text.replacen(&created, &typo, 1)).unwrap();
    let (code, stdout) = run_json(&ws, &["generate", "inflight"]);
    assert_eq!(code, 1, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    let message = document["message"].as_str().unwrap();
    let relative = rule
        .strip_prefix(&ws)
        .unwrap()
        .to_string_lossy()
        .into_owned();
    assert!(
        message.starts_with(&format!("inflight: no shard written: {relative} (")),
        "{message}"
    );
    assert!(message.contains("metadata.created"), "{message}");
    let shards = ws.join(".opentide/inflight");
    let written = std::fs::read_dir(&shards)
        .map(|entries| entries.filter_map(Result::ok).count())
        .unwrap_or(0);
    assert_eq!(written, 0);
}

/// A docs run that fails after it rendered every page (an object file that
/// does not parse fails the phase once its pages are made) leaves the pages
/// of the run before it, byte for byte: a changed rule's page is not
/// rewritten, a stale page not removed, and nothing is staged beside them.
#[test]
fn a_failed_docs_run_leaves_the_previous_pages() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let docs = ws.join("docs");
    let generated = std::fs::read_to_string(docs.join("rules/sentinel-kql-rule.md")).unwrap();
    std::fs::write(docs.join("rules/old-rule.md"), &generated).unwrap();
    let before = files_under(&docs);
    let siblings = || -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(&ws)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    };
    let around = siblings();
    let rule = ws.join("objects/rules/rule-0002-defender-kql.yaml");
    let text = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(
        &rule,
        text.replacen("name: Defender KQL Rule", "name: Renamed Rule", 1),
    )
    .unwrap();
    std::fs::write(
        ws.join("objects/rules/rule-0099-broken.yaml"),
        "name: [unclosed\n",
    )
    .unwrap();
    for words in [&["--json", "generate", "docs"][..], &["--json", "generate"]] {
        let (code, stdout) = run_at(&ws, words);
        assert_eq!(code, 1, "{words:?}: {stdout}");
        assert!(stdout.contains("logged an error"), "{stdout}");
        assert_eq!(files_under(&docs), before, "{words:?}");
        assert_eq!(siblings(), around, "{words:?}");
    }
}

/// Runs git in `dir`, without the host's configuration or a repository
/// above the scratch folders.
fn git(dir: &Path, args: &[&str]) {
    let status = isolate::command(
        std::process::Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
            .args(args)
            .current_dir(dir),
    )
    .status()
    .unwrap();
    assert!(status.success(), "git {args:?}");
}

/// A rule changed on a feature branch gets a shard naming its file, and the
/// shard is pruned once the default branch holds that version.
#[test]
fn inflight_shards_follow_the_branch() {
    if std::process::Command::new("git")
        .arg("--version")
        .output()
        .is_err()
    {
        return;
    }
    let scratch = folders_root();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus-folders", &ws);
    git(&ws, &["init", "-q", "-b", "main"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "catalogue"]);
    git(&ws, &["checkout", "-q", "-b", "feature"]);
    let rules = ws.join("objects/rules");
    let rule = std::fs::read_dir(&rules)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "yaml"))
        .min()
        .unwrap();
    let text = std::fs::read_to_string(&rule).unwrap();
    let document = opentide_schema::node::load(&text).unwrap();
    let root = document.root_node().unwrap();
    let uuid = root
        .get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .and_then(|uuid| uuid.as_str())
        .unwrap()
        .to_owned();
    std::fs::write(&rule, format!("{text}\n# changed\n")).unwrap();
    let (code, stdout) = run_json(&ws, &["generate", "inflight"]);
    assert_eq!(code, 0, "{stdout}");
    assert!(
        stdout.contains("\"message\":\"Generated 1 file in "),
        "{stdout}"
    );
    let shard_path = ws.join(".opentide/inflight").join(format!("{uuid}.json"));
    let shard: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&shard_path).unwrap()).unwrap();
    assert_eq!(shard["schema"], "inflight.shard::1.0");
    assert_eq!(shard["object"]["metadata"]["uuid"], uuid.as_str());
    assert_eq!(shard["change"]["platform"], "local");
    let relative = rule
        .strip_prefix(&ws)
        .unwrap()
        .to_string_lossy()
        .into_owned();
    assert_eq!(shard["change"]["source_path"], relative.as_str());
    // The default branch holds the shard's version: pruned.
    let (code, stdout) = run_json(&ws, &["generate", "inflight", "prune"]);
    assert_eq!(code, 0, "{stdout}");
    assert!(
        stdout.contains("\"message\":\"Removed 1 file in "),
        "{stdout}"
    );
    assert!(!shard_path.exists());
}

/// `setup ci` refuses what it cannot do before it writes anything, and
/// writes the `[promotion]` override a flag asks for beside the pipeline.
#[test]
fn setup_ci_refuses_then_writes() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let failure = |stdout: &str| -> serde_json::Value {
        serde_json::from_str::<serde_json::Value>(stdout).unwrap()["failure"].clone()
    };
    let (code, stdout) = run_json(&ws, &["setup", "ci", "azure"]);
    assert_eq!(code, 2, "{stdout}");
    assert_eq!(failure(&stdout)["code"], "usage_needs_input");
    assert_eq!(
        failure(&stdout)["message"],
        "--json cannot prompt for confirmation. Add --yes to write to '.'."
    );
    let (code, stdout) = run_json(
        &ws,
        &["setup", "ci", "github", "--default-branch", "a b", "--yes"],
    );
    assert_eq!(code, 2, "{stdout}");
    assert_eq!(failure(&stdout)["argument"], "--default-branch");
    assert_eq!(
        failure(&stdout)["message"],
        "--default-branch: \"a b\" cannot be written into a pipeline; use letters, digits, '.', '_', '/' and '-'"
    );
    let (code, stdout) = run_json(&ws, &["setup", "--name", "x", "ci", "github", "--yes"]);
    assert_eq!(code, 2, "{stdout}");
    assert_eq!(
        failure(&stdout)["message"],
        "--name configures `opentide setup` itself and would be ignored by `opentide setup ci`."
    );
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--yes",
            "--promotion-target",
            "NOPE",
        ],
    );
    assert_eq!(code, 2, "{stdout}");
    assert!(
        failure(&stdout)["message"]
            .as_str()
            .unwrap()
            .starts_with("--promotion-target: \"NOPE\" is not a status in this repository's deployment.toml; use one of: DESIGN, "),
        "{stdout}"
    );
    assert!(!ws.join(".github").exists());
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup",
            "--yes",
            "ci",
            "gitlab",
            "--no-promotion",
            "--default-branch",
            "main",
        ],
    );
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["files"],
        serde_json::json!([".gitlab-ci.yml", ".opentide/configurations/deployment.toml"])
    );
    assert_eq!(document["message"], "Wrote 2 files");
    assert_eq!(
        document["warnings"],
        serde_json::json!([
            "GitLab pipelines publish to $CI_DEFAULT_BRANCH; --default-branch is ignored."
        ])
    );
    assert_eq!(
        std::fs::read_to_string(ws.join(".opentide/configurations/deployment.toml")).unwrap(),
        "[promotion]\nenabled = false\n"
    );
    // Planned again, the pipeline is a change and the override already holds.
    let (code, stdout) = run_json(&ws, &["setup", "ci", "gitlab", "--plan", "--no-promotion"]);
    assert_eq!(code, 0, "{stdout}");
    let plan: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        plan["steps"][0]["files"],
        serde_json::json!([{"path": ".gitlab-ci.yml", "action": "merge"}])
    );
    assert_eq!(
        plan["message"],
        "Plan: 1 file to write (0 new, 1 changed) · nothing written"
    );
}

/// `--promotion-target` reads the statuses from the merged configuration,
/// unchecked, as opentide 0.23.0 does: a `paths.toml` its model refuses (a legacy
/// `[paths.core]` table) does not stop it (#957).
#[test]
fn setup_ci_reads_the_statuses_of_a_refused_paths_toml() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("vscode-docs-folder", &ws);
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--promotion-target",
            "STAGING",
            "--yes",
        ],
    );
    assert_eq!(code, 0, "{stdout}");
    assert_eq!(
        std::fs::read_to_string(ws.join(".opentide/configurations/deployment.toml")).unwrap(),
        "[promotion]\npromotion_target = \"STAGING\"\n"
    );
    // A status the merged files do not define is still refused.
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--promotion-target",
            "NOPE",
            "--yes",
        ],
    );
    assert_eq!(code, 2, "{stdout}");
    assert!(
        document(&stdout)["failure"]["message"]
            .as_str()
            .unwrap()
            .starts_with("--promotion-target: \"NOPE\" is not a status in this repository's deployment.toml; use one of: DESIGN, "),
        "{stdout}"
    );
}

/// A status without a `name` shows as a placeholder in the list of statuses
/// `--promotion-target` offers, not as Python's `None`.
#[test]
fn setup_ci_lists_a_nameless_status_as_a_placeholder() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("vscode-docs-folder", &ws);
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"STAGING\"\n\n[[statuses]]\ndescription = \"no name\"\n",
    )
    .unwrap();
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup",
            "ci",
            "github",
            "--promotion-target",
            "NOPE",
            "--yes",
        ],
    );
    assert_eq!(code, 2, "{stdout}");
    assert!(
        document(&stdout)["failure"]["message"]
            .as_str()
            .unwrap()
            .ends_with("use one of: STAGING, (no name)"),
        "{stdout}"
    );
}

/// The parsed document of a run's stdout.
fn document(stdout: &str) -> serde_json::Value {
    serde_json::from_str(stdout).unwrap()
}

/// `--include-visibility` reads the workspace's `visibility.toml`: a declared
/// source lists the rules that read it and leaves `undeclared`; a custom
/// table, which the KQL engine reports as unknown, is a read too; and a file
/// its model refuses is the report's `problem`.
#[test]
fn the_explorer_reports_declared_visibility() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let rule = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&rule).unwrap();
    assert!(text.contains("      SecurityEvent\n"));
    std::fs::write(
        &rule,
        text.replace("      SecurityEvent\n", "      MyCustom_CL\n"),
    )
    .unwrap();
    let configuration = ws.join(".opentide/configurations/visibility.toml");
    std::fs::write(
        &configuration,
        "[[logsources]]\nname = \"SecurityEvent\"\nsystem = \"sentinel\"\ndescription = \"Windows security events\"\n\n[logsources.columns.EventID]\ntype = \"int\"\n",
    )
    .unwrap();
    let visibility = ws.join(".opentide/exports/explorer.visibility.json");
    let (code, stdout) = run_json(&ws, &["generate", "explorer", "--include-visibility"]);
    assert_eq!(code, 0, "{stdout}");
    let report: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&visibility).unwrap()).unwrap();
    assert_eq!(report["present"], true);
    assert_eq!(report["problem"], serde_json::Value::Null);
    let rows = report["logsources"].as_array().unwrap();
    assert_eq!(rows.len(), 1, "{report}");
    assert_eq!(rows[0]["name"], "SecurityEvent");
    assert_eq!(
        rows[0]["read_by"],
        serde_json::json!(["00000000-0000-4000-8003-000000000008"])
    );
    assert_eq!(
        rows[0]["columns"],
        serde_json::json!([{"name": "EventID", "type": "int", "description": ""}])
    );
    assert_eq!(
        report["systems"],
        serde_json::json!({"sentinel": {"logsources": 1, "with_columns": 1, "used": 1}})
    );
    let reads = report["reads"].as_array().unwrap();
    assert!(
        reads.contains(&serde_json::json!({
            "rule": "00000000-0000-4000-8003-000000000001",
            "system": "sentinel",
            "name": "MyCustom_CL",
            "field_path": "configurations.sentinel.query",
        })),
        "{report}"
    );
    let undeclared = report["undeclared"].as_array().unwrap();
    assert!(
        undeclared
            .iter()
            .all(|entry| entry["name"] != "SecurityEvent"),
        "{report}"
    );
    assert!(
        undeclared.contains(&serde_json::json!({
            "system": "sentinel",
            "name": "MyCustom_CL",
            "rules": ["00000000-0000-4000-8003-000000000001"],
            "system_declares": true,
        })),
        "{report}"
    );
    // A source without its `system` is refused by the model.
    std::fs::write(
        &configuration,
        "[[logsources]]\nname = \"SecurityEvent\"\ndescription = \"d\"\n",
    )
    .unwrap();
    let (code, stdout) = run_json(&ws, &["generate", "explorer", "--include-visibility"]);
    assert_eq!(code, 0, "{stdout}");
    let report: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&visibility).unwrap()).unwrap();
    // As opentide 0.23.0's report: nothing could be read, so nothing is present.
    assert_eq!(report["present"], false);
    assert_eq!(report["logsources"], serde_json::json!([]));
    let problem = report["problem"].as_str().unwrap();
    assert!(
        problem.starts_with("visibility.toml could not be read: ") && problem.contains("system"),
        "{problem}"
    );
}

/// `INFLIGHT_PATHS` names the change set outside git.
#[test]
fn inflight_paths_name_the_change_set() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_json_with(
        &ws,
        &["generate", "inflight"],
        &[(
            "INFLIGHT_PATHS",
            " objects/rules/rule-0003-splunk-spl.yaml, ",
        )],
    );
    assert_eq!(code, 0, "{stdout}");
    let shards: Vec<String> = std::fs::read_dir(ws.join(".opentide/inflight"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(shards, ["00000000-0000-4000-8003-000000000003.json"]);
}

fn has_git() -> bool {
    std::process::Command::new("git")
        .arg("--version")
        .output()
        .is_ok()
}

/// The vscode fixture committed on `main`, checked out on `feature`; its
/// rule files, sorted.
fn feature_branch(ws: &Path) -> Vec<PathBuf> {
    fixture("tide-corpus-folders", ws);
    git(ws, &["init", "-q", "-b", "main"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "catalogue"]);
    git(ws, &["checkout", "-q", "-b", "feature"]);
    let mut rules: Vec<PathBuf> = std::fs::read_dir(ws.join("objects/rules"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "yaml"))
        .collect();
    rules.sort();
    rules
}

/// A deleted object file has nothing to preview: only the changed one gets
/// a shard, locally and when a CI run's diff cannot be read (the work tree
/// again).
#[test]
fn inflight_skips_deleted_object_files() {
    if !has_git() {
        return;
    }
    let scratch = folders_root();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    let rules = feature_branch(&ws);
    std::fs::remove_file(ws.join("objects/objectives/objective-0001-credential-access.yaml"))
        .unwrap();
    let text = std::fs::read_to_string(&rules[0]).unwrap();
    std::fs::write(&rules[0], format!("{text}\n# changed\n")).unwrap();
    let inflight = ws.join(".opentide/inflight");
    let count = || std::fs::read_dir(&inflight).unwrap().count();
    let (code, stdout) = run_json(&ws, &["generate", "inflight"]);
    assert_eq!(code, 0, "{stdout}");
    assert!(
        stdout.contains("\"message\":\"Generated 1 file in "),
        "{stdout}"
    );
    assert_eq!(count(), 1);
    std::fs::remove_dir_all(&inflight).unwrap();
    // A GitHub run without the pull request's refs falls back to the work tree.
    let (code, stdout) = run_json_with(
        &ws,
        &["generate", "inflight"],
        &[("GITHUB_ACTIONS", "true")],
    );
    assert_eq!(code, 0, "{stdout}");
    assert_eq!(count(), 1);
    let shard: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            std::fs::read_dir(&inflight)
                .unwrap()
                .next()
                .unwrap()
                .unwrap()
                .path(),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(shard["change"]["platform"], "github");
}

/// GitHub and Azure pipelines deploy from `origin/HEAD`'s branch; without
/// it, from the checked-out branch, with a warning when others exist.
#[test]
fn setup_ci_detects_the_default_branch() {
    if !has_git() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    git(&ws, &["init", "-q", "-b", "trunk"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "catalogue"]);
    git(&ws, &["update-ref", "refs/remotes/origin/trunk", "HEAD"]);
    git(
        &ws,
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/trunk",
        ],
    );
    git(&ws, &["checkout", "-q", "-b", "feature"]);
    let (code, stdout) = run_json(&ws, &["setup", "ci", "github", "--yes"]);
    assert_eq!(code, 0, "{stdout}");
    let written = document(&stdout);
    assert_eq!(written["default_branch"], "trunk");
    assert!(written.get("warnings").is_none(), "{stdout}");
    let (code, stdout) = run_json(&ws, &["setup", "ci", "azure", "--yes"]);
    assert_eq!(code, 0, "{stdout}");
    assert_eq!(document(&stdout)["default_branch"], "trunk");
    git(
        &ws,
        &["symbolic-ref", "--delete", "refs/remotes/origin/HEAD"],
    );
    let (code, stdout) = run_json(&ws, &["setup", "ci", "github", "--yes"]);
    assert_eq!(code, 0, "{stdout}");
    let written = document(&stdout);
    assert_eq!(written["default_branch"], "feature");
    assert_eq!(
        written["warnings"],
        serde_json::json!([
            "origin/HEAD is not set, so the pipeline targets the checked-out branch \"feature\". Re-run with --default-branch <branch> if another branch deploys.",
            // The pipeline records --backtest, which a regenerate keeps.
            "keeping --backtest from .github/workflows/opentide.yml: the backtest steps stay; pass --no-backtest to turn them off",
            // The first run wrote it for "trunk" (#1656).
            ".github/workflows/opentide.yml differs from what this run generates; it is replaced, and any hand edits in it are replaced too (`git diff -- .github/workflows/opentide.yml` shows them after the write)."
        ])
    );
}

/// The default branch is read without the `git` program (#1955): `PATH`
/// names an empty folder. Outside a repository it is `init.defaultBranch`
/// from the global file the run's environment names, a `GIT_CONFIG_COUNT`
/// override winning over it, else `main` with the not-a-repository warning;
/// in one whose branches are packed, the checked-out branch with the
/// warning that others exist.
#[test]
fn setup_ci_reads_the_default_branch_without_git() {
    let scratch = tempfile::tempdir().unwrap();
    let root = std::fs::canonicalize(scratch.path()).unwrap();
    let ws = root.join("ws");
    fixture("tide-corpus", &ws);
    let no_git = root.join("empty-path");
    std::fs::create_dir_all(&no_git).unwrap();
    let path = no_git.to_str().unwrap();
    let global = root.join("global.gitconfig");
    std::fs::write(&global, "[init]\n\tdefaultBranch = trunk\n").unwrap();
    let global = global.to_str().unwrap();
    let branch = |extra: &[(&str, &str)]| {
        let extra: Vec<(&str, &str)> = [("PATH", path)]
            .into_iter()
            .chain(extra.iter().copied())
            .collect();
        let (code, stdout) = run_json_with(&ws, &["setup", "ci", "github", "--yes"], &extra);
        assert_eq!(code, 0, "{stdout}");
        let written = document(&stdout);
        (
            written["default_branch"].as_str().unwrap().to_owned(),
            written["warnings"].clone(),
        )
    };
    let (found, _) = branch(&[("GIT_CONFIG_GLOBAL", global)]);
    assert_eq!(found, "trunk");
    let overridden = [
        ("GIT_CONFIG_GLOBAL", global),
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", "Init.DefaultBranch"),
        ("GIT_CONFIG_VALUE_0", "release"),
    ];
    assert_eq!(branch(&overridden).0, "release");
    let (found, warnings) = branch(&[]);
    assert_eq!(found, "main");
    assert!(
        warnings[0]
            .as_str()
            .unwrap()
            .starts_with("This folder is not a git repository yet"),
        "{warnings}"
    );
    if !has_git() {
        return;
    }
    git(&ws, &["init", "-q", "-b", "main"]);
    git(&ws, &["add", "-A"]);
    git(&ws, &["commit", "-q", "-m", "catalogue"]);
    git(&ws, &["checkout", "-q", "-b", "feature/x"]);
    git(&ws, &["pack-refs", "--all"]);
    let (found, warnings) = branch(&[]);
    assert_eq!(found, "feature/x");
    assert!(
        warnings[0]
            .as_str()
            .unwrap()
            .starts_with("origin/HEAD is not set, so the pipeline targets the checked-out branch"),
        "{warnings}"
    );
}

/// The first value named `key` anywhere in `value`.
fn find_key<'a>(value: &'a serde_json::Value, key: &str) -> Option<&'a serde_json::Value> {
    match value {
        serde_json::Value::Object(map) => map
            .get(key)
            .or_else(|| map.values().find_map(|inner| find_key(inner, key))),
        serde_json::Value::Array(items) => items.iter().find_map(|inner| find_key(inner, key)),
        _ => None,
    }
}

/// `new` reads its author's `user.name` without the `git` program (#1955):
/// `PATH` names an empty folder, and the name comes from the global file the
/// run's environment names, a `GIT_CONFIG_COUNT` override winning over it.
#[test]
fn new_reads_the_author_without_git() {
    let scratch = tempfile::tempdir().unwrap();
    let root = std::fs::canonicalize(scratch.path()).unwrap();
    let ws = root.join("ws");
    fixture("tide-corpus", &ws);
    let no_git = root.join("empty-path");
    std::fs::create_dir_all(&no_git).unwrap();
    let path = no_git.to_str().unwrap();
    let global = root.join("global.gitconfig");
    std::fs::write(&global, "[user]\n\tname = Zoë 😀\n").unwrap();
    let global = global.to_str().unwrap();
    let author = |name: &str, extra: &[(&str, &str)]| {
        let extra: Vec<(&str, &str)> = [("PATH", path)]
            .into_iter()
            .chain(extra.iter().copied())
            .collect();
        let (code, stdout) = run_json_with(&ws, &["new", "threat", "--name", name], &extra);
        assert_eq!(code, 0, "{stdout}");
        find_key(&document(&stdout), "author")
            .cloned()
            .unwrap_or_else(|| panic!("{stdout}"))
    };
    assert_eq!(author("First", &[("GIT_CONFIG_GLOBAL", global)]), "Zoë 😀");
    let overridden = [
        ("GIT_CONFIG_GLOBAL", global),
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", "User.Name"),
        ("GIT_CONFIG_VALUE_0", "Émile"),
    ];
    assert_eq!(author("Second", &overridden), "Émile");
    assert_eq!(author("Third", &[]), serde_json::Value::Null);
}

/// `setup hooks` finds the repository's layout without the `git` program
/// (#1955): from a nested workspace, a relative `core.hooksPath` is taken
/// from the top level, and one outside the repository is shared, so it is
/// left alone with a warning.
#[test]
fn setup_hooks_reads_the_layout_without_git() {
    if !has_git() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let root = std::fs::canonicalize(scratch.path()).unwrap();
    let repo = root.join("repo");
    let ws = repo.join("détection");
    fixture("tide-corpus", &ws);
    git(&repo, &["init", "-q", "-b", "main"]);
    git(&repo, &["config", "core.hooksPath", ".githooks"]);
    let no_git = root.join("empty-path");
    std::fs::create_dir_all(&no_git).unwrap();
    let path = no_git.to_str().unwrap();
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &[("PATH", path)]);
    assert_eq!(code, 0, "{stdout}");
    let hook = std::fs::read_to_string(repo.join(".githooks/pre-commit")).unwrap();
    assert!(
        hook.contains("# opentide-workspace: \"détection\""),
        "{hook}"
    );
    assert!(!repo.join(".git/hooks/pre-commit").exists());
    let shared = root.join("partagés");
    let shared = shared.to_str().unwrap();
    let overridden = [
        ("PATH", path),
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", "core.hooksPath"),
        ("GIT_CONFIG_VALUE_0", shared),
    ];
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &overridden);
    assert_eq!(code, 0, "{stdout}");
    assert!(
        stdout.contains("core.hooksPath points outside this repository"),
        "{stdout}"
    );
    assert!(stdout.contains(shared), "{stdout}");
    assert!(!root.join("partagés/pre-commit").exists());
}

/// Scratch folders inside another checkout (`TMPDIR` under a worktree) keep
/// a test off it once the ceiling of `common/isolate.rs` is set: `setup
/// hooks` in a workspace with no repository of its own installs nothing in
/// the checkout above, and git run there finds no repository. Without the
/// ceiling both find the checkout, and the hook lands in its `.git/hooks`,
/// which every worktree of a clone shares.
#[test]
fn setup_hooks_and_git_stay_below_the_scratch_folders() {
    if !has_git() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let outer = std::fs::canonicalize(scratch.path()).unwrap().join("outer");
    std::fs::create_dir_all(&outer).unwrap();
    git(&outer, &["init", "-q", "-b", "main"]);
    // The scratch folders, as `TMPDIR` inside the checkout places them.
    let temp = outer.join("tmp");
    let repo = temp.join(".tmp0/repo");
    let ws = repo.join("détection");
    fixture("tide-corpus", &ws);
    let hook = outer.join(".git/hooks/pre-commit");
    let ceiling = isolate::env_at(&temp.display().to_string());
    let below: Vec<(&str, &str)> = ceiling
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &below);
    assert_eq!(code, 0, "{stdout}");
    assert!(!hook.exists(), "{stdout}");
    assert!(ws.join(".opentide/hooks/pre-commit").is_file(), "{stdout}");
    let top = |command: &mut std::process::Command| {
        command
            .args(["rev-parse", "--show-toplevel"])
            .current_dir(&repo)
            .output()
            .unwrap()
    };
    let found = top(isolate::command_at(
        &mut std::process::Command::new("git"),
        &temp.display().to_string(),
    ));
    assert!(!found.status.success(), "{found:?}");
    // The hazard the ceiling stops: from the same folders, with the ceiling
    // above the checkout, both find it.
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &[]);
    assert_eq!(code, 0, "{stdout}");
    let script = std::fs::read_to_string(&hook).unwrap();
    assert!(
        script.contains("# opentide-workspace: \"tmp/.tmp0/repo/détection\""),
        "{script}"
    );
    let found = top(isolate::command(&mut std::process::Command::new("git")));
    assert_eq!(
        String::from_utf8_lossy(&found.stdout).trim(),
        outer.display().to_string()
    );
}

/// `setup hooks` finds the repository through the run's `GIT_DIR` and
/// `GIT_WORK_TREE`, as `git rev-parse` did (#1955): the work tree has no
/// `.git`, so without them there is no repository to install into.
#[test]
fn setup_hooks_follows_the_runs_git_dir() {
    if !has_git() {
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let root = std::fs::canonicalize(scratch.path()).unwrap();
    let repo = root.join("repo");
    let ws = repo.join("détection");
    fixture("tide-corpus", &ws);
    let store = root.join("dépôt 😀.git");
    git(
        &root,
        &[
            "init",
            "-q",
            "-b",
            "main",
            "--separate-git-dir",
            store.to_str().unwrap(),
            repo.to_str().unwrap(),
        ],
    );
    std::fs::remove_file(repo.join(".git")).unwrap();
    std::fs::create_dir_all(store.join("hooks")).unwrap();
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &[]);
    assert_eq!(code, 0, "{stdout}");
    assert!(!store.join("hooks/pre-commit").exists(), "{stdout}");
    let named = [
        ("GIT_DIR", store.to_str().unwrap()),
        ("GIT_WORK_TREE", repo.to_str().unwrap()),
    ];
    let (code, stdout) = run_json_with(&ws, &["setup", "hooks", "--yes"], &named);
    assert_eq!(code, 0, "{stdout}");
    let hook = std::fs::read_to_string(store.join("hooks/pre-commit")).unwrap();
    assert!(
        hook.contains("# opentide-workspace: \"détection\""),
        "{hook}"
    );
}

/// Only the platforms whose file enables them get validate query jobs; and
/// two different repository paths are refused before anything is written.
#[test]
fn setup_ci_reads_enabled_platforms_and_one_path() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    std::fs::create_dir_all(ws.join("other")).unwrap();
    let (code, stdout) = run_json(
        &ws,
        &[
            "setup", "--path", ".", "ci", "github", "--path", "other", "--yes",
        ],
    );
    assert_eq!(code, 2, "{stdout}");
    let refused = document(&stdout);
    assert_eq!(refused["failure"]["code"], "usage_invalid_value");
    assert_eq!(
        refused["failure"]["message"],
        "Pass the repository path once: . and other name different targets."
    );
    assert!(!ws.join(".github").exists());
    assert!(!ws.join("other/.github").exists());
    let splunk = ws.join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&splunk).unwrap();
    assert!(text.starts_with("[platform]\nenabled = true\n"));
    std::fs::write(
        &splunk,
        text.replacen("enabled = true", "enabled = false", 1),
    )
    .unwrap();
    let (code, stdout) = run_json(
        &ws,
        &["setup", "ci", "github", "--default-branch", "main", "--yes"],
    );
    assert_eq!(code, 0, "{stdout}");
    let platforms = document(&stdout)["platforms"].clone();
    let platforms: Vec<&str> = platforms
        .as_array()
        .unwrap()
        .iter()
        .map(|name| name.as_str().unwrap())
        .collect();
    assert!(!platforms.contains(&"splunk"), "{platforms:?}");
    assert!(platforms.contains(&"sentinel"), "{platforms:?}");
    assert_eq!(platforms.len(), 8, "{platforms:?}");
}

/// Runs the CLI in-process at `ws`; the exit code and stdout.
fn run_at(ws: &Path, words: &[&str]) -> (i32, String) {
    let sink: Sink = Arc::new(Mutex::new(Buffer::default()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = words.iter().map(|word| (*word).to_owned()).collect();
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("HOME".to_owned(), home.display().to_string())]),
    );
    let (mut out, mut err) = (Vec::new(), Buffer::default());
    let exit_code = run(&argv, &env, &host, &mut out, &mut err);
    (exit_code, String::from_utf8(out).unwrap())
}

/// Runs git in `ws`, with no system configuration, `ws` as its home and no
/// repository above the scratch folders.
fn git_at(ws: &Path, args: &[&str]) {
    let status = isolate::command(&mut std::process::Command::new("git"))
        .args(args)
        .current_dir(ws)
        // No automatic maintenance or gc: either works in `.git` in the
        // background after a commit, while the test reads the repository (#934).
        .env("GIT_CONFIG_COUNT", "2")
        .env("GIT_CONFIG_KEY_0", "maintenance.auto")
        .env("GIT_CONFIG_VALUE_0", "false")
        .env("GIT_CONFIG_KEY_1", "gc.auto")
        .env("GIT_CONFIG_VALUE_1", "0")
        .env("HOME", ws)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.invalid")
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

/// `generate docs --changed` after a rule is renamed: its page moves (the old
/// one is removed), and the pages of the objective and threat above it are
/// rewritten; nothing else is.
#[test]
fn changed_docs_rewrite_a_renamed_rule_and_its_parents() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    git_at(&ws, &["init", "-q", "-b", "main"]);
    git_at(&ws, &["add", "-A"]);
    git_at(&ws, &["commit", "-q", "-m", "base"]);
    let rule = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
    let text = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(
        &rule,
        text.replacen("name: Sentinel KQL Rule", "name: Renamed Sentinel Rule", 1),
    )
    .unwrap();
    let docs = ws.join("docs");
    let before_defender = std::fs::metadata(docs.join("rules/defender-kql-rule.md"))
        .unwrap()
        .modified()
        .unwrap();
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "--changed"]);
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["changed_paths"],
        serde_json::json!(["objects/rules/rule-0001-sentinel-kql.yaml"])
    );
    assert_eq!(
        document["changed_uuids"],
        serde_json::json!(["00000000-0000-4000-8003-000000000001"])
    );
    assert_eq!(
        document["targets"],
        serde_json::json!([
            "00000000-0000-4000-8001-000000000001",
            "00000000-0000-4000-8002-000000000001",
            "00000000-0000-4000-8003-000000000001"
        ])
    );
    assert_eq!(
        document["scopes"],
        serde_json::json!(["objective", "rule", "threat"])
    );
    assert_eq!(
        document["counts"],
        serde_json::json!({"rules": 1, "objectives": 1, "threats": 1})
    );
    assert_eq!(document["removed"], 1);
    assert!(docs.join("rules/renamed-sentinel-rule.md").is_file());
    assert!(!docs.join("rules/sentinel-kql-rule.md").exists());
    let objective =
        std::fs::read_to_string(docs.join("objectives/credential-access-objective.md")).unwrap();
    assert!(objective.contains("[Renamed Sentinel Rule](../rules/renamed-sentinel-rule.md)"));
    let after_defender = std::fs::metadata(docs.join("rules/defender-kql-rule.md"))
        .unwrap()
        .modified()
        .unwrap();
    assert_eq!(
        before_defender, after_defender,
        "an unrelated page was rewritten"
    );
    // Nothing changed against HEAD once it is committed: nothing is written.
    git_at(&ws, &["add", "-A"]);
    git_at(&ws, &["commit", "-q", "-m", "renamed"]);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "--changed"]);
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["message"],
        "No changed object documentation detected"
    );
    assert_eq!(document["changed_paths"], serde_json::json!([]));
}

/// A scoped run with `--changed` is a usage error, and two flags write both
/// families (`--rules --threats` used to write rules only).
#[test]
fn docs_scopes() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "--rules", "--changed"]);
    assert_eq!(code, 2, "{stdout}");
    assert!(stdout.contains("\"code\":\"usage_error\""), "{stdout}");
    assert!(stdout.contains("\"argument\":\"--changed\""), "{stdout}");
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "--rules", "--threats"]);
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document["scopes"], serde_json::json!(["rules", "threats"]));
    assert_eq!(
        document["counts"],
        serde_json::json!({"rules": 10, "objectives": 0, "threats": 1})
    );
    assert!(ws.join("docs/threats/simulated-actor.md").is_file());
    assert!(!ws.join("docs/objectives").exists());
}

/// Documentation previews open pull requests: a shard of a newer version
/// replaces the object for the run, a shard of a new object adds its page,
/// and a raw shard of the same version does not replace the file's object.
#[test]
fn docs_preview_the_inflight_shards() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let threat_file = ws.join("objects/threats/threat-0001-simulated-actor.yaml");
    let rule_file = ws.join("objects/rules/rule-0002-defender-kql.yaml");
    let yaml = |path: &Path| -> serde_json::Value {
        let text = std::fs::read_to_string(path).unwrap();
        let document = opentide_schema::node::load(&text).unwrap();
        let json = opentide_compile::json::Json::from_node(document.root_node().unwrap());
        serde_json::from_str(&json.to_compact()).unwrap()
    };
    let mut threat = yaml(&threat_file);
    threat["name"] = "Previewed Actor".into();
    threat["metadata"]["version"] = 2.into();
    let mut added = yaml(&rule_file);
    added["name"] = "Pull Request Rule".into();
    added["metadata"]["uuid"] = "00000000-0000-4000-8003-00000000aaaa".into();
    let mut same = yaml(&rule_file);
    same["name"] = "Not Replaced".into();
    let inflight = ws.join(".opentide/inflight");
    std::fs::create_dir_all(&inflight).unwrap();
    let wrap = |object: serde_json::Value| {
        serde_json::json!({"schema": "inflight.shard::1.0", "object": object}).to_string()
    };
    std::fs::write(inflight.join("a.json"), wrap(threat)).unwrap();
    std::fs::write(inflight.join("b.json"), wrap(added)).unwrap();
    std::fs::write(inflight.join("c.json"), same.to_string()).unwrap();
    std::fs::write(inflight.join("d.json"), "not json").unwrap();
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let docs = ws.join("docs");
    assert!(docs.join("threats/previewed-actor.md").is_file());
    assert!(!docs.join("threats/simulated-actor.md").exists());
    assert!(docs.join("rules/pull-request-rule.md").is_file());
    assert!(docs.join("rules/defender-kql-rule.md").is_file());
    assert!(!docs.join("rules/not-replaced.md").exists());
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["counts"],
        serde_json::json!({"rules": 11, "objectives": 1, "threats": 1})
    );
}

/// `generate docs --changed` after an objective is renamed: its page moves,
/// the threat above it is rewritten (a parent shows its children), and so is
/// every rule below it (their pages link to the objective by its name).
#[test]
fn changed_docs_rewrite_the_pages_below_a_renamed_objective() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    git_at(&ws, &["init", "-q", "-b", "main"]);
    git_at(&ws, &["add", "-A"]);
    git_at(&ws, &["commit", "-q", "-m", "base"]);
    let objective = ws.join("objects/objectives/objective-0001-credential-access.yaml");
    let text = std::fs::read_to_string(&objective).unwrap();
    std::fs::write(
        &objective,
        text.replacen(
            "name: Credential Access Objective",
            "name: Renamed Objective",
            1,
        ),
    )
    .unwrap();
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "--changed"]);
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        document["changed_uuids"],
        serde_json::json!(["00000000-0000-4000-8002-000000000001"])
    );
    // The upstream walk alone reaches the threat; the rules come from the
    // rename's downstream walk.
    assert_eq!(
        document["targets"],
        serde_json::json!([
            "00000000-0000-4000-8001-000000000001",
            "00000000-0000-4000-8002-000000000001",
            "00000000-0000-4000-8003-000000000001",
            "00000000-0000-4000-8003-000000000002",
            "00000000-0000-4000-8003-000000000003",
            "00000000-0000-4000-8003-000000000004",
            "00000000-0000-4000-8003-000000000005",
            "00000000-0000-4000-8003-000000000006",
            "00000000-0000-4000-8003-000000000007",
            "00000000-0000-4000-8003-000000000008",
            "00000000-0000-4000-8003-000000000009",
            "00000000-0000-4000-8003-0000005d1a90"
        ])
    );
    assert_eq!(
        document["counts"],
        serde_json::json!({"rules": 10, "objectives": 1, "threats": 1})
    );
    assert_eq!(document["removed"], 1);
    let docs = ws.join("docs");
    assert!(docs.join("objectives/renamed-objective.md").is_file());
    assert!(
        !docs
            .join("objectives/credential-access-objective.md")
            .exists()
    );
    for rule in ["sentinel-kql-rule.md", "sysdig-falco-rule.md"] {
        let page = std::fs::read_to_string(docs.join("rules").join(rule)).unwrap();
        assert!(
            page.contains("[Renamed Objective](../objectives/renamed-objective.md)"),
            "{rule}: {page}"
        );
        assert!(
            !page.contains("credential-access-objective"),
            "{rule}: {page}"
        );
    }
    let threat = std::fs::read_to_string(docs.join("threats/simulated-actor.md")).unwrap();
    assert!(
        threat.contains("[Renamed Objective](../objectives/renamed-objective.md)"),
        "{threat}"
    );
}

/// A run removes the generated pages no object writes any more, and leaves
/// the files it did not write: hand-written notes (even one with a Metadata
/// heading), README.md, and pages in subfolders.
#[test]
fn docs_remove_stale_pages_and_keep_hand_written_files() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let rules = ws.join("docs/rules");
    let generated = std::fs::read_to_string(rules.join("sentinel-kql-rule.md")).unwrap();
    std::fs::write(rules.join("old-rule.md"), &generated).unwrap();
    let notes = "# Notes\n\nHand-written.\n";
    let metadata_notes = "# Review\n\n## Metadata\n\n| UUID | to be assigned |\n";
    std::fs::write(rules.join("notes.md"), notes).unwrap();
    std::fs::write(rules.join("review.md"), metadata_notes).unwrap();
    std::fs::create_dir_all(rules.join("archive")).unwrap();
    std::fs::write(rules.join("archive/older-rule.md"), &generated).unwrap();
    std::fs::write(ws.join("docs/objectives/notes.md"), notes).unwrap();
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let document: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(document["removed"], 1, "{stdout}");
    assert!(!rules.join("old-rule.md").exists());
    assert_eq!(
        std::fs::read_to_string(rules.join("notes.md")).unwrap(),
        notes
    );
    assert_eq!(
        std::fs::read_to_string(rules.join("review.md")).unwrap(),
        metadata_notes
    );
    assert!(rules.join("archive/older-rule.md").is_file());
    assert_eq!(
        std::fs::read_to_string(ws.join("docs/objectives/notes.md")).unwrap(),
        notes
    );
    assert!(rules.join("sentinel-kql-rule.md").is_file());
}

/// The inflight preview re-reads what the shards change: an objective's
/// shard renames a signal and adds one, a new rule's shard names the new
/// signal as its detection model, and another's names the objective; the
/// objective's page shows both rules and the signals as the shard has them.
/// A new threat's shard chains to the committed threat, whose page draws
/// the chain.
#[test]
fn docs_preview_shards_refresh_signals_and_references() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let yaml = |path: &Path| -> serde_json::Value {
        let text = std::fs::read_to_string(path).unwrap();
        let document = opentide_schema::node::load(&text).unwrap();
        let json = opentide_compile::json::Json::from_node(document.root_node().unwrap());
        serde_json::from_str(&json.to_compact()).unwrap()
    };
    let mut objective = yaml(&ws.join("objects/objectives/objective-0001-credential-access.yaml"));
    objective["metadata"]["version"] = 2.into();
    objective["objective"]["signals"][0]["name"] = "Renamed logon signal".into();
    let mut signal = objective["objective"]["signals"][0].clone();
    signal["name"] = "Pull request signal".into();
    signal["uuid"] = "00000000-0000-4000-8099-000000000002".into();
    objective["objective"]["signals"]
        .as_array_mut()
        .unwrap()
        .push(signal);
    let rule = yaml(&ws.join("objects/rules/rule-0002-defender-kql.yaml"));
    let mut on_signal = rule.clone();
    on_signal["name"] = "Signal Rule".into();
    on_signal["metadata"]["uuid"] = "00000000-0000-4000-8003-00000000aaaa".into();
    on_signal["detection_model"] = "00000000-0000-4000-8099-000000000002".into();
    let mut on_objective = rule;
    on_objective["name"] = "Objective Rule".into();
    on_objective["metadata"]["uuid"] = "00000000-0000-4000-8003-00000000bbbb".into();
    let mut chained = yaml(&ws.join("objects/threats/threat-0001-simulated-actor.yaml"));
    chained["name"] = "Chained Actor".into();
    chained["metadata"]["uuid"] = "00000000-0000-4000-8001-00000000cccc".into();
    chained["threat"]["chaining"] = serde_json::json!([{
        "relation": "sequence::precedes",
        "vector": "00000000-0000-4000-8001-000000000001",
        "description": "Then the actor"
    }]);
    let inflight = ws.join(".opentide/inflight");
    std::fs::create_dir_all(&inflight).unwrap();
    for (name, object) in [
        ("a", objective),
        ("b", on_signal),
        ("c", on_objective),
        ("d", chained),
    ] {
        let shard = serde_json::json!({"schema": "inflight.shard::1.0", "object": object});
        std::fs::write(inflight.join(format!("{name}.json")), shard.to_string()).unwrap();
    }
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let page =
        std::fs::read_to_string(ws.join("docs/objectives/credential-access-objective.md")).unwrap();
    for line in [
        // The renamed signal and the pull request's signal both get a section.
        "### Renamed logon signal\n",
        "### Pull request signal\n",
        // The signals summary links each.
        "| [Renamed logon signal](#renamed-logon-signal) | Medium | Statistical | - | ",
        "| [Pull request signal](#pull-request-signal) | Medium | Statistical | - | ",
        // The related-objects table reaches the pull request's objects.
        "| Signal | [Pull request signal](credential-access-objective.md#pull-request-signal) | \
         Downstream |\n",
        "| Rule | [Signal Rule](../rules/signal-rule.md) | Downstream |\n",
        "| Rule | [Objective Rule](../rules/objective-rule.md) | Downstream |\n",
    ] {
        assert!(page.contains(line), "{line}: {page}");
    }
    assert!(!page.contains("Suspicious logon signal"), "{page}");
    // A rule that names an objective implements each of its signals (RFC 0011), one that names a
    // signal only that one: the objective's rule is on both rows, the signal's on its own.
    let row = |signal: &str| {
        page.lines()
            .find(|line| line.starts_with(&format!("| [{signal}](#")))
            .unwrap_or_else(|| panic!("{signal} has a row: {page}"))
    };
    assert!(row("Renamed logon signal").contains("[Objective Rule](../rules/objective-rule.md)"));
    assert!(!row("Renamed logon signal").contains("[Signal Rule]"));
    assert!(row("Pull request signal").contains("[Objective Rule](../rules/objective-rule.md)"));
    assert!(row("Pull request signal").contains("[Signal Rule](../rules/signal-rule.md)"));
    let threat = std::fs::read_to_string(ws.join("docs/threats/simulated-actor.md")).unwrap();
    // The pull request's threat chains into this one: the page's own threat
    // first (thr1, outlined), the shard's second, linked the `precedes` way.
    let section = &threat[threat.find("## Chaining").unwrap()..];
    for line in [
        "    thr1{{\"Simulated Actor\"}}\n",
        "    thr2{{\"Chained Actor\"}}\n",
        "    thr2 -->|\"precedes\"| thr1\n",
        "    class thr1 focus\n",
    ] {
        assert!(section.contains(line), "{line}: {threat}");
    }
}

/// A stand-in Vulnerability-Lookup on the loopback, answering the records
/// and the EPSS score opentide 0.28.1 recorded from vulnerability.circl.lu
/// (`tests/fixtures/vulnerability_lookup/`): each request's line is
/// recorded, CVE-2024-3094's EPSS score answers 503, and every other
/// identifier is not known (`{}`).
fn vulnerability_lookup() -> (String, Arc<Mutex<Vec<String>>>) {
    use std::io::{BufRead, BufReader, Write};
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/vulnerability_lookup");
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let base = format!("http://{}", listener.local_addr().unwrap());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let log = Arc::clone(&seen);
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            let mut header = String::new();
            while reader.read_line(&mut header).unwrap() > 2 {
                header.clear();
            }
            log.lock().unwrap().push(line.trim().to_owned());
            let target = line.split(' ').nth(1).unwrap_or_default();
            let path = target.split('?').next().unwrap_or_default();
            let (status, body) = match path {
                "/api/epss/CVE-2024-3094" => ("503 Service Unavailable", String::new()),
                "/api/vulnerability/CVE-2023-4966" => ("200 OK", "cve-2023-4966.json".to_owned()),
                "/api/vulnerability/CVE-2024-3094" => ("200 OK", "cve-2024-3094.json".to_owned()),
                "/api/epss/CVE-2023-4966" => ("200 OK", "epss-cve-2023-4966.json".to_owned()),
                _ => ("200 OK", String::new()),
            };
            let body = if body.is_empty() {
                if status.starts_with("200") {
                    "{}".to_owned()
                } else {
                    String::new()
                }
            } else {
                std::fs::read_to_string(fixtures.join(body)).unwrap()
            };
            let _ = write!(
                stream,
                "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
        }
    });
    (base, seen)
}

/// A threat that lists CVEs, with `[cve] retrieve_details` on (the default):
/// its page is a table of each record's severity, EPSS score, exploitation
/// and weakness, asked of Vulnerability-Lookup once per identifier with its
/// linked records, then each CVE's EPSS score (UC-4.4, #834; 0.26.0); the
/// overview counts the CVEs with the highest score, and a warning names the
/// one CISA lists as exploited. With the setting off, the CVEs are links.
/// The page's CVE parts are opentide 0.28.1's, byte for byte, on the same
/// stand-in.
#[test]
fn docs_with_cve_details_fetch_each_record() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let threat = ws.join("objects/threats/threat-0001-simulated-actor.yaml");
    let mut text = std::fs::read_to_string(&threat).unwrap();
    text.push_str(
        "  cve:\n    - CVE-2023-4966\n    - CVE-2024-3094\n    - cve-2024-9999\n    - GCVE-0-2024-3094\n",
    );
    std::fs::write(&threat, text).unwrap();
    let (base, seen) = vulnerability_lookup();
    std::fs::write(
        ws.join(".opentide/configurations/documentation.toml"),
        format!("[cve]\nbase_url = \"{base}\"\n"),
    )
    .unwrap();
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs", "threats"]);
    assert_eq!(code, 0, "{stdout}");
    let page = std::fs::read_to_string(ws.join("docs/threats/simulated-actor.md")).unwrap();
    assert!(
        page.contains("\n| CVE | 3 CVEs (highest CVSS 10.0, 1 known exploited) |\n"),
        "{page}"
    );
    assert!(
        page.contains(
            "\n> **Warning:** `CVE-2023-4966` (CISA KEV since 2023-10-18) is known to be \
             exploited in the wild.\n"
        ),
        "{page}"
    );
    assert_cve_section(&page);
    // GCVE-0-2024-3094 is CVE-2024-3094: one row, one request each; a CVE
    // the instance does not know has no EPSS request.
    assert_eq!(
        *seen.lock().unwrap(),
        [
            "GET /api/vulnerability/CVE-2023-4966?with_linked=true HTTP/1.1",
            "GET /api/epss/CVE-2023-4966 HTTP/1.1",
            "GET /api/vulnerability/CVE-2024-3094?with_linked=true HTTP/1.1",
            "GET /api/epss/CVE-2024-3094 HTTP/1.1",
            "GET /api/vulnerability/CVE-2024-9999?with_linked=true HTTP/1.1",
        ]
    );
    assert_cve_pages_without_details(&ws);
    assert_eq!(seen.lock().unwrap().len(), 5);
}

/// Where the bundled documentation.toml's
/// `default_db_link` places them.
const CVE_PAGES: &str = "https://vulnerability.circl.lu/vuln/";

/// The page's CVE section, as the stand-in Vulnerability-Lookup fills it.
fn assert_cve_section(page: &str) {
    let section = &page[page.find("## CVE").unwrap()..];
    // The CVE section ends where the next one, Detection coverage, begins.
    let section = &section[..section.find("\n## Detection coverage").unwrap()];
    assert_eq!(
        section,
        format!(
            "## CVE\n\nIdentifiers link to [CIRCL Vulnerability-Lookup](https://vulnerability.circl.lu), \
             which aggregates CVE, GHSA, CSAF, NVD, and related feeds.\n\n\
             | Identifier | Severity | EPSS | Exploitation | Weakness | Published |\n\
             | --- | --- | --- | --- | --- | --- |\n\
             | [CVE-2023-4966]({CVE_PAGES}CVE-2023-4966) | **9.4** CRITICAL<br>CVSS 3.1 | 94.3%<br>top 0.3% \
             | **Known exploited**<br>CISA KEV, 2023-10-18 \
             | [CWE-119](https://cwe.mitre.org/data/definitions/119.html) Improper Restriction of \
             Operations within the Bounds of a Memory Buffer | 2023-10-10 |\n\
             | [CVE-2024-3094]({CVE_PAGES}CVE-2024-3094) | **10.0** CRITICAL<br>CVSS 3.1 | - \
             | None reported<br>CISA SSVC \
             | [CWE-506](https://cwe.mitre.org/data/definitions/506.html) Embedded Malicious Code \
             | 2024-03-29 |\n\
             | [CVE-2024-9999]({CVE_PAGES}CVE-2024-9999) | - | - | - | - | Not found in Vulnerability-Lookup. |\n\n\
             - **CVE-2023-4966**: Unauthenticated sensitive information disclosure. Affects Citrix \
             NetScaler ADC, Citrix NetScaler Gateway. Vector \
             `CVSS:3.1/AV:N/AC:L/PR:N/UI:N/S:U/C:H/I:H/A:L`.\n\
             - **CVE-2024-3094**: Xz: malicious code in distributed source. Affects xz, Red Hat \
             Enterprise Linux 10, Red Hat Enterprise Linux 6, Red Hat Enterprise Linux 7 and 1 more. \
             Vector `CVSS:3.1/AV:N/AC:L/PR:N/UI:N/S:C/C:H/I:H/A:H`.\n\n\
             Could not resolve: `CVE-2024-9999`.\n\n\
             Vulnerability-Lookup returned no EPSS score for at least one identifier; those rows \
             show none.\n\n\
             *EPSS: FIRST's probability of exploitation in the next 30 days. Exploitation: CISA's \
             Known Exploited Vulnerabilities catalog, else its SSVC assessment.*\n"
        )
    );
}

/// The pages with the instance unreachable, and with the details turned off.
fn assert_cve_pages_without_details(ws: &Path) {
    // An instance that cannot be reached: each row says so, and no warning.
    std::fs::write(
        ws.join(".opentide/configurations/documentation.toml"),
        "[cve]\nbase_url = \"http://127.0.0.1:1\"\ntimeout = 2\n",
    )
    .unwrap();
    let (code, stdout) = run_at(ws, &["--json", "generate", "docs", "threats"]);
    assert_eq!(code, 0, "{stdout}");
    let page = std::fs::read_to_string(ws.join("docs/threats/simulated-actor.md")).unwrap();
    assert!(page.contains("\n| CVE | 3 CVEs |\n"), "{page}");
    assert!(!page.contains("exploited in the wild"), "{page}");
    assert!(
        page.contains(&format!(
            "| [CVE-2023-4966]({CVE_PAGES}CVE-2023-4966) | - | - | - | - | Details unavailable from \
             Vulnerability-Lookup. |\n"
        )),
        "{page}"
    );
    assert!(
        page.contains(
            "\nVulnerability-Lookup was unreachable for at least one identifier; links still \
             point at the CIRCL record page.\n"
        ),
        "{page}"
    );
    // With the setting off, the page lists the CVEs as links, and asks nothing.
    std::fs::write(
        ws.join(".opentide/configurations/documentation.toml"),
        "[cve]\nretrieve_details = false\n",
    )
    .unwrap();
    let (code, stdout) = run_at(ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let page = std::fs::read_to_string(ws.join("docs/threats/simulated-actor.md")).unwrap();
    assert!(
        page.contains("- [CVE-2023-4966](https://vulnerability.circl.lu/vuln/CVE-2023-4966)\n"),
        "{page}"
    );
    assert!(page.contains("\n| CVE | 3 CVEs |\n"), "{page}");
}

/// `[paths.core] docs_folder` (CoreTIDE's docs folder) is not a key of
/// paths.toml: opentide 0.23.0's `load_settings` falls back to it, but its paths
/// model refuses the table first, so the docs step fails and writes nothing,
/// neither under that folder nor under `docs/` (#936). Pinned here so a
/// later fallback cannot start writing pages opentide 0.23.0 never wrote, and the
/// failure stays the docs step's (`phase`), as opentide 0.23.0 reports it.
#[test]
fn docs_refuse_the_legacy_core_docs_folder() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("vscode-docs-folder", &ws);
    let before = replay::files(&ws);
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 1, "{stdout}");
    let document = document(&stdout);
    assert_eq!(document["failure"]["code"], "command_failed", "{stdout}");
    assert_eq!(document["phase"], "docs", "{stdout}");
    let message = document["failure"]["message"].as_str().unwrap();
    assert!(message.starts_with("docs: paths.toml"), "{message}");
    assert!(message.contains("paths.core"), "{message}");
    assert!(!ws.join("site").exists());
    assert!(!ws.join("docs").exists());
    assert_eq!(replay::files(&ws), before);
}

/// A configuration that does not load fails the step of every `generate`
/// command, as opentide 0.23.0 reports it: opentide 0.23.0 reads the configuration
/// inside the phase, so the envelope leads with `phase`, the message with
/// the phase's name, and plain mode prints the failed checklist row before
/// the error. Opened before the step, the workspace's error was a bare
/// command error, with neither (#946). Nothing is written.
#[test]
fn generate_steps_fail_on_a_configuration_they_cannot_load() {
    for (words, step, phase) in [
        (&["generate", "exports"][..], "exports", "exports"),
        (
            &["generate", "exports", "navigator"][..],
            "exports navigator",
            "exports",
        ),
        (&["generate", "explorer"][..], "explorer", "explorer"),
        (&["generate", "inflight"][..], "inflight", "inflight"),
        (
            &["generate", "inflight", "prune"][..],
            "inflight prune",
            "inflight-prune",
        ),
    ] {
        let scratch = tempfile::tempdir().unwrap();
        let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
        fixture("vscode-docs-folder", &ws);
        let before = replay::files(&ws);

        let json: Vec<&str> = std::iter::once("--json")
            .chain(words.iter().copied())
            .collect();
        let (code, stdout) = run_at(&ws, &json);
        assert_eq!(code, 1, "{words:?}: {stdout}");
        let document = document(&stdout);
        assert_eq!(
            stdout.find("\"phase\""),
            Some(1),
            "{words:?}: `phase` leads the envelope: {stdout}"
        );
        assert_eq!(document["phase"], phase, "{words:?}: {stdout}");
        assert_eq!(document["failure"]["code"], "command_failed", "{stdout}");
        let message = document["failure"]["message"].as_str().unwrap();
        assert!(
            message.starts_with(&format!("{phase}: paths.toml")),
            "{words:?}: {message}"
        );
        assert!(message.contains("paths.core"), "{words:?}: {message}");
        if let ["generate", "exports", target] = words {
            assert_eq!(document["target"], *target, "{words:?}: {stdout}");
        }

        let (code, stderr) = run_plain(&ws, words);
        assert_eq!(code, 1, "{words:?}: {stderr}");
        let lines: Vec<&str> = stderr.lines().collect();
        assert!(
            lines
                .first()
                .is_some_and(|row| row.starts_with(&format!("✗ {step} · "))),
            "{words:?}: the failed row first: {stderr}"
        );
        assert_eq!(
            lines.get(1).copied(),
            Some(format!("error: {message}").as_str()),
            "{words:?}: {stderr}"
        );
        assert_eq!(replay::files(&ws), before, "{words:?}");
    }
}

/// Runs the CLI in-process at `ws` in plain mode; the exit code and stderr.
fn run_plain(ws: &Path, words: &[&str]) -> (i32, String) {
    let sink: Sink = Arc::new(Mutex::new(Buffer::default()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = words.iter().map(|word| (*word).to_owned()).collect();
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("HOME".to_owned(), home.display().to_string())]),
    );
    let err = Buffer::default();
    let mut out = Vec::new();
    let exit_code = run(&argv, &env, &host, &mut out, &mut err.clone());
    let stderr = String::from_utf8(err.0.lock().unwrap().clone()).unwrap();
    (exit_code, stderr)
}

/// The full pipeline (UC-6.0, #841) names the object files in subfolders it
/// skipped once, after the phases, in opentide 0.23.0's `nested_object_file`
/// warning (`report_nested_object_files`), its list as Python prints one;
/// with `OPENTIDE_PROGRESS=json`, each phase's event comes before its row.
#[test]
fn the_full_pipeline_names_the_nested_files_it_skipped() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let nested = ws.join("objects/objectives/old");
    std::fs::create_dir_all(&nested).unwrap();
    let objective = std::fs::read_dir(ws.join("objects/objectives"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| path.extension().is_some_and(|ext| ext == "yaml"))
        .unwrap();
    std::fs::copy(&objective, nested.join("x.yaml")).unwrap();
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.clone()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let home = ws.with_file_name("home");
    std::fs::create_dir_all(&home).unwrap();
    let env = Env::from_pairs(isolate::env().into_iter().chain([
        ("HOME".to_owned(), home.display().to_string()),
        ("OPENTIDE_PROGRESS".to_owned(), "json".to_owned()),
    ]));
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let exit_code = run(&["generate".to_owned()], &env, &host, &mut out, &mut err);
    let stderr = String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap();
    assert_eq!(exit_code, 0, "{stderr}");
    let path = "objects/objectives/old/x.yaml";
    let issue = "https://github.com/opentidehq/opentide/issues/584";
    assert!(
        stderr.contains(&format!(
            "warning: Nested object file · detail: 1 object file(s) in subfolders of an object \
             folder are not object instances and are skipped (opentide reads only files \
             directly in each object folder; see {issue}): {path} · count: 1 · files: \
             [\"{path}\"] · issue: {issue}\n"
        )),
        "{stderr}"
    );
    let lines: Vec<&str> = stderr.lines().collect();
    let docs = lines
        .iter()
        .position(|line| *line == r#"{"event":"progress","step":"docs","done":1,"total":6}"#)
        .unwrap_or_else(|| panic!("{stderr}"));
    assert!(lines[docs + 1].starts_with("✓ docs · "), "{stderr}");
    assert!(
        stderr.contains(r#"{"event":"progress","step":"snippets","done":6,"total":6}"#),
        "{stderr}"
    );
}

/// Two rules whose long names are cut to one page name get a page each, and
/// the index links both (#4686): the run failed with "File name too long".
#[test]
fn generate_docs_writes_the_pages_of_very_long_names() {
    let scratch = tempfile::tempdir().unwrap();
    let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
    fixture("tide-corpus", &ws);
    let long = "Long name ".repeat(31);
    for (file, end) in [
        ("rule-0001-sentinel-kql.yaml", "one"),
        ("rule-0002-defender-kql.yaml", "two"),
    ] {
        let path = ws.join("objects/rules").join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        let named: Vec<String> = text
            .lines()
            .map(|line| {
                if line.starts_with("name:") {
                    format!("name: {long}{end}")
                } else {
                    line.to_owned()
                }
            })
            .collect();
        std::fs::write(&path, named.join("\n") + "\n").unwrap();
    }
    let (code, stdout) = run_at(&ws, &["--json", "generate", "docs"]);
    assert_eq!(code, 0, "{stdout}");
    let rules = ws.join("docs/rules");
    let index = std::fs::read_to_string(rules.join("README.md")).unwrap();
    let pages: Vec<String> = std::fs::read_dir(&rules)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter(|name| name.starts_with("long-name-"))
        .collect();
    assert_eq!(pages.len(), 2, "{pages:?}");
    for page in &pages {
        assert!(
            index.contains(&format!("({page})")) || index.contains(&format!("(./{page})")),
            "{page}: {index}"
        );
    }
}
