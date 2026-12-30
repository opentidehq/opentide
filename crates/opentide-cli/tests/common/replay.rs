//! What the in-process CLI tests share: the fixtures of
//! `tests/golden/cases.toml` laid out in a case's folder (`none`, `empty`,
//! `tide-corpus` and its variants, `vscode`, `tenants`, ...), the case root,
//! and small file helpers. The snapshot suite (`snapshot.rs`) runs the cases;
//! the generated fixtures (`fault`, `fault-lint`, `heavy-small`) are named in
//! `OPENTIDE_REPLAY_FIXTURES` ([`generated`]).

#![allow(dead_code, reason = "each test binary uses part of the helpers")]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// A generated fixture laid out already (`cargo xtask corpus faults --out
/// DIR`, `cargo xtask corpus generate --seed 1 ... --out DIR`), named in
/// `OPENTIDE_REPLAY_FIXTURES` as `fault=DIR,heavy-small=DIR` (`fault-lint`
/// is `fault` with lint's recommended check off, as `tests/golden/cases.toml`
/// lays it out).
pub fn generated(name: &str) -> Option<PathBuf> {
    let listed = std::env::var("OPENTIDE_REPLAY_FIXTURES").ok()?;
    listed.split(',').find_map(|pair| {
        let (key, dir) = pair.split_once('=')?;
        (key == name).then(|| PathBuf::from(dir))
    })
}

/// A case's root directory, named and placed as the retired `cargo xtask
/// golden check` placed it (`/tmp/golden-XXXXXX` on Unix,
/// whatever `TMPDIR` says). Paths in a frame or a message wrap by their
/// length, so a root of another length (`tempfile::tempdir()`'s
/// `.tmpXXXXXX`, or a `TMPDIR` elsewhere) wraps lines the real compare does
/// not, and a ledger entry drafted from this replay would not apply there.
///
/// The replay reads the root by its canonical path, so where `/tmp` is a
/// link (macOS: `/private/tmp`) the name is shortened to keep the canonical
/// root as long as the recordings' `/tmp/golden-XXXXXX`.
///
/// `OPENTIDE_CASE_ROOT` names another folder to put the roots in, for a
/// host whose `/tmp` is case-insensitive (macOS), where the snapshot harness
/// refuses to record (the `tide-corpus` fixtures held `Objects/` and
/// `objects/` side by side, one folder there, until #744). A short mount point
/// keeps the root's length (a long one is cut as above, to the room it
/// leaves); see tests/golden/README.md, "Snapshots".
pub fn case_root() -> tempfile::TempDir {
    let parent = case_root_parent();
    let (prefix, random) = root_name(&std::fs::canonicalize(&parent).unwrap_or(parent.clone()));
    tempfile::Builder::new()
        .prefix(prefix)
        .rand_bytes(random)
        .tempdir_in(parent)
        .unwrap()
}

/// Stops a run whose case root folds case (macOS's default volume), so a
/// snapshot recorded on it is not Linux's. A guard from when the `tide-corpus`
/// fixtures held `Objects/` and `objects/` side by side, which are one folder
/// there (#744 moved the corpus to the current layout).
pub fn assert_case_sensitive(root: &Path) {
    let probe = root.join("Case-Probe");
    std::fs::write(&probe, "").unwrap();
    let folds = root.join("case-probe").exists();
    std::fs::remove_file(&probe).unwrap();
    assert!(
        !folds,
        "{} is on a case-insensitive volume: \
         set OPENTIDE_CASE_ROOT to a folder on a case-sensitive volume \
         (tests/golden/README.md, \"Snapshots\")",
        root.display()
    );
}

/// The folder the case roots are made in: `OPENTIDE_CASE_ROOT`, else `/tmp`
/// (the recordings' place), else the host's temporary directory.
pub fn case_root_parent() -> PathBuf {
    if let Some(dir) = std::env::var_os("OPENTIDE_CASE_ROOT").filter(|dir| !dir.is_empty()) {
        return PathBuf::from(dir);
    }
    if Path::new("/tmp").is_dir() {
        PathBuf::from("/tmp")
    } else {
        std::env::temp_dir()
    }
}

/// The prefix and the count of random characters of a case root's name in
/// *parent* (canonical): `golden-` and six, as the retired `cargo xtask
/// golden check` named it, cut to keep the root `/tmp/golden-XXXXXX`'s length when
/// *parent* is longer than `/tmp` and leaves room for three random ones.
pub fn root_name(parent: &Path) -> (&'static str, usize) {
    const PREFIX: &str = "golden-";
    const RECORDED: usize = "/tmp/golden-XXXXXX".len();
    let name = RECORDED.saturating_sub(parent.as_os_str().len() + 1);
    if name < 3 {
        return (PREFIX, 6);
    }
    let prefix = (name - 3).min(PREFIX.len());
    (&PREFIX[..prefix], name - prefix)
}

/// The fixtures this module lays out.
pub const FIXTURES: &[&str] = &[
    "none",
    "empty",
    "tide-corpus",
    "tide-corpus-folders",
    "tide-corpus-typo",
    "tide-corpus-bad-values",
    "tide-corpus-defender-entity-identifier",
    "tide-corpus-defender-limits",
    "tide-corpus-exclusions",
    "tide-corpus-exclusions-dated",
    "tide-corpus-exclusions-filter",
    "tide-corpus-exclusions-adds-alerts",
    "tide-corpus-exclusions-file",
    "tide-corpus-exclusions-file-invalid",
    "deploy-exclusions",
    "deploy-exclusions-released",
    "deploy-exclusions-bad-record",
    "deploy-exclusions-file",
    "deploy-exclusions-push",
    "deploy-exclusions-unsupported",
    "deploy-exclusions-splunk",
    "deploy-exclusions-carbon-black",
    "deploy-exclusions-elastic",
    "deploy-exclusions-google-secops",
    "deploy-exclusions-graylog",
    "deploy-exclusions-exabeam",
    "deploy-exclusions-crowdstrike",
    "deploy-exclusions-harfanglab",
    "deploy-exclusions-sentinel-one",
    "deploy-exclusions-datadog",
    "tide-corpus-harfanglab-sigma",
    "tide-corpus-lint-code-note",
    "tide-corpus-lint-unknown-code",
    "tide-corpus-lint-engine-warning",
    "tide-corpus-lint-retired-code",
    "tide-corpus-cve",
    "tide-corpus-legacy-ids",
    "tide-corpus-legacy-id-error",
    "tide-corpus-splunk-advanced",
    "tide-corpus-legacy-text-id",
    "tide-corpus-compile-missing-field",
    "tide-corpus-compile-invalid-value",
    "tide-corpus-compile-empty-block",
    "tide-corpus-compile-invalid-rule",
    "tide-corpus-compile-elastic-severity",
    "tide-corpus-compile-hidden",
    "vscode",
    "setup-merge",
    "skills-merge",
    "vscode-docs-folder",
    "vscode-own-pipeline",
    "tenants",
    "cleanup-user-file",
    "cleanup-generated",
    "live-tenants",
    "defender-output",
    "deploy-tenants",
    "deploy-bodies",
    "rapid7-beta",
    "deploy-bodies-bad-config",
    "drift-exclusion",
    "drift-unbound",
    "drift-inflight",
    "drift-not-compiled",
    "backtest-plan",
    "backtest-plan-datadog",
    "backtest-plan-push",
    "backtest-plan-bad-config",
    "backtest-retired-tenants",
    "deploy-falco-definitions",
    "deploy-falco-definitions-staging",
    "deploy-tenants-sysdig",
    "deploy-push",
    "deploy-push-production",
    "deploy-push-anchor",
    "deploy-push-no-target",
    "deploy-push-key",
    "deploy-push-flow-target",
    "share-misp",
    "share-misp-broken",
    "share-misp-push",
    "share-misp-push-config",
    "deploy-first-commit",
    "share-misp-first-commit",
];

pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[derive(Clone, Default)]
pub struct Buffer(pub Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// The fixture as the retired `cargo xtask golden record` laid it out.
pub fn fixture(name: &str, ws: &Path) {
    if let Some(dir) = generated(name) {
        copy_tree(&dir, ws);
        return;
    }
    match name {
        "none" => {}
        "empty" => std::fs::create_dir_all(ws.join(".opentide")).unwrap(),
        // `fault` with lint's recommended check off (`cases.toml`).
        "fault-lint" => {
            fixture("fault", ws);
            apply_edits(name, ws);
        }
        // `objects/<family>` as real folders, as `tide-corpus` has them now
        // that the fixture is in the current layout; the name stays for the
        // cases and snapshots that use it.
        "tide-corpus-folders" => fixture("tide-corpus", ws),
        "tide-corpus-typo" => {
            fixture("tide-corpus", ws);
            let path = ws.join("objects/rules/rule-0001-sentinel-kql.yaml");
            let text = std::fs::read_to_string(&path).unwrap();
            assert_eq!(text.matches("\nseverity: High\n").count(), 1);
            std::fs::write(
                &path,
                text.replace("\nseverity: High\n", "\nseverity: high\n"),
            )
            .unwrap();
        }
        "tide-corpus" => {
            copy_tree(&repo().join("tests/fixtures/tide_corpus/current"), ws);
            for dir in ["schemas", "templates", "exports", "inflight"] {
                std::fs::create_dir_all(ws.join(".opentide").join(dir)).unwrap();
            }
        }
        // RFC 0011's conformance workspace, vendored: objectives that bind
        // each other's signals, and the rules on them (#4070).
        "signal-reuse" => {
            copy_tree(
                &repo().join("tests/fixtures/specifications/signal-reuse/valid"),
                &ws.join("objects"),
            );
            std::fs::create_dir_all(ws.join(".opentide")).unwrap();
        }
        "vscode" => copy_tree(&repo().join("tests/golden/fixtures/vscode-workspace"), ws),
        "setup-merge" => copy_tree(&repo().join("tests/golden/fixtures/setup-merge"), ws),
        "skills-merge" => copy_tree(&repo().join("tests/golden/fixtures/skills-merge"), ws),
        // The stand-in tenants of the cassette cases (UC-4.2c): `query`'s.
        "tenants" => copy_tree(&repo().join("tests/golden/fixtures/tenants"), ws),
        // The staging cleanup's own file, the user's or opentide's.
        "cleanup-user-file" | "cleanup-generated" => {
            fixture("tenants", ws);
            apply_edits(name, ws);
        }
        "live-tenants" => copy_tree(&repo().join("tests/golden/fixtures/live-tenants"), ws),
        "defender-output" => copy_tree(&repo().join("tests/golden/fixtures/defender-output"), ws),
        "deploy-tenants" => copy_tree(&repo().join("tests/golden/fixtures/deploy-tenants"), ws),
        "deploy-bodies" => copy_tree(&repo().join("tests/golden/fixtures/deploy-bodies"), ws),
        "rapid7-beta" => copy_tree(&repo().join("tests/golden/fixtures/rapid7-beta"), ws),
        "drift-exclusion" => copy_tree(&repo().join("tests/golden/fixtures/drift-exclusion"), ws),
        "drift-unbound" => copy_tree(&repo().join("tests/golden/fixtures/drift-unbound"), ws),
        "drift-inflight" => copy_tree(&repo().join("tests/golden/fixtures/drift-inflight"), ws),
        // #3647: `backtest`'s workspace, and as a push and with a bad file.
        "backtest-plan" => copy_tree(&repo().join("tests/golden/fixtures/backtest-plan"), ws),
        "backtest-plan-datadog" => copy_tree(
            &repo().join("tests/golden/fixtures/backtest-plan-datadog"),
            ws,
        ),
        "backtest-plan-bad-config" => {
            copy_tree(&repo().join("tests/golden/fixtures/backtest-plan"), ws);
            apply_edits(name, ws);
        }
        "deploy-exclusions-datadog" => {
            fixture("deploy-bodies", ws);
            apply_edits(name, ws);
        }
        "deploy-bodies-bad-config" => {
            copy_tree(&repo().join("tests/golden/fixtures/deploy-bodies"), ws);
            apply_edits(name, ws);
        }
        "deploy-falco-definitions" => copy_tree(
            &repo().join("tests/golden/fixtures/deploy-falco-definitions"),
            ws,
        ),
        // Every platform but Sysdig disabled (UC-4.4c): a deploy without
        // --platform sends to Sysdig's stand-in alone.
        "deploy-tenants-sysdig" => {
            fixture("deploy-tenants", ws);
            for platform in [
                "carbon_black_cloud",
                "crowdstrike",
                "microsoft_defender",
                "elastic",
                "harfanglab",
                "sentinel",
                "sentinel_one",
                "splunk",
            ] {
                let path = ws.join(format!(
                    ".opentide/configurations/platforms/{platform}.toml"
                ));
                let text = std::fs::read_to_string(&path).unwrap();
                let (on, off) = (
                    "[platform]\nenabled = true\n",
                    "[platform]\nenabled = false\n",
                );
                assert_eq!(text.matches(on).count(), 1, "{platform}");
                std::fs::write(&path, text.replace(on, off)).unwrap();
            }
        }
        other => fixture_edited(other, ws),
    }
}

/// `vscode` with its documentation folder moved.
fn vscode_docs_folder(ws: &Path) {
    fixture("vscode", ws);
    let path = ws.join(".opentide/configurations/paths.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    assert_eq!(text.matches("[paths.objects]\n").count(), 1);
    std::fs::write(
        &path,
        text.replace(
            "[paths.objects]\n",
            "[paths.core]\ndocs_folder = \"site\"\n\n[paths.objects]\n",
        ),
    )
    .unwrap();
}

/// The fixtures that are pushed checkouts or another fixture with the edits
/// `cases.toml` declares.
fn fixture_edited(name: &str, ws: &Path) {
    match name {
        // A push of one edit on `deploy-tenants` (UC-4.6c): two commits.
        "deploy-push" => pushed(
            ws,
            "objects/rules/splunk-a-create.yaml",
            "description: A rule the splunk",
            "description: A changed rule the splunk",
        ),
        "deploy-push-production" => pushed(
            ws,
            "objects/rules/crowdstrike-b-update.yaml",
            "description: A rule the crowdstrike",
            "description: A changed rule the crowdstrike",
        ),
        "deploy-push-anchor" => pushed(
            ws,
            "objects/rules/splunk-a-create.yaml",
            "    status: STAGING\n",
            "    status: &status STAGING\n",
        ),
        // #1713: `deploy-tenants` with a shard whose rule file is gone.
        // #2494: `deploy-tenants` with a configuration key of the wrong type.
        // #3437: `deploy-tenants` with a Defender rule the tenant refuses to read.
        // #3509: `deploy-tenants` whose Sysdig bindings record earlier names.
        "deploy-bad-config"
        | "deploy-bad-disabled"
        | "deploy-orphan"
        | "deploy-defender-read-refused"
        | "deploy-sysdig-renamed"
        | "drift-not-compiled" => {
            fixture("deploy-tenants", ws);
            apply_edits(name, ws);
        }
        // #3457: the Falco entries' workspace with its rule in STAGING, which
        // a PREVIEW run sends.
        "deploy-falco-definitions-staging" => {
            fixture("deploy-falco-definitions", ws);
            apply_edits(name, ws);
        }
        // UC-4.4b (#834): the MISP destinations of `share`'s cases.
        "share-misp" => copy_tree(&repo().join("tests/golden/fixtures/share-misp"), ws),
        "share-misp-broken" => {
            fixture("share-misp", ws);
            apply_edits(name, ws);
        }
        // UC-4.4e (#834): `share-misp` as a checkout whose last commit is a push.
        "share-misp-push" | "share-misp-push-config" => pushed_from_cases(name, ws),
        // #1662: a checkout of one commit, a new repository's first push.
        "deploy-first-commit" | "share-misp-first-commit" => pushed_from_cases(name, ws),
        // Checkouts whose last commit is a push: `backtest-plan` (#3647), a
        // rule whose last commit drops one block (#3765), and a push that
        // changed `exclusions.toml` alone (exclusions 1.0).
        "backtest-plan-push" | "backtest-retired-tenants" | "deploy-exclusions-push" => {
            pushed_from_cases(name, ws);
        }
        // UC-6.2e: pushes the status promotion fails the run on; #2877: one it promotes.
        "deploy-push-no-target" | "deploy-push-key" | "deploy-push-flow-target" => {
            pushed_from_cases(name, ws);
        }
        // #1139: the vscode workspace with the edits cases.toml declares.
        "vscode-unscoped"
        | "vscode-ambiguous"
        | "vscode-folded-comment"
        | "vscode-config-parse"
        | "vscode-own-pipeline"
        | "vscode-long-query"
        | "vscode-legacy-exclusions" => {
            fixture("vscode", ws);
            apply_edits(name, ws);
        }
        "vscode-docs-folder" => vscode_docs_folder(ws),
        // UC-4.4 (#834), UC-2.2 (#817): tide-corpus with the edits
        // cases.toml declares.
        "tide-corpus-cve"
        | "tide-corpus-legacy-ids"
        | "tide-corpus-legacy-id-error"
        | "tide-corpus-splunk-advanced"
        | "tide-corpus-legacy-text-id"
        | "tide-corpus-compile-missing-field"
        | "tide-corpus-compile-invalid-value"
        | "tide-corpus-compile-empty-block"
        | "tide-corpus-compile-invalid-rule"
        | "tide-corpus-compile-elastic-severity"
        | "tide-corpus-compile-hidden"
        | "tide-corpus-lint-code-note"
        | "tide-corpus-lint-unknown-code"
        | "tide-corpus-lint-engine-warning"
        | "tide-corpus-lint-retired-code"
        | "tide-corpus-bad-values"
        | "tide-corpus-defender-entity-identifier"
        | "tide-corpus-defender-limits"
        | "tide-corpus-exclusions"
        | "tide-corpus-exclusions-dated"
        | "tide-corpus-exclusions-filter"
        | "tide-corpus-exclusions-file"
        | "tide-corpus-exclusions-file-invalid"
        | "tide-corpus-exclusions-adds-alerts"
        | "tide-corpus-harfanglab-sigma"
        | "tide-corpus-sysdig-upstream-source"
        | "tide-corpus-splunk-macros"
        | "tide-corpus-splunk-macros-deploy"
        | "tide-corpus-change-recorded" => {
            fixture("tide-corpus", ws);
            apply_edits(name, ws);
        }
        // #4453: `deploy-tenants` with a rule that has exclusions.
        exclusions if exclusions.starts_with("deploy-exclusions") => {
            fixture("deploy-tenants", ws);
            apply_edits(name, ws);
        }
        other => panic!("{other}: a fixture this test does not lay out"),
    }
}

/// The `edits` of fixture `name` in `tests/golden/cases.toml`, each `find`
/// found once and replaced, or, with an empty `find`, a new file written
/// (as the retired `xtask/src/golden/fixture.rs` did).
fn apply_edits(name: &str, ws: &Path) {
    let text = std::fs::read_to_string(repo().join("tests/golden/cases.toml")).unwrap();
    let spec: toml::Table = toml::from_str(&text).unwrap();
    let edits = spec["fixtures"][name]
        .get("edits")
        .and_then(toml::Value::as_array)
        .cloned()
        .unwrap_or_default();
    for edit in edits {
        let path = ws.join(edit["path"].as_str().unwrap());
        let (find, replace) = (
            edit["find"].as_str().unwrap(),
            edit["replace"].as_str().unwrap(),
        );
        if find.is_empty() {
            assert!(!path.exists(), "{name}: {}", path.display());
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, replace).unwrap();
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.matches(find).count(), 1, "{name}: {}", path.display());
        std::fs::write(&path, text.replacen(find, replace, 1)).unwrap();
    }
}

/// `deploy-tenants` as a git checkout of two commits, the fixture and then
/// one edit (`pushed` in `cases.toml`, laid out by the retired `xtask/src/golden/fixture.rs`).
fn pushed(ws: &Path, path: &str, find: &str, replace: &str) {
    copy_tree(&repo().join("tests/golden/fixtures/deploy-tenants"), ws);
    fix_modes(ws);
    commit_push(
        ws,
        &[(path.to_owned(), find.to_owned(), replace.to_owned())],
    );
}

/// The copy fixture `name` of `tests/golden/cases.toml` as a git checkout of
/// two commits: its `source` with its `edits`, then its `pushed` edits; of
/// one commit when `pushed` is empty.
fn pushed_from_cases(name: &str, ws: &Path) {
    let text = std::fs::read_to_string(repo().join("tests/golden/cases.toml")).unwrap();
    let spec: toml::Table = toml::from_str(&text).unwrap();
    let fixture = &spec["fixtures"][name];
    copy_tree(&repo().join(fixture["source"].as_str().unwrap()), ws);
    apply_edits(name, ws);
    fix_modes(ws);
    let edits: Vec<(String, String, String)> = fixture["pushed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|edit| {
            let field = |key: &str| edit[key].as_str().unwrap().to_owned();
            (field("path"), field("find"), field("replace"))
        })
        .collect();
    commit_push(ws, &edits);
}

/// Sets every folder to 0755 and every file to 0644, or 0755 when any
/// execute bit is set, before the fixture is committed, as
/// the retired `xtask/src/golden/fixture.rs`'s `fix_modes` does: a checkout's modes follow
/// the umask of whoever cloned, and status promotion keeps a rule file's mode
/// (#987), which the recordings name.
pub fn fix_modes(dir: &Path) {
    use std::os::unix::fs::PermissionsExt;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let meta = std::fs::symlink_metadata(&path).unwrap();
        let mode = if meta.is_dir() {
            fix_modes(&path);
            0o755
        } else if meta.is_file() {
            if meta.permissions().mode() & 0o111 == 0 {
                0o644
            } else {
                0o755
            }
        } else {
            continue;
        };
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(mode)).unwrap();
    }
}

/// Commits `ws` as it is, then `edits` (path, find, replace) as a second
/// commit when there are any, with the fixed author and time of the retired
/// `xtask/src/golden/fixture.rs`.
///
/// git is kept to the scratch folders by `crate::isolate`: each test binary
/// that includes this file includes `common/isolate.rs` too.
fn commit_push(ws: &Path, edits: &[(String, String, String)]) {
    let git = |args: &[&str]| {
        let output = crate::isolate::command(&mut std::process::Command::new("git"))
            .args([
                "-c",
                "init.defaultBranch=main",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(["-c", "core.autocrlf=false"])
            // No detached auto-maintenance: its `.git/objects/maintenance.lock`
            // would outlive the commit and land in the snapshot taken before
            // the run.
            .args(["-c", "maintenance.auto=false", "-c", "gc.auto=0"])
            .args(args)
            .current_dir(ws)
            .envs([
                ("GIT_AUTHOR_NAME", "opentide golden"),
                ("GIT_AUTHOR_EMAIL", "golden@opentide.invalid"),
                ("GIT_AUTHOR_DATE", "2026-01-01T00:00:00Z"),
                ("GIT_COMMITTER_NAME", "opentide golden"),
                ("GIT_COMMITTER_EMAIL", "golden@opentide.invalid"),
                ("GIT_COMMITTER_DATE", "2026-01-01T00:00:00Z"),
            ])
            .output()
            .unwrap();
        assert!(output.status.success(), "git {args:?}: {output:?}");
    };
    git(&["init", "-q"]);
    git(&["add", "-A"]);
    git(&["commit", "-q", "--no-verify", "-m", "The fixture"]);
    if edits.is_empty() {
        return;
    }
    for (path, find, replace) in edits {
        let file = ws.join(path);
        let text = std::fs::read_to_string(&file).unwrap();
        assert_eq!(text.matches(find.as_str()).count(), 1);
        std::fs::write(&file, text.replacen(find.as_str(), replace, 1)).unwrap();
    }
    git(&["commit", "-q", "--no-verify", "-a", "-m", "A push"]);
}

/// Every file under `root` (links not followed), by relative path.
pub fn files(root: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let entry = entry.unwrap();
            let kind = entry.file_type().unwrap();
            if kind.is_dir() {
                pending.push(entry.path());
            } else if kind.is_file() {
                let relative = entry
                    .path()
                    .strip_prefix(root)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned();
                out.insert(relative, std::fs::read(entry.path()).unwrap());
            }
        }
    }
    out
}
