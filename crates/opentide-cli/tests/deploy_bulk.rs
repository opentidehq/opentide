//! The bulk-change guard of `opentide deploy` (#740): a deploy that would
//! change more rules on one tenant than `max_changed_rules` allows stops before
//! it sends anything (`deploy_bulk_refused`, exit 2), unless it is asked to
//! go on (`--allow-bulk`, `OPENTIDE_ALLOW_BULK`) or reads every rule file
//! (`--all`); a dry run says it would stop and still plans.
//!
//! Run in-process through [`opentide_cli::run`] over a workspace on disk. The
//! tenant's token variable is unset, so a run that passes the guard ends on its
//! credential, never on a request.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here is written to a fresh folder"
)]

#[path = "common/isolate.rs"]
mod isolate;

use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct Ran {
    exit_code: i32,
    stdout: String,
    stderr: String,
}

impl Ran {
    /// The `--json` document.
    fn document(&self) -> Json {
        Json::parse(&self.stdout)
            .unwrap_or_else(|error| panic!("not JSON ({error:?}): {}{}", self.stdout, self.stderr))
    }

    /// Whether the run went on to its tenants: a refusal has no `results`.
    fn reached_the_tenants(&self) -> bool {
        self.document().get("results").is_some()
    }

    fn failure_code(&self) -> Option<String> {
        self.document()
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str)
            .map(str::to_owned)
    }
}

const SYSDIG: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\n[tenants.setup]\nssl = true\nurl = \"https://s.example.org\"\n\
    api_token = \"$SYSDIG_TOKEN\"\npolicies = [{ id = 7 }]\n\n[[tenants]]\nname = \"two\"\ndescription = \"d\"\n\
    strategies = [\"RELEASE\"]\n[tenants.setup]\nssl = true\nurl = \"https://t.example.org\"\n\
    api_token = \"$SYSDIG_TOKEN\"\npolicies = [{ id = 7 }]\n";

/// The uuid of the rule numbered `n`.
fn uuid(n: usize) -> String {
    format!("00000000-0000-4000-8000-{n:012}")
}

/// A fresh workspace: Sysdig with a `PREVIEW` tenant `one` and a `RELEASE`
/// tenant `two`, and `rules` rules in STAGING, with the guard at `limit`
/// (`None`: the default).
fn workspace(rules: usize, limit: Option<usize>) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "opentide-cli-bulk-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write(".opentide/configurations/platforms/sysdig.toml", SYSDIG);
    if let Some(limit) = limit {
        write(
            ".opentide/configurations/deployment.toml",
            &format!("[deployment]\nmax_changed_rules = {limit}\n"),
        );
    }
    for n in 1..=rules {
        write(
            &format!("objects/rules/rule-{n}.yaml"),
            &format!(
                "name: Rule {n}\nmetadata:\n  uuid: {}\n  schema: rule::1.0\ndescription: d\n\
                 configurations:\n  sysdig:\n    status: STAGING\n    condition: proc.name = x{n}\n",
                uuid(n)
            ),
        );
    }
    root
}

fn deploy(ws: &Path, args: &[&str], env: &[(&str, &str)]) -> Ran {
    let mut words: Vec<String> = vec!["--json".to_owned()];
    words.extend(args.iter().map(|arg| (*arg).to_owned()));
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain(env.iter().map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))),
    );
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let exit_code = run(&words, &env, &host, &mut out, &mut err);
    Ran {
        exit_code,
        stdout: String::from_utf8(out).unwrap(),
        stderr: String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap(),
    }
}

/// `deploy --strategy PREVIEW --uuid …` for the first `n` rules, then `more`.
fn selecting(n: usize, more: &[&str]) -> Vec<String> {
    let mut args: Vec<String> = ["deploy", "--strategy", "PREVIEW"]
        .map(str::to_owned)
        .to_vec();
    for rule in 1..=n {
        args.push("--uuid".to_owned());
        args.push(uuid(rule));
    }
    args.extend(more.iter().map(|word| (*word).to_owned()));
    args
}

fn run_selecting(ws: &Path, n: usize, more: &[&str], env: &[(&str, &str)]) -> Ran {
    let args = selecting(n, more);
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    deploy(ws, &words, env)
}

#[test]
fn a_deploy_over_the_limit_stops_before_it_sends_anything() {
    let ws = workspace(3, Some(2));
    let ran = run_selecting(&ws, 3, &[], &[]);
    assert_eq!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
    let document = ran.document();
    assert_eq!(document.get("ok"), Some(&Json::Bool(false)));
    let failure = document.get("failure").unwrap();
    assert_eq!(
        failure.get("argument").and_then(Json::as_str),
        Some("--allow-bulk")
    );
    // The message names the tenant, the count, the limit and the way on.
    let message = failure.get("message").and_then(Json::as_str).unwrap();
    for part in [
        "sysdig tenant 'one' would change 3 rules (the limit is 2)",
        "--allow-bulk",
        "OPENTIDE_ALLOW_BULK",
        "max_changed_rules",
        "Nothing was sent",
    ] {
        assert!(message.contains(part), "{part}: {message}");
    }
    // The document says it as data, too.
    assert_eq!(
        document.get("bulk").unwrap().to_compact(),
        r#"{"limit":2,"tenants":[{"platform":"sysdig","tenant":"one","changes":3}]}"#
    );
    // The refusal comes before any tenant is opened: no rule has a result.
    assert!(document.get("results").is_none(), "{}", ran.stdout);
    assert!(
        !ran.stderr.contains("tenant_deployment_failed"),
        "{}",
        ran.stderr
    );
}

#[test]
fn the_default_limit_is_fifty() {
    let ws = workspace(51, None);
    let refused = run_selecting(&ws, 51, &[], &[]);
    assert_eq!(refused.exit_code, 2, "{}", refused.stdout);
    assert_eq!(
        refused.failure_code().as_deref(),
        Some("deploy_bulk_refused")
    );
    assert!(
        refused
            .document()
            .get("bulk")
            .unwrap()
            .to_compact()
            .starts_with(r#"{"limit":50,"#)
    );
    // Fifty is allowed: the run goes on to the tenant's credential.
    let allowed = run_selecting(&ws, 50, &[], &[]);
    assert_ne!(
        allowed.failure_code().as_deref(),
        Some("deploy_bulk_refused")
    );
    assert_ne!(allowed.exit_code, 2, "{}{}", allowed.stdout, allowed.stderr);
    assert!(allowed.reached_the_tenants(), "{}", allowed.stdout);
}

#[test]
fn the_limit_is_per_tenant() {
    // Three rules on each of two tenants is six changes, and three on each.
    let ws = workspace(3, Some(3));
    std::fs::write(
        ws.join(".opentide/configurations/platforms/sysdig.toml"),
        SYSDIG.replace("strategies = [\"RELEASE\"]", "strategies = [\"PREVIEW\"]"),
    )
    .unwrap();
    let ran = run_selecting(&ws, 3, &["--dry-run"], &[]);
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    let document = ran.document();
    assert_eq!(
        document
            .get("changes")
            .and_then(Json::as_array)
            .map(Vec::len),
        Some(6)
    );
    assert!(document.get("bulk").is_none(), "{}", ran.stdout);
    // At a limit of 2, each tenant is over it, and each is named.
    let ws = workspace(3, Some(2));
    std::fs::write(
        ws.join(".opentide/configurations/platforms/sysdig.toml"),
        SYSDIG.replace("strategies = [\"RELEASE\"]", "strategies = [\"PREVIEW\"]"),
    )
    .unwrap();
    let ran = run_selecting(&ws, 3, &[], &[]);
    assert_eq!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(
        ran.document().get("bulk").unwrap().to_compact(),
        r#"{"limit":2,"tenants":[{"platform":"sysdig","tenant":"one","changes":3},{"platform":"sysdig","tenant":"two","changes":3}]}"#
    );
}

#[test]
fn allow_bulk_goes_on() {
    let ws = workspace(3, Some(2));
    for (more, env) in [
        (vec!["--allow-bulk"], vec![]),
        (vec![], vec![("OPENTIDE_ALLOW_BULK", "1")]),
        (vec![], vec![("OPENTIDE_ALLOW_BULK", "true")]),
        (vec![], vec![("OPENTIDE_ALLOW_BULK", "On")]),
    ] {
        let ran = run_selecting(&ws, 3, &more, &env);
        assert_ne!(
            ran.failure_code().as_deref(),
            Some("deploy_bulk_refused"),
            "{more:?} {env:?}: {}{}",
            ran.stdout,
            ran.stderr
        );
        assert_ne!(ran.exit_code, 2, "{more:?} {env:?}: {}", ran.stdout);
        assert!(
            ran.reached_the_tenants(),
            "{more:?} {env:?}: {}",
            ran.stdout
        );
    }
}

#[test]
fn a_variable_that_is_not_a_yes_does_not_allow_it() {
    let ws = workspace(3, Some(2));
    for value in ["", "0", "false", "no", "off", "*", "bulk"] {
        let ran = run_selecting(&ws, 3, &[], &[("OPENTIDE_ALLOW_BULK", value)]);
        assert_eq!(
            ran.failure_code().as_deref(),
            Some("deploy_bulk_refused"),
            "{value:?}: {}{}",
            ran.stdout,
            ran.stderr
        );
    }
}

#[test]
fn zero_turns_the_guard_off() {
    let ws = workspace(3, Some(0));
    let ran = run_selecting(&ws, 3, &[], &[]);
    assert_ne!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
    assert_ne!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.reached_the_tenants(), "{}", ran.stdout);
}

#[test]
fn all_is_exempt() {
    let ws = workspace(3, Some(2));
    let ran = deploy(&ws, &["deploy", "--strategy", "PREVIEW", "--all"], &[]);
    assert_ne!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
    assert_ne!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.reached_the_tenants(), "{}", ran.stdout);
}

/// `--all` asks for every rule file, not for the retirement of rules whose
/// file is gone: those `--prune` deletes are counted. Three recorded ids with no
/// rule file, one rule file, a limit of 2.
#[test]
fn all_does_not_exempt_the_retirements_of_prune() {
    let ws = workspace(1, Some(2));
    for n in 101..=103 {
        let path = ws.join(format!(".opentide/states/deployment/{}.json", uuid(n)));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(
            path,
            format!(
                "{{\"object_uuid\": \"{}\", \"platforms\": {{\"sysdig\": {{\"one\": {{\"id\": \"{n}\", \"name\": \"Rule {n}\", \"policies\": []}}}}}}, \
                 \"schema\": \"deployment.state::1.0\"}}\n",
                uuid(n)
            ),
        )
        .unwrap();
    }
    let ran = deploy(
        &ws,
        &["deploy", "--strategy", "RELEASE", "--all", "--prune"],
        &[],
    );
    assert_eq!(ran.exit_code, 2, "{}{}", ran.stdout, ran.stderr);
    assert_eq!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
    assert_eq!(
        ran.document().get("bulk").unwrap().to_compact(),
        r#"{"limit":2,"tenants":[{"platform":"sysdig","tenant":"one","changes":3}]}"#
    );
    // Without `--prune` nothing is retired, and `--all` is exempt.
    let ran = deploy(&ws, &["deploy", "--strategy", "RELEASE", "--all"], &[]);
    assert_ne!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
    // Asked to go on, the retirements go too.
    let ran = deploy(
        &ws,
        &[
            "deploy",
            "--strategy",
            "RELEASE",
            "--all",
            "--prune",
            "--allow-bulk",
        ],
        &[],
    );
    assert_ne!(ran.failure_code().as_deref(), Some("deploy_bulk_refused"));
}

#[test]
fn a_dry_run_says_it_would_stop_and_still_plans() {
    let ws = workspace(3, Some(2));
    let ran = run_selecting(&ws, 3, &["--dry-run"], &[]);
    // Exits as a plan does: 0, and the plan is whole.
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    let document = ran.document();
    assert_eq!(document.get("ok"), Some(&Json::Bool(true)));
    assert_eq!(
        document
            .get("changes")
            .and_then(Json::as_array)
            .map(Vec::len),
        Some(3)
    );
    assert_eq!(
        document.get("bulk").unwrap().to_compact(),
        r#"{"limit":2,"tenants":[{"platform":"sysdig","tenant":"one","changes":3}]}"#
    );
    let warnings = document.get("warnings").and_then(Json::as_array).unwrap();
    assert!(
        warnings
            .iter()
            .any(|warning| warning.as_str().is_some_and(|text| {
                text.starts_with(
                    "a real deploy would stop: sysdig tenant 'one' would change 3 rules",
                )
            })),
        "{warnings:?}"
    );
    // Asked to go on, or under the limit: nothing to say.
    for (more, env, limit) in [
        (vec!["--dry-run", "--allow-bulk"], vec![], 2),
        (vec!["--dry-run"], vec![("OPENTIDE_ALLOW_BULK", "1")], 2),
        (vec!["--dry-run"], vec![], 3),
    ] {
        let ws = workspace(3, Some(limit));
        let ran = run_selecting(&ws, 3, &more, &env);
        assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
        assert!(ran.document().get("bulk").is_none(), "{more:?} {env:?}");
    }
}

#[test]
fn an_invalid_limit_is_the_configurations_error() {
    let ws = workspace(1, Some(0));
    std::fs::write(
        ws.join(".opentide/configurations/deployment.toml"),
        "[deployment]\nmax_changed_rules = -1\n",
    )
    .unwrap();
    let ran = run_selecting(&ws, 1, &["--dry-run"], &[]);
    assert_ne!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    assert!(
        ran.stdout.contains("max_changed_rules") || ran.stderr.contains("max_changed_rules"),
        "{}{}",
        ran.stdout,
        ran.stderr
    );
}

/// A SentinelOne workspace whose tenant `lab` accepts `PREVIEW` and
/// `RELEASE`, with `rules` rules in `REMOVED` (a `DELETION`), each bound to
/// an id in its deployment state shard, and the guard at `limit`.
fn bound_deletions(rules: usize, limit: usize) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "opentide-cli-bulk-kept-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write(
        ".opentide/configurations/platforms/sentinel_one.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n\
         strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\n\
         url = \"https://s1.example.org\"\nsite_id = \"1\"\napi_token = \"$S1_API_TOKEN\"\n",
    );
    write(
        ".opentide/configurations/deployment.toml",
        &format!("[deployment]\nmax_changed_rules = {limit}\n"),
    );
    for n in 1..=rules {
        let uuid = uuid(n);
        write(
            &format!("objects/rules/rule-{n}.yaml"),
            &format!(
                "name: Rule {n}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
                 created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Rule.\n\
                 response:\n  alert_severity: High\nconfigurations:\n  sentinel_one:\n    \
                 status: REMOVED\n    condition:\n      type: Single Event\n      single_event:\n        \
                 query: src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: \
                 Malicious\n      network_quarantine: false\n"
            ),
        );
        write(
            &format!(".opentide/states/deployment/{uuid}.json"),
            &format!(
                "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \
                 \"19000000000000000{n:02}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        );
    }
    root
}

const PULL_REQUEST: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
];

/// `deploy --strategy RELEASE` on SentinelOne for the rules `1..=n` by
/// UUID (`--all` would be exempt from the guard), then `more`.
fn releasing(n: usize, more: &[&str]) -> Vec<String> {
    let mut args: Vec<String> = [
        "deploy",
        "--strategy",
        "RELEASE",
        "--platform",
        "sentinel_one",
    ]
    .map(str::to_owned)
    .to_vec();
    for rule in 1..=n {
        args.push("--uuid".to_owned());
        args.push(uuid(rule));
    }
    args.extend(more.iter().map(|word| (*word).to_owned()));
    args
}

/// Row 3c and the guard: a pull request's dry run over more bound deletions
/// than the limit shows each one kept, never as a delete it would send, and
/// says no real deploy would stop. A push, which would send them, still
/// trips the guard.
#[test]
fn a_pull_request_dry_run_shows_bound_deletions_kept_and_does_not_trip_the_guard() {
    let ws = bound_deletions(3, 2);
    let args = releasing(3, &["--dry-run"]);
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let ran = deploy(&ws, &words, PULL_REQUEST);
    assert_eq!(ran.exit_code, 0, "{}{}", ran.stdout, ran.stderr);
    let document = ran.document();
    assert!(document.get("bulk").is_none(), "{}", ran.stdout);
    assert!(
        !ran.stdout.contains("a real deploy would stop"),
        "{}",
        ran.stdout
    );
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {}", ran.stdout)
    };
    assert_eq!(rows.len(), 3, "{}", ran.stdout);
    for row in rows {
        assert_eq!(row.get("action").and_then(Json::as_str), Some("delete"));
        assert_eq!(row.get("kept"), Some(&Json::Bool(true)), "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap();
        assert!(reason.contains("cannot persist state"), "{reason}");
    }
    // A push persists state: it would delete them, so the guard stops it.
    let pushed = deploy(
        &ws,
        &words,
        &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")],
    );
    assert!(pushed.document().get("bulk").is_some(), "{}", pushed.stdout);
    let Some(Json::Array(rows)) = pushed.document().get("changes").cloned() else {
        panic!("no changes: {}", pushed.stdout)
    };
    assert!(rows.iter().all(|row| row.get("kept").is_none()), "{rows:?}");
}

/// The same pull request, run for real: the deletions it would only keep do
/// not count toward the guard, so the run is not refused.
#[test]
fn a_pull_request_that_only_keeps_bound_deletions_is_not_refused_as_bulk() {
    let ws = bound_deletions(3, 2);
    let args = releasing(3, &[]);
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let ran = deploy(&ws, &words, PULL_REQUEST);
    assert_ne!(
        ran.failure_code().as_deref(),
        Some("deploy_bulk_refused"),
        "{}{}",
        ran.stdout,
        ran.stderr
    );
    assert!(ran.reached_the_tenants(), "{}{}", ran.stdout, ran.stderr);
    assert!(
        ran.stderr.contains("deployment_state_shard_kept"),
        "{}",
        ran.stderr
    );
    // A push would delete them: refused as bulk.
    let pushed = deploy(
        &ws,
        &words,
        &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")],
    );
    assert_eq!(
        pushed.failure_code().as_deref(),
        Some("deploy_bulk_refused"),
        "{}{}",
        pushed.stdout,
        pushed.stderr
    );
}
