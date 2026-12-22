//! What `opentide deploy` does with a rule the engines refuse (#1561). The retired
//! `harfanglab_sigma_condition` was an error of the model (a named constraint): deploy's
//! compile reads a block with the model's own checks off (`typed::read_block`), so it never
//! stopped on it, and `validate` was the one that failed the rule. The Sigma engine's findings
//! are in `validate`'s `queries` check, as the KQL and YARA engines' are, and deploy treats
//! all three the same: it plans the rule. Only what the compile refuses (a block's shape: a
//! missing field, a value outside a closed set) fails a rule in the plan.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use opentide_cli::env::Env;
use opentide_cli::logging::Sink;
use opentide_cli::{Host, run};
use serde_json::Value;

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

const SIGMA: &str = "00000000-0000-4000-8005-0000000000a1";
const YARA: &str = "00000000-0000-4000-8005-0000000000a2";
const KQL: &str = "00000000-0000-4000-8005-0000000000a3";

const HARFANGLAB: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"t\"\n\
    description = \"d\"\n[tenants.setup]\nurl = \"https://hl.example/\"\nsource_id = \"src-1\"\n\
    api_token = \"$HL_TOKEN\"\n";

const SENTINEL: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"s\"\n\
    description = \"d\"\n[tenants.setup]\nssl = true\nresource_group = \"rg\"\n\
    workspace_name = \"ws\"\nworkspace_id = \"$AZURE_WORKSPACE_ID\"\n\
    azure_tenant_id = \"$AZURE_TENANT_ID\"\nazure_subscription_id = \"$AZURE_SUBSCRIPTION_ID\"\n\
    azure_client_id = \"$AZURE_CLIENT_ID\"\nazure_client_secret = \"$AZURE_CLIENT_SECRET\"\n";

/// A rule's text: the header, then `platform` and its `block`.
fn rule(uuid: &str, name: &str, platform: &str, block: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d\n\
         response:\n  alert_severity: High\nconfigurations:\n  {platform}:\n    status: STAGING\n{block}"
    )
}

/// A workspace of three rules, each with a fault its engine reports and the compile does not
/// see: a Sigma condition that names a selection the block lacks, a YARA rule that does not
/// parse, and a KQL query that does not parse.
fn workspace() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "opentide-cli-hl-sigma-deploy-{}-{}",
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
        ".opentide/configurations/platforms/harfanglab.toml",
        HARFANGLAB,
    );
    write(".opentide/configurations/platforms/sentinel.toml", SENTINEL);
    write(
        "objects/rules/sigma.yaml",
        &rule(
            SIGMA,
            "Sigma undefined selection",
            "harfanglab",
            "    sigma:\n      logsource:\n        category: process_creation\n        product: windows\n      \
             selections:\n        - name: selection\n          field: Image\n          value: x.exe\n      \
             condition: selection and not filtr\n",
        ),
    );
    write(
        "objects/rules/yara.yaml",
        &rule(
            YARA,
            "YARA syntax error",
            "harfanglab",
            "    yara:\n      signature: |\n        rule broken { strings: $a = \"x\" condition: $a and }\n",
        ),
    );
    write(
        "objects/rules/kql.yaml",
        &rule(
            KQL,
            "KQL syntax error",
            "sentinel",
            "    query: |\n      SecurityEvent | where | project\n    scheduling:\n      frequency: PT1H\n      \
             lookback: PT2H\n    alert:\n      title: KQL syntax error\n      suppression: false\n    \
             grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n",
        ),
    );
    root
}

/// The JSON document and exit code of `opentide --json <args>` run in `ws`.
fn json(ws: &Path, args: &[&str]) -> (i32, Value) {
    let words: Vec<String> = ["--json"]
        .into_iter()
        .chain(args.iter().copied())
        .map(str::to_owned)
        .collect();
    let env = Env::from_pairs(isolate::env());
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
    let mut err = stderr;
    let code = run(&words, &env, &host, &mut out, &mut err);
    (code, serde_json::from_slice(&out).unwrap())
}

#[test]
fn validate_fails_each_engine_error_and_deploy_plans_the_rules() {
    let ws = workspace();

    // `validate` fails them all, each on the engine of its language, in the `queries` check;
    // the model (the `schema` check) has nothing against them.
    let (code, validated) = json(&ws, &["validate"]);
    assert_eq!(code, 1, "{validated}");
    assert_eq!(
        validated["checks"]["schema"]["status"], "passed",
        "{validated}"
    );
    assert_eq!(
        validated["checks"]["queries"]["status"], "failed",
        "{validated}"
    );
    let issues = validated["report"]["issues"].as_array().unwrap();
    let code_of = |uuid: &str| -> Vec<&str> {
        issues
            .iter()
            .filter(|issue| issue["object_uuid"] == uuid)
            .map(|issue| issue["code"].as_str().unwrap())
            .collect()
    };
    assert_eq!(code_of(SIGMA), ["sigma_unknown_identifier"], "{validated}");
    assert_eq!(code_of(YARA), ["yara_parse_error"], "{validated}");
    assert_eq!(code_of(KQL), ["kql_parse_error"], "{validated}");

    // `deploy --dry-run` plans every one of them, as it planned the Sigma rule when the schema
    // check, not the engine, reported its condition: none is a failed row, and the run is clean.
    let (code, plan) = json(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
    );
    assert_eq!(code, 0, "{plan}");
    assert_eq!(plan["status"], "completed", "{plan}");
    let planned: Vec<(&str, &str, &str)> = plan["changes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|change| {
            (
                change["platform"].as_str().unwrap(),
                change["uuid"].as_str().unwrap(),
                change["action"].as_str().unwrap(),
            )
        })
        .collect();
    // A YARA file with no recorded id is found by its marker, or created (#4194).
    for (platform, uuid, action) in [
        ("harfanglab", SIGMA, "upsert"),
        ("harfanglab", YARA, "adopt"),
        ("sentinel", KQL, "upsert"),
    ] {
        assert!(
            planned.contains(&(platform, uuid, action)),
            "{platform} {uuid} is not planned: {plan}"
        );
    }
    assert_eq!(plan["summary"]["upsert"], 2, "{plan}");
    let _ = std::fs::remove_dir_all(&ws);
}

#[test]
fn a_block_the_compile_cannot_read_still_fails_in_the_plan() {
    // The gate deploy has is the compile's: a Sigma block with no `condition` is a shape fault.
    let ws = workspace();
    let path = ws.join("objects/rules/sigma.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        text.replace("      condition: selection and not filtr\n", ""),
    )
    .unwrap();
    let (code, plan) = json(
        &ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
    );
    assert_eq!(code, 1, "{plan}");
    let failed: Vec<&str> = plan["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["uuid"].as_str().unwrap())
        .collect();
    assert_eq!(failed, [SIGMA], "{plan}");
    let _ = std::fs::remove_dir_all(&ws);
}

/// The dry run of `ws` with the Sigma rule renamed `name`: its exit code and document.
fn dry_run_named(ws: &Path, name: &str) -> (i32, Value) {
    let path = ws.join("objects/rules/sigma.yaml");
    let text = std::fs::read_to_string(&path).unwrap();
    let renamed = text.replacen(
        "name: Sigma undefined selection\n",
        &format!("name: {name}\n"),
        1,
    );
    assert_ne!(renamed, text);
    std::fs::write(&path, renamed).unwrap();
    json(
        ws,
        &["deploy", "--strategy", "PREVIEW", "--all", "--dry-run"],
    )
}

#[test]
fn a_sigma_name_the_tenant_refuses_fails_the_dry_run_at_name() {
    // harfanglab-1.0 1.14 (RFC 0043 §9): a rule a new code refuses has no body; it fails the dry
    // run as it fails the deploy, with its code and its field. Over 100 characters is refused.
    let ws = workspace();
    let (code, plan) = dry_run_named(&ws, &"n".repeat(101));
    assert_eq!(code, 1, "{plan}");
    let diagnostics = plan["diagnostics"].as_array().unwrap();
    let ours: Vec<&Value> = diagnostics.iter().filter(|d| d["uuid"] == SIGMA).collect();
    assert_eq!(ours.len(), 1, "{plan}");
    let text = ours[0].to_string();
    assert!(text.contains("harfanglab_sigma_name"), "{text}");
    assert!(text.contains("compile_failed"), "{text}");
    assert_eq!(
        ours[0]["help"], "shorten the rule's `name` to at most 100 characters",
        "{text}"
    );
    // The rule has no body: its change fails, its payload holds the refusal and no request, and
    // the others are still planned.
    let change = plan["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|change| change["uuid"] == SIGMA)
        .unwrap();
    assert_eq!(change["fails"], true, "{plan}");
    let payload = plan["payloads"]["harfanglab"]
        .as_array()
        .unwrap()
        .iter()
        .find(|payload| payload["uuid"] == SIGMA)
        .unwrap();
    assert_eq!(payload["status"], "failed", "{payload}");
    assert_eq!(payload["code"], "compile_failed", "{payload}");
    assert!(payload["api_request"].is_null(), "{payload}");
    assert!(payload.get("bodies").is_none(), "{payload}");
    assert_eq!(plan["summary"]["fail"], 1, "{plan}");
    assert_eq!(plan["summary"]["upsert"], 2, "{plan}");
    let _ = std::fs::remove_dir_all(&ws);

    // A name of exactly 100 characters, counted as characters, not bytes, is deployed.
    let ws = workspace();
    let (code, plan) = dry_run_named(&ws, &"é".repeat(100));
    assert_eq!(code, 0, "{plan}");
    assert_eq!(plan["summary"]["upsert"], 3, "{plan}");
    let _ = std::fs::remove_dir_all(&ws);
}
