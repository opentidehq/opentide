//! #3149: a status YAML reads as a number (`status: 1`, a status
//! `deployment.toml` names `"1"`) is the text `"1"` to every platform's
//! compile, as the routing and the change lists read it: the dry run of a
//! rule is the same whether its status is written `1` or `"1"`, for each
//! strategy the status can map to. The typed compiles (Google SecOps,
//! Exabeam, Bitdefender, Sysdig, Splunk) read the status through their
//! model, which once refused the number (`expected a string`).
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every fixture is in the repository and every workspace here opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::{Json, Owned, Rule, preview};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

/// A Splunk rule, its block's status written `STAGING`.
const SPLUNK_RULE: &str = "name: Failed logins\nmetadata:\n  \
    uuid: 11111111-2222-4333-8444-555555555555\n  schema: rule::1.0\n  version: 1\n  \
    created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n  tlp: clear\n  \
    author: Detection Engineering\ndescription: Failed logins.\nconfigurations:\n  \
    splunk:\n    schema: platform::splunk::1.0\n    status: STAGING\n    query: index=main\n";

fn fixture(path: &str) -> String {
    let full = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures")
        .join(path);
    std::fs::read_to_string(full).unwrap()
}

/// One Elastic tenant, its setup the fewest keys a body needs.
const ELASTIC_TENANT: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\
    [tenants.setup]\nurl = \"https://kibana.example\"\nelasticsearch_url = \"https://es.example\"\n";

/// A workspace holding `rule`, whose `deployment.toml` maps the statuses `1`
/// and `true` to `strategy`, and Elastic's tenant `prod`.
fn workspace(rule: &str, strategy: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/.opentide/configurations/platforms/elastic.toml",
        ELASTIC_TENANT.to_owned(),
    );
    fs.write(
        "/ws/.opentide/configurations/deployment.toml",
        format!(
            "[[statuses]]\nname = \"1\"\ndescription = \"d\"\nstrategy = \"{strategy}\"\n\n\
             [[statuses]]\nname = \"true\"\ndescription = \"d\"\nstrategy = \"{strategy}\"\n"
        ),
    );
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The dry run's entry for `rule` on `platform` with the block's status
/// written `status`, mapped to `strategy`.
fn entry(platform: &str, rule: &str, status: &str, strategy: &str) -> Json {
    entry_on(platform, rule, status, strategy, None)
}

/// [`entry`], sent to `tenant` (its name, and the id the deployment state
/// records for the rule there) when one is given.
fn entry_on(
    platform: &str,
    rule: &str,
    status: &str,
    strategy: &str,
    tenant: Option<(&str, &str)>,
) -> Json {
    let rule = rule.replacen(
        "    status: STAGING\n",
        &format!("    status: {status}\n"),
        1,
    );
    let uuid = rule
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap()
        .to_owned();
    let workspace = workspace(&rule, strategy);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenants: Vec<String> = tenant.iter().map(|(name, _)| (*name).to_owned()).collect();
    let known = |name: &str| {
        tenant
            .filter(|(tenant, _)| *tenant == name)
            .map(|(_, id)| id.to_owned())
    };
    preview::preview_planned(&cx, &PlatformKey::new(platform), &rule, &tenants, &known)
}

#[test]
fn every_typed_compile_reads_a_numeric_status_as_its_text() {
    let rules = [
        (
            "google_secops",
            fixture("google_secops/rule-google-secops-process-1.0.yaml"),
        ),
        ("exabeam", fixture("exabeam/rule-exabeam-sequence-1.0.yaml")),
        (
            "bitdefender",
            fixture("bitdefender/rule-bitdefender-detection-1.0.yaml"),
        ),
        ("sysdig", fixture("sysdig/rule-sysdig-1.0.yaml")),
        ("splunk", SPLUNK_RULE.to_owned()),
    ];
    for (platform, rule) in &rules {
        assert!(rule.contains("    status: STAGING\n"), "{platform}");
        for strategy in ["RELEASE", "DISABLEMENT", "DELETION"] {
            let quoted = entry(platform, rule, "\"1\"", strategy);
            let number = entry(platform, rule, "1", strategy);
            let text = quoted.to_compact();
            assert!(
                !text.contains("compile_failed"),
                "{platform} {strategy}: {text}"
            );
            assert_eq!(
                number.to_compact(),
                text,
                "{platform} {strategy}: `status: 1` is compiled as `status: \"1\"`"
            );
        }
    }
}

/// Elastic's deploy body carries the rule's block, read by its model, and
/// the deploy's checks read it key by key: `status: 1` is read as `"1"`
/// there too, so the block (and the defaults the model fills in) does not
/// depend on the status being quoted, whether the rule is created (no
/// tenant, no id) or updated (a tenant whose state records its id).
#[test]
fn elastic_reads_a_numeric_status_as_its_text_in_the_block_it_sends() {
    let rule = fixture("elastic/rule-query.yaml");
    assert!(rule.contains("    status: STAGING\n"));
    for tenant in [None, Some(("prod", "known-id"))] {
        for strategy in ["RELEASE", "DISABLEMENT", "DELETION"] {
            let quoted = entry_on("elastic", &rule, "\"1\"", strategy, tenant).to_compact();
            let number = entry_on("elastic", &rule, "1", strategy, tenant).to_compact();
            assert!(!quoted.contains("compile_failed"), "{strategy}: {quoted}");
            assert_eq!(
                number, quoted,
                "elastic {strategy} {tenant:?}: `status: 1` is sent as `status: \"1\"`"
            );
        }
    }
}

/// Datadog's strategy reads the status with the shared reader: `status:
/// true` names no status (as the routing reads it), though `deployment.toml`
/// has a status named `"true"`; the quoted `"true"` is that status.
#[test]
fn datadog_reads_a_boolean_status_as_none() {
    let rule = fixture("datadog/rule-datadog-anomaly-1.0.yaml");
    assert!(rule.contains("    status: STAGING\n"));
    let quoted = entry("datadog", &rule, "\"true\"", "RELEASE").to_compact();
    assert!(!quoted.contains("compile_failed"), "{quoted}");
    let boolean = entry("datadog", &rule, "true", "RELEASE").to_compact();
    assert!(
        boolean.contains("compile_failed") && boolean.contains(r#"Status \"\" is not defined"#),
        "`status: true` is routed as the status \"true\": {boolean}"
    );
}

/// The one status reading: a filled scalar is its text; a boolean, an empty
/// string or list and no value name no status, so the routing reports the
/// status missing rather than routing `status: true` as `"true"`.
#[test]
fn a_status_is_a_filled_scalar_and_never_a_boolean() {
    use opentide_compile::deploy::status_text;
    assert_eq!(status_text(&Json::Int(1)).as_deref(), Some("1"));
    assert_eq!(status_text(&Json::Float(1.0)).as_deref(), Some("1.0"));
    assert_eq!(status_text(&Json::Str("1".into())).as_deref(), Some("1"));
    for none in [
        Json::Bool(true),
        Json::Bool(false),
        Json::Null,
        Json::Str(String::new()),
        Json::Array(Vec::new()),
    ] {
        assert_eq!(status_text(&none), None, "{none:?}");
    }
}
