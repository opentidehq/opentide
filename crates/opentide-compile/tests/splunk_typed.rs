//! The Splunk compiler reads the block through `SplunkConfig`, the model
//! `opentide validate` checks it with (#1951). The writes it sends are the
//! ones the compiler sent when it read the block as `Json` (`CASES`: every
//! field of the model, written out of the model's order on purpose, for an
//! Enterprise Security tenant and a plain one), and a block the model refuses
//! fails at the field it names.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::compiler::{Compiler, Splunk, SplunkTarget};
use opentide_compile::{CompileCode, CompileError, Owned, Rule, deploy, modifiers, splunk};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8005-000000000902";

/// A modifier that fills a gap, one that overrides on PRODUCTION, a tenant
/// with Enterprise Security and every action, and a plain one.
const SPLUNK_TOML: &str = r#"[platform]
enabled = true

[[modifiers]]
name = "defaults"
[modifiers.conditions]
default = true
[modifiers.fill]
advanced."alert.track" = "default"

[[modifiers]]
name = "production"
[modifiers.conditions]
status = ["PRODUCTION"]
[modifiers.set]
advanced."alert.digest_mode" = "modifier"

[[tenants]]
name = "es"
[tenants.setup]
url = "splunk.example.org"
token = "$SPLUNK_TOKEN"
enterprise_security = true
actions_enabled = ["notable", "risk", "email", "custom"]
default_actions = ["notable"]

[[tenants]]
name = "plain"
[tenants.setup]
url = "splunk-plain.example.org"
token = "$SPLUNK_TOKEN"
actions_enabled = ["email", "custom"]
"#;

/// The rule around a block: a description, techniques and a response, which
/// the compile reads beside the block.
fn rule_text(block: &str) -> String {
    format!(
        "name: Typed rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\ndescription: A rule.\n\
         techniques: [T1059.001, T1003, T1059.001]\nresponse:\n  alert_severity: High\n\
         configurations:\n  splunk:\n{block}"
    )
}

fn workspace(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.write(
        "/ws/.opentide/configurations/platforms/splunk.toml",
        SPLUNK_TOML.to_owned(),
    );
    fs.create_dir("/ws/objects/rules");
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

/// The writes of the rule around `block` for the tenant at `tenant`, one
/// request a line, or the error compiling it fails with.
fn compile(block: &str, tenant: usize) -> Result<String, CompileError> {
    let workspace = workspace(&rule_text(block));
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant = deploy::tenants(&cx, &PlatformKey::new(splunk::PLATFORM))[tenant].clone();
    let clock = Some(splunk::Clock {
        random: (7, 7),
        now: (4, 3),
    });
    // The rule as a deploy to the tenant sends it: its modifiers applied.
    let rule = modifiers::rule_for_tenant(
        modifiers::of_platform(cx.config, &PlatformKey::new(splunk::PLATFORM)),
        &PlatformKey::new(splunk::PLATFORM),
        &rule,
        &tenant.name,
    )?;
    let writes = Splunk::compile(
        &cx,
        &rule,
        SplunkTarget {
            tenant: &tenant,
            clock,
        },
    )?;
    Ok(writes
        .iter()
        .map(|write| format!("{} {} {}", write.method, write.url, write.body.to_compact()))
        .collect::<Vec<_>>()
        .join("\n"))
}

include!("splunk_typed/cases.rs");

#[test]
fn the_writes_are_those_the_json_reader_sent() {
    for (name, block, expected) in CASES {
        let sent = format!(
            "es\n{}\nplain\n{}",
            compile(block, 0).unwrap(),
            compile(block, 1).unwrap()
        );
        assert_eq!(sent, *expected, "{name}");
    }
}

/// A block the model refuses fails with `compile_failed` at the field the
/// rule got wrong, with the model's reason and the hint to run `validate`. It
/// used to compile with the value dropped, sent as another one, or fail
/// without the field.
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (block, field, reason) in [
        (
            "    status: STAGING\n    query: index=main\n    surprise: 1\n",
            "surprise",
            "unknown field",
        ),
        (
            "    query: index=main\n",
            "status",
            "missing required field",
        ),
        ("    status: STAGING\n", "query", "missing required field"),
        (
            "    status: STAGING\n    query: index=main\n    trigger:\n      threshold: '5'\n",
            "trigger.threshold",
            "expected an integer",
        ),
        (
            "    status: STAGING\n    query: index=main\n    scheduling:\n      schedule:\n        frequency: 15\n",
            "scheduling.schedule.frequency",
            "expected a string",
        ),
        (
            "    status: STAGING\n    query: index=main\n    actions:\n      email:\n        send_csv: 'yes'\n",
            "actions.email.send_csv",
            "expected a boolean",
        ),
        (
            "    status: STAGING\n    query: index=main\n    actions:\n      risk:\n        risk_objects:\n          - {field: user, type: user}\n",
            "actions.risk.risk_objects.0.score",
            "missing required field",
        ),
        (
            "    status: STAGING\n    query: index=main\n    advanced:\n      custom: [a, b]\n",
            "advanced.custom",
            "expected a string, an integer, a number or a boolean",
        ),
    ] {
        let error = compile(block, 0).unwrap_err();
        let at: Vec<&str> = ["configurations", "splunk"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.splunk.{field}: {reason}")),
            "{field}: {error}"
        );
        assert!(
            error
                .hint
                .as_deref()
                .is_some_and(|hint| hint.contains("opentide validate")),
            "{field}: {error}"
        );
    }
}
