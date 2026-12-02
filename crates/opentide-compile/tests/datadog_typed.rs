//! The Datadog compiler reads the block through `DatadogConfig`, the model
//! `opentide validate` checks it with (#1951). The bodies it sends are the
//! ones the compiler sent when it read the block as `Json` (`CASES`: every
//! field of the model, written out of the model's order on purpose, under the
//! block's status on a tenant, in a dry run and under `PREVIEW`), and a block
//! the model refuses fails at the field it names.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::datadog::{self, compile_rule};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{CompileCode, CompileError, Json, Owned, Rule};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8004-000000000902";

/// The rule around a block: a description with template braces, techniques
/// and a response with a procedure, which the compile reads beside the block.
fn rule_text(block: &str) -> String {
    format!(
        "name: Typed rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n  tlp: clear\ndescription: Uses \
         {{{{x}}}} braces.\ntechniques: [T1110.001, T1078, T1110]\nresponse:\n  alert_severity: \
         High\n  procedure:\n    analysis: Look at {{{{the user}}}}.\n    containment: Reset it.\n\
         configurations:\n  datadog:\n    schema: platform::datadog::1.0\n{block}"
    )
}

fn workspace(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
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

fn tenant() -> opentide_compile::config::Tenant {
    let table: Json = {
        serde_json::from_value::<Json>(serde_json::json!({
            "name": "datadog-eu",
            "setup": {
                "site": "datadoghq.eu",
                "tags": ["managed-by:opentide", "team:soc"],
                "notifications": {"soc": "@slack-soc-alerts"},
            },
        }))
        .unwrap()
    };
    opentide_compile::config::Tenant::from_json(&table).unwrap()
}

/// The bodies of the rule around `block`: on a tenant under the block's
/// status, in a dry run, and under `PREVIEW` on the tenant, a line each; or
/// the error the first of them fails with.
fn compile(block: &str) -> Result<String, CompileError> {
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
    let tenant = tenant();
    let deployed = datadog::compile_deployment(&cx, &rule, Some(&tenant))?;
    let dry = datadog::compile_deployment(&cx, &rule, None)?;
    let preview = compile_rule(&cx, &rule, StatusStrategy::Preview, Some(&tenant))?;
    Ok(format!(
        "{}\n{}\n{}",
        deployed.body.to_compact(),
        dry.body.to_compact(),
        preview.body.to_compact()
    ))
}

include!("datadog_typed/cases.rs");

#[test]
fn the_bodies_are_those_the_json_reader_sent() {
    for (name, block, expected) in CASES {
        let sent = compile(block).unwrap();
        assert_eq!(sent, *expected, "{name}");
    }
}

/// A block the model refuses fails with `compile_failed` at the field the
/// rule got wrong, with the model's reason and the hint to run `validate`. It
/// used to compile with the value dropped, sent as it was written, or with an
/// empty list where the block named none.
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    const QUERIES: &str = "    queries:\n      - query: source:x\n";
    const CASES: &str = "    cases:\n      - condition: a > 1\n";
    for (block, field, reason) in [
        (
            format!("    status: PRODUCTION\n{QUERIES}{CASES}    surprise: 1\n"),
            "surprise",
            "Extra inputs are not permitted",
        ),
        (
            format!("    status: PRODUCTION\n{QUERIES}"),
            "cases",
            "Field required",
        ),
        (
            format!("    status: PRODUCTION\n{CASES}"),
            "queries",
            "Field required",
        ),
        (
            format!("    status: PRODUCTION\n{QUERIES}{CASES}    detection:\n      method: weird\n"),
            "detection.method",
            "Input should be",
        ),
        (
            format!(
                "    status: PRODUCTION\n{QUERIES}{CASES}    detection:\n      method: anomaly\n      tolerance: '3'\n"
            ),
            "detection.tolerance",
            "Input should be a valid integer",
        ),
        (
            "    status: PRODUCTION\n    queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n        notify: soc\n".to_owned(),
            "cases.0.notify",
            "Input should be a valid list",
        ),
        (
            format!(
                "    status: PRODUCTION\n{QUERIES}{CASES}    signal:\n      downgrade_non_production: 'yes'\n"
            ),
            "signal.downgrade_non_production",
            "Input should be a valid boolean",
        ),
        (
            "    status: PRODUCTION\n    queries:\n      - {query: source:x, from: sql}\n    cases:\n      - condition: a > 1\n".to_owned(),
            "queries.0.from",
            "Input should be",
        ),
    ] {
        let error = compile(&block).unwrap_err();
        let at: Vec<&str> = ["configurations", "datadog"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.datadog.{field}: {reason}")),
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
