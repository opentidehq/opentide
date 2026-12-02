//! The Elastic compiler reads the block through `ElasticConfig`, the model
//! `opentide validate` checks it with (#1951). The bodies it sends are the
//! ones the compiler sent when it read the block as `Json` (`CASES`: every
//! field of the model, written out of the model's order on purpose), and a
//! block the model refuses fails at the field it names.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{CompileCode, CompileError, Owned, Rule, elastic};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8099-000000000182";

/// The rule around a block: a description, techniques, authors and a public
/// reference, which the compile reads beside the block.
fn rule_text(block: &str) -> String {
    format!(
        "name: Typed rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Ana\n  contributors: \
         [Bo]\ndescription: A rule.\ntechniques: [T1059.001, T1003]\nresponse:\n  alert_severity: \
         High\n  procedure:\n    analysis: Look at it.\nreferences:\n  public:\n    2: \
         https://example.test/b\n    1: https://example.test/a\nconfigurations:\n  elastic:\n{block}"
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

/// The body of the rule around `block`, for a tenant with `setup`, or the
/// error compiling it fails with.
fn compile(block: &str, setup: &elastic::Setup) -> Result<String, CompileError> {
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
    elastic::compile(&cx, &rule, setup).map(|body| body.to_compact())
}

include!("elastic_typed/cases.rs");

#[test]
fn the_bodies_are_those_the_json_reader_sent() {
    for (name, block, expected) in CASES {
        let tenant = elastic::Setup {
            index: Some(vec!["tenant-*".to_owned()]),
            tags: vec!["soc".to_owned()],
            suppression: !name.ends_with("without suppression"),
        };
        let sent = compile(block, &tenant).unwrap();
        assert_eq!(sent, *expected, "{name}");
    }
}

/// A block the model refuses fails with `compile_failed` at the field the
/// rule got wrong, with the model's reason and the hint to run `validate`. It
/// used to compile with the value dropped, read as another one, or fail
/// without the field (a missing `status`).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (block, field, reason) in [
        (
            "    status: STAGING\n    type: query\n    surprise: 1\n",
            "surprise",
            "Extra inputs are not permitted",
        ),
        (
            "    type: query\n    query: a:b\n",
            "status",
            "Field required",
        ),
        (
            "    status: STAGING\n    type: sql\n",
            "type",
            "Input should be",
        ),
        (
            "    status: STAGING\n    type: query\n    index: logs-*\n",
            "index",
            "Input should be a valid list",
        ),
        (
            "    status: STAGING\n    type: query\n    risk: 47.5\n",
            "risk",
            "expected an integer or a mapping",
        ),
        (
            "    status: STAGING\n    type: query\n    scheduling:\n      interval: null\n",
            "scheduling.interval",
            "Input should be a valid string",
        ),
        (
            "    status: STAGING\n    type: threshold\n    threshold:\n      field: [a]\n",
            "threshold.value",
            "Field required",
        ),
        (
            "    status: STAGING\n    type: query\n    filters:\n      - field: f\n        value: 5\n",
            "filters.0.value",
            "Input should be a valid string",
        ),
    ] {
        let error = compile(block, &elastic::Setup::none()).unwrap_err();
        let at: Vec<&str> = ["configurations", "elastic"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.elastic.{field}: {reason}")),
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

/// A block only a check of the model's refuses, and its shape does not (a
/// named check, a duration), is read as it was and compiled: `validate`
/// reports it, and the compile refuses what it cannot send.
#[test]
fn a_suppression_without_group_by_is_the_compilers_to_refuse() {
    // A suppression with no `group_by` is the named check's; the compile's own
    // refusal stands, with its code.
    let error = compile(
        "    status: STAGING\n    type: query\n    query: a:b\n    suppression:\n      duration: 5m\n",
        &elastic::Setup::none(),
    )
    .unwrap_err();
    assert_eq!(error.code, CompileCode::MissingField, "{error}");
    assert_eq!(
        error.field,
        ["configurations", "elastic", "suppression", "group_by"]
    );
}
