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
            tenant: String::new(),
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
            "unknown field",
        ),
        (
            "    type: query\n    query: a:b\n",
            "status",
            "missing required field",
        ),
        ("    status: STAGING\n    type: sql\n", "type", "expected"),
        (
            "    status: STAGING\n    type: query\n    index: logs-*\n",
            "index",
            "expected a list",
        ),
        (
            "    status: STAGING\n    type: query\n    risk: 47.5\n",
            "risk",
            "expected an integer or a mapping",
        ),
        (
            "    status: STAGING\n    type: query\n    scheduling:\n      interval: null\n",
            "scheduling.interval",
            "expected a string",
        ),
        (
            "    status: STAGING\n    type: threshold\n    threshold:\n      field: [a]\n",
            "threshold.value",
            "missing required field",
        ),
        (
            "    status: STAGING\n    type: query\n    filters:\n      - field: f\n        value: 5\n",
            "filters.0.value",
            "expected a string",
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

/// elastic-1.0, "Exclusions": the entries of the tenant are one negated filter
/// after the block's own, or ES|QL after an `esql` rule's query; a rule to
/// delete and a `machine_learning` rule take none from the compiler.
#[test]
fn exclusions_are_in_the_filters_or_the_esql_query() {
    const ENTRIES: &str = "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
         match: [{field: host.name, is: b}]\n      - name: scoped\n        reason: r\n        \
         owner: o\n        tenants: [lab]\n        expires: 2999-01-01\n        \
         match: [{field: source.ip, cidr: 10.0.0.0/8}]\n";
    let lab = elastic::Setup {
        tenant: "lab".to_owned(),
        ..elastic::Setup::none()
    };
    let sent = |block: &str, setup: &elastic::Setup| {
        let body = compile(block, setup).unwrap();
        serde_json::from_str::<serde_json::Value>(&body).unwrap()
    };
    let kuery = format!(
        "    status: STAGING\n    type: query\n    query: 'a: b'\n    filters:\n      \
         - {{field: f, value: v}}\n{ENTRIES}"
    );
    let body = sent(&kuery, &lab);
    assert_eq!(body["query"], "a: b");
    let filters = body["filters"].as_array().unwrap();
    assert_eq!(filters.len(), 2);
    assert_eq!(filters[0]["meta"]["key"], "f");
    assert_eq!(filters[1]["meta"]["alias"], "opentide exclusions");
    assert_eq!(filters[1]["meta"]["negate"], true);
    assert_eq!(
        filters[1]["query"]["bool"]["should"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    // No tenant named: the entry that names one does not apply.
    let body = sent(&kuery, &elastic::Setup::none());
    assert_eq!(
        body["filters"][1]["query"]["bool"]["should"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    // With no `filters` of its own the rule gets the list.
    let eql = format!("    status: STAGING\n    type: eql\n    query: any where true\n{ENTRIES}");
    assert_eq!(sent(&eql, &lab)["filters"].as_array().unwrap().len(), 1);
    let piped = format!("    status: STAGING\n    type: esql\n    query: FROM logs-*\n{ENTRIES}");
    let body = sent(&piped, &lab);
    assert_eq!(
        body["query"],
        "FROM logs-*\n| WHERE NOT COALESCE((TO_LOWER(TO_STRING(host.name)) == \"b\") OR \
         (CIDR_MATCH(source.ip, \"10.0.0.0/8\")), false)"
    );
    assert!(body.get("filters").is_none());
    // A rule to delete is not sent, so an entry it cannot compile holds
    // nothing back.
    let text = |status: &str| {
        format!(
            "    status: {status}\n    type: query\n    query: 'a: b'\n    exclusions:\n      \
             - name: a\n        reason: r\n        owner: o\n        \
             match: [{{field: message, is: b}}]\n"
        )
    };
    let error = compile(&text("STAGING"), &lab).unwrap_err();
    assert!(
        error.reason.contains("exclusion_operator_unsupported")
            && error.reason.contains("analysed text"),
        "{error:?}"
    );
    assert!(sent(&text("REMOVED"), &lab).get("filters").is_none());
}
