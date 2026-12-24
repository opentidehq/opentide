//! `Extracted.scope` is what deploy sends (`specs/backtest.md`, issue #3719):
//! Elastic's `index` and Graylog's `streams`, read from the same block by
//! extraction and by the compiler, agree.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::backtest::extract::extract;
use opentide_compile::graylog::{block_of, stream_aliases};
use opentide_compile::{Json, Owned, Rule, elastic};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8099-000000000182";

fn rule_text(platform: &str, block: &str) -> String {
    format!(
        "name: Scoped rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Ana\n\
         description: A rule.\ntechniques: [T1059.001]\nresponse:\n  alert_severity: High\n  \
         procedure:\n    analysis: Look at it.\nconfigurations:\n  {platform}:\n{block}"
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

/// The rule's block as extraction reads it, and the body deploy sends.
fn elastic_sides(block: &str, setup: &elastic::Setup, setup_json: &str) -> (Vec<String>, Json) {
    let workspace = workspace(&rule_text("elastic", block));
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let extracted = extract(
        PlatformId::Elastic,
        UUID,
        rule.block("elastic").unwrap(),
        &Json::parse(setup_json).unwrap(),
    )
    .unwrap();
    (
        extracted.scope,
        elastic::compile(&cx, &rule, setup).unwrap(),
    )
}

fn sent_index(body: &Json) -> Vec<String> {
    match body.get("index") {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    }
}

#[test]
fn elastic_extraction_and_deploy_read_the_same_index() {
    let tenant = elastic::Setup {
        index: Some(vec!["tenant-*".to_owned()]),
        tags: Vec::new(),
        suppression: true,
        tenant: String::new(),
    };
    // The block names an index: both are it.
    let (scope, body) = elastic_sides(
        "    status: STAGING\n    type: query\n    query: a:b\n    index: [logs-*, winlogbeat-*]\n",
        &tenant,
        r#"{"index":["tenant-*"]}"#,
    );
    assert_eq!(scope, ["logs-*", "winlogbeat-*"]);
    assert_eq!(sent_index(&body), scope);
    // The block names none: the scope is empty and deploy sends the tenant's.
    let (scope, body) = elastic_sides(
        "    status: STAGING\n    type: query\n    query: a:b\n",
        &tenant,
        r#"{"index":["tenant-*"]}"#,
    );
    assert!(scope.is_empty());
    assert_eq!(sent_index(&body), ["tenant-*"]);
    // A data view: deploy sends the view and no index, even when the block names
    // one, and the scope is the view's marker.
    for block in [
        "    status: STAGING\n    type: query\n    query: a:b\n    data_view_id: dv-1\n",
        "    status: STAGING\n    type: query\n    query: a:b\n    index: [logs-*]\n    data_view_id: dv-1\n",
    ] {
        let (scope, body) = elastic_sides(block, &tenant, r#"{"index":["tenant-*"]}"#);
        assert_eq!(scope, ["#data_view:dv-1"]);
        assert_eq!(
            body.get("data_view_id").and_then(Json::as_str),
            Some("dv-1")
        );
        assert!(sent_index(&body).is_empty());
    }
}

#[test]
fn graylog_extraction_and_deploy_read_the_same_streams() {
    let setup = Json::parse(r#"{"streams":["sysmon"]}"#).unwrap();
    for (block, expected, deploys) in [
        (
            "    status: STAGING\n    query: a:b\n    streams: [alpha, beta]\n",
            vec!["alpha", "beta"],
            vec!["alpha", "beta"],
        ),
        (
            "    status: STAGING\n    query: a:b\n",
            vec![],
            vec!["sysmon"],
        ),
    ] {
        let workspace = workspace(&rule_text("graylog", block));
        let index = workspace.index().clone();
        let object = index.get("rule", UUID).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let extracted = extract(
            PlatformId::Graylog,
            UUID,
            rule.block("graylog").unwrap(),
            &setup,
        )
        .unwrap();
        assert_eq!(extracted.scope, expected);
        // What deploy resolves: the block's streams, else the tenant's.
        let sent = stream_aliases(&block_of(&rule).unwrap(), Some(&setup));
        assert_eq!(sent, deploys);
        // And the backtester's rule is the same: the scope, else the tenant's.
        assert_eq!(
            opentide_compile::graylog::default_streams(extracted.scope, Some(&setup)),
            sent
        );
    }
}
