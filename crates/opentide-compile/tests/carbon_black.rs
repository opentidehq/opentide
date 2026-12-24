//! The Carbon Black Cloud compiler (#1951): the report a block deploys to a
//! tenant, and the refusals of a block the model `opentide validate` checks
//! it with (`CarbonBlackConfig`) rejects.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{CompileCode, CompileError, Owned, Rule, carbon_black};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn workspace(text: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/rules/r.yaml", text.to_owned());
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

const TENANT: &str = r#"{"name":"t","setup":{"url":"https://cbc.example/","org_key":"ORG","watchlist":"Tenant List"}}"#;

/// `f` on the rule `text` and the tenant `tenant` (a table as JSON).
fn with_rule<T>(
    text: &str,
    tenant: &str,
    f: impl FnOnce(&opentide_compile::Context<'_>, &Rule, &opentide_compile::config::Tenant) -> T,
) -> T {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap();
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(tenant).unwrap())
            .unwrap();
    f(&cx, &rule, &tenant)
}

/// The report of the rule `text` for `TENANT`.
fn report(text: &str) -> Result<Option<carbon_black::Report>, CompileError> {
    with_rule(text, TENANT, |cx, rule, tenant| {
        carbon_black::report(cx, rule, tenant)
    })
}

/// A rule with the Carbon Black block `block` (indented under
/// `carbon_black_cloud:`) and the top-level text `top`.
fn rule(top: &str, block: &str) -> String {
    format!(
        "name: ' CB '\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000006e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: A rule.\n{top}configurations:\n  carbon_black_cloud:\n    status: \
         STAGING\n{block}"
    )
}

const QUERY: &str = "    query: process_name:cmd.exe\n";

fn body(text: &str) -> String {
    carbon_black::deploy_body(&report(text).unwrap()).to_compact()
}

#[test]
fn a_minimal_block_reports_to_the_tenants_watchlist() {
    assert_eq!(
        body(&rule("", QUERY)),
        r#"{"description":"A rule.","name":"CB","query":"process_name:cmd.exe","severity":3,"tags":["STAGING"],"uuid":"00000000-0000-4000-8005-0000000006e1","watchlist":"Tenant List"}"#
    );
}

#[test]
fn the_blocks_watchlist_tags_and_lines_are_sent() {
    let block = "    query: |\n      process_name:cmd.exe\n      AND process_cmdline:-enc\n    \
                 watchlist: Own List\n    tags:\n      - one\n      - two\n";
    let text = rule("response:\n  alert_severity: High\n", block);
    assert_eq!(
        body(&text),
        r#"{"description":"A rule.","name":"CB","query":"process_name:cmd.exe AND process_cmdline:-enc ","severity":8,"tags":["STAGING","one","two"],"uuid":"00000000-0000-4000-8005-0000000006e1","watchlist":"Own List"}"#
    );
}

#[test]
fn empty_names_fall_back_to_the_rule_and_the_tenant() {
    let block = format!("{QUERY}    watchlist: ''\n    tags: []\n");
    assert_eq!(
        body(&rule("", &block)),
        r#"{"description":"A rule.","name":"CB","query":"process_name:cmd.exe","severity":3,"tags":["STAGING"],"uuid":"00000000-0000-4000-8005-0000000006e1","watchlist":"Tenant List"}"#
    );
}

/// #3619: a block that still sets `report` is refused at the key, as
/// `validate` refuses it: no deploy is compiled to a report the rule does not
/// own.
#[test]
fn a_block_that_sets_report_is_refused() {
    let block = format!("{QUERY}    report: Shared\n");
    let error = report(&rule("", &block)).unwrap_err();
    assert!(error.reason.contains("report"), "{}", error.reason);
}

#[test]
fn a_block_with_no_query_is_skipped() {
    for block in ["", "    query: ''\n", "    query: ''\n    watchlist: W\n"] {
        assert_eq!(report(&rule("", block)).unwrap(), None, "{block:?}");
    }
}

#[test]
fn the_writes_are_the_new_report_and_the_watchlist() {
    let text = rule("", QUERY);
    let writes = with_rule(&text, TENANT, |cx, rule, tenant| {
        carbon_black::compile(cx, rule, tenant, Some(7)).unwrap()
    });
    assert_eq!(writes.len(), 2);
    assert_eq!(
        writes[0].url,
        "https://cbc.example/threathunter/watchlistmgr/v3/orgs/ORG/reports"
    );
    assert_eq!(
        writes[0].body.to_compact(),
        r#"{"title":"CB","description":"A rule.","severity":3,"timestamp":7,"tags":["STAGING"],"iocs_v2":[{"id":"00000000-0000-4000-8005-0000000006e1","match_type":"query","values":["process_name:cmd.exe"]}]}"#
    );
}

#[test]
fn a_tenant_with_no_watchlist_is_refused() {
    let text = rule("", QUERY);
    let error = with_rule(
        &text,
        r#"{"setup":{"url":"u","org_key":"O"}}"#,
        |cx, rule, tenant| carbon_black::compile(cx, rule, tenant, Some(7)).unwrap_err(),
    );
    assert_eq!(error.code, CompileCode::Failed);
    assert!(error.reason.contains("nonexistent Watchlist"), "{error}");
}

/// #1951: the block is read by `CarbonBlackConfig`, the model `validate`
/// checks it with. A block whose shape the model refuses fails with
/// `compile_failed` at the field the rule got wrong, where it used to
/// deploy with the value dropped (an unknown key) or read as text (a `tags`
/// that is not a list of strings, a `watchlist` that is a list).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (block, field, reason) in [
        (
            format!("{QUERY}    surprise: 1\n"),
            "surprise",
            "unknown field",
        ),
        (format!("{QUERY}    tags: one\n"), "tags", "expected a list"),
        (
            format!("{QUERY}    tags:\n      - 1\n"),
            "tags.0",
            "expected a string",
        ),
        (
            format!("{QUERY}    watchlist:\n      - a\n"),
            "watchlist",
            "expected a string",
        ),
        (
            format!("{QUERY}    organizations: org\n"),
            "organizations",
            "expected a list",
        ),
    ] {
        let error = report(&rule("", &block)).unwrap_err();
        let at: Vec<&str> = ["configurations", "carbon_black_cloud"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error.reason.contains(&format!(
                "configurations.carbon_black_cloud.{field}: {reason}"
            )),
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

/// carbon-black-cloud-1.0, "Exclusions": the report's query holds the
/// entries on one line, and a rule to delete is not held back by one it
/// cannot compile.
#[test]
fn exclusions_are_in_the_report_s_query_on_one_line() {
    let block = "    query: process_name:cmd.exe\n    exclusions:\n      - name: a\n        \
                 reason: r\n        owner: o\n        raw: \"device_name:a\\nOR device_name:b\"\n";
    let sent = report(&rule("", block)).unwrap().unwrap();
    assert_eq!(
        sent.query,
        "(process_name:cmd.exe) AND NOT ((device_name:a OR device_name:b))"
    );
    let text = "    query: T\n    exclusions:\n      - name: a\n        reason: r\n        \
                owner: o\n        match: [{field: device_name, is: b}]\n";
    let error = report(&rule("", text)).unwrap_err();
    assert!(
        error.reason.contains("exclusion_operator_unsupported"),
        "{error:?}"
    );
    let removed = rule("", text).replace("status: STAGING", "status: REMOVED");
    assert_eq!(report(&removed).unwrap().unwrap().query, "T");
}
