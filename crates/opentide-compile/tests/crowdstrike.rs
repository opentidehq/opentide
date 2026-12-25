//! The CrowdStrike compiler (#1951): the body a block deploys to a tenant,
//! and the refusals of a block the model `opentide validate` checks it with
//! (`CrowdstrikeConfig`) rejects.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{CompileCode, CompileError, Json, Owned, Rule, crowdstrike};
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

const TENANT: &str = r##"{"name":"t","setup":{"customer_id":"ABCDEF-01","api":"US-1"}}"##;

/// The body of the rule `text` for the tenant `TENANT`.
fn compiled(text: &str) -> Result<Json, CompileError> {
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
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    crowdstrike::body(&cx, &rule, &tenant)
}

/// A rule with the CrowdStrike block `block` (indented under `crowdstrike:`)
/// and the top-level text `top`.
fn rule(top: &str, block: &str) -> String {
    format!(
        "name: CS\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000005e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Detection Team\n\
         description: A rule.\n{top}configurations:\n  crowdstrike:\n    status: STAGING\n{block}"
    )
}

const QUERY: &str = "    query: '#event_simpleName=ProcessRollup2'\n";
const DETAILS: &str = "    details:\n      trigger: summary\n      outcome: detection\n";
const SCHEDULE: &str = "    schedule:\n      frequency: 1h\n      lookback: 2h\n";

fn minimal() -> String {
    format!("{QUERY}{DETAILS}{SCHEDULE}")
}

fn compact(text: &str) -> String {
    compiled(text).unwrap().to_compact()
}

#[test]
fn a_minimal_block_sends_its_search_and_the_rules_own_name() {
    assert_eq!(
        compact(&rule("", &minimal())),
        r##"{"name":"CS","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000005e1","customer_id":"abcdef","severity":10,"search":{"outcome":"detection","filter":"#event_simpleName=ProcessRollup2","lookback":"2h","trigger_mode":"summary"},"operation":{"schedule":{"definition":"@every 1h"}},"status":"active","comment":"Updated by opentide Crowdstrike Deployer - Author(s) : Detection Team"}"##
    );
}

#[test]
fn details_contributors_and_the_window_are_sent() {
    let block = format!(
        "    contributors:\n      - Analyst One\n      - Analyst Two\n{QUERY}    details:\n      name: Own \
         name\n      description: Own text\n      severity: High\n      tactic: TA0002\n      \
         technique: T1059\n      trigger: Verbose\n      outcome: Detection\n    schedule:\n      \
         frequency: 1h\n      lookback: 2h\n      start: \"2025-04-15T19:00:00Z\"\n      end: \
         \"2026-01-01 10:00:00+00:00\"\n"
    );
    assert_eq!(
        compact(&rule("response:\n  alert_severity: Low\n", &block)),
        r##"{"name":"Own name","description":"Own text\nopentide: 00000000-0000-4000-8005-0000000005e1","customer_id":"abcdef","severity":70,"search":{"outcome":"detection","filter":"#event_simpleName=ProcessRollup2","lookback":"2h","trigger_mode":"verbose"},"operation":{"schedule":{"definition":"@every 1h"},"start_on":"2025-04-15T19:00:00Z","stop_on":"2026-01-01T10:00:00Z"},"status":"active","tactic":"TA0002","technique":"T1059","comment":"Updated by opentide Crowdstrike Deployer - Author(s) : Analyst One, Analyst Two"}"##
    );
}

#[test]
fn empty_details_fall_back_and_a_disabled_status_is_inactive() {
    let block = format!(
        "{QUERY}    details:\n      name: ''\n      description: ''\n      severity: ''\n      \
         tactic: ''\n      trigger: summary\n      outcome: incident\n{SCHEDULE}      start: ''\n    \
         contributors: []\n"
    );
    let text =
        rule("response:\n  alert_severity: Critical\n", &block).replace("STAGING", "DISABLED");
    assert_eq!(
        compact(&text),
        r##"{"name":"CS","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000005e1","customer_id":"abcdef","severity":90,"search":{"outcome":"incident","filter":"#event_simpleName=ProcessRollup2","lookback":"2h","trigger_mode":"summary"},"operation":{"schedule":{"definition":"@every 1h"}},"status":"inactive","tactic":"","comment":"Updated by opentide Crowdstrike Deployer - Author(s) : Detection Team"}"##
    );
}

#[test]
fn an_outcome_or_trigger_deploy_cannot_take_is_refused() {
    for details in [
        "    details:\n      trigger: summary\n      outcome: alert\n",
        "    details:\n      trigger: sometimes\n      outcome: detection\n",
    ] {
        let error = compiled(&rule("", &format!("{QUERY}{details}{SCHEDULE}"))).unwrap_err();
        assert_eq!(error.code, CompileCode::Failed, "{details}");
        assert_eq!(
            error.reason, "CrowdStrike cannot compile this rule: Invalid Crowdstrike outcome value",
            "{details}"
        );
    }
}

#[test]
fn a_severity_deploy_cannot_take_is_refused() {
    let block = format!(
        "{QUERY}    details:\n      severity: Severe\n      trigger: summary\n      outcome: \
         detection\n{SCHEDULE}"
    );
    let error = compiled(&rule("", &block)).unwrap_err();
    assert!(error.reason.contains("Invalid Severity"), "{error}");
}

#[test]
fn a_block_that_is_empty_is_missing() {
    let text = rule("", "").replace("    status: STAGING\n", "    {}\n");
    let error = compiled(&text).unwrap_err();
    assert!(
        error.reason.contains("Missing Crowdstrike Section"),
        "{error}"
    );
}

/// #1951: the block is read by `CrowdstrikeConfig`, the model `validate`
/// checks it with. A block whose shape the model refuses fails with
/// `compile_failed` at the field the rule got wrong, where it used to
/// deploy with the key dropped (an unknown key, a `contributors` that is not
/// a list) or without a key the API needs (a missing `query` or `lookback`,
/// or a `frequency` sent as `@every `).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (block, field, reason) in [
        (
            format!("{}    surprise: 1\n", minimal()),
            "surprise",
            "unknown field",
        ),
        (
            format!("{}    contributors: Analyst\n", minimal()),
            "contributors",
            "expected a list",
        ),
        (
            format!("{DETAILS}{SCHEDULE}"),
            "query",
            "missing required field",
        ),
        (
            format!("{QUERY}{DETAILS}    schedule:\n      frequency: 1h\n"),
            "schedule.lookback",
            "missing required field",
        ),
        (
            format!("{QUERY}{DETAILS}    schedule:\n      lookback: 2h\n"),
            "schedule.frequency",
            "missing required field",
        ),
        (
            format!("{QUERY}    details:\n      trigger: summary\n{SCHEDULE}"),
            "details.outcome",
            "missing required field",
        ),
        (
            format!("{QUERY}{SCHEDULE}"),
            "details",
            "missing required field",
        ),
    ] {
        let error = compiled(&rule("", &block)).unwrap_err();
        let at: Vec<&str> = ["configurations", "crowdstrike"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.crowdstrike.{field}: {reason}")),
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

/// #4233: a description of the block that already ends with the rule's marker
/// is sent as written, once.
#[test]
fn a_description_already_marked_is_sent_unchanged() {
    let block = format!(
        "{QUERY}    details:\n      description: |-\n        Own text\n        opentide: \
         00000000-0000-4000-8005-0000000005e1\n      trigger: summary\n      outcome: detection\n\
         {SCHEDULE}"
    );
    let body = compiled(&rule("", &block)).unwrap();
    assert_eq!(
        body.get("description").and_then(Json::as_str),
        Some("Own text\nopentide: 00000000-0000-4000-8005-0000000005e1")
    );
}

/// #4233: a marker of another rule is not this rule's: this one's follows.
#[test]
fn a_description_marked_for_another_rule_gets_its_own_marker_last() {
    let block = format!(
        "{QUERY}    details:\n      description: |-\n        Own text\n        opentide: \
         00000000-0000-4000-8005-0000000005e2\n      trigger: summary\n      outcome: detection\n\
         {SCHEDULE}"
    );
    let body = compiled(&rule("", &block)).unwrap();
    assert_eq!(
        body.get("description").and_then(Json::as_str),
        Some(
            "Own text\nopentide: 00000000-0000-4000-8005-0000000005e2\nopentide: 00000000-0000-4000-8005-0000000005e1"
        )
    );
}

/// The search a tenant gets holds the block's exclusions; a rule to delete is
/// not sent, so its query stays as written.
#[test]
fn the_sent_search_holds_the_exclusions_unless_the_rule_is_removed() {
    let excluded = format!(
        "{}    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
         match: [{{field: aid, is: a}}]\n",
        minimal()
    );
    let filter = |status: &str| {
        let text = rule("", &excluded).replace("status: STAGING", &format!("status: {status}"));
        let body = compiled(&text).unwrap();
        let search = body.get("search").unwrap();
        search
            .get("filter")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    };
    assert_eq!(
        filter("STAGING"),
        "#event_simpleName=ProcessRollup2\n| !((aid=/^a$/i))"
    );
    assert_eq!(filter("REMOVED"), "#event_simpleName=ProcessRollup2");
}
