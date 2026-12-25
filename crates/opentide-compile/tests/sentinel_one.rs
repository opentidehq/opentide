//! The SentinelOne compiler (#1951): the body a block deploys to a tenant,
//! and the refusals of a block the model `opentide validate` checks it with
//! (`SentinelOneConfig`) rejects.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{CompileCode, CompileError, Json, Owned, Rule, sentinel_one};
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

const SITE: &str = r#"{"name":"t","setup":{"site_id":"123"}}"#;
const ACCOUNT: &str = r#"{"name":"t","setup":{"account_id":456}}"#;

/// The body of the rule `text` for `tenant` (a tenant table as JSON).
fn compiled(text: &str, tenant: &str) -> Result<Json, CompileError> {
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
    sentinel_one::body(&cx, &rule, &tenant)
}

/// A rule with the SentinelOne block `block` (indented under
/// `sentinel_one:`) and the top-level text `top`.
fn rule(top: &str, block: &str) -> String {
    format!(
        "name: S1\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000004e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: A rule.\n{top}configurations:\n  sentinel_one:\n    status: STAGING\n{block}"
    )
}

const SINGLE: &str = "    condition:\n      type: Single Event\n      single_event:\n        query: \
                      EventType = \"Login\"\n";

fn compact(text: &str, tenant: &str) -> String {
    compiled(text, tenant).unwrap().to_compact()
}

#[test]
fn a_single_event_rule_sends_its_query_for_a_site() {
    assert_eq!(
        compact(&rule("", SINGLE), SITE),
        r#"{"data":{"expirationMode":"Permanent","name":"S1","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"events","severity":"Low","status":"Active","queryLang":"2.0","s1ql":"EventType = \"Login\""},"filter":{"siteIds":["123"]}}"#
    );
}

#[test]
fn an_account_tenant_sends_the_account() {
    assert_eq!(
        compact(&rule("", SINGLE), ACCOUNT),
        r#"{"data":{"expirationMode":"Permanent","name":"S1","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"events","severity":"Low","status":"Active","queryLang":"2.0","s1ql":"EventType = \"Login\""},"filter":{"accountIds":["456"]}}"#
    );
}

#[test]
fn details_response_and_cool_off_are_sent() {
    let block = format!(
        "{SINGLE}      cool_off: 2h\n    response:\n      treat_as_threat: Malicious\n      \
         network_quarantine: true\n    details:\n      name: Own name\n      description: Own \
         text\n      severity: Critical\n      expiration: \"2027-01-01T00:00:00.000000Z\"\n"
    );
    assert_eq!(
        compact(&rule("", &block), SITE),
        r#"{"data":{"expirationMode":"Temporary","name":"Own name","description":"Own text\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"events","severity":"Critical","status":"Active","networkQuarantine":true,"treatAsThreat":"Malicious","queryLang":"2.0","s1ql":"EventType = \"Login\"","expiration":"2027-01-01T00:00:00.000000Z","coolOffSettings":{"renotifyMinutes":120}},"filter":{"siteIds":["123"]}}"#
    );
}

const MARKER: &str = "opentide: 00000000-0000-4000-8005-0000000004e1";

fn description(body: &Json) -> String {
    body.get("data")
        .unwrap()
        .get("description")
        .unwrap()
        .as_str()
        .unwrap()
        .to_owned()
}

/// #4233: the description ends with the marker line, after a blank line.
#[test]
fn the_description_ends_with_one_marker_line() {
    let body = compiled(&rule("", SINGLE), SITE).unwrap();
    assert_eq!(description(&body), format!("A rule.\n{MARKER}"));
}

/// A rule with no description sends the marker alone, with no blank lines
/// before it.
#[test]
fn an_empty_description_sends_the_marker_alone() {
    let text = rule("", SINGLE).replace("description: A rule.\n", "");
    let body = compiled(&text, SITE).unwrap();
    assert_eq!(description(&body), MARKER);
}

/// `details.description` replaces the rule's description and is marked too.
#[test]
fn a_details_description_is_marked_in_place_of_the_rules() {
    let block = format!("{SINGLE}    details:\n      description: Own text\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\n{MARKER}"));
}

/// Trailing whitespace of the description is dropped before the line break.
#[test]
fn trailing_whitespace_is_dropped_before_the_marker() {
    let block = format!("{SINGLE}    details:\n      description: \"Own text \\t\\n\\n\"\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\n{MARKER}"));
}

/// The body of a disablement carries the marker too (the `PUT` replaces `data`).
#[test]
fn a_disablement_body_carries_the_marker() {
    let text = rule("", SINGLE).replace("STAGING", "DISABLED");
    let body = compiled(&text, SITE).unwrap();
    assert_eq!(description(&body), format!("A rule.\n{MARKER}"));
    assert_eq!(
        body.get("data").unwrap().get("status").unwrap().as_str(),
        Some("Disabled")
    );
}

/// A description that already ends with the marker line is sent as it is,
/// the marker once.
#[test]
fn an_already_marked_description_is_not_marked_twice() {
    let block = format!(
        "{SINGLE}    details:\n      description: |-\n        Own text\n\n        {MARKER}\n"
    );
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\n\n{MARKER}"));
    // The marker of another rule is no mark of this one: ours is added.
    let other = "opentide: 00000000-0000-4000-8005-0000000004e2";
    let block = format!(
        "{SINGLE}    details:\n      description: |-\n        Own text\n\n        {other}\n"
    );
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\n\n{other}\n{MARKER}"));
}

/// A description with Windows line breaks (CRLF) is marked after its last
/// line, its own breaks kept; one that already ends in the marker line
/// before a CRLF is sent as it is, the marker once.
#[test]
fn a_crlf_description_is_marked_once() {
    let block = format!("{SINGLE}    details:\n      description: \"Own text\\r\\nmore\\r\\n\"\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\r\nmore\n{MARKER}"));
    let block =
        format!("{SINGLE}    details:\n      description: \"Own text\\r\\n{MARKER}\\r\\n\"\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\r\n{MARKER}"));
    // #4262: a lone `\r` ends a line too.
    let block = format!("{SINGLE}    details:\n      description: \"Own text\\r{MARKER}\"\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    assert_eq!(description(&body), format!("Own text\r{MARKER}"));
}

/// opentide#3599: SentinelOne's `PostRuleSchema` (Management Console API
/// reference, github.com/Sentinel-One/ai-siem
/// `mgmt-console-api/references/tags/Custom_Detection_Rule.md`) names the
/// member `coolOffSettings`, and SentinelOne's detection-as-code examples set
/// `coolOffSettings.renotifyMinutes`; `coolOffSetting` is not a member.
#[test]
fn the_cool_off_is_the_plural_member_and_never_the_singular() {
    let block = format!("{SINGLE}      cool_off: 45m\n");
    let body = compiled(&rule("", &block), SITE).unwrap();
    let data = body.get("data").unwrap().as_object().unwrap();
    assert_eq!(
        data.get("coolOffSettings").unwrap().to_compact(),
        r#"{"renotifyMinutes":45}"#
    );
    assert!(data.get("coolOffSetting").is_none(), "{data:?}");
    // No cool-off sends neither name.
    let bare = compiled(&rule("", SINGLE), SITE).unwrap();
    let data = bare.get("data").unwrap().as_object().unwrap();
    assert!(data.get("coolOffSettings").is_none() && data.get("coolOffSetting").is_none());
}

#[test]
fn a_false_treat_as_threat_is_undefined_and_empty_details_fall_back() {
    let block = format!(
        "{SINGLE}    response:\n      treat_as_threat: false\n      network_quarantine: \
         false\n    details:\n      name: ''\n      description: ''\n"
    );
    assert_eq!(
        compact(
            &rule("response:\n  alert_severity: Informational\n", &block),
            SITE
        ),
        r#"{"data":{"expirationMode":"Permanent","name":"S1","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"events","severity":"Low","status":"Active","networkQuarantine":false,"treatAsThreat":"UNDEFINED","queryLang":"2.0","s1ql":"EventType = \"Login\""},"filter":{"siteIds":["123"]}}"#
    );
}

#[test]
fn a_correlation_sends_its_sub_queries_and_window() {
    let block = "    condition:\n      type: Correlation\n      correlation:\n        entity: \
                 Endpoint\n        match_in_order: true\n        time_window: 2h\n        \
                 sub_queries:\n          - query: A = 1\n            matches_required: 5\n          \
                 - query: B = 2\n            matches_required: 1\n";
    let status = rule("", block).replace("STAGING", "DISABLED");
    assert_eq!(
        compact(&status, SITE),
        r#"{"data":{"expirationMode":"Permanent","name":"S1","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"correlation","severity":"Low","status":"Disabled","queryLang":"2.0","correlationParams":{"entity":"Endpoint","matchInOrder":true,"subQueries":[{"matchesRequired":5,"subQuery":"A = 1"},{"matchesRequired":1,"subQuery":"B = 2"}],"timeWindow":{"windowMinutes":120}}},"filter":{"siteIds":["123"]}}"#
    );
    // An empty window is no window; no sub-queries is an empty list.
    let bare = "    condition:\n      type: Correlation\n      correlation:\n        entity: \
                Endpoint\n        match_in_order: false\n        time_window: ''\n        \
                sub_queries: []\n";
    assert_eq!(
        compact(&rule("", bare), SITE),
        r#"{"data":{"expirationMode":"Permanent","name":"S1","description":"A rule.\nopentide: 00000000-0000-4000-8005-0000000004e1","queryType":"correlation","severity":"Low","status":"Active","queryLang":"2.0","correlationParams":{"entity":"Endpoint","matchInOrder":false,"subQueries":[]}},"filter":{"siteIds":["123"]}}"#
    );
}

#[test]
fn a_duration_that_is_not_minutes_or_hours_is_refused() {
    let block = format!("{SINGLE}      cool_off: 30s\n");
    let error = compiled(&rule("", &block), SITE).unwrap_err();
    assert_eq!(error.code, CompileCode::Failed);
    assert!(
        error.reason.contains("expects a duration in minutes"),
        "{error}"
    );
}

#[test]
fn a_tenant_with_neither_site_nor_account_is_refused() {
    let error = compiled(&rule("", SINGLE), r#"{"setup":{}}"#).unwrap_err();
    assert!(
        error.reason.contains("neither site_id nor account_id"),
        "{error}"
    );
}

/// A condition without the query its type needs is refused with no detail.
#[test]
fn a_condition_without_its_query_is_refused_bare() {
    for block in [
        "    condition:\n      type: Single Event\n",
        "    condition:\n      type: Correlation\n",
    ] {
        let error = compiled(&rule("", block), SITE).unwrap_err();
        assert_eq!(error.code, CompileCode::Failed, "{block}");
        assert_eq!(
            error.reason, "SentinelOne cannot compile this rule: no detail given",
            "{block}"
        );
    }
}

/// #1951: the block is read by `SentinelOneConfig`, the model `validate`
/// checks it with. A block whose shape the model refuses fails with
/// `compile_failed` at the field the rule got wrong, where it used to fail
/// with no detail (a condition `type` outside the two, a missing
/// `condition`) or deploy with the value dropped (an unknown key, a
/// `treat_as_threat` that is not one of the three).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    for (block, field, reason) in [
        (
            format!("{SINGLE}    surprise: 1\n"),
            "surprise",
            "unknown field",
        ),
        (
            SINGLE.replace("Single Event", "Sequence"),
            "condition.type",
            "expected",
        ),
        (
            format!("{SINGLE}    response:\n      treat_as_threat: yes\n      network_quarantine: true\n"),
            "response.treat_as_threat",
            "expected false, \"Malicious\" or \"Suspicious\"",
        ),
        (
            format!("{SINGLE}    response:\n      treat_as_threat: Malicious\n"),
            "response.network_quarantine",
            "missing required field",
        ),
        (
            "    condition:\n      type: Correlation\n      correlation:\n        entity: host\n        \
             match_in_order: true\n        time_window: 1h\n        sub_queries:\n          - query: A\n            \
             matches_required: many\n"
                .to_owned(),
            "condition.correlation.sub_queries.0.matches_required",
            "expected an integer",
        ),
        (String::new(), "condition", "missing required field"),
    ] {
        let error = compiled(&rule("", &block), SITE).unwrap_err();
        let at: Vec<&str> = ["configurations", "sentinel_one"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.sentinel_one.{field}: {reason}")),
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

/// The exclusions are in the single event's query and in every sub-query of
/// a correlation; one that cannot be written fails the rule, unless the
/// rule's status deletes it.
#[test]
fn exclusions_are_in_every_query_a_rule_sends() {
    let entries = "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                   match: [{field: h, is: x}]\n";
    let single = compiled(&rule("", &format!("{SINGLE}{entries}")), SITE).unwrap();
    let query = single.get("data").unwrap().get("s1ql").unwrap();
    assert_eq!(
        query.as_str().unwrap(),
        "(EventType = \"Login\"\n) AND !((h = * AND h in:anycase ('x')))"
    );
    let correlation = "    condition:\n      type: Correlation\n      correlation:\n        \
                       entity: Endpoint\n        match_in_order: true\n        time_window: 2h\n        \
                       sub_queries:\n          - query: A = 1\n            matches_required: 5\n          \
                       - query: B = 2\n            matches_required: 1\n";
    let text = rule("", &format!("{correlation}{entries}"));
    let body = compact(&text, SITE);
    for sub_query in ["A = 1", "B = 2"] {
        let sent = format!("({sub_query}\\n) AND !((h = * AND h in:anycase ('x')))");
        assert!(body.contains(&sent), "{body}");
    }
    let ipv6 = text.replace("is: x", "cidr: '2001:db8::/32'");
    let error = compiled(&ipv6, SITE).unwrap_err();
    assert!(error.to_string().contains("IPv6"), "{error}");
    let removed = ipv6.replace("STAGING", "REMOVED");
    assert!(compact(&removed, SITE).contains(r#""subQuery":"A = 1""#));
}
