//! The Graylog block model (`platform::graylog::1.0`): every constraint code
//! at the path graylog-1.0 fixes for it, the nested models, and the
//! repository's fixtures. The cases are 0.28.0's
//! 0.28.0's Graylog model tests.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test]: a fixture that cannot be read fails the test"
)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use opentide_schema::FromNode;
use opentide_schema::error::{ErrorKind, SchemaError};
use opentide_schema::from_node::Context;
use opentide_schema::node;
use opentide_schema::objects::platform::graylog::{
    self, GraylogConfig, GraylogEventField, StringOrList, block_findings, constraint_codes,
    event_field_kind, list_ok,
};
use opentide_schema::tree::{Node, NodeRef};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn yaml(text: &str) -> NodeRef {
    node::load(text).unwrap().root_ref().unwrap()
}

/// A block: the shared keys and `query: EventID:1` (unless `extra` sets
/// one), then `extra` (YAML lines at the block's level).
fn block(extra: &str) -> NodeRef {
    let query = if extra.starts_with("query:") {
        ""
    } else {
        "query: EventID:1\n"
    };
    yaml(&format!(
        "enabled: true\nschema: platform::graylog::1.0\nstatus: STAGING\n{query}{extra}"
    ))
}

fn codes(extra: &str) -> BTreeSet<&'static str> {
    block_findings(block(extra).node())
        .into_iter()
        .map(|finding| finding.code)
        .collect()
}

fn convert(node: Node<'_>) -> (Option<GraylogConfig>, Vec<SchemaError>) {
    let mut cx = Context::new();
    let value = GraylogConfig::from_node(node, &mut cx);
    (value, cx.into_errors())
}

/// Each error's type and path.
fn errors(node: Node<'_>) -> Vec<(String, Vec<String>)> {
    let (value, errors) = convert(node);
    assert!(value.is_none() || !errors.is_empty() || errors.is_empty());
    errors
        .iter()
        .map(|error| {
            (
                error.kind.name().unwrap_or_default().to_owned(),
                error.field_path(),
            )
        })
        .collect()
}

fn set(codes: &[&'static str]) -> BTreeSet<&'static str> {
    codes.iter().copied().collect()
}

#[test]
fn block_codes() {
    let cases: &[(&str, &[&'static str])] = &[
        ("", &[]),
        ("query: '  '", &["graylog_query_blank"]),
        ("streams: sysmon", &[]),
        ("streams: [a, a]", &["graylog_list_shape"]),
        ("notifications: ['']", &["graylog_list_shape"]),
        ("priority: Urgent", &["graylog_priority"]),
        ("event_limit: 0", &["graylog_event_limit"]),
        (
            "event_limit: 10\naggregation: {condition: count() > 1}",
            &["graylog_event_limit"],
        ),
        ("schedule: {every: 0m}", &["graylog_schedule"]),
        ("schedule: {cron: '0 */5 * * * ?'}", &["graylog_schedule"]),
        (
            "schedule: {cron: '0 */5 * * * ?', window: 5m, timezone: Mars/Base}",
            &["graylog_schedule"],
        ),
        ("schedule: {every: PT5M, window: 1h10m}", &[]),
        ("aggregation: {group_by: source}", &["graylog_aggregation"]),
        (
            "aggregation: {group_by: [src ip], condition: count() > 1}",
            &["graylog_field_name"],
        ),
        (
            "event_fields: {host: source, x: '${source.a}-${source.b}', y: {template: LOLBin}}",
            &[],
        ),
        (
            "event_fields: {owner: {lookup: {table: t, key_field: source}}}",
            &[],
        ),
        ("event_fields: {x: two words}", &["graylog_event_field"]),
        (
            "event_fields: {x: {lookup: {table: t}}}",
            &["graylog_event_field"],
        ),
        ("event_fields: {host: source}\nevent_key: host", &[]),
        (
            "event_fields: {host: source}\nevent_key: [user]",
            &["graylog_event_key"],
        ),
    ];
    for (extra, expected) in cases {
        assert_eq!(codes(extra), set(expected), "{extra}");
    }
}

#[test]
fn each_code_is_reported_at_its_spec_path() {
    let cases: &[(&str, &str, &[&str])] = &[
        ("query: ''", "graylog_query_blank", &["query"]),
        ("tags: [x, x]", "graylog_list_shape", &["tags"]),
        (
            "stream_categories: [1]",
            "graylog_list_shape",
            &["stream_categories"],
        ),
        (
            "aggregation: {group_by: [a, a], condition: count() > 1}",
            "graylog_list_shape",
            &["aggregation", "group_by"],
        ),
        (
            "schedule: {every: 5m, cron: '0 0 * * * ?'}",
            "graylog_schedule",
            &["schedule"],
        ),
        ("schedule: 5m", "graylog_schedule", &["schedule"]),
        (
            "schedule: {every: 1w}",
            "graylog_schedule",
            &["schedule", "every"],
        ),
        (
            "schedule: {window: 0s}",
            "graylog_schedule",
            &["schedule", "window"],
        ),
        (
            "schedule: {cron: '*/5 * * * *', window: 5m}",
            "graylog_schedule",
            &["schedule", "cron"],
        ),
        (
            "schedule: {cron: '0 0 * * * ?'}",
            "graylog_schedule",
            &["schedule", "window"],
        ),
        (
            "schedule: {every: 5m, timezone: Nowhere/City}",
            "graylog_schedule",
            &["schedule", "timezone"],
        ),
        ("event_limit: 1001", "graylog_event_limit", &["event_limit"]),
        ("event_limit: true", "graylog_event_limit", &["event_limit"]),
        ("aggregation: {}", "graylog_aggregation", &["aggregation"]),
        (
            "aggregation: {condition: count() >= 3 or count() < 9}",
            "graylog_aggregation",
            &["aggregation", "condition"],
        ),
        (
            "event_fields: {bad name: source}",
            "graylog_event_field",
            &["event_fields", "bad name"],
        ),
        (
            "event_fields: [source]",
            "graylog_event_field",
            &["event_fields"],
        ),
        (
            "event_fields: {x: {template: ' '}}",
            "graylog_event_field",
            &["event_fields", "x"],
        ),
        ("event_key: host", "graylog_event_key", &["event_key"]),
        ("priority: high", "graylog_priority", &["priority"]),
        (
            "aggregation: {group_by: src ip, condition: count() > 1}",
            "graylog_field_name",
            &["aggregation", "group_by"],
        ),
    ];
    for (extra, code, path) in cases {
        let found = errors(block(extra).node());
        let path: Vec<String> = path.iter().map(|part| (*part).to_owned()).collect();
        assert!(
            found.contains(&((*code).to_owned(), path.clone())),
            "{extra}: {found:?}"
        );
    }
}

#[test]
fn the_messages_are_the_models() {
    let message = |extra: &str| {
        let (_, errors) = convert(block(extra).node());
        errors
            .iter()
            .map(|error| error.message.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        message("query: ''"),
        ["query must not be empty: it is the Graylog search query"]
    );
    assert_eq!(
        message("schedule: {every: 5m, cron: '0 0 * * * ?'}"),
        [
            "every and cron are exclusive",
            "window is required with cron"
        ]
    );
    assert_eq!(
        message("schedule: {every: 5m, timezone: 3}"),
        ["3 is not an IANA time zone (UTC, Europe/Paris)"]
    );
    assert_eq!(
        message("priority: high"),
        ["\"high\" is not one of Informational, Low, Medium, High, Critical"]
    );
    assert_eq!(
        message("event_fields: {1: source}"),
        ["1 is not a field name ([A-Za-z0-9_.@-]+)"]
    );
    assert_eq!(
        message("event_limit: 5\naggregation: {condition: count() > 1}"),
        ["event_limit is for filters: an aggregation creates one event per group"]
    );
    assert_eq!(
        message("event_limit: x"),
        ["event_limit is an integer from 1 to 1,000, on a filter only"]
    );
    assert_eq!(
        message("aggregation: {group_by: [a b, c], condition: count() > 1}"),
        ["not field names ([A-Za-z0-9_.@-]+): a b"]
    );
    assert_eq!(
        message("event_fields: {h: source}\nevent_key: [h, u, v]"),
        ["not event_fields names: u, v"]
    );
    assert_eq!(
        message("aggregation: {condition: total() > 1}"),
        ["\"total\" is not an aggregation function"]
    );
}

#[test]
fn every_constraint_code_has_a_case() {
    let expected = set(&[
        "graylog_query_blank",
        "graylog_list_shape",
        "graylog_schedule",
        "graylog_event_limit",
        "graylog_aggregation",
        "graylog_event_field",
        "graylog_event_key",
        "graylog_priority",
        "graylog_field_name",
    ]);
    assert_eq!(constraint_codes().collect::<BTreeSet<_>>(), expected);
}

#[test]
fn a_constraint_error_is_typed_by_its_code() {
    let (value, errors) = convert((block("priority: high")).node());
    assert!(value.is_none());
    assert_eq!(errors[0].kind, ErrorKind::Constraint("graylog_priority"));
    assert_eq!(errors[0].input, None);
}

#[test]
fn a_missing_query_is_graylog_query_blank() {
    let node = yaml("enabled: true\nstatus: STAGING\n");
    assert!(
        errors(node.node()).contains(&("graylog_query_blank".to_owned(), vec!["query".to_owned()]))
    );
}

#[test]
fn status_is_required() {
    let node = yaml("enabled: true\nquery: EventID:1\n");
    assert!(errors(node.node()).contains(&("missing_field".to_owned(), vec!["status".to_owned()])));
}

#[test]
fn unknown_keys_fail() {
    for extra in [
        "rule_type: filter",
        "schedule: {every: 5m, interval: 5m}",
        "aggregation: {condition: count() > 1, series: []}",
    ] {
        assert!(
            errors(block(extra).node())
                .iter()
                .any(|(kind, _)| kind == "unknown_key"),
            "{extra}"
        );
    }
}

#[test]
fn an_unknown_key_in_an_event_field_map_fails() {
    let found = errors((block("event_fields: {x: {template: a, require_values: true}}")).node());
    assert!(found.contains(&(
        "graylog_event_field".to_owned(),
        vec!["event_fields".to_owned(), "x".to_owned()]
    )));
}

#[test]
fn a_bad_grace_period_fails() {
    let (value, errors) = convert((block("grace_period: soon")).node());
    assert!(value.is_none());
    assert_eq!(errors[0].message, "Invalid duration format: \"soon\"");
    let (value, _) = convert((block("grace_period: 0s")).node());
    assert_eq!(value.unwrap().grace_period.as_deref(), Some("0s"));
}

#[test]
fn durations_past_the_deployable_bound_fail() {
    // #2005: deploy writes milliseconds as an i64; past `i64::MAX / 1000`
    // seconds they saturated into the payload.
    assert_eq!(
        graylog::MAX_DURATION_SECONDS,
        u128::try_from(i64::MAX / 1000).unwrap()
    );
    let over = "9223372036854776s";
    let max = "9223372036854775s";
    let (value, errors) = convert((block(&format!("grace_period: {over}"))).node());
    assert!(value.is_none());
    assert_eq!(
        errors[0].message,
        format!(
            "grace_period \"{over}\" is longer than a rule can be deployed with: at most \
             9223372036854775 seconds"
        )
    );
    let (value, _) = convert((block(&format!("grace_period: {max}"))).node());
    assert_eq!(value.unwrap().grace_period.as_deref(), Some(max));
    for key in ["every", "window"] {
        let found = block_findings((block(&format!("schedule: {{{key}: {over}}}"))).node());
        assert_eq!(found.len(), 1, "{key}: {found:?}");
        assert_eq!(found[0].code, "graylog_schedule");
        assert_eq!(found[0].path, ["schedule", key]);
        assert_eq!(
            found[0].message,
            format!(
                "{key} \"{over}\" is longer than a rule can be deployed with: at most \
                 9223372036854775 seconds"
            )
        );
        assert!(
            codes(&format!("schedule: {{{key}: {max}}}")).is_empty(),
            "{key}"
        );
        // A 40-digit duration, and one long only in days, too.
        for long in ["9".repeat(40) + "s", "106751991167301d".to_owned()] {
            assert_eq!(
                codes(&format!("schedule: {{{key}: {long}}}")),
                set(&["graylog_schedule"]),
                "{key}: {long}"
            );
        }
    }
}

#[test]
fn backlog_is_zero_or_more() {
    let (value, _) = convert((block("backlog: -1")).node());
    assert!(value.is_none());
    let (value, _) = convert((block("backlog: 0")).node());
    assert_eq!(value.unwrap().backlog, Some(0));
}

#[test]
fn alert_defaults_to_true() {
    let (value, _) = convert((block("")).node());
    assert!(value.unwrap().alert);
    let (value, _) = convert((block("alert: false")).node());
    assert!(!value.unwrap().alert);
}

fn fixture_block(path: &Path) -> NodeRef {
    let text = std::fs::read_to_string(path).unwrap();
    let document = node::load(&text).unwrap();
    document
        .root_node()
        .and_then(|root| root.get("configurations"))
        .and_then(|configurations| configurations.get("graylog"))
        .unwrap()
        .to_ref()
}

#[test]
fn valid_fixtures_load() {
    let root = repo().join("tests/fixtures/graylog");
    for name in [
        "block-graylog.yaml",
        "rule-graylog-aggregation-1.0.yaml",
        "rule-graylog-filter-1.1.yaml",
    ] {
        let node = fixture_block(&root.join(name));
        assert_eq!(block_findings(node.node()), [], "{name}");
        let (value, errors) = convert(node.node());
        assert_eq!(errors, [], "{name}");
        assert!(value.is_some(), "{name}");
    }
}

#[test]
fn the_aggregation_fixture_reads_into_the_model() {
    let node =
        fixture_block(&repo().join("tests/fixtures/graylog/rule-graylog-aggregation-1.0.yaml"));
    let block = convert(node.node()).0.unwrap();
    assert_eq!(block.streams, Some(StringOrList::One("sysmon".into())));
    assert_eq!(block.stream_aliases(), ["sysmon"]);
    assert_eq!(
        block.tags,
        Some(StringOrList::Many(vec![
            "Office".into(),
            "initial access".into()
        ]))
    );
    let fields = block.event_fields.unwrap();
    assert!(matches!(fields["host"], GraylogEventField::Text(ref text) if text == "source"));
    assert!(matches!(fields["owner"], GraylogEventField::Lookup(_)));
    assert_eq!(block.grace_period.as_deref(), Some("30m"));
    assert_eq!(
        block.aggregation.unwrap().condition,
        "count() >= 3 OR card(parent_image_lc) >= 2"
    );
}

#[test]
fn a_dump_validates_again() {
    let node =
        fixture_block(&repo().join("tests/fixtures/graylog/rule-graylog-aggregation-1.0.yaml"));
    let block = convert(node.node()).0.unwrap();
    let text = serde_json::to_string(&block).unwrap();
    let again = convert((yaml(&text)).node()).0.unwrap();
    assert_eq!(again, block);
    // garde runs the same check on a block built in memory.
    let pins = opentide_schema::Pins::default();
    garde::Validate::validate_with(&block, &pins).unwrap();
    let mut broken = block;
    broken.priority = Some("high".into());
    let error = garde::Validate::validate_with(&broken, &pins).unwrap_err();
    assert!(error.to_string().contains("graylog_priority"), "{error}");
}

#[test]
fn invalid_fixtures_report_their_code() {
    let root = repo().join("tests/fixtures/graylog/invalid");
    for (name, code) in [
        ("rule-graylog-condition.yaml", "graylog_aggregation"),
        ("rule-graylog-event-field.yaml", "graylog_event_field"),
        ("rule-graylog-event-key.yaml", "graylog_event_key"),
        ("rule-graylog-schedule.yaml", "graylog_schedule"),
    ] {
        let found: BTreeSet<&str> = block_findings((fixture_block(&root.join(name))).node())
            .into_iter()
            .map(|finding| finding.code)
            .collect();
        assert!(found.contains(code), "{name}: {found:?}");
    }
}

#[test]
fn list_fields() {
    let ok = |text: &str| list_ok(Some(yaml(text).node()));
    assert!(ok("[]") && ok("x") && !ok("{a: 1}") && !ok("[a, 1]") && !ok("' '"));
    assert_eq!(
        graylog::as_list(Some(&StringOrList::One("sysmon".into()))),
        ["sysmon"]
    );
    assert!(graylog::as_list(None).is_empty());
}

#[test]
fn event_field_value_forms() {
    for (text, kind) in [
        ("source", Some("field")),
        ("winlog.event_data.User", Some("field")),
        ("'${source.User}@${source.Domain}'", Some("template")),
        ("{template: LOLBin}", Some("template")),
        (
            "{lookup: {table: owners, key_field: source}}",
            Some("lookup"),
        ),
        ("two words", None),
        ("{template: ''}", None),
        ("{lookup: {table: owners, key_field: ''}}", None),
        ("{template: a, lookup: {}}", None),
        // #1614: a lookup beside another key is no lookup.
        ("{lookup: {table: owners, key_field: source}, x: 1}", None),
        ("3", None),
    ] {
        assert_eq!(event_field_kind(yaml(text).node()), kind, "{text}");
    }
}

#[test]
fn a_block_without_status_is_left_to_the_field() {
    let node = yaml("query: ''\npriority: high\n");
    assert!(graylog::findings(node.node()).is_empty());
    assert!(!block_findings(node.node()).is_empty());
}

#[test]
fn condition_refusals() {
    let mut cases: Vec<String> = [
        "",
        "count() >= 3 or count() < 9",
        "total(bytes) > 1",
        "avg() > 1",
        "count(a, b) > 1",
        "percentile(bytes) > 1",
        "percentile(bytes, 101) > 1",
        "percentile(bytes, 0) > 1",
        "count() >= ",
        "(count() > 1",
        "count() = 1",
        "count() > 1 count() > 2",
        "count(src ip) > 1",
        "count() > 1.",
        "count() > x",
        "count() > 1 $",
        // Arguments are comma separated (graylog-1.1): no missing or trailing comma.
        "percentile(bytes 95) > 1",
        "count(x,) > 1",
        "percentile(bytes, 95,) > 1",
        "max(,a) > 1",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    cases.push(format!("{}count() > 1{}", "(".repeat(33), ")".repeat(33)));
    cases.push(format!("{}count() > 1", "NOT ".repeat(33)));
    for text in &cases {
        assert!(graylog::parse_condition(text).is_err(), "{text}");
    }
    // Refused, not a stack overflow.
    for text in [
        format!("{}count() > 1{}", "(".repeat(5000), ")".repeat(5000)),
        format!("{}count() > 1", "NOT ".repeat(50_000)),
    ] {
        let error = graylog::parse_condition(&text).unwrap_err();
        assert!(error.message.contains("nests deeper than 32"));
    }
}

#[test]
fn every_one_field_function() {
    for function in [
        "avg",
        "latest",
        "min",
        "percentage",
        "stddev",
        "sumofsquares",
        "variance",
    ] {
        let (_, series) =
            graylog::condition::compile_condition(&format!("{function}(bytes) > 1")).unwrap();
        assert_eq!(
            series,
            [
                serde_json::json!({"id": format!("{function}-bytes"), "type": function, "field": "bytes"})
            ]
        );
    }
}

#[test]
fn the_tenant_fixture_reads_into_the_configuration_model() {
    use opentide_schema::configuration::models::GraylogConfiguration;
    let text = std::fs::read_to_string(repo().join("tests/fixtures/graylog/tenant.toml")).unwrap();
    let merged = opentide_schema::configuration::toml::parse(&text).unwrap();
    let mut cx = Context::new();
    let configuration = GraylogConfiguration::from_node(merged.node(), &mut cx);
    // The fixture's `[platform]` carries the retired `identifier`,
    // `subschema` and `flags`: only the tenants are this test's.
    assert!(
        cx.into_errors()
            .iter()
            .all(|error| error.field_path()[0] == "platform")
    );
    let _ = configuration;
    let tenants = opentide_schema::configuration::toml::parse(&text).unwrap();
    let tenants = tenants.node().get("tenants").unwrap().to_ref();
    let mut cx = Context::new();
    let tenants = Vec::<opentide_schema::configuration::models::GraylogTenant>::from_node(
        tenants.node(),
        &mut cx,
    );
    assert_eq!(cx.into_errors(), []);
    let tenant = &tenants.unwrap()[0];
    let setup = &tenant.setup;
    assert_eq!(setup.url, "https://graylog.example.com");
    assert_eq!(setup.streams.items(), ["sysmon"]);
    assert_eq!(setup.tags.items(), ["managed-by-opentide"]);
    assert_eq!(
        setup.stream_ids["sysmon"].as_str(),
        "65f0c0ffee0123456789abcd"
    );
    assert_eq!(
        setup.notification_ids["soc-slack"].as_str(),
        "65f0c0ffee0123456789abcf"
    );
    assert!(!setup.allow_leading_wildcard);
}

#[test]
fn a_tenant_id_is_24_lower_case_hex() {
    use opentide_schema::configuration::models::GraylogSetup;
    let setup = |extra: &str| {
        let text = format!("url = \"https://g\"\ntoken = \"$T\"\n{extra}");
        let node = opentide_schema::configuration::toml::parse(&text).unwrap();
        let mut cx = Context::new();
        let value = GraylogSetup::from_node(node.node(), &mut cx);
        (value, cx.into_errors())
    };
    let (value, errors) = setup("");
    assert_eq!(errors, []);
    let value = value.unwrap();
    assert!(value.streams.items().is_empty() && value.stream_ids.is_empty());
    let (_, errors) = setup("[stream_ids]\nsysmon = \"65F0C0FFEE0123456789ABCD\"\n");
    assert_eq!(errors[0].field_path(), ["stream_ids", "sysmon"]);
    let (_, errors) = setup("streams = [\" \"]\n");
    assert!(!errors.is_empty());
    let (_, errors) = setup("token = \"literal\"\n".replace("token", "x").as_str());
    assert!(!errors.is_empty());
}

// --- advisories (0.28.0's Graylog advisory tests) ------------------------------------

use opentide_schema::objects::platform::graylog::{
    TenantView, advisories, leading_wildcard_allowed,
};

fn tenant(name: &str, has_streams: bool, allow_leading_wildcard: bool) -> TenantView<'_> {
    TenantView {
        name,
        has_streams,
        allow_leading_wildcard,
    }
}

fn rule(extra: &str) -> NodeRef {
    let extra: String = extra
        .lines()
        .flat_map(|line| ["    ", line, "\n"])
        .collect();
    yaml(&format!(
        "name: Encoded PowerShell\nconfigurations:\n  graylog:\n    enabled: true\n    \
         status: STAGING\n    query: EventID:1\n{extra}"
    ))
}

fn advisory_codes(extra: &str, tenants: &[TenantView<'_>]) -> Vec<&'static str> {
    advisories(rule(extra).node(), tenants)
        .into_iter()
        .map(|advisory| advisory.code)
        .collect()
}

#[test]
fn overlapping_window() {
    let prod = [tenant("prod", true, false)];
    for (extra, expected) in [
        (
            "schedule: {every: 5m, window: 15m}",
            &["graylog_overlapping_window"][..],
        ),
        ("schedule: {window: 10m}", &["graylog_overlapping_window"]),
        ("schedule: {every: 15m, window: 15m}", &[]),
        ("schedule: {every: 15m, window: 5m}", &[]),
        (
            "schedule: {every: 5m, window: 15m}\naggregation: {condition: count() > 1}",
            &[],
        ),
        ("schedule: {cron: '0 0 * * * ?', window: 2h}", &[]),
        ("schedule: {every: bad, window: 15m}", &[]),
    ] {
        assert_eq!(advisory_codes(extra, &prod), expected, "{extra}");
    }
    let found = advisories((rule("schedule: {window: 10m}")).node(), &prod);
    assert_eq!(
        found[0].field_path,
        ["configurations", "graylog", "schedule"]
    );
    assert_eq!(
        found[0].message,
        "the window (10m) is longer than the interval (5m): on a filter, each message alerts \
         once per overlapping run"
    );
}

#[test]
fn all_streams() {
    let prod = tenant("prod", true, false);
    let bare = tenant("prod", false, false);
    let lab = tenant("lab", false, false);
    let cases: Vec<(&str, Vec<TenantView<'_>>, &[&str])> = vec![
        ("", vec![prod.clone()], &[]),
        ("", vec![bare.clone()], &["graylog_all_streams"]),
        (
            "",
            vec![prod.clone(), lab.clone()],
            &["graylog_all_streams"],
        ),
        ("", vec![], &[]),
        ("streams: sysmon", vec![bare.clone()], &[]),
        ("stream_categories: [edr]", vec![bare.clone()], &[]),
        ("tenants: [prod]", vec![prod.clone(), lab.clone()], &[]),
        ("streams: [a, a]", vec![bare.clone()], &[]),
    ];
    for (extra, tenants, expected) in cases {
        assert_eq!(advisory_codes(extra, &tenants), expected, "{extra}");
    }
    let found = advisories((rule("")).node(), &[lab]);
    assert_eq!(found[0].field_path, ["configurations", "graylog"]);
    assert_eq!(
        found[0].message,
        "the block sets no streams or stream_categories, and tenant(s) lab set no streams \
         either: the definition searches every stream the token's user can read"
    );
}

#[test]
fn a_rule_without_a_graylog_block_has_none() {
    assert!(advisories((yaml("configurations: {splunk: {}}")).node(), &[]).is_empty());
    assert!(advisories((yaml("{}")).node(), &[]).is_empty());
}

#[test]
fn leading_wildcard_allowed_on_every_targeted_tenant() {
    let allowed = tenant("prod", true, true);
    let lab = tenant("lab", true, false);
    let block = |extra: &str| yaml(&format!("status: STAGING\n{extra}"));
    assert!(!leading_wildcard_allowed((block("")).node(), &[]));
    assert!(leading_wildcard_allowed(
        (block("")).node(),
        std::slice::from_ref(&allowed)
    ));
    assert!(!leading_wildcard_allowed(
        (block("")).node(),
        &[allowed.clone(), lab.clone()]
    ));
    assert!(leading_wildcard_allowed(
        (block("tenants: [prod]")).node(),
        &[allowed, lab]
    ));
}

#[test]
fn the_configured_tenants_are_read_from_the_platforms_table() {
    use opentide_schema::objects::platform::graylog::{ConfiguredTenant, configured_tenants};
    let platforms = yaml(
        "graylog:\n  tenants:\n    - name: prod\n      setup: {streams: [sysmon], allow_leading_wildcard: true}\n    - name: lab\n      setup: {streams: []}\n    - setup: {}\n",
    );
    let tenants = configured_tenants(Some(platforms.node()));
    assert_eq!(
        tenants,
        [
            ConfiguredTenant {
                name: "prod".into(),
                has_streams: true,
                allow_leading_wildcard: true,
            },
            ConfiguredTenant {
                name: "lab".into(),
                has_streams: false,
                allow_leading_wildcard: false,
            },
        ]
    );
    assert_eq!(tenants[1].view(), tenant("lab", false, false));
    assert!(configured_tenants(None).is_empty());
    assert!(configured_tenants(Some((yaml("splunk: {}")).node())).is_empty());
}

#[test]
fn one_definition_title_per_enabled_block() {
    use opentide_schema::objects::platform::graylog::{
        definition_title, title_duplicate_message, title_duplicates,
    };
    let rule_with = |name: &str, block: &str| {
        yaml(&format!(
            "name: {name}\nconfigurations:\n  graylog:\n    status: STAGING\n    \
             query: EventID:1\n{block}"
        ))
    };
    let a = rule_with("Encoded PowerShell", "    enabled: true\n");
    let b = rule_with("Encoded PowerShell", "    enabled: true\n");
    let c = rule_with(
        "Own title",
        "    enabled: true\n    name: Encoded PowerShell\n",
    );
    let off = rule_with("Encoded PowerShell", "    enabled: false\n");
    assert_eq!(definition_title(a.node()), Some("Encoded PowerShell"));
    assert_eq!(definition_title(c.node()), Some("Encoded PowerShell"));
    assert_eq!(definition_title(off.node()), None);
    assert_eq!(definition_title((yaml("name: x")).node()), None);
    let rules: Vec<(&str, Node<'_>)> = vec![
        ("a", a.node()),
        ("b", b.node()),
        ("c", c.node()),
        ("d", off.node()),
    ];
    assert_eq!(
        title_duplicates("a", "Encoded PowerShell", &rules),
        ["b", "c"]
    );
    assert!(title_duplicates("d", "Encoded PowerShell", &rules).contains(&"a"));
    let (message, suggestion) = title_duplicate_message("Encoded PowerShell", &["b", "c"]);
    assert_eq!(
        message,
        "Graylog event definition title \"Encoded PowerShell\" is also the title of rule(s) b, c; \
         Graylog's alert list cannot tell them apart"
    );
    assert_eq!(
        suggestion,
        "Set a distinct configurations.graylog.name on one of the rules"
    );
}

/// #1614: what the block-level checks hold that the per-code cases do not.
#[test]
fn a_malformed_event_key_and_a_filter_s_event_limit_are_one_finding_each() {
    // A blank `event_key` is its list shape, not names missing from
    // `event_fields`.
    assert_eq!(codes("event_key: ' '"), set(&["graylog_list_shape"]));
    // On a filter, an event limit out of range takes the code's message.
    let found = block_findings(block("event_limit: 0").node());
    let limit: Vec<&str> = found
        .iter()
        .filter(|finding| finding.code == "graylog_event_limit")
        .map(|finding| finding.message.as_str())
        .collect();
    assert_eq!(limit.len(), 1, "{found:?}");
    assert!(!limit[0].contains("aggregation"), "{}", limit[0]);
    assert_eq!(
        graylog::block_codes(block("query: ' '").node()),
        set(&["graylog_query_blank"])
    );
    assert!(graylog::block_codes(block("").node()).is_empty());
}

#[test]
fn garde_checks_the_grace_period_of_a_block_built_in_memory() {
    let mut built = convert(block("grace_period: 0s").node()).0.unwrap();
    let pins = opentide_schema::Pins::default();
    garde::Validate::validate_with(&built, &pins).unwrap();
    built.grace_period = Some("soon".into());
    let error = garde::Validate::validate_with(&built, &pins).unwrap_err();
    assert!(error.to_string().contains("soon"), "{error}");
}

#[test]
fn an_empty_every_or_tenants_list_and_a_malformed_stream_list_are_defaults() {
    let bare = [tenant("prod", false, false)];
    let prod = [tenant("prod", true, false)];
    // An empty or null `every` is the default interval (5m).
    for every in ["''", "null"] {
        let extra = format!("schedule: {{every: {every}, window: 10m}}");
        assert_eq!(
            advisory_codes(&extra, &prod),
            ["graylog_overlapping_window"],
            "{extra}"
        );
    }
    // An empty `tenants` list reaches every tenant.
    assert_eq!(
        advisory_codes("tenants: []", &bare),
        ["graylog_all_streams"]
    );
    // A malformed list is graylog_list_shape's finding, not an empty one.
    for extra in ["streams: [1]", "stream_categories: [1]"] {
        assert!(advisory_codes(extra, &bare).is_empty(), "{extra}");
    }
}
