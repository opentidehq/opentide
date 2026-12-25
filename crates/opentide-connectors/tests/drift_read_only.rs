//! `opentide drift` writes nothing (RFC 0024 section 9.1): each read-back's
//! source holds no call of its platform's write endpoints, and the `drift`
//! command's module reaches neither a deploy nor the workspace's state.
//!
//! The read-back is the platform's `Auditor` implementation and its
//! `audit_held`; the deploy beside them in the same module writes, so the
//! check reads only those two items.

use std::path::Path;

/// What a read-back must not call: every write verb, and the platforms'
/// write helpers.
const WRITES: [&str; 18] = [
    "Method::POST",
    "Method::PUT",
    "Method::PATCH",
    "Method::DELETE",
    "create_rule",
    "update_rule",
    "delete_rule",
    "validate_rule",
    "create_or_update",
    ".delete(",
    "deploy_rule",
    "write_rule",
    "put_",
    "DeployRequest",
    "update_text",
    "update_scope",
    "update_deployment",
    "set_archived",
];

/// What a read-back must call: the read of the rule.
const READS: [(&str, &str); 14] = [
    ("bitdefender", "list_rules("),
    ("sentinel_one", ".get_rule("),
    ("sentinel", ".read_raw(cx"),
    ("elastic", ".get_rule("),
    ("datadog", ".read_rule("),
    ("crowdstrike", ".get_rules("),
    ("harfanglab", ".read_rule("),
    ("exabeam", ".get_rule("),
    ("microsoft_defender", "Method::GET"),
    ("splunk", ".saved_search("),
    ("sysdig", ".read_rule("),
    ("carbon_black", ".held_report("),
    ("graylog", ".get(&request.rule_id)"),
    ("google_secops", "read(&client"),
];

/// The file of a platform's read-back, under `src/`: the platform's module,
/// or, for a platform whose connector is a directory, the read-back's file.
fn read_back_file(platform: &str) -> String {
    match platform {
        "google_secops" => "google_secops/audit.rs".to_owned(),
        _ => format!("{platform}.rs"),
    }
}

fn source(file: &str) -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("src").join(file))
        .unwrap_or_default()
}

/// The item that starts with `start`, up to the first `\n}\n` after it.
fn item<'a>(text: &'a str, start: &str) -> &'a str {
    let begin = text.find(start).unwrap_or_else(|| panic!("no `{start}`"));
    let rest = text.get(begin..).unwrap_or_default();
    let end = rest
        .find("\n}\n")
        .unwrap_or_else(|| panic!("`{start}` does not end"));
    rest.get(..end).unwrap_or_default()
}

#[test]
fn each_read_back_calls_only_the_platforms_read() {
    for (platform, read) in READS {
        let text = source(&read_back_file(platform));
        let auditor = format!(
            "impl crate::connector::Auditor for {} {{",
            match platform {
                "bitdefender" => "Bitdefender",
                "sentinel" => "Sentinel",
                "elastic" => "Elastic",
                "carbon_black" => "CarbonBlack",
                "harfanglab" => "HarfangLab",
                "microsoft_defender" => "MicrosoftDefender",
                "exabeam" => "Exabeam",
                "google_secops" => "GoogleSecops",
                "crowdstrike" => "Crowdstrike",
                "sentinel_one" => "SentinelOne",
                "splunk" => "Splunk",
                "sysdig" => "Sysdig",
                "graylog" => "Graylog",
                _ => "Datadog",
            }
        );
        let readback = format!(
            "{}\n{}",
            item(&text, &auditor),
            item(&text, "pub fn audit_held(")
        );
        assert!(
            readback.contains(read),
            "{platform}'s read-back does not read: {readback}"
        );
        for write in WRITES {
            assert!(
                !readback.contains(write),
                "{platform}'s read-back calls `{write}`:\n{readback}"
            );
        }
    }
}

/// The helpers a read-back calls besides its own implementation: the deploy's
/// check and what it is built from, the explanation, the error mapping.
/// CrowdStrike's `sent_by_update` is not listed: it builds the update's body
/// with `opentide_compile::crowdstrike::update_rule`, a pure function that
/// sends nothing, whose name is a write helper's by this list.
const HELPERS: [(&str, &[&str]); 14] = [
    (
        "sentinel_one.rs",
        &[
            "pub fn held_rule(",
            "pub fn sent_by_update(",
            "pub fn differences(",
            "fn explain(",
            "fn names_id(",
            "fn wanted_scope(",
            "pub fn unchanged(",
        ],
    ),
    (
        "bitdefender.rs",
        &[
            "pub fn list_params(",
            "pub fn list_page(",
            "fn audit_error(",
            "pub async fn list_rules(",
            "pub fn held_rule(",
            "pub fn sent_by_update(",
            "pub fn differences(",
            "pub fn unchanged(",
        ],
    ),
    (
        "carbon_black.rs",
        &[
            "fn next_report(",
            "fn stamp(",
            "fn reads_of(",
            "async fn audit_get(",
            "fn ioc_of(",
            "fn plan_from_body(",
            "fn audit_plan(",
            "pub fn deploy_writes(",
            "fn explainable(",
            "fn answered(",
            "fn watchlists_of(",
            "fn watchlist_named<",
            "fn report_ids(",
            "pub fn unchanged(",
        ],
    ),
    (
        "crowdstrike.rs",
        &[
            "pub fn held_rule(",
            "pub fn differences(",
            "fn explain(",
            "fn added(",
            "pub fn unchanged(",
        ],
    ),
    ("sentinel.rs", &["pub fn holds(", "fn rule_not_found("]),
    (
        "sysdig.rs",
        &[
            "pub fn unchanged(",
            "pub fn differences(",
            "pub fn held_by_recorded(",
            "fn value_at<",
            "fn is_tuning(",
            "fn names_id(",
            "fn audit_error(",
            // `Client::read_rule` and `Client::holding`: the reads of a read-back.
            "async fn read_rule(",
        ],
    ),
    (
        "microsoft_defender.rs",
        &[
            "pub fn changes(",
            "fn differences(",
            "fn same_status(",
            "fn names_rule(",
        ],
    ),
    (
        "splunk.rs",
        &[
            "pub fn expected_settings(",
            "pub fn explain(",
            "fn resolved(",
            "fn matches_send_time(",
        ],
    ),
    (
        "elastic.rs",
        &[
            "pub fn unchanged(",
            "pub fn replaced(",
            "pub fn update_body(",
            "pub fn parts(",
            "pub fn with_held_placeholders(",
            "fn is_rule_not_found(",
        ],
    ),
    (
        "exabeam.rs",
        &["pub fn unchanged(", "fn same(", "fn is_rule_not_found("],
    ),
    (
        "graylog.rs",
        &[
            "pub fn unchanged(",
            "pub fn explain(",
            "pub fn expected_definition(",
            "pub fn held_definition(",
            "fn audit_error(",
        ],
    ),
    (
        "datadog.rs",
        &[
            "pub fn unchanged_check(",
            "pub fn explain(",
            "fn compared(",
            "fn audit_error(",
            "pub fn differences(",
            "async fn lists(",
        ],
    ),
    (
        "google_secops/audit.rs",
        &[
            "async fn read(",
            "fn read_failed(",
            "fn names_rule(",
            "pub fn expected_of(",
            "pub fn held_of(",
            "pub fn explain(",
            "fn comparable(",
            "pub fn archives(",
        ],
    ),
    (
        "google_secops/deploy.rs",
        &[
            "pub fn unchanged(",
            "pub fn holds(",
            "pub fn left_archived(",
            "fn readable(",
        ],
    ),
];

#[test]
fn the_helpers_a_read_back_calls_write_nothing() {
    for (file, starts) in HELPERS {
        let text = source(file);
        for start in starts {
            let body = item(&text, start);
            for write in WRITES {
                assert!(
                    !body.contains(write),
                    "{file}: `{start}` calls `{write}`:\n{body}"
                );
            }
        }
    }
    // The engine, and the report's renderers, hold no write either.
    for file in ["drift.rs", "drift/path.rs"] {
        let text = source(file);
        for write in WRITES {
            assert!(!text.contains(write), "{file} mentions `{write}`");
        }
    }
}

/// GravityZone's JSON-RPC is all `POST`, so the verb says nothing: what a
/// read-back sends is the method it names. Bitdefender's names `LIST` alone.
#[test]
fn bitdefenders_read_back_names_only_the_list_method() {
    let text = source("bitdefender.rs");
    let reading = [
        item(&text, "async fn list_rules_calls("),
        item(&text, "pub async fn list_rules("),
        item(&text, "impl crate::connector::Auditor for Bitdefender {"),
    ];
    for part in reading {
        for method in [
            "CREATE",
            "UPDATE",
            "DELETE",
            "createCustomRule",
            "updateCustomRule",
        ] {
            assert!(
                !part.contains(method),
                "the read-back names `{method}`:\n{part}"
            );
        }
    }
    let squeezed: String = reading[0].split_whitespace().collect();
    assert!(squeezed.contains(".call(LIST,"), "{squeezed}");
}

#[test]
fn the_check_is_not_vacuous() {
    // The deploy of each platform, beside its read-back, does write.
    for (platform, write) in [
        ("sentinel", "create_or_update"),
        ("elastic", "update_rule"),
        ("datadog", "deploy::deploy("),
        ("carbon_black", "Method::DELETE"),
        ("microsoft_defender", "Method::PATCH"),
        ("exabeam", "update_rule"),
        ("google_secops", "update_text"),
        ("crowdstrike", "update_detection_rule"),
        ("sentinel_one", "create_update_rule"),
        ("bitdefender", "deploy_rule_with"),
        ("splunk", "update_saved_search"),
        ("sysdig", "update_rule"),
        ("graylog", "client.update("),
    ] {
        assert!(
            source(&read_back_file(platform).replace("audit.rs", "deploy.rs")).contains(write),
            "{platform}"
        );
    }
    // The cut finds the end of an item.
    assert_eq!(item("a\nfn x() {\n  b\n}\nrest", "fn x"), "fn x() {\n  b");
}

#[test]
fn the_drift_command_reaches_no_writer() {
    let command = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../opentide-cli/src/commands/drift.rs"),
    )
    .unwrap();
    let markdown = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../opentide-cli/src/commands/drift/markdown.rs"),
    )
    .unwrap();
    for writer in [
        "Deployer",
        "deploy_rule",
        "DeployRequest",
        "state::write",
        "write_state",
        "save_state",
        "persist",
        "std::fs::write",
    ] {
        assert!(
            !command.contains(writer),
            "the drift command reaches `{writer}`"
        );
        assert!(
            !markdown.contains(writer),
            "the Markdown report reaches `{writer}`"
        );
    }
}

/// A connector that keeps what it read must forget it when a run begins, or a
/// second run would answer with the first's listing.
#[test]
fn the_drift_command_begins_each_run_and_the_caching_auditors_forget() {
    let command = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../opentide-cli/src/commands/drift.rs"),
    )
    .unwrap();
    assert!(command.contains("auditor.begin_run()"));
    for file in ["bitdefender.rs", "carbon_black.rs", "datadog.rs"] {
        assert!(source(file).contains("fn begin_run(&self)"), "{file}");
    }
}

/// The objects of Sysdig that are not rules are read back by one module that
/// holds nothing but reads: no write verb or helper appears anywhere in it.
#[test]
fn the_sysdig_kinds_module_reads_and_writes_nothing() {
    let text = source("sysdig/kinds.rs");
    assert!(text.contains(".read_object("), "it does not read");
    assert!(text.contains("impl KindAuditor for Sysdig"), "no read-back");
    for write in WRITES {
        assert!(!text.contains(write), "sysdig/kinds.rs mentions `{write}`");
    }
}
