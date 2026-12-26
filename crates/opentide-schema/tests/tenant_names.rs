//! The `[[tenants]]` names of a platform file: no white space at either end,
//! and no two of one platform alike (#4684).
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_schema::configuration::Finding;
use opentide_schema::configuration::checks::{self, Layers};
use opentide_schema::configuration::resolve::Resolved;
use opentide_schema::configuration::toml;

const PATH: &str = "/w/.opentide/configurations/platforms/splunk.toml";

/// A `splunk.toml` with one complete tenant per name.
fn file(names: &[&str]) -> String {
    use std::fmt::Write as _;
    let mut text = "[platform]\nenabled = true\n".to_owned();
    for name in names {
        write!(
            text,
            "\n[[tenants]]\nname = \"{name}\"\n[tenants.setup]\nurl = \"$SPLUNK_URL\"\n\
             token = \"$SPLUNK_TOKEN\"\nport = \"$SPLUNK_PORT\"\n"
        )
        .unwrap();
    }
    text
}

/// The `(code, field path)` of each tenant-name finding.
fn named(findings: &[Finding]) -> Vec<(&str, String)> {
    findings
        .iter()
        .filter(|finding| finding.code.starts_with("tenant_"))
        .map(|finding| (finding.code.as_str(), finding.field_path.join(".")))
        .collect()
}

fn issues(text: &str) -> Vec<Finding> {
    checks::text_issues(PATH, text, &Layers::default())
}

#[test]
fn two_tenants_of_one_name_are_refused_at_the_second_name() {
    let found = issues(&file(&["lab", "prod", "lab"]));
    assert_eq!(
        named(&found),
        [("tenant_duplicate_name", "tenants.2.name".to_owned())]
    );
    assert!(found.iter().any(|f| f.message.contains("\"lab\"")));
}

#[test]
fn a_name_with_white_space_at_either_end_is_refused() {
    for name in ["lab ", " lab", "lab\\t", "lab\u{a0}", "\u{3000}lab", "  "] {
        assert_eq!(
            named(&issues(&file(&[name]))),
            [("tenant_name_padded", "tenants.0.name".to_owned())],
            "{name:?}"
        );
    }
}

#[test]
fn names_that_match_once_trimmed_are_both_faults() {
    assert_eq!(
        named(&issues(&file(&["lab", "lab "]))),
        [
            ("tenant_name_padded", "tenants.1.name".to_owned()),
            ("tenant_duplicate_name", "tenants.1.name".to_owned()),
        ]
    );
}

#[test]
fn names_that_differ_are_not_refused() {
    for names in [
        ["lab", "Lab"],
        ["é", "É"],
        // Precomposed and combining: two names, byte for byte.
        ["\u{e9}", "e\u{301}"],
        ["eu lab", "eulab"],
        ["eu  lab", "eu lab"],
    ] {
        assert_eq!(named(&issues(&file(&names))), [], "{names:?}");
    }
}

#[test]
fn a_tenant_a_later_layer_replaces_is_one_tenant() {
    let parent = toml::parse(&file(&["lab"])).unwrap();
    let layers = Layers {
        later: vec![parent.node()],
        ..Layers::default()
    };
    assert_eq!(
        named(&checks::text_issues(PATH, &file(&["lab"]), &layers)),
        []
    );
}

#[test]
fn a_workspace_checks_each_platform_alone_a_plugin_s_included() {
    let resolved = toml::parse(
        "[[platforms.splunk.tenants]]\nname = \"lab\"\n\
         [[platforms.splunk.tenants]]\nname = \"lab\"\n\
         [[platforms.elastic.tenants]]\nname = \"lab\"\n\
         [[platforms.acme_siem.tenants]]\nname = \"a\"\n\
         [[platforms.acme_siem.tenants]]\nname = \"a\"\n",
    )
    .unwrap();
    let found = checks::workspace_issues(resolved.node());
    let messages: Vec<&str> = found
        .iter()
        .filter(|finding| finding.code == "tenant_duplicate_name")
        .map(|finding| finding.message.as_str())
        .collect();
    assert_eq!(messages.len(), 2, "{messages:?}");
    assert!(messages[0].starts_with("platforms/acme_siem.toml.tenants.1.name: "));
    assert!(messages[1].starts_with("platforms/splunk.toml.tenants.1.name: "));
}

#[test]
fn a_plugins_file_takes_the_keys_a_plugin_is_handed() {
    let resolved = toml::parse(
        "[platforms.acme_siem.platform]\nenabled = true\n\
         [platforms.acme_siem.extra]\na = 1\n\
         [[platforms.acme_siem.tenants]]\nname = \"a\"\nstrategis = [\"PREVIEW\"]\n\
         [platforms.acme_siem.tenants.setup]\nany_key = \"$KEY\"\n",
    )
    .unwrap();
    let mut messages: Vec<String> = checks::workspace_issues(resolved.node())
        .into_iter()
        .map(|finding| finding.message)
        .collect();
    messages.sort();
    assert_eq!(
        messages,
        [
            "platforms/acme_siem.toml.extra: unknown key",
            "platforms/acme_siem.toml.tenants.0.strategis: unknown key",
        ]
    );
}

#[test]
fn a_document_issue_is_the_named_one_with_its_place_apart() {
    let resolved =
        toml::parse("deployment = 1\n[[platforms.splunk.tenants]]\nname = \"a\"\nmanuel = true\n")
            .unwrap();
    let named = checks::workspace_issues(resolved.node());
    let apart = checks::document_issues(resolved.node());
    assert_eq!(named.len(), apart.len());
    for (finding, (file, issue)) in named.iter().zip(&apart) {
        assert!(finding.message.starts_with(file.as_str()));
        assert!(finding.message.ends_with(&format!(": {}", issue.message)));
        assert_eq!(finding.code, issue.code);
    }
    assert!(
        named
            .iter()
            .any(|finding| finding.message == "deployment.toml: the file must be a TOML table.")
    );
}

#[test]
fn a_resolved_configuration_gives_each_issue_with_its_file_apart() {
    let resolved = Resolved {
        tree: toml::parse("deployment = 1\n").unwrap(),
        parsed: 1,
        exclusions: std::sync::Arc::default(),
        sysdig_rule_sources: std::sync::Arc::default(),
    };
    let found: Vec<(String, String)> = resolved
        .document_issues()
        .into_iter()
        .map(|(file, issue)| (file, issue.message))
        .collect();
    assert!(
        found.contains(&(
            "deployment.toml".to_owned(),
            "the file must be a TOML table.".to_owned()
        )),
        "{found:?}"
    );
}
