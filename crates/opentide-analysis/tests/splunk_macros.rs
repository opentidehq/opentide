//! Splunk search macros (splunk-macros-1.0, #3554) end to end: the spec's
//! resolution and expansion cases (`resolution.json`, opentidehq/
//! specifications#209) against its `valid/splunk-macros.toml` and the
//! snapshot of `splunk-prod`, read by the workspace's one reader; and a
//! Splunk rule's findings through the engine's entry points, as `validate`
//! and the editor ask for them.

#![cfg(feature = "splunk-macros")]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_analysis::tide::splunk_macros::{catalogue, search_findings};
use opentide_analysis::{
    AnalyzeRequest, LanguageId, MemoryWorkspace, Severity, WorkspaceHost, analyze, completions,
    hover,
};
use opentide_core::splunk_macros::{MacroWorkspace, expand};
use opentide_workspace::MemoryFs;

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-splunk-macros")
}

fn read(relative: &str) -> String {
    std::fs::read_to_string(folder().join(relative)).unwrap()
}

/// The spec's workspace: `tenant.toml`'s tenants and
/// `valid/splunk-macros.toml`'s entries in `splunk.toml`, and the snapshot of
/// `splunk-prod`.
fn spec_workspace(extra: &str) -> MacroWorkspace {
    let fs = MemoryFs::new();
    fs.write(
        format!("/ws/{}", opentide_workspace::splunk_macros::FILE),
        format!(
            "{}\n{}\n{extra}",
            read("tenant.toml"),
            read("valid/splunk-macros.toml")
        ),
    );
    let snapshot = "/ws/.opentide/catalogs/splunk/splunk-prod";
    fs.write(
        format!("{snapshot}/meta.json"),
        read("snapshot/splunk-prod/meta.json"),
    );
    fs.write(
        format!("{snapshot}/macros.json"),
        read("snapshot/splunk-prod/macros.json"),
    );
    opentide_workspace::splunk_macros::workspace(&fs, Path::new("/ws"), |tenant, error| {
        panic!("{tenant}: {error}")
    })
    .unwrap()
}

fn level(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        _ => "other",
    }
}

#[test]
fn the_specs_resolution_cases_hold() {
    let workspace = spec_workspace("");
    let cases: serde_json::Value = serde_json::from_str(&read("resolution.json")).unwrap();
    // The spec's catalogue rows are the bundled catalogue's.
    for (name, arities) in cases["catalogue"].as_object().unwrap() {
        let arities: Vec<usize> = arities
            .as_array()
            .unwrap()
            .iter()
            .map(|a| usize::try_from(a.as_u64().unwrap()).unwrap())
            .collect();
        assert_eq!(catalogue(name), arities, "{name}");
    }
    let cases = cases["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 17);
    for case in cases {
        let name = case["case"].as_str().unwrap();
        let tenant_name = case["tenant"].as_str().unwrap();
        let search = case["search"].as_str().unwrap();
        let tenant = workspace.tenant(tenant_name).unwrap();
        let named = vec![tenant_name.to_owned()];
        let found: Vec<(String, String)> = search_findings(search, &workspace, Some(&named))
            .into_iter()
            .map(|f| (f.code.to_owned(), level(f.severity).to_owned()))
            .collect();
        let expected: Vec<(String, String)> = case["codes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|pair| {
                (
                    pair[0].as_str().unwrap().to_owned(),
                    pair[1].as_str().unwrap().to_owned(),
                )
            })
            .collect();
        assert_eq!(found, expected, "{name}");
        if let Some(expanded) = case["expanded"].as_str() {
            assert_eq!(
                expand(search, &workspace, tenant, &catalogue).text,
                expanded,
                "{name}"
            );
        }
    }
}

/// A macro that breaks the search where it is called: a stray `|`, a `(`
/// never closed, a fragment of its own; each reported at the call, naming
/// the macros, and nothing when it fits.
#[test]
fn an_expansion_that_breaks_the_search_is_reported_at_the_call() {
    let extra = "[[macros]]\nname = \"corp_piped\"\ndefinition = \"index=a |\"\ntenants = [\"splunk-prod\"]\n\n[[macros]]\nname = \"corp_open\"\ndefinition = \"(index=a\"\ntenants = [\"splunk-prod\"]\n\n[[macros]]\nname = \"corp_outer\"\ndefinition = \"`corp_open` x=1\"\ntenants = [\"splunk-prod\"]\n";
    let workspace = spec_workspace(extra);
    let prod = vec!["splunk-prod".to_owned()];
    let one = |search: &str| search_findings(search, &workspace, Some(&prod));
    let piped = one("`corp_piped` | stats count");
    assert_eq!(piped.len(), 1, "{piped:?}");
    assert_eq!(piped[0].code, "splunk_macro_expansion");
    assert_eq!(piped[0].span, 0..12);
    assert!(
        piped[0]
            .message
            .contains("`corp_piped` expanded on tenant 'splunk-prod'")
            && piped[0].message.contains("spl_parse_error"),
        "{}",
        piped[0].message
    );
    let nested = one("index=b `corp_outer` | head 1");
    assert_eq!(nested.len(), 1, "{nested:?}");
    assert_eq!(nested[0].span, 8..20);
    assert!(
        nested[0].message.contains("`corp_outer` → `corp_open`"),
        "{}",
        nested[0].message
    );
    // At the end of the search, the stray pipe is a warning alone.
    assert!(one("index=b | search `corp_piped`").is_empty());
    // The search's own error stays the engine's, not the macro's.
    assert!(one("`corp_windows_process` | stats count by").is_empty());
    // A search with no call has nothing to say.
    assert!(one("index=a | head 1").is_empty());
}

/// ESCU's searches as Splunk runs them (checked on Splunk 10.6 with ESCU
/// built from splunk/security_content): a quoted argument glued to `.*` in
/// `drop_dm_object_name`'s `rename`, and a macro that expands to `IN`'s list.
#[test]
fn escu_shaped_macros_expand_without_findings() {
    let extra = "[[macros]]\nname = \"drop_dm_object_name\"\nargs = [\"object\"]\ndefinition = \"rename $object$.* AS *\"\nsharing = \"global\"\ntenants = [\"splunk-prod\"]\n\n[[macros]]\nname = \"non_public_ip_blocks\"\ndefinition = '( \"10.0.0.0/8\", \"192.168.0.0/16\" )'\nsharing = \"global\"\ntenants = [\"splunk-prod\"]\n";
    let workspace = spec_workspace(extra);
    let prod = vec!["splunk-prod".to_owned()];
    for search in [
        "| tstats count from datamodel=Web.Web by Web.dest | `drop_dm_object_name(\"Web\")`",
        "| tstats count from datamodel=Endpoint.Processes by Processes.dest | `drop_dm_object_name(Processes)`",
        "| tstats count from datamodel=Network_Traffic.All_Traffic where NOT (All_Traffic.dest_ip IN `non_public_ip_blocks`) by All_Traffic.dest",
        "index=a | where dest IN `non_public_ip_blocks`",
    ] {
        let found = search_findings(search, &workspace, Some(&prod));
        assert!(found.is_empty(), "{search}: {found:?}");
    }
}

struct Host {
    files: MemoryWorkspace,
    macros: Arc<MacroWorkspace>,
}

impl WorkspaceHost for Host {
    fn document(&self, uri: &str) -> Option<String> {
        self.files.document(uri)
    }
    fn documents(&self) -> Vec<(String, String)> {
        self.files.documents()
    }
    fn splunk_macros(&self) -> Option<Arc<MacroWorkspace>> {
        Some(Arc::clone(&self.macros))
    }
}

const RULE: &str = "name: r\nconfigurations:\n  splunk:\n    query: |\n      `corp_process_by_user(alice)` | `corp_no_such`\n";

fn host() -> Host {
    Host {
        files: MemoryWorkspace { files: Vec::new() },
        macros: Arc::new(spec_workspace("")),
    }
}

#[test]
fn a_rules_calls_are_findings_of_its_query_per_tenant() {
    let host = host();
    let response = analyze(
        &host,
        AnalyzeRequest {
            uri: "objects/r.yaml".into(),
            language: LanguageId::TideYaml,
            text: RULE.into(),
        },
    );
    let found: Vec<(&str, u32, &str)> = response
        .diagnostics
        .iter()
        .filter(|d| d.code.starts_with("splunk_macro_"))
        .map(|d| (d.code.as_str(), d.range.start.line, level(d.severity)))
        .collect();
    assert_eq!(
        found,
        [
            ("splunk_macro_arity", 4, "error"),
            ("splunk_macro_unknown", 4, "error"),
            // On splunk-es, which has no snapshot: no `corp_process_by_user`
            // of one argument anywhere, so not the arity's code.
            ("splunk_macro_unknown", 4, "warning"),
            ("splunk_macro_unknown", 4, "warning"),
        ]
    );
    // Placed at the call in the file.
    let arity = &response
        .diagnostics
        .iter()
        .find(|d| d.code == "splunk_macro_arity")
        .unwrap()
        .range;
    assert_eq!((arity.start.character, arity.end.character), (6, 35));
    // Limited to a tenant by the block's `tenants`.
    let only_es = RULE
        .replace("  splunk:\n", "  splunk:\n    tenants: [splunk-es]\n")
        .replace("(alice)", "(alice, cmd.exe)");
    let response = analyze(
        &host,
        AnalyzeRequest {
            uri: "objects/r.yaml".into(),
            language: LanguageId::TideYaml,
            text: only_es,
        },
    );
    let codes: Vec<&str> = response
        .diagnostics
        .iter()
        .filter(|d| d.code.starts_with("splunk_macro_"))
        .map(|d| d.code.as_str())
        .collect();
    assert_eq!(codes, ["splunk_macro_not_deployed", "splunk_macro_unknown"]);
    // Without the host's macros, the calls stay opaque.
    let none = analyze(
        &MemoryWorkspace { files: Vec::new() },
        AnalyzeRequest {
            uri: "objects/r.yaml".into(),
            language: LanguageId::TideYaml,
            text: RULE.into(),
        },
    );
    assert!(
        !none
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with("splunk_macro_"))
    );
}

#[test]
fn hover_shows_the_definition_and_expansion_and_completion_offers_names() {
    let host = host();
    let rule = "name: r\nconfigurations:\n  splunk:\n    tenants: [splunk-prod]\n    query: '`corp_process_by_user(a, b)` | head 1'\n";
    let at = rule.find("corp_process").unwrap() + 2;
    let md = hover(&host, LanguageId::TideYaml, rule, at).unwrap();
    assert!(md.contains("corp_process_by_user(user, process)"), "{md}");
    assert!(
        md.contains("app 'search' (app), from .opentide/configurations/platforms/splunk.toml"),
        "{md}"
    );
    assert!(md.contains("user=\"a\" process_name=\"b\""), "{md}");
    let typing =
        "name: r\nconfigurations:\n  splunk:\n    tenants: [splunk-prod]\n    query: '`corp_'\n";
    let at = typing.find("`corp_").unwrap() + 6;
    let items = completions(&host, LanguageId::TideYaml, typing, at);
    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    for expected in [
        "corp_process_by_user(user, process)",
        "corp_windows_process",
        "corp_lookback(days)",
        "drop_dm_object_name(object)",
    ] {
        assert!(labels.contains(&expected), "{expected}: {labels:?}");
    }
    let item = items
        .iter()
        .find(|i| i.label == "corp_lookback(days)")
        .unwrap();
    assert_eq!(item.insert_text.as_deref(), Some("corp_lookback"));
    assert_eq!(item.detail.as_deref(), Some("corp_lookback(1) (app)"));
}
