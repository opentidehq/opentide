//! Configuration TOML: the host checks, the engine places, and the schemas
//! the caller passes give hover and completion.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{
    AnalyzeRequest, ConfigIssue, ConfigurationSchemas, LanguageId, MemoryWorkspace, SchemasError,
    Severity, analyze, configuration_completions, configuration_hover, place_configuration_issues,
};
use std::path::PathBuf;

const SHARING: &str = "/w/.opentide/configurations/sharing.toml";

fn schemas() -> ConfigurationSchemas {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/config/schemas");
    let mut router = None;
    let mut schemas = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("crates/testdata/config/schemas") {
        let path = entry.expect("entry").path();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(&path).expect("schema");
        if name == "configurations.router.json" {
            router = Some(text);
        } else {
            schemas.push((name, text));
        }
    }
    ConfigurationSchemas::parse(&router.expect("the router"), &schemas).expect("schemas")
}

fn issue(code: &str, path: &[&str], severity: Severity, message: &str) -> ConfigIssue {
    ConfigIssue {
        code: code.into(),
        field_path: path.iter().map(|s| s.to_string()).collect(),
        severity,
        message: message.into(),
    }
}

fn line_text(text: &str, line: u32) -> &str {
    text.lines().nth(line as usize).unwrap_or("")
}

#[test]
#[expect(
    clippy::cast_possible_truncation,
    reason = "positions in a test document of a few lines"
)]
fn each_finding_is_placed_on_its_key() {
    let text = "# Sharing\n[[misp]]\nname = \"misp-internal\"\ndistribution = \"this-community\"\n\n[[misp]]\nname = \"misp-lab\"\nmax_tlp = \"white\"\n";
    let found = place_configuration_issues(
        text,
        vec![
            issue(
                "unknown_key",
                &["misp", "0", "distribution"],
                Severity::Error,
                "unknown key",
            ),
            issue(
                "max_tlp_unknown",
                &["misp", "1", "max_tlp"],
                Severity::Error,
                "not a tlp",
            ),
            issue(
                "missing_field",
                &["misp", "1", "url"],
                Severity::Error,
                "missing required field",
            ),
            issue(
                "missing_field",
                &["misp", "1", "api_key"],
                Severity::Error,
                "[[misp]] block 'misp-lab' is missing api_key.",
            ),
            issue(
                "sharing_directory",
                &[],
                Severity::Error,
                "configurations/sharing/ is not a sharing configuration.",
            ),
        ],
    );
    assert_eq!(found.len(), 5);

    let unknown = &found[0];
    assert_eq!(unknown.code, "unknown_key");
    assert_eq!(unknown.range.start.line, 3);
    assert_eq!(
        &line_text(text, 3)
            [unknown.range.start.character as usize..unknown.range.end.character as usize],
        "distribution"
    );
    assert_eq!(unknown.message, "unknown key");
    assert_eq!(
        unknown.field_path.as_deref(),
        Some(&["misp".to_string(), "0".into(), "distribution".into()][..])
    );

    assert_eq!(found[1].range.start.line, 7);
    assert_eq!(found[1].severity, Severity::Error);

    // A key the block lacks: the block's header, and the message names it.
    let missing = &found[2];
    assert_eq!(missing.range.start.line, 5, "{missing:?}");
    assert_eq!(missing.message, "misp[1].url: missing required field");

    // A message that names the key is left as it is.
    assert_eq!(found[3].range.start.line, 5);
    assert_eq!(
        found[3].message,
        "[[misp]] block 'misp-lab' is missing api_key."
    );

    // About the whole file: its first line.
    let directory = &found[4];
    assert_eq!(directory.range.start.line, 0);
    assert_eq!(directory.range.end.character, "# Sharing".len() as u32);
    assert_eq!(directory.field_path, None);
}

#[test]
fn a_parse_error_is_placed_where_toml_breaks() {
    let text = "[promotion]\nenabled = \n";
    let found = place_configuration_issues(
        text,
        vec![issue(
            "config_parse",
            &[],
            Severity::Error,
            "Not valid TOML: expected `=`.",
        )],
    );
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, "config_parse");
    assert_eq!(found[0].range.start.line, 1, "{:?}", found[0]);
}

/// The engine reports nothing on a configuration buffer by itself: the
/// host's checks are the findings (UC-2.6, #821).
#[test]
fn analyze_leaves_configuration_findings_to_the_host() {
    let host = MemoryWorkspace {
        files: vec![(SHARING.into(), "[[misp]]\ndistribution = 1\n".into())],
    };
    let response = analyze(
        &host,
        AnalyzeRequest {
            uri: SHARING.into(),
            language: LanguageId::Config,
            text: "[[misp]]\ndistribution = 1\n".into(),
        },
    );
    assert!(response.diagnostics.is_empty());
    assert!(
        response.tokens.is_empty(),
        "configuration TOML has no tokens"
    );
}

fn labels(schemas: &ConfigurationSchemas, path: &str, text: &str) -> Vec<String> {
    configuration_completions(schemas, path, text, text.len())
        .into_iter()
        .map(|item| item.label)
        .collect()
}

#[test]
fn completion_offers_the_schema_keys_and_values() {
    let schemas = schemas();
    assert_eq!(
        labels(&schemas, SHARING, "[[misp]]\nname = \"a\"\nmax_tlp = "),
        [
            "\"clear\"",
            "\"green\"",
            "\"amber\"",
            "\"amber+strict\"",
            "\"red\""
        ]
    );
    // Inside the quotes, the bare names.
    assert!(labels(&schemas, SHARING, "[[misp]]\nmax_tlp = \"").contains(&"clear".to_string()));

    let keys = labels(&schemas, SHARING, "[[misp]]\nname = \"a\"\n");
    for key in [
        "enabled",
        "url",
        "api_key",
        "max_tlp",
        "object_types",
        "verify_ssl",
    ] {
        assert!(keys.contains(&key.to_string()), "{key} in {keys:?}");
    }
    assert!(!keys.contains(&"name".to_string()), "name is already set");
    assert!(!keys.contains(&"distribution".to_string()));

    assert_eq!(labels(&schemas, SHARING, "[["), ["misp"]);
    assert_eq!(
        labels(&schemas, SHARING, "[[misp]]\nenabled = "),
        ["true", "false"]
    );
    assert_eq!(
        labels(&schemas, SHARING, "[[misp]]\nobject_types = [\"threat\", "),
        ["\"threat\"", "\"objective\"", "\"rule\""]
    );
}

#[test]
fn hover_shows_the_schema_and_never_the_value() {
    let schemas = schemas();
    let text = "[[misp]]\napi_key = \"literal-secret\"\nmax_tlp = \"red\"\n";
    let hover = configuration_hover(&schemas, SHARING, text, text.find("api_key").unwrap() + 2)
        .expect("hover");
    assert!(hover.contains("Api Key"), "{hover}");
    assert!(hover.contains("${NAME}"), "{hover}");
    assert!(!hover.contains("literal-secret"), "{hover}");

    let on_value =
        configuration_hover(&schemas, SHARING, text, text.find("literal").unwrap()).expect("hover");
    assert!(!on_value.contains("literal-secret"), "{on_value}");

    let tlp =
        configuration_hover(&schemas, SHARING, text, text.find("max_tlp").unwrap()).expect("hover");
    assert!(tlp.contains("`\"amber+strict\"`"), "{tlp}");
    assert!(!tlp.contains("white"), "{tlp}");

    let header = configuration_hover(&schemas, SHARING, text, 3).expect("header hover");
    assert!(header.contains("MISP instances"), "{header}");
}

/// #1946: multi-byte text before, around and inside the cursor gives the
/// hover and the completions ASCII text gives.
#[test]
fn multi_byte_text_around_the_cursor_reads_the_same_schema() {
    let schemas = schemas();
    let path = "/w/é😀/.opentide/configurations/sharing.toml";
    let text = "# é😀\n[[misp]]\nname = \"é😀\" # 😀\napi_key = \"😀\"\nmax_tlp = ";
    assert_eq!(
        labels(&schemas, path, text),
        [
            "\"clear\"",
            "\"green\"",
            "\"amber\"",
            "\"amber+strict\"",
            "\"red\""
        ]
    );
    let keys = labels(&schemas, path, "# é😀\n[[misp]]\nname = \"é😀\" # 😀\n");
    assert!(keys.contains(&"url".to_string()), "{keys:?}");
    assert!(!keys.contains(&"name".to_string()), "name is already set");

    let on_key = text.find("api_key").unwrap() + 2;
    let hover = configuration_hover(&schemas, path, text, on_key).expect("hover");
    assert!(hover.contains("Api Key"), "{hover}");
    // Inside the `😀` of the value: the key's schema, never the value.
    let inside = text.find("😀\"\nmax").unwrap() + 1;
    let hover = configuration_hover(&schemas, path, text, inside).expect("hover");
    assert!(
        hover.contains("Api Key") && !hover.contains('😀'),
        "{hover}"
    );
    // Every offset, on a boundary or not, answers without a panic.
    for offset in 0..=text.len() {
        let _ = configuration_hover(&schemas, path, text, offset);
        let _ = configuration_completions(&schemas, path, text, offset);
    }
}

#[test]
fn files_route_through_the_router() {
    let schemas = schemas();
    // A third-party platform file falls back to the generic platform schema.
    let acme = "/w/.opentide/configurations/platforms/acme.toml";
    let text = "[platform]\nenabled = ";
    assert_eq!(labels(&schemas, acme, text), ["true", "false"]);
    // A file without a schema gets nothing.
    let resources = "/w/.opentide/configurations/resources.toml";
    assert!(labels(&schemas, resources, "[").is_empty());
    assert!(configuration_hover(&schemas, resources, "[x]\n", 1).is_none());
    // Without schemas, nothing either.
    let none = ConfigurationSchemas::default();
    assert!(labels(&none, SHARING, "[[").is_empty());
    assert!(configuration_hover(&none, SHARING, "[[misp]]\n", 3).is_none());
}

#[test]
fn schemas_that_are_not_json_or_lack_the_router_s_files_are_refused() {
    let err = ConfigurationSchemas::parse("{", &[]).unwrap_err();
    assert!(matches!(err, SchemasError::Router(_)), "{err}");
    assert!(err.to_string().starts_with("configurations.router.json: "));
    let err = ConfigurationSchemas::parse("{}", &[]).unwrap_err();
    assert!(matches!(err, SchemasError::NoFiles), "{err}");
    assert_eq!(
        err.to_string(),
        "configurations.router.json: no `files` table"
    );
    let err = ConfigurationSchemas::parse(r#"{"files": {}}"#, &[("a.json".into(), "[".into())])
        .unwrap_err();
    assert!(
        matches!(&err, SchemasError::Document { name, .. } if name == "a.json"),
        "{err}"
    );
    assert!(err.to_string().starts_with("a.json: "), "{err}");
    let schemas = schemas();
    assert_eq!(labels(&schemas, SHARING, "[["), ["misp"]);
}

/// Placing many findings converts them through one line table, not by a
/// scan of the file from its start each (a work count, not a wall clock).
#[test]
fn many_findings_are_placed_through_one_table() {
    let n = 500;
    let mut text = String::new();
    for i in 0..n {
        text.push_str("[[misp]]\nname = \"m");
        text.push_str(&i.to_string());
        text.push_str("\"\nmax_tlp = \"white\"\n");
    }
    let issues = (0..n)
        .map(|i| {
            let index = i.to_string();
            issue(
                "max_tlp_unknown",
                &["misp", &index, "max_tlp"],
                Severity::Error,
                "not a tlp",
            )
        })
        .collect();
    let before = opentide_core::scans_from_the_start();
    let found = place_configuration_issues(&text, issues);
    assert_eq!(
        opentide_core::scans_from_the_start(),
        before,
        "a finding was converted by a scan"
    );
    assert_eq!(found.len(), n);
    assert_eq!(
        found[n - 1].range.start.line,
        u32::try_from(3 * n - 1).unwrap()
    );
}
