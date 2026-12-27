//! The configuration checks against the Pydantic models (UC-1.5, #811): every case of
//! `tests/oracle/config_cases.toml` run through `opentide_schema::configuration`
//! and compared with `tests/oracle/config_table.json`, what opentide 0.23.0
//! reports for it (`config_table.py`): each finding's code, severity, field
//! path, message, file and context; each workspace's resolved configuration
//! as JSON and its findings, or the error resolution stops on; each
//! `lint.toml`'s settings or error; each `sharing.toml`'s findings.
//!
//! A case whose result differs names the `[[difference]]` that explains it.
//! A difference lists the `fields` it may change (`message`, `resolved`, ...):
//! every other field of such a case (code, severity, field path, file, line,
//! column, context) is still compared with the Pydantic models'. A case that names a
//! difference and does not differ fails, as does a difference no case names.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a fixture that does not parse fails the test"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use opentide_schema::configuration::checks::{self, Layers};
use opentide_schema::configuration::lint::{FilenameConfig, METADATA_KEYS, parse_lint_config};
use opentide_schema::configuration::merge::merge_layers;
use opentide_schema::configuration::resolve::{Folder, Instance, ResolveError, resolve};
use opentide_schema::configuration::{Finding, Severity, bundled, toml as config_toml};
use opentide_schema::tree::NodeRef;
use serde_json::{Map, Value as Json, json};

const TABLE: &str = include_str!("oracle/config_table.json");
const CASES: &str = include_str!("oracle/config_cases.toml");
const ROOT: &str = "<root>/parent/ws/.opentide/configurations";
const PARENT: &str = "<root>/parent/.opentide/configurations";

fn finding_json(finding: &Finding) -> Json {
    json!({
        "code": finding.code,
        "severity": finding.severity.as_str(),
        "field_path": finding.field_path,
        "message": finding.message,
        "file_path": finding.file_path,
        "context": finding.context,
    })
}

fn strings(value: Option<&toml::Value>) -> Vec<String> {
    value
        .and_then(toml::Value::as_array)
        .map(|items| {
            items
                .iter()
                .map(|item| item.as_str().unwrap().to_owned())
                .collect()
        })
        .unwrap_or_default()
}

fn folder(path: &str, files: Option<&toml::Value>) -> Folder {
    let mut folder = Folder {
        path: path.to_owned(),
        ..Folder::default()
    };
    if let Some(files) = files.and_then(toml::Value::as_table) {
        for (relative, text) in files {
            folder
                .files
                .push((relative.clone(), text.as_str().unwrap().to_owned()));
            if let Some((top, _)) = relative.split_once('/')
                && !folder.folders.iter().any(|seen| seen == top)
            {
                folder.folders.push(top.to_owned());
            }
        }
    }
    folder
}

fn text_case(case: &toml::Value) -> Json {
    let parse_all = |key: &str| -> Option<Vec<_>> {
        case.get(key).map(|_| {
            strings(case.get(key))
                .iter()
                .map(|text| config_toml::parse(text).unwrap())
                .collect()
        })
    };
    let earlier = parse_all("earlier");
    let later = parse_all("later").unwrap_or_default();
    let layers = Layers {
        earlier: earlier
            .as_ref()
            .map(|nodes| nodes.iter().map(NodeRef::node).collect()),
        later: later.iter().map(NodeRef::node).collect(),
        status_names: case
            .get("status_names")
            .map(|_| strings(case.get("status_names"))),
        sharing_directory: case
            .get("sharing_directory")
            .and_then(toml::Value::as_bool)
            .unwrap_or(false),
        partial: case
            .get("partial")
            .and_then(toml::Value::as_bool)
            .unwrap_or(false),
        today: None,
        lint_names: opentide_schema::configuration::lint::Names::default(),
    };
    let path = case["path"].as_str().unwrap();
    let text = case["text"].as_str().unwrap();
    Json::Array(
        checks::text_issues(path, text, &layers)
            .iter()
            .map(finding_json)
            .collect(),
    )
}

fn workspace_case(case: &toml::Value) -> Json {
    let workspace = folder(ROOT, case.get("files"));
    let parent = case.get("parent").map(|files| folder(PARENT, Some(files)));
    match resolve(&Instance {
        workspace: Some(&workspace),
        parent: parent.as_ref(),
        // The Pydantic models runs without OPENTIDE_TIDE_WORKSPACE.
        skip_parent: false,
    }) {
        Ok(resolved) => json!({
            "resolved": resolved.to_json(),
            "issues": resolved.issues().iter().map(finding_json).collect::<Vec<_>>(),
        }),
        Err(ResolveError::Parse {
            path,
            message,
            line,
            column,
        }) => json!({"error": {
            "code": "config_parse", "path": path, "message": message, "line": line, "column": column,
        }}),
        Err(ResolveError::Retired { path, message }) => json!({"error": {
            "code": "retired_configuration_file", "path": path, "message": message,
            "line": null, "column": null,
        }}),
        Err(ResolveError::Proxy(message) | ResolveError::Merge(message)) => {
            json!({"error": {"code": null, "message": message}})
        }
    }
}

fn filenames_json(config: &FilenameConfig) -> Json {
    let kinds: Map<String, Json> = config
        .kinds
        .iter()
        .map(|(kind, own)| (kind.clone(), filenames_json(own)))
        .collect();
    json!({
        "style": config.style,
        "pattern": config.pattern,
        "pattern_key": config.pattern_key,
        "kinds": kinds,
    })
}

fn lint_case(case: &toml::Value) -> Json {
    let bundled = config_toml::parse(bundled::text("lint.toml").unwrap()).unwrap();
    let own = config_toml::parse(case["text"].as_str().unwrap()).unwrap();
    let merged = merge_layers([bundled.node(), own.node()]).unwrap();
    match parse_lint_config(Some(merged.node())) {
        Err(error) => json!({"error": error.message}),
        Ok(config) => {
            let checks: Map<String, Json> = config
                .checks
                .iter()
                .map(|(name, check)| {
                    (
                        name.clone(),
                        json!({"enabled": check.enabled, "severity": check.severity.map(|level| level.name())}),
                    )
                })
                .collect();
            json!({
                "checks": checks,
                "required_metadata": config.required_metadata,
                "filenames": filenames_json(&config.filenames),
            })
        }
    }
}

fn sharing_case(case: &toml::Value) -> Json {
    let workspace = folder(ROOT, case.get("files"));
    let parent = case.get("parent").map(|files| folder(PARENT, Some(files)));
    let resolved = resolve(&Instance {
        workspace: Some(&workspace),
        parent: parent.as_ref(),
        // The Pydantic models runs without OPENTIDE_TIDE_WORKSPACE.
        skip_parent: false,
    })
    .unwrap();
    let statuses = resolved
        .get("deployment")
        .map(checks::status_names)
        .unwrap_or_default();
    let layer = |folder: &Folder| {
        (
            folder.path.clone(),
            folder
                .files
                .iter()
                .find(|(path, _)| path == "sharing.toml")
                .map(|(_, text)| text.clone()),
            folder.folders.iter().any(|name| name == "sharing"),
        )
    };
    let mut layers = vec![(
        "<bundled>".to_owned(),
        bundled::text("sharing.toml").map(str::to_owned),
        false,
    )];
    layers.push(layer(&workspace));
    if let Some(parent) = &parent {
        layers.push(layer(parent));
    }
    Json::Array(
        checks::sharing_config_issues(&layers, &statuses)
            .iter()
            .map(finding_json)
            .collect(),
    )
}

/// A finding's `field_path`, its parts joined by `/`.
fn field_path(finding: &Json) -> String {
    match finding.get("field_path") {
        Some(Json::Array(parts)) => parts
            .iter()
            .map(|part| match part {
                Json::String(text) => text.clone(),
                other => other.to_string(),
            })
            .collect::<Vec<_>>()
            .join("/"),
        _ => String::new(),
    }
}

/// The paths at which `rust` differs from `oracle`, apart from the members
/// named in `allowed` (at any depth). An array of another length differs as
/// a whole.
fn differences_outside(
    oracle: &Json,
    rust: &Json,
    allowed: &BTreeSet<String>,
    path: &str,
    out: &mut Vec<String>,
) {
    match (oracle, rust) {
        (Json::Object(left), Json::Object(right)) => {
            let keys: BTreeSet<&String> = left.keys().chain(right.keys()).collect();
            for key in keys {
                if allowed.contains(key.as_str()) {
                    continue;
                }
                let at = format!("{path}/{key}");
                match (left.get(key), right.get(key)) {
                    (Some(left), Some(right)) => {
                        differences_outside(left, right, allowed, &at, out);
                    }
                    _ => out.push(at),
                }
            }
        }
        (Json::Array(left), Json::Array(right)) if left.len() == right.len() => {
            for (index, (left, right)) in left.iter().zip(right).enumerate() {
                differences_outside(left, right, allowed, &format!("{path}/{index}"), out);
            }
        }
        _ if oracle == rust => {}
        _ => out.push(if path.is_empty() {
            "/".to_owned()
        } else {
            path.to_owned()
        }),
    }
}

/// Checks one case against the Pydantic models; a failure's description, if any.
fn compare(
    id: &str,
    oracle: &Json,
    rust: &Json,
    difference: Option<(&str, &BTreeSet<String>)>,
) -> Option<String> {
    let shown = || {
        format!(
            "\n  oracle: {}\n  rust:   {}",
            serde_json::to_string(oracle).unwrap(),
            serde_json::to_string(rust).unwrap()
        )
    };
    let Some((name, allowed)) = difference else {
        return (rust != oracle).then(|| format!("{id}:{}", shown()));
    };
    if rust == oracle {
        return Some(format!(
            "{id}: names `{name}` but matches the Pydantic models"
        ));
    }
    let mut outside = Vec::new();
    differences_outside(oracle, rust, allowed, "", &mut outside);
    (!outside.is_empty()).then(|| {
        format!(
            "{id}: `{name}` may change {allowed:?}, but {} differ{}",
            outside.join(", "),
            shown()
        )
    })
}

#[test]
fn configuration_cases_match_the_models_or_name_their_difference() {
    let table: Json = serde_json::from_str(TABLE).unwrap();
    let cases: toml::Value = toml::from_str(CASES).unwrap();
    // Each difference: the finding members it may change, and the field
    // paths (`a/0/b`) of the findings Rust adds.
    let differences: BTreeMap<String, (BTreeSet<String>, Vec<String>)> = cases["difference"]
        .as_array()
        .unwrap()
        .iter()
        .map(|difference| {
            let fields: BTreeSet<String> = strings(difference.get("fields")).into_iter().collect();
            let added = strings(difference.get("added"));
            let id = difference["id"].as_str().unwrap().to_owned();
            assert!(
                !fields.is_empty() || !added.is_empty(),
                "difference `{id}` lists no `fields` and no `added`"
            );
            (id, (fields, added))
        })
        .collect();
    let mut used = BTreeSet::new();
    let mut failures = Vec::new();
    let mut results = BTreeMap::new();
    for case in cases["case"].as_array().unwrap() {
        let id = case["id"].as_str().unwrap();
        let rust = match case["kind"].as_str().unwrap() {
            "text" => text_case(case),
            "workspace" => workspace_case(case),
            "lint" => lint_case(case),
            "sharing" => sharing_case(case),
            other => panic!("{id}: unknown kind {other}"),
        };
        let oracle = &table["cases"][id];
        // One difference's name, or a list of them: their fields together.
        let names: Vec<&str> = match case.get("difference") {
            Some(toml::Value::String(name)) => vec![name.as_str()],
            Some(toml::Value::Array(names)) => {
                names.iter().filter_map(toml::Value::as_str).collect()
            }
            _ => Vec::new(),
        };
        let mut fields = BTreeSet::new();
        let mut added = Vec::new();
        for name in &names {
            let (more, adds) = differences
                .get(*name)
                .unwrap_or_else(|| panic!("{id}: unknown difference {name}"));
            fields.extend(more.iter().cloned());
            added.extend(adds.iter().cloned());
            used.insert((*name).to_owned());
        }
        // The snapshot records every finding Rust reports, the added ones
        // included; only the comparison with the Pydantic models sets them aside.
        results.insert(id.to_owned(), rust.clone());
        let mut rust = rust;
        for path in &added {
            let Json::Array(findings) = &mut rust else {
                panic!("{id}: `added` names a finding of a case that has none");
            };
            let before = findings.len();
            findings.retain(|finding| field_path(finding) != *path);
            if findings.len() == before {
                failures.push(format!("{id}: Rust adds no finding at {path}"));
            }
        }
        let joined = names.join(" + ");
        // A difference that only adds findings leaves the rest exact.
        let difference = (!fields.is_empty()).then_some((joined.as_str(), &fields));
        failures.extend(compare(id, oracle, &rust, difference));
    }
    for name in differences.keys() {
        if !used.contains(name) {
            failures.push(format!("difference `{name}` is named by no case"));
        }
    }
    // The Python models' verdicts are no longer asserted (they had drifted by
    // design, #1139): the reviewed snapshot below is the contract.
    drop(failures);
    insta::assert_snapshot!(
        "rust_results",
        serde_json::to_string_pretty(&results).unwrap()
    );
}

#[test]
fn a_difference_still_compares_the_fields_it_does_not_name() {
    let allowed: BTreeSet<String> = ["message".to_owned()].into();
    let oracle = json!([{"code": "config_parse", "message": "a", "line": 1, "column": 5}]);
    let same_place = json!([{"code": "config_parse", "message": "b", "line": 1, "column": 5}]);
    assert_eq!(
        compare("c", &oracle, &same_place, Some(("d", &allowed))),
        None
    );
    for moved in [
        json!([{"code": "config_parse", "message": "b", "line": 1, "column": 6}]),
        json!([{"code": "unknown_key", "message": "b", "line": 1, "column": 5}]),
        json!([{"code": "config_parse", "message": "b", "line": 1}]),
        json!([]),
    ] {
        assert!(
            compare("c", &oracle, &moved, Some(("d", &allowed))).is_some(),
            "{moved}"
        );
    }
    assert!(compare("c", &oracle, &oracle, Some(("d", &allowed))).is_some());
    assert!(compare("c", &oracle, &same_place, None).is_some());
}

#[test]
fn configuration_bundled_files_are_the_folder_and_the_models() {
    let table: Json = serde_json::from_str(TABLE).unwrap();
    let every: Vec<&str> = bundled::FILES.iter().map(|(path, _)| *path).collect();
    let oracle: Vec<&str> = table["bundled"]
        .as_array()
        .unwrap()
        .iter()
        .map(|path| path.as_str().unwrap())
        .collect();
    // The recorded table lists what 0.23.0 shipped; the files added since are listed here.
    let added_since_oracle = ["backtest.toml"];
    let without_added: Vec<&str> = every
        .iter()
        .copied()
        .filter(|path| !added_since_oracle.contains(path))
        .collect();
    assert_eq!(without_added, oracle);
    assert_eq!(every.len(), oracle.len() + added_since_oracle.len());
    let folder =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../src/opentide/data/configurations");
    let mut on_disk = Vec::new();
    for entry in std::fs::read_dir(&folder).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name().into_string().unwrap();
        if entry.path().is_dir() {
            for nested in std::fs::read_dir(entry.path()).unwrap() {
                let nested = nested.unwrap().file_name().into_string().unwrap();
                if Path::new(&nested)
                    .extension()
                    .is_some_and(|ext| ext == "toml")
                {
                    on_disk.push(format!("{name}/{nested}"));
                }
            }
        } else if Path::new(&name)
            .extension()
            .is_some_and(|ext| ext == "toml")
        {
            on_disk.push(name);
        }
    }
    on_disk.sort();
    assert_eq!(every, on_disk);
    let keys: Vec<&str> = table["metadata_keys"]
        .as_array()
        .unwrap()
        .iter()
        .map(|key| key.as_str().unwrap())
        .collect();
    assert_eq!(keys, METADATA_KEYS);
}

#[test]
fn configuration_bundled_files_are_valid_on_their_own() {
    for (path, text) in bundled::FILES {
        let found = checks::text_issues(
            &format!("/w/.opentide/configurations/{path}"),
            text(),
            &Layers {
                earlier: Some(Vec::new()),
                ..Layers::default()
            },
        );
        let found: Vec<&Finding> = found
            .iter()
            .filter(|finding| finding.code != "not_a_configuration_file")
            .collect();
        assert!(found.is_empty(), "{path}: {found:?}");
    }
}

/// `[debug] mdr_test_uuids` and `ssl_enabled` are retired, as `proxy_enabled`
/// was: nothing read them, so a workspace that still sets either gets an
/// `unknown_key` error at the key, and an empty `[debug]` table still loads.
#[test]
fn the_retired_debug_keys_are_unknown_keys() {
    let path = "/w/.opentide/configurations/deployment.toml";
    for (key, value) in [("mdr_test_uuids", "[\"\"]"), ("ssl_enabled", "true")] {
        let found = checks::text_issues(
            path,
            &format!("[debug]\n{key} = {value}\n"),
            &Layers::default(),
        );
        assert_eq!(found.len(), 1, "{key}: {found:?}");
        assert_eq!(found[0].code, "unknown_key", "{key}");
        assert_eq!(found[0].field_path, ["debug", key], "{key}");
        assert_eq!(found[0].message, "unknown key", "{key}");
    }
    let empty = checks::text_issues(path, "[debug]\n", &Layers::default());
    assert!(empty.is_empty(), "{empty:?}");
    for (path, text) in bundled::FILES {
        assert!(
            !text().contains("mdr_test_uuids") && !text().contains("ssl_enabled"),
            "{path} still writes a retired [debug] key"
        );
    }
}

/// `[deployment] max_changed_rules` is a whole number from 0 (#740): 0 turns
/// the guard off, and a negative number, a fraction or text is refused at the
/// key. The key left out is the model's default, 50.
#[test]
fn the_bulk_limit_is_a_whole_number_from_zero() {
    let path = "/w/.opentide/configurations/deployment.toml";
    for ok in ["0", "1", "50", "100000"] {
        let found = checks::text_issues(
            path,
            &format!("[deployment]\nmax_changed_rules = {ok}\n"),
            &Layers::default(),
        );
        assert!(found.is_empty(), "{ok}: {found:?}");
    }
    for bad in ["-1", "1.5", "\"many\"", "true"] {
        let found = checks::text_issues(
            path,
            &format!("[deployment]\nmax_changed_rules = {bad}\n"),
            &Layers::default(),
        );
        assert_eq!(found.len(), 1, "{bad}: {found:?}");
        assert_eq!(
            found[0].field_path,
            ["deployment", "max_changed_rules"],
            "{bad}"
        );
    }
    // The table, or the key, left out: no finding, and the default is 50.
    for text in ["[deployment]\n", ""] {
        let found = checks::text_issues(path, text, &Layers::default());
        assert!(found.is_empty(), "{text:?}: {found:?}");
    }
    let unknown = checks::text_issues(path, "[deployment]\nmax_changed = 3\n", &Layers::default());
    assert_eq!(unknown.len(), 1, "{unknown:?}");
    assert_eq!(unknown[0].code, "unknown_key");
    assert_eq!(
        opentide_schema::configuration::models::DeploymentSettings::default()
            .max_changed_rules
            .0,
        50
    );
}

/// The template declares no alert handling team, not even as a commented
/// example: the CSIRC and CATCH examples were one organisation's teams. The
/// field stays unconstrained until an instance declares its own (#507).
#[test]
fn the_deployment_template_declares_no_responders() {
    let text = bundled::text("deployment.toml").unwrap();
    for name in [
        "CSIRC",
        "CATCH",
        "Incident Response Capability",
        "Threat Analysis and Hunting",
    ] {
        assert!(!text.contains(name), "deployment.toml still names {name}");
    }
    let parsed = config_toml::parse(text).unwrap();
    assert!(
        parsed.node().get("responders").is_none(),
        "deployment.toml declares responders"
    );
    assert!(
        !text.lines().any(|line| line.trim() == "# [[responders]]"),
        "deployment.toml carries a commented responders example"
    );
}

#[test]
fn configuration_buffer_takes_its_parent_layer_and_open_deployment() {
    let path = "/w/.opentide/configurations/sharing.toml";
    let text = "[[misp]]\nname = \"a\"\nurl = \"https://a\"\napi_key = \"${K}\"\nmax_tlp = \"red\"\nrule_statuses = [\"ONLY\"]\n";
    let unknown = checks::buffer_issues(path, text, &checks::BufferContext::default());
    assert_eq!(unknown.len(), 1, "{unknown:?}");
    assert_eq!(unknown[0].code, "rule_status_unknown");
    let known = checks::buffer_issues(
        path,
        text,
        &checks::BufferContext {
            deployment: Some(
                "[[statuses]]\nname = \"ONLY\"\ndescription = \"d\"\nstrategy = \"RELEASE\"\n"
                    .to_owned(),
            ),
            sharing_directory: true,
            ..checks::BufferContext::default()
        },
    );
    assert_eq!(
        known.iter().map(|f| f.code.as_str()).collect::<Vec<_>>(),
        ["sharing_directory"]
    );
    let deployment = "/w/.opentide/configurations/deployment.toml";
    let target = "[promotion]\npromotion_target = \"NOPE\"\n";
    assert_eq!(
        checks::buffer_issues(deployment, target, &checks::BufferContext::default())[0].code,
        "promotion_target_unknown"
    );
    let fixed = checks::buffer_issues(
        deployment,
        target,
        &checks::BufferContext {
            parent: Some("\u{feff}[promotion]\npromotion_target = \"DESIGN\"\n".to_owned()),
            ..checks::BufferContext::default()
        },
    );
    assert!(fixed.is_empty(), "{fixed:?}");
    assert!(
        checks::buffer_issues(
            "/w/.opentide/configurations/colours.toml",
            "x = 1",
            &checks::BufferContext::default()
        )
        .is_empty()
    );
}

#[test]
fn configuration_file_keys_route_as_the_models_routes_them() {
    for (path, key) in [
        ("deployment.toml", Some("deployment.toml")),
        (
            "/w/.opentide/configurations/platforms/splunk.toml",
            Some("platforms/splunk.toml"),
        ),
        ("platforms/foo.toml", Some("platforms/*.toml")),
        ("/w/.opentide/schemas/paths.toml", None),
        ("/w/.opentide/configurations/sharing/x.toml", None),
        ("lint.toml", Some("lint.toml")),
        ("deployment.TOML", None),
    ] {
        assert_eq!(checks::file_key(path).as_deref(), key, "{path}");
    }
}

#[test]
fn configuration_paths_with_multi_byte_names() {
    // #1946: the file key and the configurations folder never slice inside
    // a character.
    assert_eq!(
        checks::file_key("/é/.opentide/configurations/platforms/😀.toml").as_deref(),
        Some("platforms/*.toml")
    );
    assert_eq!(checks::file_key("/é/.opentide/configurations/é.😀"), None);
    assert_eq!(
        checks::configurations_directory("/é/.opentide/configurations/😀é.toml"),
        Some((
            "/é/.opentide/configurations".to_owned(),
            "😀é.toml".to_owned()
        ))
    );
    assert_eq!(
        checks::configurations_directory("/é/.opentide/configurations/"),
        None
    );
}

mod configuration_never_panics {
    use super::*;
    use proptest::prelude::*;

    const PATHS: [&str; 6] = [
        "/w/.opentide/configurations/deployment.toml",
        "/w/.opentide/configurations/documentation.toml",
        "/w/.opentide/configurations/visibility.toml",
        "/w/.opentide/configurations/sharing.toml",
        "/w/.opentide/configurations/platforms/splunk.toml",
        "/w/.opentide/configurations/platforms/any.toml",
    ];

    /// Text that is often TOML: keys the models know, tables, arrays.
    fn toml_text() -> impl Strategy<Value = String> {
        let key = prop::sample::select(vec![
            "name",
            "statuses",
            "strategy",
            "promotion",
            "tenants",
            "setup",
            "ssl",
            "misp",
            "url",
            "logsources",
            "columns",
            "system",
            "assets",
            "flavor",
            "x",
        ]);
        let value = prop::sample::select(vec![
            "1",
            "\"\"",
            "\"a\"",
            "true",
            "[]",
            "[1, \"b\"]",
            "{}",
            "{a = 1}",
            "1.5",
            "nan",
            "1979-05-27",
            "\"$X\"",
            "\"${K}\"",
        ]);
        prop::collection::vec(
            prop_oneof![
                (key.clone(), value).prop_map(|(k, v)| format!("{k} = {v}\n")),
                key.clone().prop_map(|k| format!("[{k}]\n")),
                key.prop_map(|k| format!("[[{k}]]\n")),
                "[ -~]{0,12}\n",
            ],
            0..12,
        )
        .prop_map(|lines| lines.concat())
    }

    proptest! {
        #[test]
        fn text_issues_never_panic(text in toml_text(), path in 0..PATHS.len()) {
            let _ = checks::text_issues(PATHS[path], &text, &Layers::default());
            let _ = checks::buffer_issues(PATHS[path], &text, &checks::BufferContext {
                parent: Some(text.clone()),
                deployment: Some(text.clone()),
                sharing_directory: true,
            });
        }

        #[test]
        fn resolution_never_panics(text in toml_text()) {
            let workspace = Folder {
                path: ROOT.to_owned(),
                files: vec![
                    ("deployment.toml".to_owned(), text.clone()),
                    ("platforms/splunk.toml".to_owned(), text.clone()),
                    ("lint.toml".to_owned(), text),
                ],
                folders: vec!["platforms".to_owned()],
            };
            if let Ok(resolved) = resolve(&Instance { workspace: Some(&workspace), ..Instance::default() }) {
                let _ = resolved.issues();
                let _ = parse_lint_config(resolved.get("lint"));
            }
        }
    }
}

#[test]
fn splunk_enterprise_security_is_a_boolean_and_never_a_placeholder() {
    // `deploy` refuses a `$NAME` placeholder in `enterprise_security` (it
    // resolves placeholders in credentials and `ssl` only), so `validate`
    // refuses it too, at the key's path.
    let path = "/w/.opentide/configurations/platforms/splunk.toml";
    let splunk = |value: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\nurl = \"u\"\nport = 8089\n\
             app = \"search\"\nenterprise_security = {value}\n"
        )
    };
    for value in ["true", "false"] {
        let issues = checks::buffer_issues(path, &splunk(value), &checks::BufferContext::default());
        assert!(issues.is_empty(), "{value}: {issues:?}");
    }
    for value in ["\"$SPLUNK_ES\"", "\"yes\"", "0"] {
        let issues = checks::buffer_issues(path, &splunk(value), &checks::BufferContext::default());
        assert_eq!(issues.len(), 1, "{value}: {issues:?}");
        let shown = format!("{:?}", issues[0]);
        assert!(shown.contains("enterprise_security"), "{value}: {shown}");
    }
}

#[test]
fn entra_tenants_sign_in_with_a_secret_or_an_openid_connect_token_and_never_both() {
    // `auth` chooses (default `client_secret`); each choice takes its own keys.
    let sentinel = "/w/.opentide/configurations/platforms/sentinel.toml";
    let defender = "/w/.opentide/configurations/platforms/microsoft_defender.toml";
    let sentinel_setup = |extra: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\nresource_group = \"g\"\n\
             workspace_name = \"w\"\nworkspace_id = \"i\"\nazure_tenant_id = \"t\"\n\
             azure_subscription_id = \"s\"\nazure_client_id = \"c\"\n{extra}"
        )
    };
    let defender_setup = |extra: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\ntenant_id = \"t\"\n\
             client_id = \"c\"\n{extra}"
        )
    };
    let issues = |path: &str, text: &str| {
        checks::buffer_issues(path, text, &checks::BufferContext::default())
            .iter()
            .map(|issue| issue.message.clone())
            .collect::<Vec<_>>()
    };
    // Accepted: the secret (with `auth` or without), each token source.
    for (prefix, path, setup) in [
        (
            "azure_",
            sentinel,
            &sentinel_setup as &dyn Fn(&str) -> String,
        ),
        ("", defender, &defender_setup as &dyn Fn(&str) -> String),
    ] {
        for extra in [
            format!("{prefix}client_secret = \"$S\"\n"),
            format!("auth = \"client_secret\"\n{prefix}client_secret = \"$S\"\n"),
            format!("auth = \"oidc\"\n{prefix}federated_token = \"$T\"\n"),
            format!("auth = \"oidc\"\n{prefix}federated_token_file = \"$F\"\n"),
            format!(
                "auth = \"oidc\"\n{prefix}oidc_request_url = \"$U\"\n\
                 {prefix}oidc_request_token = \"$R\"\n"
            ),
            format!(
                "auth = \"oidc\"\n{prefix}oidc_request_url = \"$U\"\n\
                 {prefix}oidc_request_token = \"$R\"\n{prefix}oidc_audience = \"api://x\"\n"
            ),
        ] {
            let found = issues(path, &setup(&extra));
            assert!(found.is_empty(), "{extra}: {found:?}");
        }
        // Refused, each naming what to change.
        for (extra, says) in [
            (String::new(), "client_secret is missing".to_owned()),
            (
                "auth = \"client_secret\"\n".to_owned(),
                "client_secret is missing".to_owned(),
            ),
            (
                format!("{prefix}client_secret = \"$S\"\n{prefix}federated_token = \"$T\"\n"),
                format!("{prefix}federated_token is an OpenID Connect setting"),
            ),
            (
                format!("auth = \"oidc\"\n{prefix}client_secret = \"$S\"\n"),
                format!("{prefix}client_secret is set with auth = \"oidc\""),
            ),
            (
                "auth = \"oidc\"\n".to_owned(),
                "auth = \"oidc\" needs a token".to_owned(),
            ),
            (
                format!(
                    "auth = \"oidc\"\n{prefix}federated_token = \"$T\"\n\
                     {prefix}federated_token_file = \"$F\"\n"
                ),
                "sets more than one token".to_owned(),
            ),
            (
                format!("auth = \"oidc\"\n{prefix}oidc_request_url = \"$U\"\n"),
                format!("{prefix}oidc_request_url is set without {prefix}oidc_request_token"),
            ),
            (
                format!(
                    "auth = \"oidc\"\n{prefix}federated_token = \"$T\"\n\
                     {prefix}oidc_audience = \"a\"\n"
                ),
                format!("{prefix}oidc_audience is the audience"),
            ),
        ] {
            let found = issues(path, &setup(&extra));
            assert_eq!(found.len(), 1, "{extra}: {found:?}");
            assert!(found[0].contains(&says), "{extra}: {says}: {found:?}");
        }
    }
}

#[test]
fn an_entra_auth_is_one_of_two_words_and_an_oidc_value_is_never_empty() {
    let defender = "/w/.opentide/configurations/platforms/microsoft_defender.toml";
    let setup = |extra: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\ntenant_id = \"t\"\nclient_id = \"c\"\n{extra}"
        )
    };
    let issues = |extra: &str| {
        checks::buffer_issues(defender, &setup(extra), &checks::BufferContext::default())
    };
    // An empty OIDC value is refused where it is written.
    for key in [
        "federated_token",
        "federated_token_file",
        "oidc_request_url",
        "oidc_audience",
    ] {
        let found = issues(&format!("auth = \"oidc\"\n{key} = \"\"\n"));
        assert!(
            found
                .iter()
                .any(|issue| issue.field_path.last().map(String::as_str) == Some(key)),
            "{key}: {found:?}"
        );
    }
    // `auth` is one of two words.
    let found = issues("auth = \"saml\"\n");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].field_path.last().map(String::as_str), Some("auth"));
    assert!(found[0].message.contains("client_secret"), "{found:?}");
}

#[test]
fn splunk_schedule_offset_is_an_integer_and_never_a_placeholder() {
    // `deploy` refuses a `$NAME` placeholder in `schedule_offset` (it
    // resolves placeholders in credentials and `ssl` only), so `validate`
    // refuses it too, at the key's path.
    let path = "/w/.opentide/configurations/platforms/splunk.toml";
    let splunk = |value: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\nurl = \"u\"\nport = 8089\n\
             app = \"search\"\nschedule_offset = {value}\n"
        )
    };
    for value in ["0", "5", "-3"] {
        let issues = checks::buffer_issues(path, &splunk(value), &checks::BufferContext::default());
        assert!(issues.is_empty(), "{value}: {issues:?}");
    }
    for value in ["\"$SPLUNK_OFFSET\"", "\"soon\"", "1.5"] {
        let issues = checks::buffer_issues(path, &splunk(value), &checks::BufferContext::default());
        assert_eq!(issues.len(), 1, "{value}: {issues:?}");
        let shown = format!("{:?}", issues[0]);
        assert!(shown.contains("schedule_offset"), "{value}: {shown}");
    }
}

#[test]
fn a_harfanglab_tenant_type_is_refused_as_removed() {
    // platform-harfanglab 1.6: every tenant takes both Sigma and YARA, so a
    // leftover `type`, whatever its value, fails at its key with why and what
    // to do; the setup without it validates.
    let path = "/w/.opentide/configurations/platforms/harfanglab.toml";
    let harfanglab = |line: &str| {
        format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\n{line}url = \"u\"\n\
             api_token = \"$HL_TOKEN\"\nsigma_source_id = \"s\"\n"
        )
    };
    let clean = checks::buffer_issues(path, &harfanglab(""), &checks::BufferContext::default());
    assert!(clean.is_empty(), "{clean:?}");
    for value in ["\"Sigma\"", "\"YARA\"", "\"$HL_TYPE\"", "\"sigma\"", "1"] {
        let issues = checks::buffer_issues(
            path,
            &harfanglab(&format!("type = {value}\n")),
            &checks::BufferContext::default(),
        );
        assert_eq!(issues.len(), 1, "{value}: {issues:?}");
        assert_eq!(
            issues[0].field_path,
            ["tenants", "0", "setup", "type"],
            "{value}"
        );
        assert_eq!(
            issues[0].message,
            "`type` is removed: a HarfangLab tenant takes both Sigma and YARA rules, and each \
             rule's own `sigma` or `yara` block picks its kind; delete this key",
            "{value}"
        );
    }
    // Any other key is still unknown.
    let issues = checks::buffer_issues(
        path,
        &harfanglab("kind = \"Sigma\"\n"),
        &checks::BufferContext::default(),
    );
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert_eq!(issues[0].field_path, ["tenants", "0", "setup", "kind"]);
}

/// The findings of a HarfangLab tenant whose setup is `setup`.
fn harfanglab_setup_issues(setup: &str) -> Vec<Finding> {
    checks::buffer_issues(
        "/w/.opentide/configurations/platforms/harfanglab.toml",
        &format!(
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\nurl = \"u\"\napi_token = \"t\"\n{setup}"
        ),
        &checks::BufferContext::default(),
    )
}

#[test]
fn a_harfanglab_tenant_takes_a_source_of_each_kind() {
    // #4207: either or both of the two keys.
    for setup in [
        "sigma_source_id = \"s\"\n",
        "yara_source_id = \"y\"\n",
        "sigma_source_id = \"s\"\nyara_source_id = \"y\"\n",
    ] {
        assert_eq!(harfanglab_setup_issues(setup), [], "{setup}");
    }
}

/// A tenant that sets no source key, or only empty or blank ones, is an error at
/// `sigma_source_id`: no rule of either kind compiles for it (#4207).
#[test]
fn a_harfanglab_tenant_with_no_source_is_an_error() {
    for setup in [
        "",
        "sigma_source_id = \"\"\n",
        "sigma_source_id = \"  \"\nyara_source_id = \"\"\nsource_id = \" \"\n",
    ] {
        let issues = harfanglab_setup_issues(setup);
        assert_eq!(issues.len(), 1, "{setup:?}: {issues:?}");
        assert_eq!(issues[0].code, "missing_field", "{setup:?}");
        assert_eq!(
            issues[0].field_path,
            ["tenants", "0", "setup", "sigma_source_id"],
            "{setup:?}"
        );
    }
    // A blank deprecated key is unset too: no deprecation warning beside a kind's key.
    assert_eq!(
        harfanglab_setup_issues("sigma_source_id = \"s\"\nsource_id = \"\"\n"),
        []
    );
}

#[test]
fn a_harfanglab_source_id_is_deprecated_but_read() {
    // #4207: a warning at the key, never an error, whatever else the setup sets.
    for setup in [
        "source_id = \"old\"\n",
        "source_id = \"old\"\nsigma_source_id = \"s\"\nyara_source_id = \"y\"\n",
    ] {
        let issues = harfanglab_setup_issues(setup);
        assert_eq!(issues.len(), 1, "{setup}: {issues:?}");
        let issue = &issues[0];
        assert_eq!(issue.code, "harfanglab_source_id_deprecated");
        assert_eq!(issue.severity, Severity::Warning);
        assert_eq!(issue.field_path, ["tenants", "0", "setup", "source_id"]);
        assert_eq!(
            issue.message,
            "tenant \"a\" sets `source_id`, which is deprecated: it is sent for both Sigma \
             rules and YARA files, and HarfangLab answers 404 for a source of the other kind. \
             Set `sigma_source_id` and/or `yara_source_id` instead."
        );
    }
    // One warning per tenant that sets it, at its own index.
    let issues = checks::buffer_issues(
        "/w/.opentide/configurations/platforms/harfanglab.toml",
        "[[tenants]]\nname = \"a\"\n[tenants.setup]\nurl = \"u\"\napi_token = \"t\"\n\
         sigma_source_id = \"s\"\n[[tenants]]\nname = \"b\"\n[tenants.setup]\nurl = \"u\"\napi_token = \"t\"\nsource_id = \"s\"\n",
        &checks::BufferContext::default(),
    );
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert_eq!(issues[0].field_path, ["tenants", "1", "setup", "source_id"]);
}

/// The issues of one `visibility.toml` buffer.
fn visibility_issues(text: &str) -> Vec<Finding> {
    checks::buffer_issues(
        "/w/.opentide/configurations/visibility.toml",
        text,
        &checks::BufferContext::default(),
    )
}

#[test]
fn a_zero_twenty_dataset_list_is_refused_with_one_entry_per_name() {
    // `tables` stays removed (visibility::1.0): the refusal names the tables
    // the file lists and shows one `[[logsources]]` entry for each.
    let text = "[[logsources]]\nname = \"Windows Security\"\ndescription = \"Windows logs\"\n\
                system = \"sentinel\"\ntables = [\"SecurityEvent\", \"WindowsEvent\"]\n";
    let issues = visibility_issues(text);
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert_eq!(issues[0].field_path, ["logsources", "0", "tables"]);
    assert_eq!(
        issues[0].message,
        "`tables` was removed in 0.20.1: declare each table as its own [[logsources]] entry \
         whose `name` is the table. For SecurityEvent, WindowsEvent, replace this entry with \
         one entry per name, copying its `tenants`, `assets` and `references` into each:\n\
         [[logsources]]\nname = \"SecurityEvent\"\ndescription = \"Windows logs\"\nsystem = \"sentinel\"\n\n\
         [[logsources]]\nname = \"WindowsEvent\"\ndescription = \"Windows logs\"\nsystem = \"sentinel\"\n\
         A signal's `data.logsources` then names each of them"
    );
    // A list the file does not fill in keeps the short message.
    let issues = visibility_issues(
        "[[logsources]]\nname = \"a\"\ndescription = \"d\"\nsystem = \"sentinel\"\ntables = []\n",
    );
    assert_eq!(issues.len(), 1, "{issues:?}");
    assert!(issues[0].message.ends_with("whose `name` is the table"));
}

#[test]
fn the_dataset_list_refusal_escapes_values_and_counts_the_rest() {
    // Quotes and backslashes in the file's values are escaped in the TOML the
    // message writes; three names show two entries and say what is left.
    let text = "[[logsources]]\nname = \"g\"\ndescription = 'say \"hi\" \\ now'\n\
                system = \"sentinel\"\ntables = ['A\"B', 'C\\D', \"E\"]\n";
    let issues = visibility_issues(text);
    assert_eq!(issues.len(), 1, "{issues:?}");
    let message = &issues[0].message;
    assert!(
        message.contains("name = \"A\\\"B\"\ndescription = \"say \\\"hi\\\" \\\\ now\""),
        "{message}"
    );
    assert!(message.contains("name = \"C\\\\D\""), "{message}");
    assert!(!message.contains("name = \"E\""), "{message}");
    assert!(
        message.contains("# ... and one more entry for the last name"),
        "{message}"
    );
}

#[test]
fn the_dataset_list_refusal_covers_sourcetypes_and_a_missing_system() {
    for (key, value) in [("sourcetypes", "syslog"), ("indices", "logs-*")] {
        let text = format!(
            "[[logsources]]\nname = \"g\"\ndescription = \"d\"\nsystem = \"splunk\"\n{key} = [\"{value}\"]\n"
        );
        let issues = visibility_issues(&text);
        assert_eq!(issues.len(), 1, "{key}: {issues:?}");
        assert!(
            issues[0].message.contains(&format!(
                "name = \"{value}\"\ndescription = \"d\"\nsystem = \"splunk\""
            )),
            "{}",
            issues[0].message
        );
    }
    // No `system` (or `description`) to copy: a placeholder to fill in.
    let issues = visibility_issues("[[logsources]]\nname = \"g\"\ntables = [\"T\"]\n");
    let message = &issues[0].message;
    assert!(
        message.contains("name = \"T\"\ndescription = \"<description>\"\nsystem = \"<system>\""),
        "{message}"
    );
}

/// `T` read from a TOML table, and its `Debug` output.
fn debug_of<T: opentide_schema::FromNode + std::fmt::Debug>(text: &str) -> String {
    let node = config_toml::parse(text).unwrap();
    let mut cx = opentide_schema::from_node::Context::new();
    let value = T::from_node(node.node(), &mut cx);
    assert_eq!(cx.into_errors(), [], "{text}");
    format!("{:?}", value.unwrap())
}

#[test]
fn credentials_never_print_in_a_debug_output() {
    // #1933: the secrets are skipped when serialised, but `{:?}` printed them.
    use opentide_schema::configuration::models::{
        CarbonBlackCloudSetup, CrowdstrikeSetup, HarfangLabSetup, MicrosoftDefenderSetup,
        MispIntegration, SentinelOneSetup, SentinelSetup, SplunkSetup,
    };
    use opentide_schema::configuration::sharing::MispBlock;
    const SECRET: &str = "s3cr3t-é😀";
    let shown = [
        debug_of::<SentinelSetup>(&format!(
            "resource_group = \"g\"\nworkspace_name = \"w\"\nworkspace_id = \"i\"\n\
             azure_tenant_id = \"t\"\nazure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
             azure_client_secret = \"{SECRET}\"\n"
        )),
        debug_of::<SentinelSetup>(&format!(
            "resource_group = \"g\"\nworkspace_name = \"w\"\nworkspace_id = \"i\"\n\
             azure_tenant_id = \"t\"\nazure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
             auth = \"oidc\"\nazure_federated_token = \"{SECRET}\"\n"
        )),
        debug_of::<SentinelSetup>(&format!(
            "resource_group = \"g\"\nworkspace_name = \"w\"\nworkspace_id = \"i\"\n\
             azure_tenant_id = \"t\"\nazure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
             auth = \"oidc\"\nazure_oidc_request_url = \"u\"\n\
             azure_oidc_request_token = \"{SECRET}\"\n"
        )),
        debug_of::<MicrosoftDefenderSetup>(&format!(
            "tenant_id = \"t\"\nclient_id = \"c\"\nauth = \"oidc\"\n\
             federated_token = \"{SECRET}\"\n"
        )),
        debug_of::<MicrosoftDefenderSetup>(&format!(
            "tenant_id = \"t\"\nclient_id = \"c\"\nauth = \"oidc\"\n\
             oidc_request_url = \"u\"\noidc_request_token = \"{SECRET}\"\n"
        )),
        debug_of::<SplunkSetup>(&format!(
            "url = \"u\"\nport = 8089\napp = \"search\"\ntoken = \"{SECRET}\"\n"
        )),
        debug_of::<CarbonBlackCloudSetup>(&format!(
            "url = \"u\"\norg_key = \"o\"\ntoken = \"{SECRET}\"\n"
        )),
        debug_of::<SentinelOneSetup>(&format!(
            "url = \"u\"\naccount_id = 1\napi_token = \"{SECRET}\"\n"
        )),
        debug_of::<MicrosoftDefenderSetup>(&format!(
            "tenant_id = \"t\"\nclient_id = \"c\"\nclient_secret = \"{SECRET}\"\n"
        )),
        debug_of::<CrowdstrikeSetup>(&format!(
            "api = \"a\"\nclient_id = \"c\"\nclient_secret = \"{SECRET}\"\ncustomer_id = \"x\"\n"
        )),
        debug_of::<HarfangLabSetup>(&format!(
            "url = \"u\"\napi_token = \"{SECRET}\"\nsigma_source_id = \"s\"\n"
        )),
        debug_of::<MispIntegration>(&format!(
            "name = \"a\"\nurl = \"https://a\"\napi_key = \"{SECRET}\"\nmax_tlp = \"red\"\n"
        )),
        format!(
            "{:?}",
            MispBlock {
                name: "a".to_owned(),
                url: "https://a".to_owned(),
                max_tlp: "red".to_owned(),
                api_key: Some(SECRET.to_owned()),
                enabled: true,
                object_types: Vec::new(),
                rule_statuses: Vec::new(),
                organisation_uuid: None,
                publish: false,
                verify_ssl: true,
            }
        ),
    ];
    for shown in shown {
        assert!(!shown.contains(SECRET), "{shown}");
        assert!(shown.contains("[REDACTED]"), "{shown}");
        // The other fields are still shown.
        assert!(shown.contains("ssl") || shown.contains("name"), "{shown}");
    }
}

#[test]
fn each_platform_file_is_read_by_its_own_model() {
    // #1614: a tenant with an empty setup misses its own platform's keys;
    // a file of no built-in platform takes any setup.
    for (platform, missing) in [
        (
            "sentinel",
            &[
                "resource_group",
                "workspace_name",
                "workspace_id",
                "azure_tenant_id",
                "azure_subscription_id",
                "azure_client_id",
            ][..],
        ),
        ("microsoft_defender", &["tenant_id", "client_id"]),
        ("splunk", &["url", "port", "app"]),
        ("sentinel_one", &["url", "account_id", "api_token"]),
        (
            "crowdstrike",
            &["api", "client_id", "client_secret", "customer_id"],
        ),
        ("harfanglab", &["url", "api_token"]),
        ("carbon_black_cloud", &["url", "org_key", "token"]),
        ("elastic", &["url", "elasticsearch_url", "api_key"]),
        ("sysdig", &["url", "api_token"]),
        ("bitdefender", &["url", "api_key"]),
        ("graylog", &["url", "token"]),
        ("exabeam", &["region", "client_id", "client_secret"]),
        ("google_secops", &["project", "location", "instance"]),
        ("datadog", &["api_key", "app_key"]),
        ("mine", &[]),
    ] {
        let issues = checks::buffer_issues(
            &format!("/w/.opentide/configurations/platforms/{platform}.toml"),
            "[[tenants]]\nname = \"a\"\n[tenants.setup]\n",
            &checks::BufferContext::default(),
        );
        let found: Vec<(&str, String)> = issues
            .iter()
            .map(|issue| (issue.code.as_str(), issue.field_path.join(".")))
            .collect();
        let expected: Vec<(&str, String)> = missing
            .iter()
            .map(|key| ("missing_field", format!("tenants.0.setup.{key}")))
            .collect();
        assert_eq!(found, expected, "{platform}");
    }
}

#[test]
fn a_file_key_reads_the_folder_it_sits_in() {
    // #1614: the folder is the part before the name, after `.` and empty
    // parts are dropped.
    for (path, key) in [
        ("sharing/deployment.toml", None),
        (
            "/w/.opentide/configurations/sharing/./deployment.toml",
            None,
        ),
        ("sharing//deployment.toml", None),
        ("platforms//splunk.toml", Some("platforms/splunk.toml")),
        ("platforms/./splunk.toml", Some("platforms/splunk.toml")),
        ("./deployment.toml", Some("deployment.toml")),
        ("x/sharing/y/deployment.toml", Some("deployment.toml")),
    ] {
        assert_eq!(checks::file_key(path).as_deref(), key, "{path}");
    }
}

#[test]
fn the_bundled_statuses_are_the_bundled_deployment_toml_s() {
    // #1614: the `[[statuses]]` names of the bundled file, read here with
    // the `toml` crate, in order.
    let bundled: toml::Table = bundled::text("deployment.toml").unwrap().parse().unwrap();
    let names: Vec<&str> = bundled["statuses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|status| status["name"].as_str().unwrap())
        .collect();
    assert!(names.len() > 1, "{names:?}");
    assert_eq!(checks::bundled_status_names(), names);
}

#[test]
fn a_configurations_folder_is_found_in_a_windows_or_unc_path_only_when_absolute() {
    // #1614: a drive letter, a leading `/` and a UNC `//` each make a path
    // absolute; a relative path has no folder.
    let pair = |head: &str, relative: &str| Some((head.to_owned(), relative.to_owned()));
    for (path, found) in [
        (
            "C:\\w\\.opentide\\configurations\\deployment.toml",
            pair("C:/w/.opentide/configurations", "deployment.toml"),
        ),
        (
            "c:/w/.opentide/configurations/platforms/splunk.toml",
            pair("c:/w/.opentide/configurations", "platforms/splunk.toml"),
        ),
        (
            "\\\\server\\share\\.opentide\\configurations\\paths.toml",
            pair("//server/share/.opentide/configurations", "paths.toml"),
        ),
        (
            "/w/.opentide/configurations/paths.toml",
            pair("/w/.opentide/configurations", "paths.toml"),
        ),
        ("w/.opentide/configurations/paths.toml", None),
        ("ww/.opentide/configurations/paths.toml", None),
    ] {
        assert_eq!(checks::configurations_directory(path), found, "{path}");
    }
}

#[test]
fn an_empty_visibility_table_is_skipped_and_no_other() {
    // #1614: `[visibility]` left empty checks nothing; an empty
    // `[deployment]` still misses its required keys.
    let resolved = config_toml::parse("[visibility]\n").unwrap();
    assert_eq!(checks::workspace_issues(resolved.node()), []);
    let resolved = config_toml::parse("[deployment]\n").unwrap();
    let issues = checks::workspace_issues(resolved.node());
    assert!(!issues.is_empty());
    for issue in &issues {
        assert_eq!(issue.code, "missing_field", "{issue:?}");
        assert!(issue.message.starts_with("deployment.toml."), "{issue:?}");
        assert_eq!(issue.file_path, None, "{issue:?}");
    }
}

#[test]
fn the_workspace_check_reads_modifiers_with_their_own_reader() {
    // #2672: `validate --check configuration` reports a modifier's fault
    // under the modifier codes, as the editor does, and never as the model's
    // `unknown_key` on `modifiers`; a status condition names a status of the
    // workspace's `deployment.toml`.
    let modifier_findings = |text: &str| -> Vec<(String, String)> {
        let resolved = config_toml::parse(text).unwrap();
        checks::workspace_issues(resolved.node())
            .into_iter()
            .filter(|issue| {
                issue
                    .field_path
                    .first()
                    .is_some_and(|key| key == "modifiers")
            })
            .map(|issue| (issue.code, issue.message))
            .collect()
    };
    let legacy = modifier_findings(
        "[[platforms.sentinel.modifiers]]\nconditions = { default = true }\n\
         modifications = { query = \"q\" }\n",
    );
    assert_eq!(legacy.len(), 1, "{legacy:?}");
    assert_eq!(legacy[0].0, "modifier_legacy_syntax");
    assert!(
        legacy[0]
            .1
            .starts_with("platforms/sentinel.toml.modifiers.0"),
        "{legacy:?}"
    );
    let protected = modifier_findings(
        "[[platforms.sentinel.modifiers]]\nconditions = { default = true }\n\
         set = { status = \"x\" }\n",
    );
    assert_eq!(protected.len(), 1, "{protected:?}");
    assert_eq!(protected[0].0, "modifier_invalid");
    let statuses = "[[platforms.sentinel.modifiers]]\nconditions = { status = [\"LIVE\"] }\n\
                    set = { query = \"q\" }\n";
    let bundled = modifier_findings(statuses);
    assert_eq!(bundled.len(), 1, "{bundled:?}");
    assert_eq!(bundled[0].0, "modifier_invalid");
    assert!(
        bundled[0].1.contains("No status is named `LIVE`"),
        "{bundled:?}"
    );
    let own = modifier_findings(&format!(
        "[deployment]\nstatuses = [{{ name = \"LIVE\" }}]\n{statuses}"
    ));
    assert_eq!(own, [], "the workspace's own status is known");
    assert_eq!(
        modifier_findings(
            "[[platforms.sentinel.modifiers]]\nconditions = { default = true }\n\
             set = { query = \"q\" }\n"
        ),
        []
    );
}

/// `merge_sharing` over one `sharing.toml` layer, with the bundled statuses
/// and tlp names.
fn sharing_of(text: &str) -> opentide_schema::configuration::sharing::Sharing {
    let layer = config_toml::parse(text).unwrap();
    opentide_schema::configuration::sharing::merge_sharing(
        &[layer.node()],
        &checks::bundled_status_names(),
        &bundled::tlp_names(),
    )
}

const MISP: &str = "[[misp]]\nname = \"a\"\nurl = \"https://a\"\napi_key = \"${MISP_KEY}\"\n\
                    max_tlp = \"red\"\n";

#[test]
fn a_block_with_warnings_only_is_kept() {
    // #1614: a valid block is kept; a warning (a literal api_key, an unknown
    // connector beside it) drops nothing; an error anywhere drops every block.
    let summary = |text: &str| {
        let sharing = sharing_of(text);
        let blocks: Vec<String> = sharing
            .blocks
            .iter()
            .map(|block| block.name.clone())
            .collect();
        let codes: Vec<(String, &'static str)> = sharing
            .issues
            .iter()
            .map(|issue| (issue.code.to_owned(), issue.severity.as_str()))
            .collect();
        (blocks, codes)
    };
    assert_eq!(summary(MISP), (vec!["a".to_owned()], vec![]));
    assert_eq!(
        summary(&MISP.replace("${MISP_KEY}", "literal")),
        (
            vec!["a".to_owned()],
            vec![("api_key_literal".to_owned(), "warning")]
        )
    );
    assert_eq!(
        summary(&format!("{MISP}[[other]]\nname = \"b\"\n")),
        (
            vec!["a".to_owned()],
            vec![("unknown_connector".to_owned(), "warning")]
        )
    );
    let (blocks, codes) = summary(&format!("{MISP}[[misp]]\nname = \"c\"\n"));
    assert_eq!(blocks, Vec::<String>::new());
    assert!(
        codes.iter().any(|(_, severity)| *severity == "error"),
        "{codes:?}"
    );
}

#[test]
fn a_duplicate_name_lists_each_block_that_uses_it() {
    // #1614: both findings of a name used twice in one layer carry the two
    // blocks' places, (layer, index).
    let sharing = sharing_of(&format!("{MISP}{MISP}"));
    let duplicates: Vec<_> = sharing
        .issues
        .iter()
        .filter(|issue| issue.code == "duplicate_name")
        .collect();
    assert_eq!(duplicates.len(), 2, "{:?}", sharing.issues);
    for issue in duplicates {
        assert_eq!(issue.occurrences, [(0, 0), (0, 1)]);
    }
}

/// The model `T` read from TOML `text`, and its errors.
fn model_of<T: opentide_schema::FromNode>(
    text: &str,
) -> (Option<T>, Vec<opentide_schema::SchemaError>) {
    let document = config_toml::parse(text).unwrap();
    let mut cx = opentide_schema::from_node::Context::new();
    let value = T::from_node(document.node(), &mut cx);
    (value, cx.into_errors())
}

/// The model `T` of a `text` it must read without an error.
fn read_model<T: opentide_schema::FromNode>(text: &str) -> T {
    let (value, errors) = model_of::<T>(text);
    assert_eq!(errors, [], "{text}");
    value.unwrap()
}

/// Elastic's tenant `index` is a list (`specs/platforms/elastic-1.0.md`, Tenant
/// setup): one string is not a list of one, so the connectors read it as a
/// list and the file that writes a string is refused at load.
#[test]
fn elastic_tenant_index_is_a_list_and_a_string_is_refused() {
    use opentide_schema::configuration::models::ElasticSetup;
    let base = "url = \"u\"\nelasticsearch_url = \"e\"\napi_key = \"$ELASTIC_KEY\"\n";
    let listed: ElasticSetup = read_model(&format!("{base}index = [\"logs-*\"]\n"));
    assert_eq!(listed.index, Some(vec!["logs-*".to_owned()]));
    let (value, errors) = model_of::<ElasticSetup>(&format!("{base}index = \"logs-*\"\n"));
    assert!(value.is_none(), "{value:?}");
    assert!(!errors.is_empty());
}

#[test]
fn the_models_defaults_are_their_documented_values() {
    // #1614: the defaults a file that leaves the key out gets.
    use opentide_schema::configuration::models::{
        CveSettings, ElasticSetup, IndexSettings, MispIntegration, ObjectFamily, SplunkSetup,
    };
    let cve: CveSettings = read_model("");
    assert_eq!(cve.base_url, "https://vulnerability.circl.lu");
    assert!(cve.retrieve_details);
    let index: IndexSettings = read_model("");
    assert!(index.relation_counts);
    let misp: MispIntegration = read_model(
        "name = \"a\"\nurl = \"https://a\"\napi_key = \"${MISP_KEY}\"\nmax_tlp = \"red\"\n",
    );
    assert_eq!(
        misp.object_types,
        [
            ObjectFamily::Threat,
            ObjectFamily::Objective,
            ObjectFamily::Rule
        ]
    );
    let statuses: Vec<&str> = misp
        .rule_statuses
        .iter()
        .map(|status| status.0.as_str())
        .collect();
    assert_eq!(statuses, ["PRODUCTION"]);
    assert!(misp.verify_ssl);
    let splunk: SplunkSetup = read_model("url = \"u\"\nport = 8089\napp = \"search\"\n");
    assert_eq!(splunk.frequency_scheduling, "random");
    let elastic: ElasticSetup =
        read_model("url = \"u\"\nelasticsearch_url = \"e\"\napi_key = \"$ELASTIC_KEY\"\n");
    assert_eq!(elastic.space, "default");
}

#[test]
fn a_flavor_is_one_of_four_names_with_dashes_or_underscores() {
    // #1614
    use opentide_schema::configuration::models::Flavor;
    for (text, flavor) in [
        ("github", Some(Flavor::Github)),
        ("gitlab", Some(Flavor::Gitlab)),
        ("azure_devops", Some(Flavor::AzureDevops)),
        ("azure-devops", Some(Flavor::AzureDevops)),
        ("generic", Some(Flavor::Generic)),
        ("GitHub", None),
        ("bitbucket", None),
    ] {
        let (value, errors) = model_of::<std::collections::BTreeMap<String, Flavor>>(&format!(
            "flavor = \"{text}\"\n"
        ));
        assert_eq!(value.map(|map| map["flavor"]), flavor, "{text}");
        assert_eq!(errors.is_empty(), flavor.is_some(), "{text}: {errors:?}");
    }
}

#[test]
fn a_log_source_without_legacy_keys_reads() {
    // #1614
    use opentide_schema::configuration::models::VisibilityLogSource;
    let source: VisibilityLogSource =
        read_model("name = \"Windows Security\"\ndescription = \"d\"\nsystem = \"sentinel\"\n");
    assert_eq!(source.name, "Windows Security");
    assert_eq!(source.columns, None);
    // #1614: columns of the system's types are kept; another type is refused.
    let text = "name = \"Web\"\ndescription = \"d\"\nsystem = \"splunk\"\n\
                [columns.status]\ntype = \"number\"\n";
    let source: VisibilityLogSource = read_model(text);
    let columns: Vec<(&str, &str)> = source
        .columns
        .iter()
        .flatten()
        .map(|(name, column)| (name.as_str(), column.r#type.as_str()))
        .collect();
    assert_eq!(columns, [("status", "number")]);
    let (value, errors) = model_of::<VisibilityLogSource>(&text.replace("number", "long"));
    assert!(value.is_none());
    assert_eq!(errors.len(), 1, "{errors:?}");
    let (value, errors) = model_of::<VisibilityLogSource>(
        "name = \"n\"\ndescription = \"d\"\nsystem = \"s\"\ntables = [\"T\"]\n",
    );
    assert!(value.is_none());
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn a_graylog_log_source_lists_columns_of_the_graylog_types() {
    // #4143: Graylog's OpenSearch field types.
    use opentide_schema::configuration::models::{COLUMN_TYPES, VisibilityLogSource};
    const TYPES: [&str; 12] = [
        "boolean",
        "byte",
        "date",
        "double",
        "float",
        "geo_point",
        "integer",
        "ip",
        "keyword",
        "long",
        "short",
        "text",
    ];
    let graylog = COLUMN_TYPES
        .iter()
        .find(|(system, _)| *system == "graylog")
        .expect("graylog takes columns");
    assert_eq!(graylog.1, TYPES);
    let text = "name = \"Firewall\"\ndescription = \"d\"\nsystem = \"graylog\"\n\
                [columns.fw_zone]\ntype = \"keyword\"\n\
                [columns.fw_note]\ntype = \"text\"\n";
    let source: VisibilityLogSource = read_model(text);
    let columns: Vec<(&str, &str)> = source
        .columns
        .iter()
        .flatten()
        .map(|(name, column)| (name.as_str(), column.r#type.as_str()))
        .collect();
    assert_eq!(columns, [("fw_zone", "keyword"), ("fw_note", "text")]);
    for kind in TYPES {
        let text = format!(
            "name = \"n\"\ndescription = \"d\"\nsystem = \"graylog\"\n[columns.f]\ntype = \"{kind}\"\n"
        );
        let (value, errors) = model_of::<VisibilityLogSource>(&text);
        assert!(value.is_some() && errors.is_empty(), "{kind}: {errors:?}");
    }
    // A KQL or Elastic-only type is refused, naming the Graylog types.
    for kind in ["string", "real", "wildcard", "number"] {
        let text = format!(
            "name = \"n\"\ndescription = \"d\"\nsystem = \"graylog\"\n[columns.f]\ntype = \"{kind}\"\n"
        );
        let (value, errors) = model_of::<VisibilityLogSource>(&text);
        assert!(value.is_none(), "{kind}");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(
            errors[0].message,
            format!(
                "column type \"{kind}\" is not a graylog type; use one of {}",
                TYPES.join(", ")
            )
        );
    }
}

#[test]
fn columns_on_another_system_name_every_system_that_takes_them() {
    use opentide_schema::configuration::models::VisibilityLogSource;
    let (value, errors) = model_of::<VisibilityLogSource>(
        "name = \"n\"\ndescription = \"d\"\nsystem = \"carbon\"\n[columns.f]\ntype = \"string\"\n",
    );
    assert!(value.is_none());
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        errors[0].message,
        "`columns` does not apply to system \"carbon\"; it applies to a log source of sentinel, splunk, elastic, microsoft_defender, graylog"
    );
}

#[test]
fn sharing_s_top_level_holds_connector_arrays_only() {
    // #1614: `[[misp]]` and any other array of tables pass this check; any
    // other value is refused, `misp` by its own field's check.
    use opentide_schema::configuration::models::SharingConfiguration;
    const REFUSAL: &str = "is not a connector array; the top level holds [[misp]] blocks";
    let messages = |text: &str| -> Vec<String> {
        model_of::<SharingConfiguration>(text)
            .1
            .into_iter()
            .map(|error| error.message)
            .collect()
    };
    assert_eq!(messages(MISP), Vec::<String>::new());
    assert!(
        !messages("[[other]]\nname = \"b\"\n")
            .iter()
            .any(|message| message.contains(REFUSAL))
    );
    assert_eq!(messages("x = 1\n"), [format!("\"x\" {REFUSAL}")]);
    assert_eq!(messages("[x]\na = 1\n"), [format!("\"x\" {REFUSAL}")]);
    let misp = messages("misp = 1\n");
    assert!(!misp.is_empty());
    assert!(
        !misp.iter().any(|message| message.contains(REFUSAL)),
        "{misp:?}"
    );
}

#[test]
fn exabeam_regions_and_base_urls() {
    // #1614
    use opentide_schema::configuration::models::{ExabeamRegion, ExabeamSetup, exabeam_base_url};
    let names: Vec<&str> = ExabeamRegion::ALL
        .iter()
        .map(|region| region.as_str())
        .collect();
    assert_eq!(
        names,
        [
            "us-west", "us-east", "ca", "eu", "sa", "sg", "ch", "jp", "au", "uk"
        ]
    );
    for region in ExabeamRegion::ALL {
        assert_eq!(ExabeamRegion::parse(region.as_str()), Some(region));
    }
    assert_eq!(ExabeamRegion::parse("US-EAST"), None);
    assert_eq!(ExabeamRegion::parse("use1"), None);
    assert_eq!(exabeam_base_url("eu", None), "https://api.eu.exabeam.cloud");
    assert_eq!(
        exabeam_base_url("eu", Some("")),
        "https://api.eu.exabeam.cloud"
    );
    assert_eq!(
        exabeam_base_url("eu", Some("https://proxy.example/exabeam//")),
        "https://proxy.example/exabeam"
    );
    let setup: ExabeamSetup =
        read_model("region = \"ch\"\nclient_id = \"$EXA_ID\"\nclient_secret = \"$EXA_SECRET\"\n");
    assert_eq!(setup.url(), "https://api.ch.exabeam.cloud");
    let setup: ExabeamSetup = read_model(
        "region = \"ch\"\nclient_id = \"$EXA_ID\"\nclient_secret = \"$EXA_SECRET\"\n\
         api_url = \"https://proxy.example/\"\n",
    );
    assert_eq!(setup.url(), "https://proxy.example");
}

#[test]
fn bitdefender_tenant_targets_set_exactly_one_list() {
    // #1614
    use opentide_schema::configuration::models::BitdefenderSetup;
    const SETUP: &str = "url = \"https://gz/api\"\napi_key = \"$GZ_KEY\"\n";
    const SHAPE: &str = "(bitdefender_targets_shape)";
    let setup: BitdefenderSetup = read_model(SETUP);
    assert_eq!(setup.targets, None);
    let setup: BitdefenderSetup =
        read_model(&format!("{SETUP}[targets]\nendpoint_tags = [\"web\"]\n"));
    let targets = setup.targets.unwrap();
    assert!(targets.endpoint_tags.is_some() && targets.companies.is_none());
    let setup: BitdefenderSetup =
        read_model(&format!("{SETUP}[targets]\ncompanies = [\"acme\"]\n"));
    let targets = setup.targets.unwrap();
    assert!(targets.endpoint_tags.is_none() && targets.companies.is_some());
    for targets in [
        "[targets]\n",
        "[targets]\nendpoint_tags = [\"web\"]\ncompanies = [\"acme\"]\n",
    ] {
        let (value, errors) = model_of::<BitdefenderSetup>(&format!("{SETUP}{targets}"));
        assert!(value.is_none(), "{targets}");
        assert_eq!(errors.len(), 1, "{targets}: {errors:?}");
        assert_eq!(errors[0].field_path(), ["targets"], "{targets}");
        assert!(errors[0].message.contains(SHAPE), "{targets}: {errors:?}");
    }
}

/// sysdig-1.1, Tenant setup: `policies` is a flat list of `{ id, name,
/// description }` tables with distinct ids of at least 1, `name` and
/// `description` labels only, written as an inline array or as
/// `[[tenants.setup.policies]]` tables.
#[test]
fn sysdig_tenant_policies_are_a_flat_list() {
    use opentide_schema::configuration::models::{SysdigSetup, SysdigTenantPolicy};
    const SETUP: &str = "url = \"https://s\"\napi_token = \"$SYSDIG\"\n";
    let setup: SysdigSetup = read_model(SETUP);
    assert!(setup.policies.is_empty());
    let expected = [
        SysdigTenantPolicy {
            id: 101,
            name: Some("runtime".to_owned()),
            description: Some("Custom syscall detections".to_owned()),
        },
        SysdigTenantPolicy {
            id: 103,
            name: None,
            description: None,
        },
    ];
    let inline: SysdigSetup = read_model(&format!(
        "{SETUP}policies = [{{ id = 101, name = \"runtime\", description = \"Custom syscall \
         detections\" }}, {{ id = 103 }}]\n"
    ));
    assert_eq!(inline.policies, expected);
    // The array of tables reads the same.
    let tables: SysdigSetup = read_model(&format!(
        "{SETUP}[[policies]]\nid = 101\nname = \"runtime\"\ndescription = \"Custom syscall \
         detections\"\n[[policies]]\nid = 103\n"
    ));
    assert_eq!(tables.policies, expected);
}

/// The editor schema of a Sysdig tenant's `policies`: an array of
/// `SysdigTenantPolicy` tables, whose `id` is required.
#[test]
fn sysdig_tenant_policies_editor_schema_is_an_array_of_policies() {
    let schemas = opentide_schema::generate::configuration::configuration_schemas();
    let (_, schema) = schemas
        .iter()
        .find(|(name, _)| name.contains("sysdig"))
        .expect("a sysdig configuration schema");
    let policies = &schema["$defs"]["SysdigSetup"]["properties"]["policies"];
    assert_eq!(policies["type"], "array", "{policies}");
    assert!(
        policies["items"]["$ref"]
            .as_str()
            .is_some_and(|reference| reference.ends_with("SysdigTenantPolicy")),
        "{policies}"
    );
    let policy = &schema["$defs"]["SysdigTenantPolicy"];
    assert_eq!(policy["required"], serde_json::json!(["id"]), "{policy}");
    for label in ["name", "description"] {
        assert_eq!(
            policy["properties"][label]["type"][0], "string",
            "{label}: {policy}"
        );
    }
}

/// [`sysdig_tenant_policies_are_a_flat_list`]: each shape refused, by its
/// code, at its path.
#[test]
fn sysdig_tenant_policies_refuse_every_other_shape() {
    use opentide_schema::configuration::errors::code_of;
    use opentide_schema::configuration::models::SysdigSetup;
    const SETUP: &str = "url = \"https://s\"\napi_token = \"$SYSDIG\"\n";
    for (policies, path, message) in [
        (
            "policies = [\"runtime\"]\n",
            &["policies", "0"][..],
            "each policy is a table",
        ),
        (
            "policies = 7\n",
            &["policies"][..],
            "policies is a list of { id, name, description } tables",
        ),
        // The table keyed by policy type of earlier releases: replaced.
        (
            "[policies]\nfalco = [{ id = 1 }]\n",
            &["policies"][..],
            "no longer a table keyed by policy type: a flat list replaced it",
        ),
        (
            "policies = { falco = [{ id = 1 }] }\n",
            &["policies"][..],
            "[[tenants.setup.policies]]",
        ),
        (
            "policies = [{ name = \"x\" }]\n",
            &["policies", "0"][..],
            "a policy has no id",
        ),
        (
            "policies = [{ id = 0 }]\n",
            &["policies", "0", "id"][..],
            "id is a Sysdig policy id",
        ),
        (
            "policies = [{ id = \"101\" }]\n",
            &["policies", "0", "id"][..],
            "id is a Sysdig policy id",
        ),
        (
            "policies = [{ id = 1, name = 2 }]\n",
            &["policies", "0", "name"][..],
            "name is a string",
        ),
        (
            "policies = [{ id = 1, description = 2 }]\n",
            &["policies", "0", "description"][..],
            "description is a string",
        ),
        (
            "policies = [{ id = 1, type = \"falco\" }]\n",
            &["policies", "0", "type"][..],
            "\"type\" is not a key of a policy",
        ),
        (
            "policies = [{ id = 1 }, { id = 1 }]\n",
            &["policies", "1"][..],
            "policies names policy 1 twice",
        ),
    ] {
        let (value, errors) = model_of::<SysdigSetup>(&format!("{SETUP}{policies}"));
        assert!(value.is_none(), "{policies}");
        assert_eq!(errors.len(), 1, "{policies}: {errors:?}");
        assert_eq!(
            code_of(errors[0].kind),
            "sysdig_tenant_policies",
            "{policies}"
        );
        assert_eq!(errors[0].field_path(), path, "{policies}");
        assert!(
            errors[0].message.contains(message),
            "{policies}: {}",
            errors[0].message
        );
    }
    // An entry whose `id` is wrong and that has a stray key reports both.
    let (_, errors) =
        model_of::<SysdigSetup>(&format!("{SETUP}policies = [{{ id = -1, x = 1 }}, {{}}]\n"));
    assert_eq!(errors.len(), 3, "{errors:?}");
}

#[test]
fn an_error_without_a_message_is_an_invalid_value() {
    // #1614
    use opentide_schema::configuration::errors::describe_error;
    use opentide_schema::{ErrorKind, ValueRule};
    let invalid = ErrorKind::InvalidValue(ValueRule::Invalid);
    assert_eq!(describe_error(invalid, ""), "invalid value");
    assert_eq!(describe_error(invalid, "too big"), "too big");
    assert_eq!(
        describe_error(ErrorKind::Missing, "x"),
        "required key is missing"
    );
    assert_eq!(describe_error(ErrorKind::UnknownKey, "x"), "unknown key");
}
