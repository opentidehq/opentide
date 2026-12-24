//! The reverse fixtures (`tests/fixtures/drift/<platform>/reverse/<case>.json`,
//! `{field, held, text}`, drift 1.4 *Fixtures*): for each field with a reverse
//! mapping, the held value must give the text, and compiling the text must
//! give the held value again. The layout is the one the specifications
//! repository copies (`fixtures/drift/`).
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every fixture reads and every workspace opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::preview::{self, Inputs};
use opentide_compile::write_back::reverse;
use opentide_compile::write_back::yaml::{self, Op, Value};
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

/// What a platform's cases are written into: the rule's file name and text,
/// its uuid, the tenant, and the platform's configuration file (a tenant).
struct Template {
    file: String,
    text: String,
    uuid: String,
    tenant: String,
    config: Option<(String, String)>,
}

const SINGLE_EVENT: &str = "    condition:\n      type: Single Event\n      single_event:\n        query: event.type = 'Process Creation'\n";

/// The template of `platform`, in the `variant` a fixture names.
#[expect(
    clippy::too_many_lines,
    reason = "one arm per platform: the table of what each is written into"
)]
fn template(platform: &str, variant: Option<&str>) -> Template {
    let tests = repo().join("tests/fixtures");
    let corpus = tests.join("tide_corpus/current");
    let read = |path: PathBuf| std::fs::read_to_string(path).unwrap();
    let corpus_rule = |file: &str| read(corpus.join("objects/rules").join(file));
    let uuid_of = |text: &str| {
        text.lines()
            .find_map(|line| line.trim().strip_prefix("uuid: "))
            .unwrap()
            .to_owned()
    };
    let make = |file: &str, text: String, tenant: &str, config: Option<(&str, String)>| Template {
        file: file.to_owned(),
        uuid: uuid_of(&text),
        text,
        tenant: tenant.to_owned(),
        config: config.map(|(name, text)| (name.to_owned(), text)),
    };
    let setup = |platform: &str, lines: &str| {
        (
            format!("{platform}.toml").leak() as &str,
            format!(
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\n{lines}"
            ),
        )
    };
    let fixture_config = |dir: &str, name: &str| {
        let text = read(tests.join(dir).join("tenant.toml"));
        let tenant = text
            .lines()
            .skip_while(|line| !line.starts_with("[[tenants]]"))
            .find_map(|line| line.strip_prefix("name = "))
            .unwrap()
            .trim_matches('"')
            .to_owned();
        (tenant, (format!("{name}.toml").leak() as &str, text))
    };
    match platform {
        "sentinel" => make(
            "rule-0001.yaml",
            corpus_rule("rule-0001-sentinel-kql.yaml"),
            "prod",
            None,
        ),
        "splunk" => make(
            "rule-0003.yaml",
            {
                let mut text = corpus_rule("rule-0003-splunk-spl.yaml");
                if variant == Some("own_severity") {
                    text = text.replace(
                        "    status: STAGING\n",
                        "    status: STAGING\n    trigger:\n      severity: 4\n",
                    );
                }
                text
            },
            "prod",
            None,
        ),
        "elastic" => make(
            "rule-0009.yaml",
            {
                let mut text = corpus_rule("rule-0009-elastic-kql.yaml");
                // A block that sets `risk` holds `risk_score` as a field of
                // its own; without it the score derives from the alert level.
                if variant == Some("own_risk") {
                    text = text.replace(
                        "    status: STAGING\n",
                        "    status: STAGING\n    risk: 50\n",
                    );
                }
                text
            },
            "prod",
            None,
        ),
        "microsoft_defender" => make(
            "rule-0002.yaml",
            corpus_rule("rule-0002-defender-kql.yaml"),
            "prod",
            None,
        ),
        "crowdstrike" => make(
            "rule-0006.yaml",
            corpus_rule("rule-0006-crowdstrike-deploy-only.yaml"),
            "prod",
            Some(setup(
                "crowdstrike",
                "ssl = true\ncustomer_id = \"ABCDEF-01\"\napi = \"US-1\"\n",
            )),
        ),
        "sentinel_one" => {
            let mut text = corpus_rule("rule-0004-sentinel-one-s1ql.yaml");
            if variant == Some("single_event") {
                let from = text.find("    condition:\n").unwrap();
                let to = text.find("    response:\n").unwrap();
                text.replace_range(from..to, SINGLE_EVENT);
            }
            make(
                "rule-0004.yaml",
                text,
                "prod",
                Some(setup("sentinel_one", "site_id = \"123\"\n")),
            )
        }
        "carbon_black_cloud" => make(
            "rule-0005.yaml",
            corpus_rule("rule-0005-carbon-black-lucene.yaml"),
            "prod",
            Some(setup(
                "carbon_black_cloud",
                "url = \"https://cbc.example/\"\norg_key = \"ORG\"\nwatchlist = \"Tenant List\"\n",
            )),
        ),
        "harfanglab" => make(
            "rule-yara.yaml",
            {
                let mut text = read(tests.join("harfanglab/harfanglab-yara-signature.yaml"));
                // A block that sets its maturity and confidence: write-back never adds a key.
                if variant == Some("settings") {
                    text = text.replace(
                        "    action: \"Alert & Block\"\n",
                        "    action: \"Alert & Block\"\n    maturity: Experimental\n    confidence: Moderate\n",
                    );
                    assert!(text.contains("    maturity: Experimental\n"));
                }
                text
            },
            "prod",
            Some(setup(
                "harfanglab",
                "url = \"https://hl.example/\"\nsource_id = \"src-1\"\n",
            )),
        ),
        "sysdig" => {
            let mut text = corpus_rule("rule-0013-sysdig-falco.yaml");
            if variant == Some("block_priority") {
                text = text.replace(
                    "    status: STAGING\n",
                    "    status: STAGING\n    priority: WARNING\n",
                );
            }
            make("rule-0013.yaml", text, "staging", None)
        }
        "graylog" => {
            let (tenant, config) = fixture_config("graylog", "graylog");
            make(
                "rule-graylog.yaml",
                read(tests.join("graylog/rule-graylog-aggregation-1.0.yaml")),
                &tenant,
                Some(config),
            )
        }
        "exabeam" => {
            let (tenant, config) = fixture_config("exabeam", "exabeam");
            let mut text = read(tests.join("exabeam/rule-exabeam-sequence-1.0.yaml"));
            if variant == Some("own_severity") {
                text = text.replace(
                    "    status: STAGING\n",
                    "    status: STAGING\n    severity: medium\n",
                );
            }
            make("rule-exabeam.yaml", text, &tenant, Some(config))
        }
        "datadog" => {
            let (tenant, config) = fixture_config("datadog", "datadog");
            make(
                "rule-datadog.yaml",
                read(tests.join("datadog/rule-datadog-threshold-1.0.yaml")),
                &tenant,
                Some(config),
            )
        }
        "bitdefender" => {
            let (tenant, config) = fixture_config("bitdefender", "bitdefender");
            make(
                "rule-bitdefender.yaml",
                read(tests.join("bitdefender/rule-bitdefender-detection-1.0.yaml")),
                &tenant,
                Some(config),
            )
        }
        other => panic!("no template for {other}"),
    }
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn files(dir: &Path, prefix: &Path, out: &mut Vec<(PathBuf, String)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let relative = prefix.join(path.file_name().unwrap());
        if path.is_dir() {
            files(&path, &relative, out);
        } else {
            out.push((relative, std::fs::read_to_string(&path).unwrap()));
        }
    }
}

fn workspace(template: &Template, rule: &str) -> Workspace {
    let source = repo().join("tests/fixtures/tide_corpus/current");
    let fs = Arc::new(MemoryFs::new());
    for top in [
        ".opentide/configurations",
        "objects/threats",
        "objects/objectives",
    ] {
        let mut found = Vec::new();
        files(&source.join(top), Path::new(""), &mut found);
        let base = Path::new("/ws").join(top);
        fs.create_dir(&base);
        for (relative, text) in found {
            fs.write(base.join(relative), text);
        }
    }
    fs.write(
        Path::new("/ws/objects/rules").join(&template.file),
        rule.to_owned(),
    );
    if let Some((name, text)) = &template.config {
        fs.write(
            Path::new("/ws/.opentide/configurations/platforms").join(name),
            text.clone(),
        );
    }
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

fn same(compiled: &Json, held: &Json) -> bool {
    match (compiled, held) {
        (Json::Str(a), Json::Str(b)) => a == b,
        (a, b) => a == b || reverse::whole(a).is_some_and(|a| reverse::whole(b) == Some(a)),
    }
}

/// One reverse fixture.
struct Case {
    platform: String,
    name: String,
    field: String,
    held: Json,
    text: Option<Json>,
    /// The refusal code `held` is met with, for a case that has no text.
    refused: Option<String>,
    /// The indexes the held path has (`queries[1]`), when it has any.
    index: Vec<usize>,
    /// The template variant it is written into.
    variant: Option<String>,
}

/// Every case of every platform.
fn cases() -> Vec<Case> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/drift");
    let mut out = Vec::new();
    for platform in std::fs::read_dir(&root).unwrap() {
        let platform = platform.unwrap().path();
        let reverse = platform.join("reverse");
        if !reverse.is_dir() {
            continue;
        }
        for case in std::fs::read_dir(&reverse).unwrap() {
            let path = case.unwrap().path();
            let data = Json::parse(&std::fs::read_to_string(&path).unwrap()).unwrap();
            let get = |key: &str| data.get(key).unwrap().clone();
            out.push(Case {
                platform: platform.file_name().unwrap().to_string_lossy().into_owned(),
                name: path.file_stem().unwrap().to_string_lossy().into_owned(),
                field: get("field").as_str().unwrap().to_owned(),
                held: get("held"),
                text: data.get("text").cloned(),
                refused: data
                    .get("refused")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                index: data
                    .get("index")
                    .and_then(Json::as_array)
                    .map(|items| {
                        items
                            .iter()
                            .map(|i| usize::try_from(i.as_i64().unwrap()).unwrap())
                            .collect()
                    })
                    .unwrap_or_default(),
                variant: data
                    .get("variant")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
            });
        }
    }
    out.sort_by(|a, b| (&a.platform, &a.name).cmp(&(&b.platform, &b.name)));
    out
}

/// The path of the block field a case writes, in the rule's text.
fn block_path(field: &reverse::Field, platform: &str, index: &[usize]) -> Vec<yaml::Seg> {
    let mut next = index.iter();
    ["configurations", platform]
        .into_iter()
        .chain(field.block.iter().copied())
        .map(|step| match step {
            "[]" => yaml::Seg::Index(*next.next().unwrap()),
            key => yaml::Seg::key(key),
        })
        .collect()
}

/// Whether the rule's text sets the field at `path`.
fn sets(source: &str, path: &[yaml::Seg]) -> bool {
    let document = opentide_schema::node::load(source).unwrap();
    let mut at = document.root_node();
    for seg in path {
        at = at.and_then(|node| match seg {
            yaml::Seg::Key(key) => node.get(key),
            yaml::Seg::Index(index) => node.items().and_then(|items| items.get(*index)),
        });
    }
    at.is_some()
}

#[test]
fn every_reverse_fixture_gives_its_text_and_compiles_back_to_its_held_value() {
    let all = cases();
    assert!(all.len() >= 40, "{} fixtures", all.len());
    for case in all {
        let name = format!("{}/{}", case.platform, case.name);
        let platform = case.platform.as_str();
        let field = reverse::fields(platform)
            .iter()
            .find(|field| field.id == case.field)
            .unwrap_or_else(|| {
                panic!(
                    "{name}: {platform} has no reverse mapping for {}",
                    case.field
                )
            });
        let template = template(platform, case.variant.as_deref());
        let own = block_path(field, platform, &case.index);
        let shared: Vec<yaml::Seg> = field
            .shared
            .unwrap_or_default()
            .iter()
            .map(|key| yaml::Seg::key(key))
            .collect();
        // Where the rule keeps the field: the block's own, else the shared one.
        let (path, via_shared) =
            if !field.block.is_empty() && sets(&template.text, &own) || field.shared.is_none() {
                (own, false)
            } else {
                (shared, true)
            };
        let expected = if via_shared {
            field.shared_text(&case.held)
        } else {
            field.text(&case.held)
        };
        if let Some(code) = &case.refused {
            assert!(case.text.is_none(), "{name}: a refusal has no text");
            assert_eq!(expected.unwrap_err().code, code, "{name}");
            continue;
        }
        let value = match case.text.as_ref().unwrap() {
            Json::Str(text) => Value::Text(text.clone()),
            Json::Int(number) => Value::Int(*number),
            other => panic!("{name}: text {other:?}"),
        };
        // Held to text.
        assert_eq!(expected, Ok(value.clone()), "{name}");
        // Text to held: write the text where the rule keeps the field, compile.
        let written = yaml::apply(&template.text, &[Op::Set { path, value }]).unwrap();
        let ws = workspace(&template, &written);
        let owned = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved).unwrap();
        let index = ws.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", &template.uuid).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let compiled = preview::compile_tenant(
            &cx,
            PlatformId::parse(platform).unwrap(),
            &rule,
            &template.tenant,
            &Inputs::dry_run(None),
        )
        .unwrap_or_else(|error| panic!("{name}: {}", error.reason));
        let found = reverse::compiled_values(&compiled, field.compiled, &case.index);
        assert!(
            found.iter().any(|value| match field.canon {
                Some(canon) => same(&canon(value), &canon(&case.held)),
                None => same(value, &case.held),
            }),
            "{name}: compiling {:?} gives {:?}, not {:?} (the body is {})",
            case.text,
            found
                .iter()
                .map(|value| value.to_compact())
                .collect::<Vec<_>>(),
            case.held,
            compiled.to_compact().chars().take(700).collect::<String>()
        );
    }
}

#[test]
fn every_field_with_a_reverse_mapping_has_a_reverse_fixture() {
    let all = cases();
    let platforms = [
        "sentinel",
        "splunk",
        "elastic",
        "microsoft_defender",
        "crowdstrike",
        "sentinel_one",
        "carbon_black_cloud",
        "graylog",
        "exabeam",
        "datadog",
        "bitdefender",
        "harfanglab",
        "sysdig",
    ];
    for platform in platforms {
        for field in reverse::fields(platform) {
            assert!(
                all.iter()
                    .any(|case| case.platform == platform && case.field == field.id),
                "{platform}.{} has no reverse fixture",
                field.id
            );
        }
    }
    // The fixtures name only fields that have a mapping.
    for case in &all {
        assert!(
            reverse::fields(&case.platform)
                .iter()
                .any(|candidate| candidate.id == case.field),
            "{}/{}: no reverse mapping for {}",
            case.platform,
            case.name,
            case.field
        );
    }
}

fn plan_for(
    platform: &str,
    edit: impl Fn(String) -> String,
    path: &str,
    held: &str,
) -> opentide_compile::write_back::WriteBack {
    plan_in(platform, template(platform, None), edit, path, held)
}

fn plan_in(
    platform: &str,
    template: Template,
    edit: impl Fn(String) -> String,
    path: &str,
    held: &str,
) -> opentide_compile::write_back::WriteBack {
    plan_paths(platform, template, edit, &[path], held)
}

/// As [`plan_in`], for a finding that differs at each of `paths`.
fn plan_paths(
    platform: &str,
    template: Template,
    edit: impl Fn(String) -> String,
    paths: &[&str],
    held: &str,
) -> opentide_compile::write_back::WriteBack {
    use opentide_compile::write_back::{Finding, Kind, Options, State, plan};
    let ws = workspace(&template, &edit(template.text.clone()));
    let finding = Finding {
        kind: Kind::Rule,
        platform: platform.to_owned(),
        tenant: template.tenant.clone(),
        uuid: Some(template.uuid.clone()),
        key: Json::Null,
        state: State::Drifted,
        held: Json::parse(held).unwrap(),
        paths: paths.iter().map(|path| (*path).to_owned()).collect(),
    };
    plan(
        &ws,
        &[finding],
        &Options {
            date: "2026-12-13".to_owned(),
            delete: false,
        },
    )
}

#[test]
fn a_datadog_query_is_written_to_its_own_index_unless_rules_build_it() {
    let held = r#"{"queries":[{"query":"a"},{"query":"source:okta @x:1"}]}"#;
    let write_back = plan_for("datadog", |text| text, "queries[1].query", held);
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(after.contains("source:okta @x:1"), "{after}");
    assert!(
        after.contains("source:okta @evt.name:user.session.start @evt.outcome:FAILURE"),
        "the first query stays: {after}"
    );
    // `rules` ANDs a clause with the search: the text is not the block's.
    let with_rules = |text: String| {
        text.replacen(
            "        from: logs\n",
            "        from: logs\n        rules: [abc-def-ghi]\n",
            1,
        )
    };
    let write_back = plan_for("datadog", with_rules, "queries[0].query", held);
    assert_eq!(
        write_back.not_expressible[0].code, "compiled_from_parts",
        "{:?}",
        write_back.not_expressible
    );
    assert!(
        write_back.not_expressible[0]
            .reason
            .contains("queries[].rules")
    );
}

#[test]
fn a_datadog_case_severity_is_never_read_from_the_shared_level() {
    let no_severity = |text: String| text.replace("        severity: high\n", "");
    let held = r#"{"cases":[{"status":"critical"}]}"#;
    let write_back = plan_for("datadog", no_severity, "cases[0].status", held);
    assert_eq!(write_back.not_expressible[0].code, "field_unset");
    let write_back = plan_for("datadog", |text| text, "cases[0].status", held);
    assert!(write_back.not_expressible.is_empty());
    assert!(
        write_back.files()[0]
            .after
            .contains("        severity: critical\n")
    );
}

#[test]
fn a_harfanglab_yara_signature_is_written_back() {
    let held = "{\"content\":\"rule A {\\n  condition:\\n    true\\n}\\n\"}";
    let write_back = plan_for("harfanglab", |text| text, "content", held);
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert!(write_back.files()[0].after.contains("      signature: |\n        rule A {\n          condition:\n            true\n        }\n"), "{}", write_back.files()[0].after);
}

/// The HarfangLab template's finding at `paths`, the tenant holding `held`: the block's action
/// is `Alert & Block` (`global_state: block`, block on, quarantine off).
fn harfanglab_plan(paths: &[&str], held: &str) -> opentide_compile::write_back::WriteBack {
    plan_paths(
        "harfanglab",
        template("harfanglab", Some("settings")),
        |text| text,
        paths,
        held,
    )
}

/// The codes of the fields a write-back refuses, by field.
fn refusals(write_back: &opentide_compile::write_back::WriteBack) -> Vec<(String, &'static str)> {
    write_back
        .not_expressible
        .iter()
        .map(|refusal| (refusal.field.clone().unwrap_or_default(), refusal.code))
        .collect()
}

#[test]
fn a_harfanglab_action_changed_with_its_flags_is_written_once() {
    // Quarantine on the tenant: `global_state` and `quarantine_on_agent` differ, and the one
    // action that compiles to both is written.
    let write_back = harfanglab_plan(
        &["global_state", "quarantine_on_agent"],
        r#"{"global_state":"quarantine","block_on_agent":true,"quarantine_on_agent":true}"#,
    );
    assert_eq!(refusals(&write_back), []);
    let files = write_back.files();
    assert_eq!(files.len(), 1);
    assert!(
        files[0]
            .after
            .contains("    action: \"Alert, Block & Quarantine\"\n"),
        "{}",
        files[0].after
    );
    // Alert only: both flags go off with the action.
    let write_back = harfanglab_plan(
        &["global_state", "block_on_agent"],
        r#"{"global_state":"alert","block_on_agent":false,"quarantine_on_agent":false}"#,
    );
    assert_eq!(refusals(&write_back), []);
    assert!(
        write_back.files()[0]
            .after
            .contains("    action: \"Alert\"\n"),
        "{}",
        write_back.files()[0].after
    );
}

#[test]
fn a_harfanglab_action_whose_flags_the_tenant_did_not_change_is_not_written() {
    // The tenant moved `global_state` to quarantine and left quarantine off: no action compiles
    // to that, since writing one would also turn the flag on.
    let write_back = harfanglab_plan(
        &["global_state"],
        r#"{"global_state":"quarantine","block_on_agent":true,"quarantine_on_agent":false}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(
        refusals(&write_back),
        [("action".to_owned(), "derived_field")]
    );
    // A flag the tenant holds against its action's: what the action compiles to is checked.
    let write_back = harfanglab_plan(
        &["global_state", "block_on_agent", "quarantine_on_agent"],
        r#"{"global_state":"alert","block_on_agent":false,"quarantine_on_agent":true}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(refusals(&write_back), [("action".to_owned(), "round_trip")]);
}

#[test]
fn a_harfanglab_flag_alone_or_a_disabled_state_is_not_written_back() {
    let write_back = harfanglab_plan(
        &["block_on_agent"],
        r#"{"global_state":"block","block_on_agent":false,"quarantine_on_agent":false}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(
        refusals(&write_back),
        [("block_on_agent".to_owned(), "derived_field")]
    );
    let write_back = harfanglab_plan(
        &["quarantine_on_agent"],
        r#"{"global_state":"block","block_on_agent":true,"quarantine_on_agent":true}"#,
    );
    assert_eq!(
        refusals(&write_back),
        [("quarantine_on_agent".to_owned(), "derived_field")]
    );
    // `disabled` is the status strategy's, not an action: it and the flags with it are refused.
    let write_back = harfanglab_plan(
        &["global_state", "block_on_agent"],
        r#"{"global_state":"disabled","block_on_agent":false,"quarantine_on_agent":false}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(
        refusals(&write_back),
        [
            ("global_state".to_owned(), "outside_schema"),
            ("block_on_agent".to_owned(), "outside_schema"),
        ]
    );
}

#[test]
fn harfanglab_maturity_confidence_and_level_are_written_where_the_rule_keeps_them() {
    let write_back = harfanglab_plan(
        &[
            "hl_status",
            "rule_confidence_override",
            "rule_level_override",
        ],
        r#"{"hl_status":"stable","rule_confidence_override":"strong","rule_level_override":"critical"}"#,
    );
    assert_eq!(refusals(&write_back), []);
    let after = &write_back.files()[0].after;
    assert!(after.contains("    maturity: Stable\n"), "{after}");
    assert!(after.contains("    confidence: Strong\n"), "{after}");
    assert!(
        after.contains("response:\n  alert_severity: Critical\n"),
        "{after}"
    );
}

#[test]
fn a_harfanglab_setting_the_block_leaves_unset_is_not_added() {
    // The template without the settings variant sets neither maturity nor confidence.
    let write_back = plan_for(
        "harfanglab",
        |text| text,
        "hl_status",
        r#"{"hl_status":"stable"}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(
        refusals(&write_back),
        [("hl_status".to_owned(), "field_unset")]
    );
}

/// #4671: a rule that leaves an override unset expects `null` (#4297). One set on the tenant is
/// refused, not written into the rule as a key its author never gave.
#[test]
fn a_harfanglab_override_the_rule_leaves_null_is_not_added() {
    let unset = |text: String| {
        assert!(!text.contains("    confidence:"), "{text}");
        let kept: Vec<&str> = text
            .lines()
            .filter(|line| !line.contains("alert_severity:"))
            .collect();
        kept.join("\n") + "\n"
    };
    for (path, held) in [
        (
            "rule_confidence_override",
            r#"{"rule_confidence_override":"strong"}"#,
        ),
        (
            "rule_level_override",
            r#"{"rule_level_override":"critical"}"#,
        ),
    ] {
        let write_back = plan_for("harfanglab", unset, path, held);
        assert!(write_back.files().is_empty(), "{path}");
        assert_eq!(
            refusals(&write_back),
            [(path.to_owned(), "field_unset")],
            "{path}"
        );
    }
}

#[test]
fn a_graylog_priority_that_depends_on_the_server_version_is_not_written_back() {
    let one = plan_for("graylog", |text| text, "priority", r#"{"priority":1}"#);
    assert!(one.files().is_empty());
    assert_eq!(one.not_expressible[0].code, "version_dependent");
    let three = plan_for("graylog", |text| text, "priority", r#"{"priority":2}"#);
    assert!(
        three.not_expressible.is_empty(),
        "{:?}",
        three.not_expressible
    );
    assert!(
        three.files()[0].after.contains("alert_severity: Medium"),
        "{}",
        three.files()[0].after
    );
}

#[test]
fn a_sysdig_priority_the_block_sets_is_written_to_the_block_and_the_shared_level_is_left_alone() {
    let own = |text: String| {
        text.replace(
            "    status: STAGING\n",
            "    status: STAGING\n    priority: WARNING\n",
        )
    };
    let write_back = plan_for(
        "sysdig",
        own,
        "details.priority",
        r#"{"details":{"priority":"error"}}"#,
    );
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(after.contains("    priority: ERROR\n"), "{after}");
    assert!(
        after.contains("response:\n  alert_severity: Medium\n"),
        "the shared level stays: {after}"
    );
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.sysdig.priority"
    );
}

#[test]
fn a_splunk_severity_the_trigger_sets_is_written_as_the_number_it_holds() {
    let own = |text: String| {
        text.replace(
            "    status: STAGING\n",
            "    status: STAGING\n    trigger:\n      severity: 3\n",
        )
    };
    let write_back = plan_for(
        "splunk",
        own,
        r"alert\.severity",
        r#"{"alert.severity":"6"}"#,
    );
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    let after = &write_back.files()[0].after;
    assert!(
        after.contains("    trigger:\n      severity: 6\n"),
        "{after}"
    );
    assert!(
        after.contains("response:\n  alert_severity: High\n"),
        "the shared level stays: {after}"
    );
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.splunk.trigger.severity"
    );
    // A number outside 1 to 6 is not the block's.
    let own = |text: String| {
        text.replace(
            "    status: STAGING\n",
            "    status: STAGING\n    trigger:\n      severity: 3\n",
        )
    };
    let out = plan_for("splunk", own, r"alert\.severity", r#"{"alert.severity":9}"#);
    assert_eq!(out.not_expressible[0].code, "outside_schema");
}

#[test]
fn an_exabeam_severity_the_block_sets_is_written_there_and_only_a_name_it_takes() {
    let own =
        |text: String| text.replacen("    sequences:\n", "    severity: low\n    sequences:\n", 1);
    let write_back = plan_for("exabeam", own, "severity", r#"{"severity":"high"}"#);
    assert!(
        write_back.not_expressible.is_empty(),
        "{:?}",
        write_back.not_expressible
    );
    assert!(
        write_back.files()[0].after.contains("    severity: high\n"),
        "{}",
        write_back.files()[0].after
    );
    assert_eq!(
        write_back.files()[0].paths[0],
        "configurations.exabeam.severity"
    );
    // A value outside the block's names is refused, not written.
    let out = plan_for("exabeam", own, "severity", r#"{"severity":"urgent"}"#);
    assert!(out.files().is_empty());
    assert_eq!(out.not_expressible[0].code, "outside_schema");
}

#[test]
fn a_sentinel_one_block_severity_takes_only_its_names() {
    let own = |text: String| {
        text.replacen(
            "    condition:\n",
            "    details:\n      severity: Low\n    condition:\n",
            1,
        )
    };
    let held = |name: &str| format!(r#"{{"severity":"{name}"}}"#);
    let ok = plan_for("sentinel_one", own, "severity", &held("High"));
    assert!(ok.not_expressible.is_empty(), "{:?}", ok.not_expressible);
    assert!(
        ok.files()[0].after.contains("      severity: High\n"),
        "{}",
        ok.files()[0].after
    );
    let out = plan_for("sentinel_one", own, "severity", &held("Informational"));
    assert!(out.files().is_empty());
    assert_eq!(out.not_expressible[0].code, "outside_schema");
}

#[test]
fn a_datadog_case_severity_takes_only_datadogs_names() {
    let held = |name: &str| format!(r#"{{"cases":[{{"status":"{name}"}}]}}"#);
    let ok = plan_for("datadog", |text| text, "cases[0].status", &held("low"));
    assert!(ok.not_expressible.is_empty(), "{:?}", ok.not_expressible);
    assert!(
        ok.files()[0].after.contains("        severity: low\n"),
        "{}",
        ok.files()[0].after
    );
    let out = plan_for("datadog", |text| text, "cases[0].status", &held("urgent"));
    assert!(out.files().is_empty());
    assert_eq!(out.not_expressible[0].code, "outside_schema");
}

/// Splunk with Enterprise Security, the notable action on, and no title the
/// block sets: the notable's severity is the rule's level lowercased.
fn splunk_with_a_notable() -> Template {
    let mut template = template("splunk", None);
    template.config = Some((
        "splunk.toml".to_owned(),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nenterprise_security = true\nactions_enabled = [\"notable\"]\ndefault_actions = [\"notable\"]\n".to_owned(),
    ));
    template
}

#[test]
fn a_splunk_level_the_notable_carries_too_is_not_written_to_the_shared_level() {
    let write_back = plan_in(
        "splunk",
        splunk_with_a_notable(),
        |text| {
            text.replace(
                "    status: STAGING\n",
                "    status: STAGING\n    actions:\n      allowed: [notable]\n",
            )
        },
        r"alert\.severity",
        r#"{"alert.severity":"3"}"#,
    );
    assert!(write_back.files().is_empty(), "{:?}", write_back.files());
    assert_eq!(write_back.not_expressible[0].code, "derived_field");
}

#[test]
fn a_splunk_advanced_alert_severity_overrides_both_levels() {
    let advanced = |text: String| {
        text.replace(
            "    status: STAGING\n",
            "    status: STAGING\n    advanced:\n      alert.severity: 5\n",
        )
    };
    let write_back = plan_for(
        "splunk",
        advanced,
        r"alert\.severity",
        r#"{"alert.severity":"3"}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "compiled_from_parts");
}

#[test]
fn an_index_beyond_the_blocks_list_is_not_written() {
    let held = r#"{"queries":[{"query":"a"},{"query":"b"},{"query":"c"}]}"#;
    let write_back = plan_for("datadog", |text| text, "queries[5].query", held);
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "not_held");
    let write_back = plan_for("datadog", |text| text, "queries[2].query", held);
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "field_unset");
}

#[test]
fn a_carbon_black_query_with_a_line_break_is_not_written_back() {
    let held = r#"{"iocs_v2":{"00000000-0000-4000-8003-000000000005":{"values":["a\nb"]}}}"#;
    let write_back = plan_for(
        "carbon_black_cloud",
        |text| text,
        "iocs_v2.00000000-0000-4000-8003-000000000005.values[0]",
        held,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "forward_normalises");
}

#[test]
fn a_rule_that_does_not_compile_as_it_stands_is_not_written_to() {
    // The tenant's `allow_skew` is not a number: the rule compiles for no
    // edit, and there is no unedited compile to compare the edit with.
    let mut template = template("splunk", None);
    template.config = Some((
        "splunk.toml".to_owned(),
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nallow_skew = \"abc\"\n".to_owned(),
    ));
    let write_back = plan_in(
        "splunk",
        template,
        |text| text,
        "search",
        r#"{"search":"index=other"}"#,
    );
    assert!(write_back.files().is_empty());
    assert_eq!(write_back.not_expressible[0].code, "baseline_failed");
}
