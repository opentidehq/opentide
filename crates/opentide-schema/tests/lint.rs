//! `lint.toml` (`specs/linting.md`): the settings, their layering, every
//! validation code and the level each finding gets, against the specifications
//! repository's fixtures (`tests/fixtures/linting/{valid,invalid,resolution}/`,
//! copied verbatim: a new file there is a new case).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a fixture that does not parse fails the test"
)]

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

use opentide_schema::configuration::checks::{self, Layers as CheckLayers};
use opentide_schema::configuration::conditions::{Block, Object, Text, text};
use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lint::{
    Issue, Layers, LintConfig, Names, Override, Read, parse_lint_config,
};
use opentide_schema::configuration::lints::{CATALOGUE, Catalogue, Entry};
use opentide_schema::configuration::merge::merge_layers;
use opentide_schema::configuration::resolver::{Finding, Resolution, Resolver, highest};
use opentide_schema::configuration::{Severity, bundled, codes, toml as config_toml};
use opentide_schema::tree::NodeRef;

const PATH: &str = "/w/.opentide/configurations/lint.toml";

fn root(directory: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/linting")
        .join(directory)
}

fn fixtures(directory: &str) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = std::fs::read_dir(root(directory))
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_str().unwrap().to_owned();
            (name, std::fs::read_to_string(path).unwrap())
        })
        .collect();
    files.sort();
    assert!(!files.is_empty(), "{directory}");
    files
}

fn names() -> Names {
    let set = |names: &[&str]| Some(names.iter().map(|name| (*name).to_owned()).collect());
    Names {
        tenants: set(&["soc"]),
        statuses: set(&["DEVELOPMENT", "STAGING", "PRODUCTION"]),
    }
}

/// `files` read as the layers after the bundled default.
fn read(files: &[&str]) -> Read {
    let layers: Vec<NodeRef> = [bundled::text("lint.toml").unwrap()]
        .iter()
        .chain(files)
        .map(|text| config_toml::parse(text).unwrap())
        .collect();
    let merged = merge_layers(layers.iter().map(NodeRef::node)).unwrap();
    Layers(layers).read(Some(merged.node()), &names())
}

fn config(files: &[&str]) -> LintConfig {
    let read = read(files);
    let errors: Vec<&Issue> = read.issues.iter().flatten().collect();
    read.config.clone().unwrap_or_else(|| panic!("{errors:?}"))
}

/// The codes, field paths and messages of the last layer of `file`.
fn found(file: &str) -> Vec<(&'static str, String, String)> {
    read(&[file])
        .issues
        .pop()
        .unwrap()
        .into_iter()
        .map(|issue| (issue.code, issue.field_path.join("."), issue.message))
        .collect()
}

fn one(file: &str) -> (&'static str, String, String) {
    let mut all = found(file);
    assert_eq!(all.len(), 1, "{all:?}");
    all.remove(0)
}

fn owned(values: &[&str]) -> Vec<String> {
    values.iter().map(|value| (*value).to_owned()).collect()
}

// --- the specifications repository's fixtures, every file a case ----------------------------

#[test]
fn every_valid_fixture_loads_without_a_word() {
    for (name, text) in fixtures("valid") {
        let read = read(&[&text]);
        assert!(
            read.issues.iter().all(Vec::is_empty),
            "{name}: {:?}",
            read.issues
        );
        assert!(read.config.is_some(), "{name}");
    }
}

#[test]
fn every_invalid_fixture_has_its_code_alone_and_no_settings() {
    for (name, text) in fixtures("invalid") {
        let expected = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# expect: "))
            .unwrap_or_else(|| panic!("{name} starts with `# expect: <code>`"));
        let read = read(&[&text]);
        let codes: BTreeSet<&str> = read
            .issues
            .iter()
            .flatten()
            .map(|issue| issue.code)
            .collect();
        assert_eq!(
            codes,
            BTreeSet::from([expected]),
            "{name}: {:?}",
            read.issues
        );
        assert!(read.config.is_none(), "{name}");
    }
}

fn values(table: &toml::Value, key: &str) -> Vec<Text> {
    match table.get(key) {
        None => Vec::new(),
        Some(toml::Value::Array(items)) => items
            .iter()
            .map(|item| text(item.as_str().unwrap()))
            .collect(),
        Some(value) => vec![text(value.as_str().unwrap())],
    }
}

fn object(rule: &toml::Value) -> Object {
    Object {
        kinds: values(rule, "kinds"),
        paths: values(rule, "paths"),
        objective_priority: values(rule, "objective_priority"),
        blocks: rule["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| Block {
                platforms: values(block, "platforms"),
                tenants: values(block, "tenants"),
                severity: values(block, "severity"),
                status: values(block, "status"),
                flags: values(block, "flags"),
                uses: values(block, "uses"),
            })
            .collect(),
    }
}

/// The settings of a resolution case: its `config`, or the file it names.
fn settings(name: &str, document: &toml::Value) -> LintConfig {
    let own = match (document.get("config"), document.get("config_file")) {
        (Some(config), None) => toml::to_string(config).unwrap(),
        (None, Some(file)) => {
            std::fs::read_to_string(root("resolution").join(file.as_str().unwrap())).unwrap()
        }
        _ => panic!("{name} has a config or a config_file"),
    };
    config(&[&own])
}

fn expected(case: &toml::Value) -> Option<Resolution> {
    let expect = &case["expect"];
    Some(Resolution {
        level: Level::parse(expect.get("level")?.as_str()?)?,
        from: expect.get("from")?.as_str()?.to_owned(),
        allow: expect.get("allow")?.as_bool()?,
    })
}

#[test]
fn every_resolution_fixture_gets_its_level() {
    let mut cases = 0;
    for (name, text) in fixtures("resolution") {
        let document: toml::Value = toml::from_str(&text).unwrap();
        let resolver = Resolver::new(&settings(&name, &document));
        for case in document["case"].as_array().unwrap() {
            let get = |key: &str| case.get(key).and_then(toml::Value::as_str);
            let judge = |rule: &str, platform: Option<&str>| {
                let object = object(&document["rules"][rule]);
                let block = platform.map(|platform| {
                    let platform = vec![self::text(platform)];
                    object
                        .blocks
                        .iter()
                        .position(|block| block.platforms == platform)
                        .unwrap()
                });
                let finding = Finding {
                    code: get("code").unwrap(),
                    case: get("case"),
                    language: get("language"),
                    platform,
                    block,
                };
                resolver.resolve(&finding, &object)
            };
            let level = match case.get("places") {
                None => judge(get("rule").unwrap(), get("platform")),
                Some(places) => {
                    let left = places.as_array().unwrap().iter().filter_map(|place| {
                        // What an allow comment covers is left out before.
                        if place.get(2).is_some() {
                            return None;
                        }
                        judge(place[0].as_str().unwrap(), place[1].as_str())
                    });
                    let needs = usize::try_from(case["needs"].as_integer().unwrap()).unwrap();
                    highest(left.collect(), needs)
                }
            };
            assert_eq!(level, expected(case), "{name}: {}", case["name"]);
            cases += 1;
        }
    }
    assert!(cases >= 25, "{cases}");
}

// --- the file --------------------------------------------------------------------------------

#[test]
fn a_file_from_before_the_levels_keeps_its_meaning() {
    let today = std::fs::read_to_string(root("valid/today.toml")).unwrap();
    let config = config(&[&today]);
    assert_eq!(config.filenames.style, "name");
    assert_eq!(config.required_metadata, ["author"]);
    let resolver = Resolver::new(&config);
    let level = |code: &str| {
        let finding = Finding {
            code,
            ..Finding::default()
        };
        let found = resolver.resolve(&finding, &Object::default()).unwrap();
        (found.level, found.from)
    };
    assert_eq!(
        level("kql_unknown_table"),
        (Level::Error, "[codes] kql_unknown_table".to_owned())
    );
    assert_eq!(level("kql_wildcard_table").0, Level::Off);
    assert_eq!(
        level("metadata_recommended"),
        (Level::Error, "[metadata] severity".to_owned())
    );
    assert_eq!(
        level("filename_mismatch"),
        (Level::Warning, "default".to_owned())
    );
}

#[test]
fn every_key_of_an_override_is_read() {
    let file = "[[overrides]]\nname = \"all\"\nallow = false\ncodes = { tests = \"error\" }\n\
                [overrides.conditions]\nkinds = [\"rule\"]\npaths = [\"objects/**\"]\n\
                objective_priority = [\"Urgent\"]\nplatforms = [\"splunk\"]\ntenants = [\"soc\"]\n\
                severity = [\"High\"]\nstatus = [\"STAGING\"]\nflags = [\"any\"]\nuses = [\"join\"]\n";
    let config = config(&[file]);
    let [entry] = config.overrides.as_slice() else {
        panic!("{:?}", config.overrides);
    };
    let Override {
        name,
        conditions,
        codes,
        allow,
    } = entry;
    assert_eq!(name, "all");
    assert_eq!(codes, &[("tests".to_owned(), Level::Error)]);
    assert_eq!(*allow, Some(false));
    let written = [
        (&conditions.kinds, "rule"),
        (&conditions.paths, "objects/**"),
        (&conditions.objective_priority, "Urgent"),
        (&conditions.platforms, "splunk"),
        (&conditions.tenants, "soc"),
        (&conditions.severity, "High"),
        (&conditions.status, "STAGING"),
        (&conditions.flags, "any"),
        (&conditions.uses, "join"),
    ];
    for (values, one) in written {
        assert_eq!(values, &Some(owned(&[one])));
    }
}

#[test]
fn layers_merge_codes_one_by_one_and_overrides_by_name() {
    let base = "[codes]\nperformance = \"off\"\n[queries.codes]\nkql_unknown_table = \"off\"\n\
                [queries]\nmax_runtime = \"60s\"\n\
                [[overrides]]\nname = \"a\"\nconditions = { platforms = [\"splunk\"] }\ncodes = { tests = \"off\" }\n\
                [[overrides]]\nname = \"b\"\nconditions = { platforms = [\"splunk\"] }\ncodes = { tests = \"info\" }\n";
    let own = "[codes]\nkql_unknown_table = \"error\"\n\
               [[overrides]]\nname = \"a\"\nconditions = { platforms = [\"sentinel\"] }\ncodes = { tests = \"error\" }\n\
               [[overrides]]\nname = \"c\"\nconditions = { platforms = [\"splunk\"] }\ncodes = { tests = \"warning\" }\n";
    let config = config(&[base, own]);
    // One setting per code, whichever table spells it: two layers may set it.
    assert_eq!(
        config.codes,
        [
            ("performance".to_owned(), Level::Off),
            ("kql_unknown_table".to_owned(), Level::Error)
        ]
    );
    assert_eq!(config.max_runtime, Some(Duration::from_mins(1)));
    let names: Vec<&str> = config
        .overrides
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert_eq!(names, ["a", "b", "c"]);
    assert_eq!(
        config.overrides[0].conditions.platforms,
        Some(owned(&["sentinel"]))
    );
}

#[test]
fn a_run_stops_on_the_first_fault_and_counts_the_others() {
    let refused = |file: &str| {
        let document = config_toml::parse(file).unwrap();
        Layers(vec![document]).config(None, &names()).unwrap_err()
    };
    let error = refused("[codes]\nnope_nope_nope = \"off\"\ntests = \"loud\"\nhygiene = 3\n");
    assert_eq!(error.code, codes::LINT_UNKNOWN_CODE);
    assert_eq!(
        error.message,
        "lint.toml [codes]: unknown code \"nope_nope_nope\" (and 2 more)"
    );
    let error = refused("[codes]\ntests = \"loud\"\n");
    assert_eq!(
        error.message,
        "lint.toml [codes].tests must be one of error, warning, advisory, info, off, got \"loud\""
    );
    assert!(Layers::default().config(None, &names()).is_ok());
}

#[test]
#[expect(clippy::too_many_lines, reason = "one table: a fault a row")]
fn each_fault_names_its_place_and_what_to_write() {
    let entry = |rest: &str| format!("[[overrides]]\nname = \"x\"\n{rest}\n");
    let ok = "conditions = { platforms = [\"splunk\"] }";
    let codes_ok = "codes = { tests = \"off\" }";
    let cases: Vec<(String, &str, &str, &str)> = vec![
        (
            "[querys]\n".to_owned(),
            codes::LINT_UNKNOWN_KEY,
            "querys",
            "lint.toml: unknown table \"querys\". Did you mean \"queries\"?",
        ),
        (
            "codes = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "codes",
            "lint.toml [codes] must be a table",
        ),
        (
            "queries = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "queries",
            "lint.toml [queries] must be a table",
        ),
        (
            "[queries]\nlevel = 1\n".to_owned(),
            codes::LINT_UNKNOWN_KEY,
            "queries.level",
            "lint.toml [queries]: unknown key \"level\". Known keys: codes, enabled, max_runtime, severity",
        ),
        (
            "[filenames.others]\n".to_owned(),
            codes::LINT_UNKNOWN_KEY,
            "filenames.others",
            "lint.toml [filenames.others]: unknown object kind \"others\"",
        ),
        (
            "[queries]\nenabled = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "queries.enabled",
            "lint.toml [queries].enabled must be true or false, got 1",
        ),
        (
            "[queries]\nseverity = \"off\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "queries.severity",
            "lint.toml [queries].severity must be one of error, warning, advisory, info, got \"off\"",
        ),
        (
            "[queries]\nmax_runtime = \"soon\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "queries.max_runtime",
            "lint.toml [queries].max_runtime must be a duration such as \"60s\", got \"soon\"",
        ),
        (
            "[metadata]\nrequired = \"author\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "metadata.required",
            "lint.toml [metadata].required must be a list of metadata keys",
        ),
        (
            "[metadata]\nrequired = [1]\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "metadata.required",
            "lint.toml [metadata].required must be a list of metadata keys",
        ),
        (
            "[metadata]\nrequired = [\"nope\"]\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "metadata.required",
            "lint.toml [metadata].required: unknown metadata field(s) \"nope\"",
        ),
        (
            "[filenames]\nstyle = \"loud\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "filenames.style",
            "lint.toml [filenames].style must be one of slug, name, none, got \"loud\"",
        ),
        (
            "[filenames]\npattern = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "filenames.pattern",
            "lint.toml [filenames].pattern must be a string, got 1",
        ),
        (
            "[filenames]\npattern = \"\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "filenames.pattern",
            "lint.toml [filenames].pattern must not be empty",
        ),
        (
            "[filenames.rules]\npattern = \"(\"\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "filenames.rules.pattern",
            "lint.toml [filenames.rules].pattern: invalid regular expression",
        ),
        (
            "[filenames]\nrules = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "filenames.rules",
            "lint.toml [filenames].rules must be a table, got 1",
        ),
        (
            "[filenames.rules]\nzz = 1\naa = 1\n".to_owned(),
            codes::LINT_UNKNOWN_KEY,
            "filenames.rules.aa",
            "lint.toml [filenames.rules]: unknown key(s) \"aa\", \"zz\". Known keys: pattern, style",
        ),
        (
            "overrides = 1\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "overrides",
            "lint.toml [[overrides]] must be a list of tables",
        ),
        (
            "overrides = [1]\n".to_owned(),
            codes::LINT_INVALID_VALUE,
            "overrides.0",
            "lint.toml [[overrides]] #1 must be a table",
        ),
        (
            format!("[[overrides]]\nname = \" \"\n{ok}\n{codes_ok}\n"),
            codes::LINT_INVALID_VALUE,
            "overrides.0.name",
            "lint.toml [[overrides]] #1.name must be a text that is not blank, got \" \"",
        ),
        (
            entry(codes_ok),
            codes::LINT_MISSING_KEY,
            "overrides.0",
            "lint.toml [[overrides]] #1: missing conditions",
        ),
        (
            entry(ok),
            codes::LINT_MISSING_KEY,
            "overrides.0",
            "lint.toml [[overrides]] #1: missing codes",
        ),
        (
            entry(&format!("{ok}\ncodes = {{}}")),
            codes::LINT_MISSING_KEY,
            "overrides.0.codes",
            "lint.toml [[overrides]] #1.codes is empty: name at least one code or group",
        ),
        (
            entry(&format!("{ok}\n{codes_ok}\nallow = 1")),
            codes::LINT_INVALID_VALUE,
            "overrides.0.allow",
            "lint.toml [[overrides]] #1.allow must be true or false, got 1",
        ),
        (
            entry(&format!("conditions = 1\n{codes_ok}")),
            codes::LINT_INVALID_VALUE,
            "overrides.0.conditions",
            "lint.toml [[overrides]] #1.conditions must be a table",
        ),
        (
            entry(&format!(
                "conditions = {{ statuses = [\"x\"] }}\n{codes_ok}"
            )),
            codes::LINT_UNKNOWN_KEY,
            "overrides.0.conditions.statuses",
            "lint.toml [[overrides]] #1.conditions: unknown key \"statuses\". Did you mean \"status\"?",
        ),
        (
            entry(&format!(
                "conditions = {{ status = \"PRODUCTION\" }}\n{codes_ok}"
            )),
            codes::LINT_INVALID_VALUE,
            "overrides.0.conditions.status",
            "lint.toml [[overrides]] #1.conditions.status must be a list of texts that are not empty, got \"PRODUCTION\"",
        ),
        (
            entry(&format!("conditions = {{ flags = [\"\"] }}\n{codes_ok}")),
            codes::LINT_INVALID_VALUE,
            "overrides.0.conditions.flags",
            "lint.toml [[overrides]] #1.conditions.flags must be a list of texts that are not empty",
        ),
        (
            entry(&format!(
                "conditions = {{ paths = [\"a//b\"] }}\n{codes_ok}"
            )),
            codes::LINT_INVALID_VALUE,
            "overrides.0.conditions.paths",
            "lint.toml [[overrides]] #1.conditions.paths: \"a//b\" can match no path",
        ),
        (
            entry(&format!(
                "conditions = {{ paths = [\"../b\"] }}\n{codes_ok}"
            )),
            codes::LINT_INVALID_VALUE,
            "overrides.0.conditions.paths",
            "lint.toml [[overrides]] #1.conditions.paths: \"../b\" can match no path",
        ),
    ];
    for (file, code, place, message) in cases {
        let (found_code, found_place, found_message) = one(&file);
        assert_eq!((found_code, found_place.as_str()), (code, place), "{file}");
        assert!(
            found_message.starts_with(message),
            "{file}: {found_message}"
        );
    }
    // The document itself is no table.
    let list = config_toml::parse("a = [1]\n").unwrap();
    let error = parse_lint_config(list.node().get("a")).unwrap_err();
    assert_eq!(error.message, "lint.toml must hold tables");
}

#[test]
fn a_table_or_a_value_that_is_no_key_of_a_check_is_an_unknown_key() {
    // Only a table under `[filenames]` is read as the name of an object kind.
    for (file, place, message) in [
        (
            "[metadata.hunts]\nstyle = \"slug\"\n",
            "metadata.hunts",
            "lint.toml [metadata]: unknown key \"hunts\". Known keys: ",
        ),
        (
            "[filenames]\nhunts = 1\n",
            "filenames.hunts",
            "lint.toml [filenames]: unknown key \"hunts\". Known keys: ",
        ),
        (
            "[filenames.hunts]\nstyle = \"slug\"\n",
            "filenames.hunts",
            "lint.toml [filenames.hunts]: unknown object kind \"hunts\". Known kinds: ",
        ),
    ] {
        let (code, at, said) = one(file);
        assert_eq!((code, at.as_str()), (codes::LINT_UNKNOWN_KEY, place));
        assert!(said.starts_with(message), "{said}");
    }
}

#[test]
fn a_file_read_alone_keeps_its_codes_and_its_overrides() {
    let file = "[codes]\nperformance = \"off\"\n[[overrides]]\nname = \"a\"\n\
                conditions = { platforms = [\"splunk\"] }\ncodes = { tests = \"info\" }\n";
    let document = config_toml::parse(file).unwrap();
    let config = parse_lint_config(Some(document.node())).unwrap();
    assert_eq!(config.codes, [("performance".to_owned(), Level::Off)]);
    assert_eq!(config.overrides.len(), 1);
    assert_eq!(config.overrides[0].name, "a");
}

#[test]
fn a_condition_names_what_exists() {
    for (key, wrong, near) in [
        ("kinds", "rules", ". Did you mean \"rule\"?"),
        ("platforms", "splnk", ". Did you mean \"splunk\"?"),
        ("tenants", "sco", ". Did you mean \"soc\"?"),
        ("severity", "high", ". Did you mean \"High\"?"),
        ("status", "PRODUCTON", ". Did you mean \"PRODUCTION\"?"),
        ("uses", "joins", ". Did you mean \"join\"?"),
    ] {
        let file = format!(
            "[[overrides]]\nname = \"x\"\nconditions = {{ {key} = [\"{wrong}\"] }}\ncodes = {{ tests = \"off\" }}\n"
        );
        let (code, place, message) = one(&file);
        assert_eq!(code, codes::LINT_UNKNOWN_SELECTOR, "{key}");
        assert_eq!(place, format!("overrides.0.conditions.{key}"));
        let start = format!(
            "lint.toml [[overrides]] #1.conditions.{key}: \"{wrong}\" does not exist{near} Known values: "
        );
        assert!(message.starts_with(&start), "{message}");
        // Without the workspace's names, its tenants and statuses go unchecked.
        let document = config_toml::parse(&file).unwrap();
        let alone = parse_lint_config(Some(document.node())).is_ok();
        assert_eq!(alone, matches!(key, "tenants" | "status"), "{key}");
    }
}

#[test]
fn a_code_with_no_effect_loads_with_a_warning() {
    let validate_only = CATALOGUE.validate_only.first().unwrap();
    let warned = |file: &str| {
        let read = read(&[file]);
        let config = read.config.unwrap();
        let issues = read.issues.into_iter().flatten().collect::<Vec<_>>();
        assert!(!issues.is_empty());
        for issue in &issues {
            assert_eq!(issue.code, codes::LINT_CODE_WITHOUT_EFFECT);
            assert_eq!(issue.severity, Severity::Warning);
        }
        assert_eq!(
            config.warnings,
            issues
                .iter()
                .map(|issue| issue.message.clone())
                .collect::<Vec<_>>()
        );
        config
    };
    for table in ["codes", "queries.codes"] {
        let config = warned(&format!("[{table}]\n{validate_only} = \"off\"\n"));
        assert_eq!(config.codes, []);
        assert_eq!(
            config.warnings,
            [format!(
                "lint.toml [{table}]: code \"{validate_only}\" has no effect: only opentide validate reports it"
            )]
        );
    }
    let (code, _, message) = one(&format!("[metadata.codes]\n{validate_only} = \"off\"\n"));
    assert_eq!(code, codes::LINT_UNKNOWN_CODE);
    assert!(
        message.contains("belongs to the queries check"),
        "{message}"
    );
}

#[test]
fn a_group_is_a_name_of_codes_and_overrides_but_of_no_check() {
    let (code, _, message) = one("[queries.codes]\nperformance = \"off\"\n");
    assert_eq!(code, codes::LINT_UNKNOWN_CODE);
    assert_eq!(
        message,
        "lint.toml [queries.codes]: unknown code \"performance\""
    );
    let (_, _, message) = one("[codes]\nperformence = \"off\"\n");
    assert!(
        message.ends_with("Did you mean \"performance\"?"),
        "{message}"
    );
}

#[test]
fn several_old_codes_of_one_lint_name_the_entry_to_write() {
    let lint = |reported: bool| {
        CATALOGUE.lints.values().find(|lint| {
            lint.is_reported() == reported && lint.replaces.values().any(|old| old.len() > 1)
        })
    };
    // A lint that is not built yet replaces nothing: its old codes still report.
    // The warning itself is tested on this one, in `lint.rs`.
    assert_eq!(lint(false).unwrap().code, "schedule_gap");
    assert!(lint(true).is_none(), "test the warning on this lint");
}

// --- the checks of the file --------------------------------------------------------------------

#[test]
fn a_file_is_checked_by_its_text() {
    let layers = CheckLayers {
        lint_names: names(),
        ..CheckLayers::default()
    };
    let found = |text: &str| checks::text_issues(PATH, text, &layers);
    assert_eq!(found("[codes]\ntests = \"off\"\n"), []);
    let [broken] = <[_; 1]>::try_from(found("[codes\n")).unwrap();
    assert_eq!(broken.code, codes::LINT_INVALID_VALUE);
    assert!(
        broken.message.starts_with("Not valid TOML: "),
        "{}",
        broken.message
    );
    let status = "[[overrides]]\nname = \"x\"\nconditions = { status = [\"LIVE\"] }\ncodes = { tests = \"off\" }\n";
    let [unknown] = <[_; 1]>::try_from(found(status)).unwrap();
    assert_eq!(unknown.code, codes::LINT_UNKNOWN_SELECTOR);
    assert_eq!(unknown.severity, Severity::Error);
    assert_eq!(
        unknown.field_path.join("."),
        "overrides.0.conditions.status"
    );
    assert_eq!(unknown.file_path.as_deref(), Some(PATH));
}

// --- the resolver ------------------------------------------------------------------------------

#[test]
fn a_code_that_is_no_lint_keeps_the_level_it_has() {
    let resolver = Resolver::new(&config(&["[codes]\ntests = \"off\"\n"]));
    let finding = Finding {
        code: CATALOGUE.validate_only.first().unwrap(),
        ..Finding::default()
    };
    assert_eq!(resolver.resolve(&finding, &Object::default()), None);
    assert!(!resolver.reads_objects());
    let file = "[[overrides]]\nname = \"x\"\nconditions = { kinds = [\"rule\"] }\ncodes = { tests = \"off\" }\n";
    assert!(Resolver::new(&config(&[file])).reads_objects());
}

#[test]
fn a_block_the_object_does_not_have_is_judged_as_the_whole_object() {
    let file = "[[overrides]]\nname = \"x\"\nconditions = { platforms = [\"splunk\"] }\ncodes = { reliability = \"error\" }\n";
    let resolver = Resolver::new(&config(&[file]));
    let block = |platform: &str| Block {
        platforms: vec![text(platform)],
        ..Block::default()
    };
    let object = Object {
        blocks: vec![block("sentinel"), block("splunk")],
        ..Object::default()
    };
    let from = |at: usize| {
        let finding = Finding {
            code: "name_unused",
            block: Some(at),
            ..Finding::default()
        };
        resolver.resolve(&finding, &object).unwrap().from
    };
    assert_eq!(
        [from(0), from(1), from(2)],
        ["default", "override x", "override x"]
    );
}

#[test]
fn an_unknown_table_is_a_note_in_a_workspace_without_a_visibility_file() {
    let level = |resolver: &Resolver, code: &str| {
        let finding = Finding {
            code,
            ..Finding::default()
        };
        let found = resolver.resolve(&finding, &Object::default()).unwrap();
        (found.level, found.from)
    };
    let own = |level: Level| (level, "default".to_owned());
    let has = Resolver::new(&config(&[""])).with_visibility(true);
    assert_eq!(level(&has, "kql_unknown_table"), own(Level::Warning));
    let none = has.with_visibility(false);
    let when = "default: the workspace has no visibility.toml".to_owned();
    assert_eq!(level(&none, "kql_unknown_table"), (Level::Info, when));
    assert_eq!(level(&none, "kql_table_not_declared"), own(Level::Warning));
    // A setting replaces the level of the case, as any other.
    let set = config(&["[codes]\nreliability = \"error\"\n"]);
    let set = Resolver::new(&set).with_visibility(false);
    assert_eq!(
        level(&set, "kql_unknown_table"),
        (Level::Error, "[codes] reliability".to_owned())
    );
}

// --- the catalogue -----------------------------------------------------------------------------

#[test]
fn the_catalogue_is_whole() {
    use opentide_schema::configuration::lint::RETIRED_CODES;
    for lint in CATALOGUE.lints.values() {
        assert!(
            !CATALOGUE.validate_only.contains(&lint.code),
            "{}",
            lint.code
        );
        for old in lint.replaces.values().flatten() {
            assert!(
                CATALOGUE.lint(old).is_some(),
                "{} replaces {old}",
                lint.code
            );
        }
        for other in &lint.yields_to {
            assert!(
                CATALOGUE.lint(other).is_some(),
                "{} yields to {other}",
                lint.code
            );
        }
    }
    for (code, _) in RETIRED_CODES {
        assert!(!CATALOGUE.codes().any(|known| known == code), "{code}");
    }
    assert!(Catalogue::parse("lints = 1").is_err());
    let lint = |code: &str| {
        format!(
            "[[lints]]\ncode = \"{code}\"\ngroup = \"hygiene\"\ncheck = \"metadata\"\nlevel = \"info\"\n\
             judged = \"object\"\nneeds = []\nrfc = \"shipped\"\n"
        )
    };
    let listed = |codes: &[&str]| {
        let lints: String = codes.iter().map(|code| lint(code)).collect();
        Catalogue::parse(&format!("validate_only = []\n{lints}"))
    };
    let two: Vec<String> = listed(&["b", "a"]).unwrap().lints.into_keys().collect();
    assert_eq!(two, ["b", "a"]);
    let twice = listed(&["a", "b", "a"]).unwrap_err().to_string();
    assert!(twice.contains("a is listed twice"), "{twice}");
}

#[test]
fn an_engine_note_of_a_warning_is_a_case_of_its_lint() {
    let noted: Vec<&Entry> = CATALOGUE
        .lints
        .values()
        .filter(|lint| lint.note_case().is_some())
        .collect();
    assert!(!noted.is_empty());
    for lint in noted {
        assert_eq!(
            lint.note_case().unwrap().level,
            Level::Info,
            "{}",
            lint.code
        );
        assert_ne!(lint.level, Level::Info, "{}", lint.code);
    }
}

#[test]
fn a_lint_takes_codes_over_by_language_or_by_platform() {
    let gap = CATALOGUE.lint("schedule_gap").unwrap();
    let replaced = |language, platform| gap.replaced(language, platform).collect::<Vec<_>>();
    let eql = ["eql_maxspan_lookback", "eql_maxspan_window"];
    assert_eq!(replaced(Some("eql"), None), eql);
    assert_eq!(replaced(Some("eql"), Some("elastic")), eql);
    // A scope is looked up as either.
    assert_eq!(replaced(None, Some("eql")), eql);
    assert!(replaced(Some("kql"), Some("sentinel")).is_empty());
    assert!(replaced(None, None).is_empty());
}

#[test]
fn a_setting_may_name_every_lint_and_every_code_of_validate() {
    let codes: Vec<&str> = CATALOGUE.codes().collect();
    assert_eq!(
        codes.len(),
        CATALOGUE.lints.len() + CATALOGUE.validate_only.len()
    );
    assert!(codes.contains(&"schedule_gap"));
    assert!(codes.contains(&"kql_parse_error"));
}
