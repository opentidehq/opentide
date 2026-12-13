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
use opentide_compile::write_back::reverse::{self, Seg};
use opentide_compile::write_back::yaml::{self, Op, Value};
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

/// The corpus rule each platform's cases are written into, and the extra
/// files its compile needs (a tenant).
fn template(platform: &str) -> (&'static str, &'static str, Vec<(&'static str, String)>) {
    let corpus = repo().join("tests/fixtures/tide_corpus/current");
    let config = |name: &str| {
        std::fs::read_to_string(corpus.join(".opentide/configurations/platforms").join(name))
            .unwrap()
    };
    match platform {
        "sentinel" => (
            "rule-0001-sentinel-kql.yaml",
            "00000000-0000-4000-8003-000000000001",
            vec![],
        ),
        "splunk" => (
            "rule-0003-splunk-spl.yaml",
            "00000000-0000-4000-8003-000000000003",
            vec![],
        ),
        "elastic" => (
            "rule-0009-elastic-kql.yaml",
            "00000000-0000-4000-8003-000000000009",
            vec![],
        ),
        "microsoft_defender" => (
            "rule-0002-defender-kql.yaml",
            "00000000-0000-4000-8003-000000000002",
            vec![],
        ),
        "crowdstrike" => (
            "rule-0006-crowdstrike-deploy-only.yaml",
            "00000000-0000-4000-8003-000000000006",
            vec![(
                "crowdstrike.toml",
                format!(
                    "{}\n[[tenants]]\nname = \"prod\"\n[tenants.setup]\nssl = true\ncustomer_id = \"ABCDEF-01\"\napi = \"US-1\"\n",
                    config("crowdstrike.toml")
                ),
            )],
        ),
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

fn workspace(rule_file: &str, rule: &str, extra: &[(&str, String)]) -> Workspace {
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
        Path::new("/ws/objects/rules").join(rule_file),
        rule.to_owned(),
    );
    for (name, text) in extra {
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

fn candidates<'a>(json: &'a Json, segs: &[Seg]) -> Vec<&'a Json> {
    let Some((first, rest)) = segs.split_first() else {
        return vec![json];
    };
    match first {
        Seg::Key(name) => json
            .get(name)
            .map(|next| candidates(next, rest))
            .unwrap_or_default(),
        Seg::Index(index) => json
            .as_array()
            .and_then(|items| items.get(*index))
            .map(|next| candidates(next, rest))
            .unwrap_or_default(),
        Seg::AnyIndex => json
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .flat_map(|next| candidates(next, rest))
                    .collect()
            })
            .unwrap_or_default(),
    }
}

fn same(compiled: &Json, held: &Json) -> bool {
    match (compiled, held) {
        (Json::Str(a), Json::Str(b)) => a.trim_end() == b.trim_end(),
        (a, b) => a == b,
    }
}

/// Every case of every platform: `(platform, case, field, held, text)`.
fn cases() -> Vec<(String, String, String, Json, String)> {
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
            out.push((
                platform.file_name().unwrap().to_string_lossy().into_owned(),
                path.file_stem().unwrap().to_string_lossy().into_owned(),
                get("field").as_str().unwrap().to_owned(),
                get("held"),
                get("text").as_str().unwrap().to_owned(),
            ));
        }
    }
    out.sort_by(|a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
    out
}

#[test]
fn every_reverse_fixture_gives_its_text_and_compiles_back_to_its_held_value() {
    let all = cases();
    assert!(all.len() >= 13, "{} fixtures", all.len());
    for (platform, case, field_id, held, text) in all {
        let name = format!("{platform}/{case}");
        let field = reverse::fields(&platform)
            .iter()
            .find(|field| field.id == field_id)
            .unwrap_or_else(|| panic!("{name}: {platform} has no reverse mapping for {field_id}"));
        // Held to text.
        assert_eq!(field.text(&held), Ok(Value::Text(text.clone())), "{name}");
        // Text to held: write the text where the rule keeps the field, compile.
        let (file, uuid, extra) = template(&platform);
        let corpus = std::fs::read_to_string(
            repo()
                .join("tests/fixtures/tide_corpus/current/objects/rules")
                .join(file),
        )
        .unwrap();
        let block_has = |source: &str| {
            let document = opentide_schema::node::load(source).unwrap();
            let mut at = document
                .root_node()
                .unwrap()
                .get("configurations")
                .unwrap()
                .get(&platform);
            for key in field.block {
                at = at.and_then(|node| node.get(key));
            }
            at.is_some()
        };
        let path: Vec<yaml::Seg> = match field.shared {
            Some(shared) if !block_has(&corpus) => {
                shared.iter().map(|key| yaml::Seg::key(key)).collect()
            }
            _ => ["configurations", platform.as_str()]
                .into_iter()
                .chain(field.block.iter().copied())
                .map(yaml::Seg::key)
                .collect(),
        };
        let written = yaml::apply(
            &corpus,
            &[Op::Set {
                path,
                value: Value::Text(text.clone()),
            }],
        )
        .unwrap();
        let ws = workspace(file, &written, &extra);
        let owned = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved).unwrap();
        let index = ws.index().clone();
        let cx = owned.context(&index);
        let object = index.get("rule", uuid).unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        let compiled = preview::compile_tenant(
            &cx,
            PlatformId::parse(&platform).unwrap(),
            &rule,
            "prod",
            &Inputs::dry_run(None),
        )
        .unwrap_or_else(|error| panic!("{name}: {}", error.reason));
        let found: Vec<&Json> = field
            .body
            .iter()
            .filter_map(|pattern| reverse::split(pattern, true))
            .flat_map(|segs| candidates(&compiled, &segs))
            .collect();
        assert!(
            found.iter().any(|value| same(value, &held)),
            "{name}: compiling {text:?} gives {:?}, not {held:?}",
            found
                .iter()
                .map(|value| value.to_compact())
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn every_field_with_a_reverse_mapping_has_a_reverse_fixture() {
    let all = cases();
    for platform in [
        "sentinel",
        "splunk",
        "elastic",
        "microsoft_defender",
        "crowdstrike",
    ] {
        for field in reverse::fields(platform) {
            assert!(
                all.iter()
                    .any(|case| case.0 == platform && case.2 == field.id),
                "{platform}.{} has no reverse fixture",
                field.id
            );
        }
    }
    // The fixtures name only fields that have a mapping.
    for (platform, case, field, ..) in &all {
        assert!(
            reverse::fields(platform)
                .iter()
                .any(|candidate| candidate.id == field),
            "{platform}/{case}: no reverse mapping for {field}"
        );
    }
}
