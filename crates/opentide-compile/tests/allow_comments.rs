//! An allow comment is no part of what a deploy sends (`specs/linting.md`,
//! "Allow comments"; #5135): every rule of the compile corpus and of the platforms'
//! fixtures gives the same payload with a comment on each of its lines that can
//! hold one.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: the workspaces are in the repository"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::{Owned, Rule, preview};
use opentide_schema::configuration::allow::{Insertion, insertion, read};
use opentide_schema::node::load;
use opentide_schema::platforms::{PLATFORMS, PlatformKey};
use opentide_schema::tree::Value;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

/// The files under `folder`, relative to it, with their text.
fn files(folder: &Path) -> Vec<(PathBuf, String)> {
    let mut found = Vec::new();
    let mut folders = vec![folder.to_path_buf()];
    while let Some(next) = folders.pop() {
        for entry in std::fs::read_dir(next).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
            } else if let Ok(text) = std::fs::read_to_string(&path) {
                found.push((path.strip_prefix(folder).unwrap().to_path_buf(), text));
            }
        }
    }
    found
}

/// `text` with `insertions` made, each at its line's own column.
fn with(text: &str, insertions: &[Insertion]) -> String {
    let mut lines: Vec<String> = text.split('\n').map(str::to_owned).collect();
    for insertion in insertions {
        let line = &mut lines[insertion.line - 1];
        let at = line
            .char_indices()
            .nth(insertion.column - 1)
            .map_or(line.len(), |(at, _)| at);
        line.insert_str(at, &format!("{}a reason", insertion.text));
    }
    lines.join("\n")
}

/// `text` with a comment wherever one can stand, and how many it has.
fn commented(text: &str) -> (String, usize) {
    let document = load(text).unwrap();
    let mut insertions: Vec<Insertion> = Vec::new();
    for line in 1..=text.lines().count() {
        let Some(insertion) = insertion(&document, line, "kql_unscoped_search") else {
            continue;
        };
        if insertions.iter().all(|other| other.line != insertion.line) {
            insertions.push(insertion);
        }
    }
    (with(text, &insertions), insertions.len())
}

/// What a deploy of each rule sends, by rule and platform.
fn payloads(files: &[(PathBuf, String)]) -> BTreeMap<(String, String), String> {
    let fs = Arc::new(MemoryFs::new());
    for (path, text) in files {
        fs.write(Path::new("/ws").join(path), text.clone());
    }
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let mut sent = BTreeMap::new();
    for object in index.family("rule") {
        let Some(root) = object.root() else { continue };
        let Some(Value::Map(blocks)) = root.get("configurations").map(|node| node.value()) else {
            continue;
        };
        let rule = Rule::new(root, Some(object.path.to_string_lossy().into_owned()));
        for block in blocks.iter() {
            let platform = block.key.to_string();
            let tenants = tenants(files, &platform);
            let key = PlatformKey::new(&platform);
            let planned = preview::preview_planned(&cx, &key, &rule, &tenants, &|_| None);
            let file = object.path.to_string_lossy().into_owned();
            sent.insert((file, platform), planned.to_compact());
        }
    }
    sent
}

/// The tenants of `platform` in the workspace's configuration.
fn tenants(files: &[(PathBuf, String)], platform: &str) -> Vec<String> {
    let name = format!("{platform}.toml");
    let Some((_, text)) = files.iter().find(|(path, _)| path.ends_with(&name)) else {
        return Vec::new();
    };
    let table: toml::Table = toml::from_str(text).unwrap();
    let tenants = table.get("tenants").and_then(toml::Value::as_array);
    tenants
        .into_iter()
        .flatten()
        .filter_map(|tenant| Some(tenant.get("name")?.as_str()?.to_owned()))
        .collect()
}

/// A workspace of each rule under `tests/fixtures/<platform>`, with one tenant
/// for each platform.
fn fixtures(repo: &Path) -> Vec<(PathBuf, String)> {
    let mut found = Vec::new();
    for platform in PLATFORMS {
        found.push((
            format!(".opentide/configurations/platforms/{}.toml", platform.id).into(),
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n".to_owned(),
        ));
        let folder = repo.join("tests/fixtures").join(platform.id);
        if !folder.is_dir() {
            continue;
        }
        for (path, text) in files(&folder) {
            let name = path.to_string_lossy().into_owned();
            if name.starts_with("rule-") {
                found.push((Path::new("objects/rules").join(name), text));
            }
        }
    }
    // Defender has none there.
    let defender = files(&repo.join("tests/golden/fixtures/defender-output/objects"));
    found.extend(
        defender
            .into_iter()
            .map(|(path, text)| (Path::new("objects").join(path), text)),
    );
    found
}

#[test]
fn no_payload_changes_with_the_comments_of_its_rule() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut platforms = BTreeSet::new();
    let mut comments = 0;
    for plain in [
        files(&repo.join("tests/golden/payloads/corpus")),
        fixtures(&repo),
    ] {
        let mut marked = plain.clone();
        for (path, text) in &mut marked {
            // A rule may keep its query in a file of its own beside it.
            if path.starts_with("objects/rules") && path.extension().is_some_and(|it| it == "yaml")
            {
                let (with_comments, count) = commented(text);
                let read = read(&load(&with_comments).unwrap());
                assert_eq!(read.len(), count, "{}", path.display());
                comments += count;
                *text = with_comments;
            }
        }
        let (before, after) = (payloads(&plain), payloads(&marked));
        assert_eq!(before.len(), after.len());
        for (rule, payload) in &before {
            assert_eq!(payload, &after[rule], "{rule:?}");
            assert!(!payload.contains("opentide:allow"), "{rule:?}");
            // A rule that does not compile has no payload to hold.
            if payload.contains("\"api_request\":") {
                platforms.insert(rule.1.clone());
            }
        }
    }
    assert!(comments > 1000, "{comments} comments");
    let all: BTreeSet<String> = PLATFORMS.iter().map(|of| of.id.to_owned()).collect();
    assert_eq!(platforms, all);
}
