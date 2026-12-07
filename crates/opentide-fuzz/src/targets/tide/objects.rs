//! Tide objects and configuration from generated input (#2774): how the
//! older Tide targets read their bytes, and the targets built on the
//! generators of [`crate::generate`].
//!
//! # Reading (format 2 of `tide`, `from_node` and `semantic`, format 1 of
//! the targets below)
//!
//! The first byte is the mode. `0` (or no byte at all) is **raw**: the rest
//! is what the target always took, the bytes of a file. Any other value is
//! **generated**: the rest picks what the generators draw, and the target
//! runs on the text they write. An input saved under format 1 is the same
//! input after a `0` byte in front.

use arbitrary::Unstructured;
use opentide_core::json::Json;
use opentide_schema::configuration::{
    checks::{self, Layers},
    lint::parse_lint_config,
    merge::merge_layers,
    resolve::{Folder, Instance, resolve},
    sharing::merge_sharing,
    toml as config_toml,
};
use opentide_schema::migration;
use opentide_schema::node;
use opentide_schema::revisions::{self, Selection, TideObject, dispatch};
use opentide_schema::vocab::{Version, Vocabulary, parse_version};

use crate::Target;
use crate::generate::config::{self, Config};
use crate::generate::objects::{self, Object, ObjectKind};
use crate::generate::{Draw, vocab};
use crate::generate::{alias, fault, render};
use crate::input::rest;
use crate::oracles;

use super::CONFIGURATION_FILES;

/// The targets of this module.
pub const TARGETS: &[Target] = &[
    Target {
        name: "revisions",
        format: 1,
        run: revisions_target,
    },
    Target {
        name: "config_resolve",
        format: 1,
        run: config_resolve_target,
    },
    Target {
        name: "vocabularies",
        format: 1,
        run: vocabularies_target,
    },
];

/// How the first byte reads the rest.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// The rest is the bytes of a file.
    Raw,
    /// The rest picks what the generators draw.
    Generated,
}

/// Takes the mode byte: `0`, or no byte, is [`Mode::Raw`].
pub fn mode(u: &mut Unstructured<'_>) -> Mode {
    if u.is_empty() {
        return Mode::Raw;
    }
    match u.arbitrary::<u8>() {
        Ok(0) | Err(_) => Mode::Raw,
        Ok(_) => Mode::Generated,
    }
}

/// An object file's bytes: the rest as it is (raw), or an object drawn from
/// it (generated).
pub fn object_input(u: &mut Unstructured<'_>) -> (Vec<u8>, Option<Object>) {
    match mode(u) {
        Mode::Raw => (rest(u).to_vec(), None),
        Mode::Generated => {
            let object = objects::object(&mut Draw::new(u));
            (object.text.clone().into_bytes(), Some(object))
        }
    }
}

/// An object drawn from the rest of the input (the mode byte already read).
pub fn objects_from(u: &mut Unstructured<'_>) -> Object {
    objects::object(&mut Draw::new(u))
}

/// How often the generated mode of `semantic` ends a short text of its rule (a duration) with a
/// character of more than one byte: one rule in this many (#2992).
const MULTIBYTE_ONE_IN: u8 = 3;

/// How often the generated mode of `semantic` ends its rule with a chain of anchors and aliases
/// (`generate::alias`): one rule in this many (#2993).
const ALIAS_ONE_IN: u8 = 4;

/// The generated mode of `semantic`: a rule and a configuration folder drawn
/// together, the folder written into the workspace the rule is validated in.
/// A rule of any revision, valid or with one field wrong, over a folder that
/// is valid or has one field wrong.
pub fn semantic_generated(u: &mut Unstructured<'_>) {
    let mut draw = Draw::new(u);
    let kind = if draw.flip() {
        ObjectKind::RuleV1_1
    } else {
        ObjectKind::RuleV1_0
    };
    let mut rule = objects::of_kind(&mut draw, kind);
    let config = config::configuration(&mut draw);
    // After every other choice, so that an input saved before this one reads as it did (#1926).
    if draw.chance(1, MULTIBYTE_ONE_IN) && fault::multibyte(&mut draw, &mut rule.value).is_some() {
        rule.text = render::yaml(&mut draw, &rule.value);
    }
    // After the multi-byte step, for the same reason (#1927).
    if draw.chance(1, ALIAS_ONE_IN) {
        rule.text.push_str(&alias::chain(&mut draw));
    }
    if let Some((validation, dry_run)) = super::semantic_run_in(rule.text.as_bytes(), Some(&config))
    {
        super::semantic_check(rule.text.as_bytes(), &validation, dry_run.as_ref(), false);
    }
}

// --- revisions ----------------------------------------------------------------

const FAMILIES: [&str; 3] = ["rule", "threat", "objective"];

/// Identifiers `metadata.schema` is set to in a generated object: every
/// registered revision, other families', unregistered ones of each family,
/// and text that is none.
const SCHEMAS: &[&str] = &[
    "rule::1.0",
    "rule::1.1",
    "threat::1.0",
    "objective::1.0",
    "rule::7.0",
    "rule::0.9",
    "threat::2.0",
    "objective::1.1",
    "Rule::1.1",
    "rule",
    "rule::",
    "rule::1",
    "::1.0",
    "visibility::1.0",
    "platform::sentinel::1.0",
    "",
];

fn revisions_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match mode(u) {
        Mode::Raw => revisions(rest(u)),
        Mode::Generated => {
            let mut draw = Draw::new(u);
            let kind = draw.pick(&ObjectKind::ALL);
            let mut value = objects::valid(&mut draw, kind);
            if draw.chance(1, 4)
                && let Json::Object(root) = &mut value
                && let Some(Json::Object(metadata)) = root.get_mut("metadata")
            {
                metadata.insert("schema".to_owned(), Json::str(draw.pick(SCHEMAS)));
            }
            let object = objects::finish(&mut draw, kind, value);
            revisions(object.text.as_bytes());
        }
    }
    Ok(())
}

/// An object file through the registry (`revisions::dispatch::{select,
/// read}`) and, when it reads, through the migrations
/// (`migration::{path, chain}`, `TideObject::migrate_to`). A migrated object
/// validates: written and read back through the registry it is the same
/// object, and migrating it again changes nothing.
pub fn revisions(data: &[u8]) {
    // A reader that keeps repeated keys reads whatever the strict one reads,
    // with at least as many entries.
    if let Ok(text) = std::str::from_utf8(data)
        && let Ok(strict) = node::load(text)
    {
        let kept = node::load_keeping_repeated_keys(text)
            .unwrap_or_else(|e| panic!("keeping repeated keys refuses what load reads: {e:?}"));
        assert!(
            entry_count(&kept) >= entry_count(&strict),
            "keeping repeated keys lost an entry"
        );
    }
    let Ok(document) = node::load_bytes(data) else {
        return;
    };
    for family in FAMILIES {
        let selected = dispatch::select(&document, family);
        let read = dispatch::read(&document, family);
        // `read` is `select` and then the conversion: they agree on the row.
        match (&selected, &read) {
            (Ok(selection), Ok(read)) => {
                assert_eq!(
                    selection, &read.selection,
                    "{family}: select and read differ"
                );
            }
            (Err(rejection), Err(other)) => {
                assert_eq!(
                    rejection, other,
                    "{family}: select and read reject differently"
                );
            }
            (selected, read) => panic!("{family}: select {selected:?} but read {read:?}"),
        }
        let Ok(read) = read else {
            continue;
        };
        match &read.result {
            Ok(object) => migrate(family, &read.selection, object),
            Err(errors) => {
                assert!(!errors.is_empty(), "{family}: a failed read with no error");
            }
        }
    }
}

fn entry_count(document: &node::Document) -> usize {
    document.root_node().map_or(0, |root| match root.value() {
        opentide_schema::tree::Value::Map(entries) => entries.len(),
        _ => 0,
    })
}

fn migrate(family: &str, selection: &Selection, object: &TideObject) {
    let newest = revisions::newest(family).map(|revision| revision.identifier);
    let moved = object.clone().into_newest();
    assert_eq!(
        Some(moved.schema_identifier()),
        newest,
        "{family}: not the newest revision"
    );
    // Migrating twice changes nothing.
    oracles::idempotent(|object: &TideObject| object.clone().into_newest(), object);
    // A migrated object validates: it is written, read back through the
    // registry, and is the same object.
    oracles::round_trip(
        |yaml: &String| {
            let document = node::load(yaml).map_err(|e| format!("loads: {e:?}"))?;
            let read = revisions::read(&document, family).map_err(|e| format!("selects: {e}"))?;
            read.result.map_err(|e| format!("converts: {e:?}"))
        },
        |object: &TideObject| node::to_yaml(object).map_err(|e| format!("does not write: {e:?}")),
        &moved,
    );
    let from = selection.revision().identifier;
    for target in revisions::revisions_of(family) {
        match migration::path(from, target.identifier) {
            Ok(path) => {
                // The chain a migration walks ends at the target.
                assert_eq!(
                    path.last().map(|revision| revision.identifier),
                    Some(target.identifier),
                    "{from} to {}",
                    target.identifier
                );
                let there = object
                    .clone()
                    .migrate_to(target.identifier)
                    .unwrap_or_else(|e| {
                        panic!(
                            "path {from} to {} exists but migrating fails: {e:?}",
                            target.identifier
                        )
                    });
                assert_eq!(there.schema_identifier(), target.identifier);
                // One revision at a time and straight there agree.
                let mut stepped = object.clone();
                for revision in &path {
                    stepped = stepped
                        .migrate_to(revision.identifier)
                        .unwrap_or_else(|e| panic!("step to {} fails: {e:?}", revision.identifier));
                }
                assert_eq!(
                    stepped, there,
                    "{from} to {}: steps differ from direct",
                    target.identifier
                );
            }
            Err(_) => {
                // No way back: a migration never goes to an older revision.
                assert!(
                    object.clone().migrate_to(target.identifier).is_err(),
                    "{from} to {}: no path, but it migrates",
                    target.identifier
                );
            }
        }
    }
    // The chain over versions the input names: versions ascend strictly, each
    // within the bounds, none skipped.
    let versions: Vec<Version> = revisions::revisions_of(family)
        .iter()
        .map(|revision| Version::new(revision.id().major(), revision.id().minor()))
        .collect();
    if let (Some(first), Some(last)) = (versions.first(), versions.last()) {
        let order = migration::chain(&versions, *first, *last);
        assert_eq!(
            order.len(),
            versions.len(),
            "{family}: the chain skips a revision"
        );
    }
}

// --- config_resolve -----------------------------------------------------------

const CONFIG_ROOT: &str = "<root>/ws/.opentide/configurations";

fn config_resolve_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match mode(u) {
        Mode::Raw => {
            // `<file byte><text>`, one file for each `\0`-separated part.
            let mut files: Vec<(String, String)> = Vec::new();
            for part in rest(u).split(|b| *b == 0) {
                let Some((&pick, text)) = part.split_first() else {
                    continue;
                };
                let Ok(text) = std::str::from_utf8(text) else {
                    continue;
                };
                let name = CONFIGURATION_FILES
                    .get(usize::from(pick) % CONFIGURATION_FILES.len())
                    .copied()
                    .unwrap_or("deployment.toml");
                if !files.iter().any(|(existing, _)| existing == name) {
                    files.push((name.to_owned(), text.to_owned()));
                }
            }
            config_resolve(&files, None);
        }
        Mode::Generated => {
            let mut draw = Draw::new(u);
            let config = config::configuration(&mut draw);
            let lint = if draw.flip() {
                let tree = config::lint(&mut draw);
                Some(crate::generate::render::toml(&tree))
            } else {
                None
            };
            let files: Vec<(String, String)> = config
                .files
                .iter()
                .map(|file| (file.path.clone(), file.text.clone()))
                .collect();
            config_resolve(&files, lint.as_deref());
        }
    }
    Ok(())
}

/// Whether `path`, less its last step, leads somewhere in `tree`: a finding
/// names a key of the document (or the one a document lacks, whose parent is
/// there).
fn lands(tree: &Json, path: &[String]) -> bool {
    let Some((_, parent)) = path.split_last() else {
        return true;
    };
    let mut here = tree;
    for step in parent {
        here = match here {
            Json::Object(map) => match map.get(step.as_str()) {
                Some(next) => next,
                None => return false,
            },
            Json::Array(items) => match step.parse::<usize>().ok().and_then(|i| items.get(i)) {
                Some(next) => next,
                None => return false,
            },
            _ => return false,
        };
    }
    true
}

/// The tree of `name`'s file merged onto the bundled file of that name, as the
/// checks of a single file read it.
fn layered_json(name: &str, file: &opentide_schema::tree::NodeRef) -> Json {
    static BUNDLED: std::sync::OnceLock<Folder> = std::sync::OnceLock::new();
    let bundled = BUNDLED.get_or_init(Folder::bundled);
    let earlier = bundled
        .files
        .iter()
        .find(|(own, _)| own == name)
        .and_then(|(_, text)| config_toml::parse(text).ok());
    match earlier {
        Some(earlier) => match merge_layers([earlier.node(), file.node()]) {
            Ok(merged) => json_of(&merged),
            Err(_) => json_of(file),
        },
        None => json_of(file),
    }
}

fn json_of(tree: &opentide_schema::tree::NodeRef) -> Json {
    Json::from_node(tree.node())
}

/// The configuration entry points on `files` (path under `configurations/`,
/// text): each file parsed, checked as a buffer and as text, the folder
/// resolved, its layers merged, `lint` and `sharing` read. Every finding
/// lands on a key of its document, carries a code, and the merge keeps what
/// it was given.
pub fn config_resolve(files: &[(String, String)], lint: Option<&str>) {
    let parsed = check_files(files);
    check_merge(&parsed);
    check_sharing(&parsed);
    check_folder(files, &parsed);
    if let Some(text) = lint
        && let Ok(tree) = config_toml::parse(text)
    {
        let _ = parse_lint_config(Some(tree.node()));
    }
}

type Parsed = Vec<(String, opentide_schema::tree::NodeRef)>;

/// Each file as a buffer and as text: its findings land on its keys. The
/// files that are TOML, parsed.
fn check_files(files: &[(String, String)]) -> Parsed {
    let mut parsed: Vec<(String, opentide_schema::tree::NodeRef)> = Vec::new();
    for (name, text) in files {
        let path = format!("/ws/.opentide/configurations/{name}");
        let document = config_toml::parse(text).ok();
        let layers = Layers::default();
        for finding in
            checks::text_issues(&path, text, &layers)
                .into_iter()
                .chain(checks::buffer_issues(
                    &path,
                    text,
                    &checks::BufferContext::default(),
                ))
        {
            assert!(!finding.code.is_empty(), "{name}: {finding:?}");
            if let Some(tree) = &document {
                // A finding of the file's own text names a key of it, or of
                // the bundled file of the same name it is layered onto.
                if finding.file_path.as_deref() == Some(path.as_str()) {
                    let layered = layered_json(name, tree);
                    assert!(
                        lands(&layered, &finding.field_path),
                        "{name}: {finding:?} is on no key of\n{text}"
                    );
                }
            }
        }
        if let Some(tree) = document {
            parsed.push((name.clone(), tree));
        }
    }
    parsed
}

/// The merge keeps what it is given: one layer is itself, and the keys of
/// every layer are in the result.
fn check_merge(parsed: &Parsed) {
    let nodes: Vec<_> = parsed.iter().map(|(_, tree)| tree.node()).collect();
    if let Ok(merged) = merge_layers(nodes.iter().copied()) {
        let merged_json = json_of(&merged);
        if let Json::Object(map) = &merged_json {
            for (name, tree) in parsed {
                if let Json::Object(layer) = json_of(tree) {
                    for key in layer.keys() {
                        assert!(
                            map.contains_key(key.as_str()),
                            "{name}: the merge lost the key {key:?}"
                        );
                    }
                }
            }
        }
        if let [only] = nodes.as_slice()
            && let Ok(alone) = merge_layers([*only])
        {
            assert_eq!(
                json_of(&alone),
                json_of(&parsed[0].1),
                "one layer is not itself"
            );
        }
    }
}

/// Sharing: every `sharing.toml` layer, with the bundled statuses.
fn check_sharing(parsed: &Parsed) {
    let statuses = checks::bundled_status_names();
    let tlp: Vec<String> = crate::generate::pools::vocabulary("tlp").to_vec();
    let sharing_layers: Vec<_> = parsed
        .iter()
        .filter(|(name, _)| name == "sharing.toml")
        .map(|(_, tree)| tree.node())
        .collect();
    let sharing = merge_sharing(&sharing_layers, &statuses, &tlp);
    for issue in &sharing.issues {
        assert!(!issue.code.is_empty(), "{issue:?}");
        if let Some((layer, _)) = issue.location {
            assert!(
                layer < sharing_layers.len().max(1),
                "{issue:?}: layer {layer} of {}",
                sharing_layers.len()
            );
        }
    }
    if sharing
        .issues
        .iter()
        .any(|issue| matches!(issue.severity, opentide_core::Severity::Error))
    {
        assert!(sharing.blocks.is_empty(), "blocks left after an error");
    }
}

/// The folder resolves, or says why not; its findings land in the merge.
fn check_folder(files: &[(String, String)], parsed: &Parsed) {
    let folder = Folder {
        path: CONFIG_ROOT.to_owned(),
        files: files.to_vec(),
        folders: vec!["platforms".to_owned()],
    };
    let instance = Instance {
        workspace: Some(&folder),
        skip_parent: true,
        ..Instance::default()
    };
    if let Ok(resolved) = resolve(&instance) {
        let merged = json_of(&resolved.tree);
        for finding in resolved.issues() {
            assert!(!finding.code.is_empty(), "{finding:?}");
            // A finding names the file it is about (`context.file`) and the
            // path in that file; one with no file is on the merged tree.
            let file = finding.context.get("file").and_then(|file| file.as_str());
            let tree = match file {
                Some(name) => parsed
                    .iter()
                    .find(|(own, _)| own == name)
                    .map(|(own, tree)| layered_json(own, tree)),
                None => Some(merged.clone()),
            };
            if let Some(tree) = tree {
                assert!(
                    lands(&tree, &finding.field_path),
                    "{finding:?} is on no key of {}",
                    file.unwrap_or("the merge")
                );
            }
        }
        let _ = parse_lint_config(resolved.get("lint"));
        let _ = resolved.to_json();
        let _ = resolved.enabled_platform_ids();
    }
}

// --- vocabularies -------------------------------------------------------------

fn vocabularies_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match mode(u) {
        Mode::Raw => {
            // `<version text>\0<vocabulary document>`.
            let data = rest(u);
            let (version, document) =
                data.split_at(data.iter().position(|b| *b == 0).unwrap_or(data.len()));
            versions(version);
            if let Ok(text) = std::str::from_utf8(document.get(1..).unwrap_or_default()) {
                let _ = Vocabulary::parse(text, "fuzz.vocab.toml");
                let _ = Vocabulary::from_file("fuzz.vocab.toml", text);
            }
        }
        Mode::Generated => {
            let mut draw = Draw::new(u);
            let text = vocab::version_text(&mut draw);
            versions(text.as_bytes());
            let version = vocab::version(&mut draw);
            versions(version.to_string().as_bytes());
            vocabulary(&vocab::document(&mut draw));
        }
    }
    Ok(())
}

/// `version::parse_version` on `text`: what it reads, it reads back the same
/// from what [`Version`] prints.
pub fn versions(text: &[u8]) {
    if let Some(version) = parse_version(text) {
        let printed = version.to_string();
        assert_eq!(
            parse_version(printed.as_bytes()),
            Some(version),
            "{version:?} prints as {printed:?}, which does not read back"
        );
        // A version is its two numbers: nothing else is in the text.
        assert_eq!(printed.split('.').count(), 2, "{printed:?}");
    }
}

/// A generated vocabulary through `Vocabulary::{parse, from_file}`: a valid
/// document reads with every key it has, at its versions; a broken one is
/// read or refused, never a panic.
pub fn vocabulary(document: &vocab::Document) {
    let parsed = Vocabulary::parse(&document.text, &document.file_name);
    let by_file = Vocabulary::from_file(&document.file_name, &document.text);
    assert_eq!(
        parsed.is_ok(),
        by_file.is_ok() || parsed.is_ok(),
        "parse and from_file disagree"
    );
    if document.fault.is_some() {
        return;
    }
    let vocabulary = match by_file {
        Ok(vocabulary) => vocabulary,
        Err(error) => panic!(
            "a valid vocabulary is refused: {error:?}\n{}",
            document.text
        ),
    };
    assert_eq!(
        vocabulary.entries.len(),
        document.keys.len(),
        "{}",
        document.text
    );
    for key in &document.keys {
        let entry = vocabulary
            .entries
            .get(&key.name)
            .unwrap_or_else(|| panic!("{:?} is not in the vocabulary", key.name));
        assert_eq!(entry.version, key.added, "{:?}", key.name);
        assert_eq!(entry.removed, key.removed, "{:?}", key.name);
        for pin in [key.added, Version::new(0, 0), Version::new(9, 9)] {
            assert_eq!(
                entry.active_at(pin),
                pin.admits(key.added, key.removed),
                "{:?} at {pin:?}",
                key.name
            );
        }
    }
}

/// A [`Config`] as the resolver's folder (re-exported for the targets of
/// #2775, which lint and index the same workspace).
pub fn folder_of(config: &Config) -> Folder {
    config.folder(CONFIG_ROOT)
}
