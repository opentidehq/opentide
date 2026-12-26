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
use opentide_schema::{SchemaError, Surface};

use crate::Target;
use crate::generate::config::{self, Config};
use crate::generate::objects::{self, Object, ObjectKind};
use crate::generate::{Draw, exclusions, vocab};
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

/// How often the generated mode of `semantic` gives one duration of its rule a count at the edge
/// of an integer (`generate::fault::extreme_count`): one rule in this many (#3584, for #1928).
const EXTREME_COUNT_ONE_IN: u8 = 3;

/// How often the generated mode of `semantic` keeps one Splunk block whose lookback is a count at
/// the edge of an integer and runs it in the template workspace, where the dry run's minutes are
/// held to the lookback (`generate::fault::splunk_lookback_edge`): one rule in this many (#4124).
/// A drawn configuration cannot show #1928: its statuses, skew and offsets end the dry run
/// before the Splunk payload or refuse a negative lookback through another check.
const SPLUNK_EDGE_ONE_IN: u8 = 4;

/// The generated mode of `semantic`: a rule and a configuration folder drawn
/// together, the folder written into the workspace the rule is validated in.
/// A rule of any revision, valid or with one field wrong, over a folder that
/// is valid or has one field wrong.
pub fn semantic_generated(u: &mut Unstructured<'_>) {
    let mut draw = Draw::new(u);
    let (rule, config, template) = semantic_input(&mut draw);
    // The template's own settings (no skew, no offset) are what the exact value check holds.
    let config = (!template).then_some(&config);
    if let Some((validation, dry_run)) = super::semantic_run_in(rule.text.as_bytes(), config) {
        super::semantic_check(
            rule.text.as_bytes(),
            &validation,
            dry_run.as_ref(),
            template,
        );
    }
}

/// The rule and the configuration folder [`semantic_generated`] draws: a rule of either revision,
/// sometimes with a multi-byte character put in it, sometimes with an alias chain after it,
/// sometimes with a duration whose count is at the edge of an integer and sometimes with
/// exclusions, its own and shared ones (#5470). The last flag is true for a rule that keeps one
/// Splunk block with such a lookback (#4124): it runs in the template workspace, not over the
/// configuration.
fn semantic_input(draw: &mut Draw<'_, '_>) -> (Object, Config, bool) {
    let kind = if draw.flip() {
        ObjectKind::RuleV1_1
    } else {
        ObjectKind::RuleV1_0
    };
    let mut rule = objects::of_kind(draw, kind);
    let mut config = config::configuration(draw);
    // After every other choice, so that an input saved before this one reads as it did (#1926).
    if draw.chance(1, MULTIBYTE_ONE_IN) && fault::multibyte(draw, &mut rule.value).is_some() {
        rule.text = render::yaml(draw, &rule.value);
    }
    // After the multi-byte step, for the same reason (#1927).
    let chain = draw.chance(1, ALIAS_ONE_IN).then(|| alias::chain(draw));
    if let Some(chain) = &chain {
        rule.text.push_str(chain);
    }
    // After the alias step, for the same reason (#3584): the rule is written again, and the
    // chain, if any, put back after it.
    if draw.chance(1, EXTREME_COUNT_ONE_IN) && fault::extreme_count(draw, &mut rule.value).is_some()
    {
        rule.text = render::yaml(draw, &rule.value);
        if let Some(chain) = &chain {
            rule.text.push_str(chain);
        }
    }
    // After the edge-count step, for the same reason (#4124): the rule keeps one Splunk block.
    let template = draw.chance(1, SPLUNK_EDGE_ONE_IN)
        && fault::splunk_lookback_edge(draw, &mut rule.value).is_some();
    if template {
        rule.text = render::yaml(draw, &rule.value);
        if let Some(chain) = &chain {
            rule.text.push_str(chain);
        }
    }
    // After the Splunk step, for the same reason (#5470): exclusions on the rule's blocks, an
    // `exclusions.toml` over it and their platforms, in the configuration the rule runs over.
    if !template && draw.flip() {
        exclusions::add(draw, &mut [&mut rule.value], &mut config);
        rule.text = render::yaml(draw, &rule.value);
        if let Some(chain) = &chain {
            rule.text.push_str(chain);
        }
    }
    (rule, config, template)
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
    "objective::1.1",
    "rule::7.0",
    "rule::0.9",
    "threat::2.0",
    "objective::7.0",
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
        Mode::Raw => {
            revisions(rest(u));
        }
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
/// object, and migrating it again changes nothing. Returns whether `data` was a document the
/// registry was asked about.
pub fn revisions(data: &[u8]) -> bool {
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
        return false;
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
            Ok(object) => {
                migrate(family, &read.selection, object);
            }
            Err(errors) => {
                assert!(!errors.is_empty(), "{family}: a failed read with no error");
            }
        }
    }
    true
}

fn entry_count(document: &node::Document) -> usize {
    document.root_node().map_or(0, |root| match root.value() {
        opentide_schema::tree::Value::Map(entries) => entries.len(),
        _ => 0,
    })
}

/// Whether `error` is `invalid_uuid` at the `uuid` of an `objective.signals` entry: what
/// `objective::1.1` says of a definition that `objective::1.0` let through
/// (`From<ObjectiveV1_0> for ObjectiveV1_1` keeps the definition as it was).
fn is_migrated_signal_uuid(error: &SchemaError) -> bool {
    let path = error.field_path();
    error.code(Surface::Object) == opentide_core::codes::INVALID_UUID
        && matches!(
            path.as_slice(),
            [objective, signals, index, uuid]
                if objective == "objective"
                    && signals == "signals"
                    && index.parse::<usize>().is_ok()
                    && uuid == "uuid"
        )
}

/// Returns how many revisions of the family the object was migrated towards.
fn migrate(family: &str, selection: &Selection, object: &TideObject) -> usize {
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
    // registry, and is the same object. The one exception is a signal definition's `uuid` on
    // an `objective::1.0` that is not a UUIDv4: the old revision does not check it, migration
    // rewrites `metadata.schema` and nothing else, and `objective::1.1` reports it as
    // `invalid_uuid` at that `uuid`. Such an object reads back with only those findings, and
    // the rest of it is held by the read that reported nothing else.
    let from = selection.revision().identifier;
    oracles::round_trip(
        |yaml: &String| {
            let document = node::load(yaml).map_err(|e| format!("loads: {e:?}"))?;
            let read = revisions::read(&document, family).map_err(|e| format!("selects: {e}"))?;
            match read.result {
                Err(errors)
                    if from == "objective::1.0"
                        && !errors.is_empty()
                        && errors.iter().all(is_migrated_signal_uuid) =>
                {
                    Ok(moved.clone())
                }
                result => result.map_err(|e| format!("converts: {e:?}")),
            }
        },
        |object: &TideObject| node::to_yaml(object).map_err(|e| format!("does not write: {e:?}")),
        &moved,
    );
    let mut towards = 0;
    for target in revisions::revisions_of(family) {
        towards += 1;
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
    towards
}

// --- config_resolve -----------------------------------------------------------

const CONFIG_ROOT: &str = "<root>/ws/.opentide/configurations";

fn config_resolve_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match mode(u) {
        Mode::Raw => {
            config_resolve(&raw_files(rest(u)), None);
        }
        Mode::Generated => {
            let mut draw = Draw::new(u);
            let mut config = config::configuration(&mut draw);
            let lint = if draw.flip() {
                let tree = config::lint(&mut draw);
                Some(crate::generate::render::toml(&tree))
            } else {
                None
            };
            // After every other choice (#5470): an `exclusions.toml` over a rule.
            if draw.flip() {
                let mut rule = objects::rule(&mut draw, true);
                exclusions::add(&mut draw, &mut [&mut rule], &mut config);
            }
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

/// `<file byte><text>`, one file for each `\0`-separated part: the file the byte picks, once.
fn raw_files(data: &[u8]) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = Vec::new();
    for part in data.split(|b| *b == 0) {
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
    files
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
/// it was given. Returns how many of the files are TOML.
pub fn config_resolve(files: &[(String, String)], lint: Option<&str>) -> usize {
    let parsed = check_files(files);
    check_merge(&parsed);
    check_sharing(&parsed);
    check_folder(files, &parsed);
    if let Some(text) = lint
        && let Ok(tree) = config_toml::parse(text)
    {
        let _ = parse_lint_config(Some(tree.node()));
    }
    parsed.len()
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
                own_finding_lands(name, &path, text, tree, &finding);
            }
        }
        if let Some(tree) = document {
            parsed.push((name.clone(), tree));
        }
    }
    parsed
}

/// A finding of the file's own text names a key of it, or of the bundled file of the same name it
/// is layered onto. One about another file is not held to this.
fn own_finding_lands(
    name: &str,
    path: &str,
    text: &str,
    tree: &opentide_schema::tree::NodeRef,
    finding: &opentide_schema::configuration::Finding,
) {
    if finding.file_path.as_deref() == Some(path) {
        let layered = layered_json(name, tree);
        assert!(
            lands(&layered, &finding.field_path),
            "{name}: {finding:?} is on no key of\n{text}"
        );
    }
}

/// The merge keeps what it is given: one layer is itself, and the keys of
/// every layer are in the result. Returns how many keys it found in the result.
fn check_merge(parsed: &Parsed) -> usize {
    let mut kept = 0;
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
                        kept += 1;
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
    kept
}

/// Sharing: every `sharing.toml` layer, with the bundled statuses. Returns how many layers there
/// were.
fn check_sharing(parsed: &Parsed) -> usize {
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
    sharing_layers.len()
}

/// The folder resolves, or says why not; its findings land in the merge. Returns how many
/// findings it checked, `None` when the folder does not resolve.
fn check_folder(files: &[(String, String)], parsed: &Parsed) -> Option<usize> {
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
        let mut checked = 0;
        for finding in resolved.issues() {
            checked += 1;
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
        return Some(checked);
    }
    None
}

// --- vocabularies -------------------------------------------------------------

fn vocabularies_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match mode(u) {
        Mode::Raw => {
            // `<version text>\0<vocabulary document>`.
            let (version, document) = split_version(rest(u));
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

/// `<version text>\0<vocabulary document>`: the text before the first NUL, and the rest from it
/// (the NUL included).
fn split_version(data: &[u8]) -> (&[u8], &[u8]) {
    data.split_at(data.iter().position(|b| *b == 0).unwrap_or(data.len()))
}

/// `version::parse_version` on `text`: what it reads, it reads back the same
/// from what [`Version`] prints. Returns whether `text` read as a version.
pub fn versions(text: &[u8]) -> bool {
    if let Some(version) = parse_version(text) {
        let printed = version.to_string();
        assert_eq!(
            parse_version(printed.as_bytes()),
            Some(version),
            "{version:?} prints as {printed:?}, which does not read back"
        );
        // A version is its two numbers: nothing else is in the text.
        assert_eq!(printed.split('.').count(), 2, "{printed:?}");
        return true;
    }
    false
}

/// A generated vocabulary through `Vocabulary::{parse, from_file}`: a valid
/// document reads with every key it has, at its versions; a broken one is
/// read or refused, never a panic.
/// Returns whether the document was held to its keys: `false` for one with a fault.
pub fn vocabulary(document: &vocab::Document) -> bool {
    let parsed = Vocabulary::parse(&document.text, &document.file_name);
    let by_file = Vocabulary::from_file(&document.file_name, &document.text);
    assert_eq!(
        parsed.is_ok(),
        by_file.is_ok() || parsed.is_ok(),
        "parse and from_file disagree"
    );
    if document.fault.is_some() {
        return false;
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
    true
}

/// A [`Config`] as the resolver's folder (re-exported for the targets of
/// #2775, which lint and index the same workspace).
pub fn folder_of(config: &Config) -> Folder {
    config.folder(CONFIG_ROOT)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Deterministic bytes, as the generator tests draw them.
    fn bytes(seed: u64, len: usize) -> Vec<u8> {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        (0..len)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                u8::try_from((state >> 24) & 0xff).unwrap_or(0)
            })
            .collect()
    }

    fn target(name: &str) -> &'static Target {
        super::super::objects::TARGETS
            .iter()
            .find(|target| target.name == name)
            .unwrap_or_else(|| panic!("no target {name}"))
    }

    /// How many bytes of `data` the target `name` read.
    fn read_by(name: &str, data: &[u8]) -> usize {
        let mut u = Unstructured::new(data);
        assert!(target(name).call(&mut u).is_ok(), "{name}");
        data.len() - u.len()
    }

    /// A rule of `kind`, valid by construction.
    fn valid_rule(kind: ObjectKind, seed: u64) -> String {
        let data = bytes(seed, 600);
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        let value = objects::valid(&mut draw, kind);
        objects::finish_without_fault(&mut draw, kind, value).text
    }

    #[test]
    fn every_target_of_the_area_reads_its_input() {
        let data = bytes(3, 400);
        for name in ["revisions", "config_resolve", "vocabularies"] {
            assert!(read_by(name, &data) >= 1, "{name} (generated)");
            let mut raw = vec![0u8];
            raw.extend_from_slice(b"a: 1\n");
            assert!(read_by(name, &raw) >= 1, "{name} (raw)");
        }
        let mut u = Unstructured::new(&data);
        semantic_generated(&mut u);
        assert!(u.len() < data.len(), "semantic_generated read nothing");
    }

    #[test]
    fn a_document_goes_through_the_registry_and_a_non_document_does_not() {
        assert!(revisions(valid_rule(ObjectKind::RuleV1_1, 4).as_bytes()));
        assert!(revisions(b"a: 1\n"));
        assert!(!revisions(b"\xff\xfe"));
        assert!(!revisions(b"a: [\n"));
    }

    #[test]
    fn an_object_is_migrated_towards_every_revision_of_its_family() {
        for (kind, family) in [
            (ObjectKind::RuleV1_0, "rule"),
            (ObjectKind::RuleV1_1, "rule"),
            (ObjectKind::ThreatV1_0, "threat"),
            (ObjectKind::ObjectiveV1_0, "objective"),
            (ObjectKind::ObjectiveV1_1, "objective"),
        ] {
            let text = valid_rule(kind, 8);
            let document = node::load(&text).expect("a generated object is YAML");
            let read = dispatch::read(&document, family).expect("it selects a revision");
            let object = read.result.expect("it reads");
            let towards = migrate(family, &read.selection, &object);
            assert_eq!(towards, revisions::revisions_of(family).len(), "{family}");
            assert!(towards >= 1, "{family}");
        }
        assert_eq!(revisions::revisions_of("rule").len(), 2);
    }

    #[test]
    fn a_migrated_objective_may_fail_only_on_a_definition_uuid_the_old_revision_let_through() {
        let text = valid_rule(ObjectKind::ObjectiveV1_0, 8);
        let document = node::load(&text).expect("a generated object is YAML");
        let read = dispatch::read(&document, "objective").expect("it selects a revision");
        let mut object = read.result.expect("it reads");
        let TideObject::ObjectiveV1_0(old) = &mut object else {
            panic!("an objective::1.0 document reads as objective::1.0");
        };
        // A UUID version 1: `objective::1.0` does not check it, `objective::1.1` does.
        old.objective.signals[0].uuid = "00000000-0000-1000-8000-000000000001".to_owned();
        let towards = migrate("objective", &read.selection, &object);
        assert_eq!(towards, revisions::revisions_of("objective").len());
    }

    #[test]
    fn only_invalid_uuid_at_a_signal_uuid_is_a_migrated_signal_uuid() {
        let (text, uuid) = (0..32)
            .find_map(|seed| {
                let text = valid_rule(ObjectKind::ObjectiveV1_1, seed);
                let document = node::load(&text).expect("a generated object is YAML");
                let Some(TideObject::ObjectiveV1_1(valid)) =
                    revisions::read(&document, "objective")
                        .expect("it selects a revision")
                        .result
                        .ok()
                else {
                    panic!("a generated objective::1.1 is valid");
                };
                let uuid = valid.definitions().next()?.uuid.clone();
                Some((text, uuid))
            })
            .expect("a generated objective::1.1 defines a signal");
        let errors = |text: &str| {
            let document = node::load(text).expect("YAML");
            revisions::read(&document, "objective")
                .expect("it selects a revision")
                .result
                .expect_err("it does not read")
        };
        let bad_uuid = errors(&text.replace(&uuid, "00000000-0000-1000-8000-000000000001"));
        assert!(
            !bad_uuid.is_empty() && bad_uuid.iter().all(is_migrated_signal_uuid),
            "{bad_uuid:?}"
        );
        // Any other finding is not excused.
        let bad_schema = errors(&text.replace("tlp:", "tlq:"));
        assert!(
            !bad_schema.iter().all(is_migrated_signal_uuid),
            "{bad_schema:?}"
        );
    }

    #[test]
    fn the_entries_of_a_document_are_the_keys_of_its_root_map() {
        let count = |text: &str| entry_count(&node::load(text).expect("YAML"));
        assert_eq!(count("a: 1\nb: 2\nc: 3\n"), 3);
        assert_eq!(count("a: 1\n"), 1);
        assert_eq!(count("- a\n- b\n"), 0);
        assert_eq!(count("just a scalar\n"), 0);
        assert_eq!(count(""), 0);
        let kept = node::load_keeping_repeated_keys("a: 1\na: 2\n").expect("YAML");
        assert_eq!(entry_count(&kept), 2);
    }

    #[test]
    fn a_raw_configuration_input_is_a_file_a_part_by_its_byte_picked_once() {
        let mut data = vec![1u8];
        data.extend_from_slice(b"a = 1");
        data.extend_from_slice(b"\0\x02b = 2");
        let files = raw_files(&data);
        assert_eq!(
            files,
            [
                (CONFIGURATION_FILES[1].to_owned(), "a = 1".to_owned()),
                (CONFIGURATION_FILES[2].to_owned(), "b = 2".to_owned()),
            ]
        );
        // The byte picks a file modulo the files there are, and a file already taken is not
        // taken again.
        let wrap = u8::try_from(CONFIGURATION_FILES.len()).unwrap() + 1;
        let again = [&[1u8][..], b"x\0", &[wrap][..], b"y\0\x02z"].concat();
        let files = raw_files(&again);
        assert_eq!(files.len(), 2, "{files:?}");
        assert_eq!(
            files[0],
            (CONFIGURATION_FILES[1].to_owned(), "x".to_owned())
        );
        assert_eq!(files[1].0, CONFIGURATION_FILES[2]);
        // A part with no byte, and one that is not text, are no file.
        assert!(raw_files(b"").is_empty());
        assert!(raw_files(b"\0\0").is_empty());
        assert!(raw_files(b"\x03\xff\xfe").is_empty());
    }

    #[test]
    fn a_finding_lands_where_its_parent_is_in_the_tree() {
        let tree = Json::parse(r#"{"a":{"b":[1,{"c":2}]}}"#).expect("JSON");
        let path = |steps: &[&str]| steps.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        assert!(lands(&tree, &[]));
        assert!(
            lands(&tree, &path(&["zz"])),
            "a key the document lacks, whose parent is there"
        );
        assert!(lands(&tree, &path(&["a", "b", "1", "c"])));
        assert!(lands(&tree, &path(&["a", "b", "0"])));
        assert!(
            lands(&tree, &path(&["a", "b", "9"])),
            "a missing item of a list that is there"
        );
        assert!(!lands(&tree, &path(&["a", "x", "c"])));
        assert!(!lands(&tree, &path(&["a", "b", "5", "c"])));
        assert!(!lands(&tree, &path(&["a", "b", "k", "c"])));
        assert!(
            !lands(&tree, &path(&["a", "b", "0", "c", "d"])),
            "through a number"
        );
        assert!(!lands(&tree, &path(&["q", "r"])));
    }

    fn files(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(name, text)| ((*name).to_owned(), (*text).to_owned()))
            .collect()
    }

    #[test]
    fn the_files_that_are_toml_are_parsed_and_the_rest_are_left() {
        let given = files(&[
            ("deployment.toml", "a = 1\n"),
            ("paths.toml", "= not toml"),
            ("sharing.toml", "b = 2\n"),
        ]);
        let parsed = check_files(&given);
        let names: Vec<&str> = parsed.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["deployment.toml", "sharing.toml"]);
        assert_eq!(config_resolve(&given, None), 2);
        assert_eq!(config_resolve(&[], None), 0);
    }

    #[test]
    fn a_finding_of_the_files_own_text_must_land_on_a_key_of_it() {
        use opentide_schema::configuration::{Finding, Severity};
        let path = "/ws/.opentide/configurations/deployment.toml";
        let tree = config_toml::parse("a = 1\n").expect("TOML");
        let finding = |file: &str, steps: &[&str]| {
            Finding::new(
                "x",
                Severity::Error,
                steps.iter().map(|s| (*s).to_owned()).collect(),
                "m",
                Some(file),
            )
        };
        // On a key of the file, or about another file: nothing to say.
        own_finding_lands(
            "deployment.toml",
            path,
            "a = 1\n",
            &tree,
            &finding(path, &["a"]),
        );
        own_finding_lands(
            "deployment.toml",
            path,
            "a = 1\n",
            &tree,
            &finding("/ws/other.toml", &["no", "such", "key"]),
        );
        let outcome = std::panic::catch_unwind(|| {
            let tree = config_toml::parse("a = 1\n").expect("TOML");
            own_finding_lands(
                "deployment.toml",
                path,
                "a = 1\n",
                &tree,
                &finding(path, &["no", "such", "key"]),
            );
        });
        assert!(
            outcome.is_err(),
            "a finding on no key of its own file passes"
        );
    }

    #[test]
    fn the_merge_keeps_every_key_of_every_layer() {
        let one = check_files(&files(&[("deployment.toml", "x = 1\ny = 2\n")]));
        assert_eq!(check_merge(&one), 2);
        let two = check_files(&files(&[
            ("deployment.toml", "x = 1\ny = 2\n"),
            ("paths.toml", "z = 3\n"),
        ]));
        assert_eq!(check_merge(&two), 3);
        assert_eq!(check_merge(&Vec::new()), 0);
    }

    #[test]
    fn the_sharing_layers_are_the_files_named_sharing() {
        let parsed = check_files(&files(&[
            ("deployment.toml", "x = 1\n"),
            ("sharing.toml", "y = 2\n"),
            ("paths.toml", "z = 3\n"),
        ]));
        assert_eq!(check_sharing(&parsed), 1);
        assert_eq!(check_sharing(&Vec::new()), 0);
    }

    #[test]
    fn a_folder_of_files_resolves_and_its_findings_are_checked() {
        let given = files(&[("deployment.toml", "no_such_key = 1\n")]);
        let parsed = check_files(&given);
        let checked = check_folder(&given, &parsed).expect("the folder resolves");
        assert!(checked >= 1, "no finding was checked: {checked}");
        let clean = files(&[("deployment.toml", "[deployment]\n")]);
        let parsed = check_files(&clean);
        assert!(check_folder(&clean, &parsed).is_some());
    }

    #[test]
    fn the_version_text_ends_at_the_first_nul() {
        assert_eq!(split_version(b"1.2\0doc"), (&b"1.2"[..], &b"\0doc"[..]));
        assert_eq!(split_version(b"1.2"), (&b"1.2"[..], &b""[..]));
        assert_eq!(split_version(b"\0doc"), (&b""[..], &b"\0doc"[..]));
        assert_eq!(split_version(b"a\0b\0c"), (&b"a"[..], &b"\0b\0c"[..]));
        assert_eq!(split_version(b""), (&b""[..], &b""[..]));
    }

    #[test]
    fn a_version_reads_and_a_vocabulary_is_held_to_its_keys() {
        assert!(versions(b"1.2"));
        assert!(!versions(b"not a version"));
        assert!(!versions(b""));
        let (mut valid, mut broken) = (0, 0);
        for seed in 0..60 {
            let data = bytes(seed, 400);
            let mut u = Unstructured::new(&data);
            let mut draw = Draw::new(&mut u);
            let document = vocab::document(&mut draw);
            let held = vocabulary(&document);
            assert_eq!(held, document.fault.is_none(), "{}", document.text);
            if held {
                valid += 1;
            } else {
                broken += 1;
            }
        }
        assert!(valid > 0 && broken > 0, "{valid} valid, {broken} broken");
    }

    #[test]
    fn the_resolver_folder_is_the_generated_files_under_the_root() {
        let data = bytes(5, 400);
        let mut u = Unstructured::new(&data);
        let config = config::configuration(&mut Draw::new(&mut u));
        let folder = folder_of(&config);
        assert_eq!(folder.path, CONFIG_ROOT);
        assert!(!folder.files.is_empty());
        assert_eq!(folder.files.len(), config.files.len());
        assert!(folder.folders.contains(&"platforms".to_owned()));
    }

    /// What [`semantic_input`] is: the choices, one after another, each made only when it is
    /// reached.
    fn semantic_input_by_hand(draw: &mut Draw<'_, '_>) -> String {
        let kind = if draw.flip() {
            ObjectKind::RuleV1_1
        } else {
            ObjectKind::RuleV1_0
        };
        let mut rule = objects::of_kind(draw, kind);
        let mut config = config::configuration(draw);
        if draw.chance(1, MULTIBYTE_ONE_IN) && fault::multibyte(draw, &mut rule.value).is_some() {
            rule.text = render::yaml(draw, &rule.value);
        }
        let mut chain = String::new();
        if draw.chance(1, ALIAS_ONE_IN) {
            chain = alias::chain(draw);
            rule.text.push_str(&chain);
        }
        if draw.chance(1, EXTREME_COUNT_ONE_IN)
            && fault::extreme_count(draw, &mut rule.value).is_some()
        {
            rule.text = render::yaml(draw, &rule.value) + &chain;
        }
        if draw.chance(1, SPLUNK_EDGE_ONE_IN)
            && fault::splunk_lookback_edge(draw, &mut rule.value).is_some()
        {
            rule.text = render::yaml(draw, &rule.value) + &chain;
        } else if draw.flip() {
            exclusions::add(draw, &mut [&mut rule.value], &mut config);
            rule.text = render::yaml(draw, &rule.value) + &chain;
        }
        rule.text
    }

    #[test]
    fn the_semantic_input_makes_each_choice_only_when_it_is_reached() {
        let (mut multibyte, mut aliased, mut extreme, mut excluded) = (0, 0, 0, 0);
        for seed in 0..300u64 {
            let data = bytes(seed + 900, 900);
            let mut u = Unstructured::new(&data);
            let (rule, _, _) = semantic_input(&mut Draw::new(&mut u));
            let mut by_hand = Unstructured::new(&data);
            let expected = semantic_input_by_hand(&mut Draw::new(&mut by_hand));
            assert_eq!(rule.text, expected, "seed {seed}");
            assert_eq!(
                u.len(),
                by_hand.len(),
                "seed {seed}: the same bytes are read"
            );
            multibyte += usize::from(!rule.text.is_ascii());
            aliased += usize::from(rule.text.contains("&a0"));
            extreme += usize::from(
                [
                    "9223372036854775807",
                    "9223372036854775808",
                    "18446744073709551616",
                ]
                .iter()
                .any(|count| rule.text.contains(count)),
            );
            excluded += usize::from(rule.value.to_compact().contains("\"exclusions\""));
        }
        assert!(
            multibyte > 0 && aliased > 0 && extreme > 0 && excluded > 60,
            "{multibyte} multi-byte, {aliased} aliased, {extreme} at the edge of an integer, \
             {excluded} with exclusions"
        );
    }

    #[test]
    fn a_files_json_is_laid_over_the_bundled_file_of_the_same_name() {
        let bundled = Folder::bundled();
        let (name, _) = bundled.files.first().expect("the bundled folder has files");
        let tree = config_toml::parse("an_own_key = 1\n").expect("TOML");
        let Json::Object(alone) = json_of(&tree) else {
            panic!("a file is an object");
        };
        let Json::Object(layered) = layered_json(name, &tree) else {
            panic!("a layered file is an object");
        };
        assert!(
            layered.contains_key("an_own_key"),
            "the file's own key is kept"
        );
        assert!(
            layered.len() > alone.len(),
            "the bundled keys of {name} are in: {} against {}",
            layered.len(),
            alone.len()
        );
        // A file the bundle has no copy of is only itself.
        let Json::Object(unknown) = layered_json("no_such_file.toml", &tree) else {
            panic!("an object");
        };
        assert_eq!(unknown.len(), alone.len());
    }

    #[test]
    fn a_folder_checks_each_finding_against_the_file_it_names() {
        // One finding (the unknown key), none, and two (an unknown key of a second file whose
        // parent table is in that file and not in the first).
        for (given, want) in [
            (files(&[("deployment.toml", "no_such_key = 1\n")]), 1),
            (files(&[("deployment.toml", "[deployment]\n")]), 0),
            (
                files(&[
                    ("deployment.toml", "x = 1\n"),
                    (
                        "platforms/splunk.toml",
                        "[platform]\nenabled = true\nbogus = 1\n",
                    ),
                ]),
                2,
            ),
        ] {
            let parsed = check_files(&given);
            assert_eq!(check_folder(&given, &parsed), Some(want), "{given:?}");
        }
    }
}
