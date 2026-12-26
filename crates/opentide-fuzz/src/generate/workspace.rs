//! A Tide workspace in memory (#2775): the objects of [`super::objects`]
//! with the references between them drawn over the whole set, a
//! configuration folder ([`super::config`]), a `lint.toml` and the files a
//! repository holds that are not objects, written into a
//! [`MemoryFs`].
//!
//! Half of the workspaces with a rule give their rules exclusions, their own
//! and shared ones ([`super::exclusions`], #5470).
//!
//! A valid object here reads without a finding alone. The fields that name
//! another object (a rule's `detection_model`, a threat's `chaining`, an
//! objective's `threats`, a signal's `parent`) are drawn here, over the UUIDs
//! of the workspace: most of them name an object that exists, some a UUID
//! nothing holds, some the same UUID in another case. Some UUIDs are used by
//! two objects; some values are written in a spelling that only a safe fix
//! corrects (`high` for `High`); some file names are the ones lint expects,
//! most are not; a file may carry a byte-order mark or `\r\n` line ends.
//!
//! [`workspace`] draws a whole workspace; [`linked`] and [`file_text`] draw
//! one object over a [`Names`], for a target that edits one file at a time.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use arbitrary::Unstructured;
use opentide_core::json::Json;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions};

use super::config::{self, Config};
use super::objects::{self, ObjectKind};
use super::{Draw, exclusions, pools, render, sysdig};
use crate::choose;

/// The workspace's root in the filesystem.
pub const ROOT: &str = "/ws";

/// The folder of each family, under `objects/`.
pub const FAMILIES: [(&str, &str); 3] = [
    ("rule", "rules"),
    ("threat", "threats"),
    ("objective", "objectives"),
];

/// The UUIDs a workspace holds, by family, and its signals' UUIDs: what a
/// reference field names.
#[derive(Debug, Clone, Default)]
pub struct Names {
    /// The rules' UUIDs.
    pub rules: Vec<String>,
    /// The threats' UUIDs.
    pub threats: Vec<String>,
    /// The objectives' UUIDs.
    pub objectives: Vec<String>,
    /// The signals' UUIDs.
    pub signals: Vec<String>,
}

impl Names {
    /// Takes in the UUIDs of `value`, an object of `kind`.
    pub fn add(&mut self, kind: ObjectKind, value: &Json) {
        let Some(uuid) = uuid_of(value) else {
            return;
        };
        match kind.family() {
            "rule" => self.rules.push(uuid),
            "threat" => self.threats.push(uuid),
            _ => {
                self.objectives.push(uuid);
                for signal in signals(value) {
                    if let Some(Json::Str(id)) = signal.get("uuid") {
                        self.signals.push(id.clone());
                    }
                }
            }
        }
    }
}

fn signals(value: &Json) -> Vec<&Json> {
    match value
        .get("objective")
        .and_then(|objective| objective.get("signals"))
    {
        Some(Json::Array(items)) => items.iter().collect(),
        _ => Vec::new(),
    }
}

/// The `metadata.uuid` of an object.
pub fn uuid_of(value: &Json) -> Option<String> {
    match value.get("metadata")?.get("uuid")? {
        Json::Str(uuid) => Some(uuid.clone()),
        _ => None,
    }
}

/// Gives `value` the UUID `uuid`.
pub fn set_uuid(value: &mut Json, uuid: &str) {
    if let Json::Object(root) = value
        && let Some(Json::Object(metadata)) = root.get_mut("metadata")
    {
        metadata.insert("uuid".to_owned(), Json::str(uuid));
    }
}

/// Something a reference names: an existing UUID, mostly; else one nothing
/// holds, or an existing one in upper case.
fn target(draw: &mut Draw<'_, '_>, pool: &[String]) -> String {
    if pool.is_empty() || draw.chance(1, 6) {
        return draw.uuid();
    }
    let name = draw.pick_ref(pool).clone();
    if draw.chance(1, 8) {
        name.to_uppercase()
    } else {
        name
    }
}

/// `value`, an object of `kind`, with the fields that name another object
/// drawn over `names`.
pub fn link(draw: &mut Draw<'_, '_>, kind: ObjectKind, value: &mut Json, names: &Names) {
    let Json::Object(root) = value else {
        return;
    };
    match kind.family() {
        "rule" => {
            if draw.flip() {
                let pool: Vec<String> = names
                    .objectives
                    .iter()
                    .chain(&names.signals)
                    .cloned()
                    .collect();
                root.insert("detection_model".to_owned(), Json::Str(target(draw, &pool)));
            }
        }
        "threat" => {
            if let Some(Json::Object(body)) = root.get_mut("threat")
                && draw.flip()
            {
                let relations = pools::vocabulary("chaining_relations");
                let links = (0..=draw.below(3))
                    .map(|_| {
                        let relation = if relations.is_empty() || draw.chance(1, 8) {
                            "precedes".to_owned()
                        } else {
                            draw.pick_ref(relations).clone()
                        };
                        Json::object([
                            ("relation", Json::Str(relation)),
                            ("vector", Json::Str(target(draw, &names.threats))),
                        ])
                    })
                    .collect();
                body.insert("chaining".to_owned(), Json::Array(links));
            }
        }
        _ => {
            if let Some(Json::Object(body)) = root.get_mut("objective") {
                if draw.flip() {
                    let threats = (0..=draw.below(3))
                        .map(|_| Json::Str(target(draw, &names.threats)))
                        .collect();
                    body.insert("threats".to_owned(), Json::Array(threats));
                }
                if let Some(Json::Array(items)) = body.get_mut("signals") {
                    let own: Vec<String> = items
                        .iter()
                        .filter_map(|signal| match signal.get("uuid") {
                            Some(Json::Str(id)) => Some(id.clone()),
                            _ => None,
                        })
                        .collect();
                    for signal in items.iter_mut() {
                        if let Json::Object(signal) = signal
                            && draw.chance(1, 4)
                        {
                            let pool: Vec<String> =
                                own.iter().chain(&names.signals).cloned().collect();
                            signal.insert("parent".to_owned(), Json::Str(target(draw, &pool)));
                        }
                    }
                }
            }
        }
    }
}

/// The words of the vocabularies whose fields a safe fix corrects.
fn vocabulary_words() -> &'static std::collections::HashSet<String> {
    static WORDS: std::sync::OnceLock<std::collections::HashSet<String>> =
        std::sync::OnceLock::new();
    WORDS.get_or_init(|| {
        [
            "severity",
            "impact",
            "leverage",
            "viability",
            "tlp",
            "criticality",
            "killchain",
            "chaining_relations",
            "detection.methodology",
        ]
        .into_iter()
        .flat_map(|field| pools::vocabulary(field).iter().cloned())
        .collect()
    })
}

/// A vocabulary word in a spelling a safe fix corrects.
fn respell(draw: &mut Draw<'_, '_>, word: &str) -> String {
    choose!(*draw;
        1 => word.to_lowercase(),
        1 => word.to_uppercase(),
        1 => word.replace(' ', "_"),
        1 => word.replace([' ', '_'], "-").to_lowercase(),
        else 1 => format!("{} ", word.replace(' ', "")),
    )
}

/// Writes some vocabulary words of `value` in another case, with `_` or `-`
/// for a space: what `validate` reports as `vocab_unknown` with a safe fix.
pub fn respelled(draw: &mut Draw<'_, '_>, value: &mut Json) {
    match value {
        Json::Str(text) => {
            if vocabulary_words().contains(text.as_str()) && draw.chance(1, 3) {
                *text = respell(draw, text);
            }
        }
        Json::Array(items) => items.iter_mut().for_each(|item| respelled(draw, item)),
        Json::Object(map) => map.values_mut().for_each(|item| respelled(draw, item)),
        _ => {}
    }
}

/// Gives a rule's Elastic and Graylog blocks a schedule the engine advises
/// against (a zero or very long lookback, a window longer than the interval):
/// what `opentide lint` reports as block findings.
pub fn advised(draw: &mut Draw<'_, '_>, value: &mut Json) {
    let Json::Object(root) = value else {
        return;
    };
    let Some(Json::Object(blocks)) = root.get_mut("configurations") else {
        return;
    };
    if let Some(Json::Object(elastic)) = blocks.get_mut("elastic")
        && draw.chance(2, 3)
    {
        let lookback = Json::str(draw.pick(&["0m", "2h", "90m", "30s"]));
        match elastic.get_mut("scheduling") {
            Some(Json::Object(scheduling)) => {
                scheduling.insert("lookback".to_owned(), lookback);
            }
            _ => {
                elastic.insert(
                    "scheduling".to_owned(),
                    Json::object([("interval", Json::str("5m")), ("lookback", lookback)]),
                );
            }
        }
    }
    if let Some(Json::Object(graylog)) = blocks.get_mut("graylog")
        && !graylog.contains_key("aggregation")
        && let Some(Json::Object(schedule)) = graylog.get_mut("schedule")
        && draw.chance(2, 3)
    {
        schedule.shift_remove("cron");
        schedule.insert("window".to_owned(), Json::str("1h"));
        schedule.insert("every".to_owned(), Json::str("5m"));
    }
}

/// One object of `kind` over `names`: valid, with its references drawn and
/// some of its values respelled, before a fault is injected.
pub fn linked(draw: &mut Draw<'_, '_>, kind: ObjectKind, names: &Names) -> Json {
    let mut value = objects::valid(draw, kind);
    link(draw, kind, &mut value, names);
    if draw.chance(1, 3) {
        respelled(draw, &mut value);
    }
    if draw.chance(1, 3) {
        advised(draw, &mut value);
    }
    value
}

/// A file's placeholder marker (one in ten), line ends (`\r\n`, one in twelve)
/// and byte-order mark (one in sixteen).
fn decorate(draw: &mut Draw<'_, '_>, mut text: String) -> Vec<u8> {
    // A value `opentide new` marked, for lint's placeholders check.
    if draw.chance(1, 10) {
        let lines = text.lines().count().max(1);
        let at = draw.below(lines);
        text = text
            .split_inclusive('\n')
            .enumerate()
            .map(|(index, line)| {
                if index == at && !line.trim().is_empty() {
                    let (body, end) = line
                        .strip_suffix('\n')
                        .map_or((line, ""), |body| (body, "\n"));
                    format!("{body} # opentide:placeholder{end}")
                } else {
                    line.to_owned()
                }
            })
            .collect();
    }
    if draw.chance(1, 12) {
        text = text.replace('\n', "\r\n");
    }
    if draw.chance(1, 16) {
        text.insert(0, '\u{feff}');
    }
    text.into_bytes()
}

/// The bytes of an object file: the YAML of `value` (one in five has a field
/// wrong, `finish`), with a byte-order mark one time in sixteen and `\r\n`
/// line ends one in twelve. Returns whether a fault was injected too.
pub fn file_text(draw: &mut Draw<'_, '_>, kind: ObjectKind, value: Json) -> (Vec<u8>, bool) {
    let object = objects::finish(draw, kind, value);
    let fault = object.fault.is_some();
    (decorate(draw, object.text), fault)
}

/// [`file_text`] with no field broken.
pub fn valid_file_text(draw: &mut Draw<'_, '_>, kind: ObjectKind, value: Json) -> Vec<u8> {
    let object = objects::finish_without_fault(draw, kind, value);
    decorate(draw, object.text)
}

/// One file of the workspace.
#[derive(Debug, Clone)]
pub struct Entry {
    /// Its path from the root (`objects/rules/a.yaml`).
    pub path: String,
    /// What it is, for an object file.
    pub kind: Option<ObjectKind>,
    /// Its `metadata.uuid`, for an object file.
    pub uuid: Option<String>,
    /// Its bytes.
    pub bytes: Vec<u8>,
    /// Whether a field of it was broken.
    pub fault: bool,
}

/// A generated workspace.
#[derive(Debug, Clone, Default)]
pub struct Workspace {
    /// Every file that is not configuration, in the order they were drawn.
    pub entries: Vec<Entry>,
    /// The configuration folder.
    pub config: Config,
    /// The text of `lint.toml`, when the workspace has one.
    pub lint: Option<String>,
    /// The text of `paths.toml`, when the workspace has one.
    pub paths: Option<String>,
    /// The Sysdig tenants' snapshots (`generate::sysdig`): each file's path
    /// from the root, and its text.
    pub sysdig: Vec<(String, String)>,
}

fn stem(draw: &mut Draw<'_, '_>, value: &Json) -> String {
    let name = match value.get("name") {
        Some(Json::Str(name)) => name.clone(),
        _ => String::new(),
    };
    choose!(*draw;
        2 => expected_or_slug(draw, &name),
        1 => draw.slug(),
        else 1 => uuid_of(value).unwrap_or_else(|| draw.slug()),
    )
}

/// The stem lint expects of an object called `name`, or a slug when it
/// expects none.
fn expected_or_slug(draw: &mut Draw<'_, '_>, name: &str) -> String {
    opentide_workspace::lint::stems::expected_stem(name, "slug")
        .filter(|stem| !stem.is_empty())
        .unwrap_or_else(|| draw.slug())
}

/// The path of an object file of `family`: in its folder, mostly with the
/// name lint expects or a slug, sometimes `.yml`, `.debug.yaml`, nested or
/// with no folder of its own.
fn place(draw: &mut Draw<'_, '_>, family: &str, stem: &str, taken: &[Entry]) -> String {
    let folder = FAMILIES
        .iter()
        .find(|(name, _)| *name == family)
        .map_or("rules", |(_, folder)| folder);
    let suffix = choose!(*draw;
        2 => ".yml",
        1 => ".debug.yaml",
        else 9 => ".yaml",
    );
    let nested = if draw.chance(1, 10) { "team/" } else { "" };
    let mut path = format!("objects/{folder}/{nested}{stem}{suffix}");
    let mut copy = 0;
    while taken.iter().any(|entry| entry.path == path) {
        copy += 1;
        path = format!("objects/{folder}/{nested}{stem}-{copy}{suffix}");
    }
    path
}

/// A `lint.toml`'s tree: each check enabled or not with a severity and a
/// severity for single codes (or `off`), the `[filenames]` convention (a style,
/// a pattern, a style of its own for a kind of object) and the metadata the
/// objects must hold. One in eight is [`config::lint`]'s (which draws a style
/// `lint` refuses), one in sixteen has a value nothing accepts.
pub fn lint_settings(draw: &mut Draw<'_, '_>) -> Json {
    if draw.chance(1, 8) {
        return config::lint(draw);
    }
    let levels = ["error", "warning", "info"];
    let mut settings = Json::object::<String>([]);
    let Json::Object(tables) = &mut settings else {
        return settings;
    };
    for (check, codes) in [
        (
            "filenames",
            &[
                "filename_mismatch",
                "yaml_parse",
                "name_missing",
                "filename_pattern",
            ][..],
        ),
        (
            "metadata",
            &["metadata_recommended", "reviewed_before_modified"][..],
        ),
        ("recommended", &["recommended_field_missing"][..]),
        ("placeholders", &["placeholder"][..]),
        ("queries", &[][..]),
    ] {
        if !draw.chance(2, 3) {
            continue;
        }
        let mut table = Json::object::<String>([]);
        if let Json::Object(map) = &mut table {
            if draw.flip() {
                map.insert("enabled".to_owned(), Json::Bool(draw.chance(3, 4)));
            }
            if draw.chance(1, 3) {
                map.insert("severity".to_owned(), Json::str(draw.pick(&levels)));
            }
            if !codes.is_empty() && draw.chance(1, 3) {
                let code = draw.pick(codes);
                let level = draw.pick(&["error", "warning", "info", "off"]);
                map.insert("codes".to_owned(), Json::object([(code, Json::str(level))]));
            }
            if check == "filenames" {
                if draw.flip() {
                    map.insert(
                        "style".to_owned(),
                        Json::str(draw.pick(&["slug", "name", "none"])),
                    );
                }
                if draw.chance(1, 4) {
                    let pattern = draw.pick(&["[a-z0-9-]+", "[a-z]+(-[a-z0-9]+)*", ".*"]);
                    map.insert("pattern".to_owned(), Json::str(pattern));
                }
                if draw.chance(1, 4) {
                    let kind = draw.pick(&["rules", "threats", "objectives"]);
                    let style = draw.pick(&["slug", "name", "none"]);
                    map.insert(kind.to_owned(), Json::object([("style", Json::str(style))]));
                }
            }
            if check == "metadata" && draw.flip() {
                let keys = [
                    "author",
                    "organisation",
                    "tlp",
                    "contributors",
                    "reviewed",
                    "version",
                ];
                let required = (0..=draw.below(3))
                    .map(|_| Json::str(draw.pick(&keys)))
                    .collect();
                map.insert("required".to_owned(), Json::Array(required));
            }
        }
        tables.insert(check.to_owned(), table);
    }
    // A value no check accepts.
    if draw.chance(1, 16) {
        tables.insert(
            "filenames".to_owned(),
            Json::object([("style", Json::str("bogus")), ("pattern", Json::str("("))]),
        );
    }
    settings
}

/// Three or four objects of one family given one name and one UUID prefix, so
/// that lint gives them the collision names `<stem>`, `<stem>-<prefix>` and
/// `<stem>-<prefix>-<n>`: the positions of those objects, one workspace in six.
fn share_a_stem(draw: &mut Draw<'_, '_>, values: &mut [(ObjectKind, Json)]) -> Vec<usize> {
    if values.len() < 3 || !draw.chance(1, 6) {
        return Vec::new();
    }
    let family = values[draw.below(values.len())].0.family();
    let members: Vec<usize> = values
        .iter()
        .enumerate()
        .filter(|(_, (kind, _))| kind.family() == family)
        .map(|(position, _)| position)
        .take(4)
        .collect();
    if members.len() < 3 {
        return Vec::new();
    }
    let name = draw.name();
    let prefix: String = members
        .first()
        .and_then(|&first| uuid_of(&values[first].1))
        .unwrap_or_default()
        .chars()
        .take(8)
        .collect();
    for &position in &members {
        let value = &mut values[position].1;
        if let Json::Object(root) = value {
            root.insert("name".to_owned(), Json::Str(name.clone()));
        }
        let rest: String = uuid_of(value).unwrap_or_default().chars().skip(8).collect();
        set_uuid(value, &format!("{prefix}{rest}"));
    }
    members
}

/// A file moved onto the name another object's file should have: lint then
/// finds the other file misnamed and cannot rename it (the name is taken), one
/// workspace in six.
fn swap_names(draw: &mut Draw<'_, '_>, entries: &mut [Entry]) {
    if entries.len() < 2 || !draw.chance(1, 6) {
        return;
    }
    let (a, b) = (draw.below(entries.len()), draw.below(entries.len()));
    if a == b {
        return;
    }
    let folder = |entry: &Entry| entry.path.split('/').nth(1).map(str::to_owned);
    let name = |entry: &Entry| {
        let text = String::from_utf8_lossy(&entry.bytes);
        let line = text
            .lines()
            .find_map(|line| line.trim_start_matches('\u{feff}').strip_prefix("name:"))?;
        Some(line.trim().to_owned())
    };
    let (Some(folder_a), Some(folder_b)) = (folder(&entries[a]), folder(&entries[b])) else {
        return;
    };
    let Some(wanted) = name(&entries[b])
        .and_then(|name| opentide_workspace::lint::stems::expected_stem(&name, "slug"))
        .filter(|stem| !stem.is_empty())
    else {
        return;
    };
    let path = format!("objects/{folder_b}/{wanted}.yaml");
    if folder_a == folder_b
        && entries[a].kind.is_some()
        && entries.iter().all(|entry| entry.path != path)
    {
        entries[a].path = path;
    }
}

/// The stem of a file among those [`share_a_stem`] made: the plain one, the
/// one with the UUID prefix, one with a counter after it, or any other.
fn collision_stem(draw: &mut Draw<'_, '_>, value: &Json) -> String {
    let name = match value.get("name") {
        Some(Json::Str(name)) => name.clone(),
        _ => String::new(),
    };
    let slug = opentide_workspace::lint::stems::expected_stem(&name, "slug").unwrap_or(name);
    let prefix: String = uuid_of(value).unwrap_or_default().chars().take(8).collect();
    choose!(*draw;
        1 => slug,
        1 => format!("{slug}-{prefix}"),
        1 => format!("{slug}-{prefix}-{}", 1 + draw.below(2)),
        else 1 => stem(draw, value),
    )
}

/// One workspace in four holds Sysdig tenants' snapshots, and up to two
/// Sysdig rules that name what they hold (pushed to `entries`).
fn sysdig_snapshots(draw: &mut Draw<'_, '_>, entries: &mut Vec<Entry>) -> Vec<(String, String)> {
    if !draw.chance(1, 4) {
        return Vec::new();
    }
    let (files, names) = sysdig::snapshot(draw);
    for _ in 0..draw.below(3) {
        let uuid = draw.uuid();
        let text = sysdig::rule(draw, &names, &uuid);
        let stem = draw.slug();
        let path = place(draw, "rule", &stem, entries);
        entries.push(Entry {
            path,
            kind: Some(ObjectKind::RuleV1_0),
            uuid: Some(uuid),
            bytes: text.into_bytes(),
            fault: false,
        });
    }
    files
}

/// Up to two files that are no object, or a broken one.
fn broken_files(draw: &mut Draw<'_, '_>, entries: &mut Vec<Entry>) {
    for _ in 0..draw.below(3) {
        let (path, bytes): (&str, &[u8]) = choose!(*draw;
            1 => ("objects/rules/broken.yaml", b"metadata: [unclosed\n"),
            1 => ("objects/threats/binary.yaml", b"\xff\xfe not text"),
            1 => ("objects/objectives/empty.yaml", b""),
            1 => (
                "objects/rules/no-uuid.yaml",
                b"name: no uuid\nmetadata:\n  name: x\n",
            ),
            1 => ("notes/readme.yaml", b"metadata:\n  uuid: elsewhere\n"),
            else 1 => ("objects/rules/list.yaml", b"- not\n- a mapping\n"),
        );
        if entries.iter().all(|entry| entry.path != path) {
            entries.push(Entry {
                path: path.to_owned(),
                kind: None,
                uuid: None,
                bytes: bytes.to_vec(),
                fault: true,
            });
        }
    }
}

/// Gives the rules exclusions, writes their files again and adds the shared
/// ones and the platforms to `config` ([`exclusions::add`]).
fn exclude(
    draw: &mut Draw<'_, '_>,
    entries: &mut [Entry],
    mut rules: Vec<(usize, Json)>,
    config: &mut Config,
) {
    let mut values: Vec<&mut Json> = rules.iter_mut().map(|(_, value)| value).collect();
    let added = exclusions::add(draw, &mut values, config);
    for (at, (position, value)) in rules.iter().enumerate() {
        if let Some(entry) = entries.get_mut(*position) {
            let text = render::yaml(draw, value);
            entry.bytes = decorate(draw, text);
            entry.fault |= added.rule.is_some_and(|(spoiled, _)| spoiled == at);
        }
    }
}

/// A workspace: up to four rules, three threats and three objectives with
/// their references drawn over each other, the files that are not objects,
/// a configuration folder, a `lint.toml` and a `paths.toml`.
pub fn workspace(draw: &mut Draw<'_, '_>) -> Workspace {
    let mut kinds = Vec::new();
    for _ in 0..draw.below(5) {
        kinds.push(if draw.flip() {
            ObjectKind::RuleV1_1
        } else {
            ObjectKind::RuleV1_0
        });
    }
    kinds.extend((0..draw.below(4)).map(|_| ObjectKind::ThreatV1_0));
    kinds.extend((0..draw.below(4)).map(|_| ObjectKind::ObjectiveV1_0));
    // Every object first, so a reference can name any of them.
    let mut values: Vec<(ObjectKind, Json)> = kinds
        .into_iter()
        .map(|kind| (kind, objects::valid(draw, kind)))
        .collect();
    // A UUID used twice: the index keeps one and reports the other.
    if values.len() > 1 && draw.chance(1, 8) {
        let from = draw.below(values.len());
        let to = draw.below(values.len());
        if let Some(uuid) = values.get(from).and_then(|(_, value)| uuid_of(value))
            && let Some((_, value)) = values.get_mut(to)
        {
            set_uuid(value, &uuid);
        }
    }
    let shared = share_a_stem(draw, &mut values);
    let mut names = Names::default();
    for (kind, value) in &values {
        names.add(*kind, value);
    }
    let mut entries: Vec<Entry> = Vec::new();
    // Each rule as its file is written, and its place in `entries`.
    let mut rules: Vec<(usize, Json)> = Vec::new();
    for (position, (kind, mut value)) in values.into_iter().enumerate() {
        link(draw, kind, &mut value, &names);
        if draw.chance(1, 3) {
            respelled(draw, &mut value);
        }
        if draw.chance(1, 3) {
            advised(draw, &mut value);
        }
        let stem = if shared.contains(&position) {
            collision_stem(draw, &value)
        } else {
            stem(draw, &value)
        };
        let uuid = uuid_of(&value);
        let object = objects::finish(draw, kind, value);
        let fault = object.fault.is_some();
        let bytes = decorate(draw, object.text);
        if kind.family() == "rule" {
            rules.push((entries.len(), object.value));
        }
        let path = place(draw, kind.family(), &stem, &entries);
        entries.push(Entry {
            path,
            kind: Some(kind),
            uuid,
            bytes,
            fault,
        });
    }
    swap_names(draw, &mut entries);
    broken_files(draw, &mut entries);
    let mut config = if draw.chance(3, 4) {
        config::configuration_without_fault(draw)
    } else {
        config::configuration(draw)
    };
    let lint = draw
        .chance(3, 4)
        .then(|| render::toml(&lint_settings(draw)));
    let paths = draw.chance(1, 8).then(|| {
        choose!(*draw;
            1 => "[paths.objects]\nrule = \"detections/\"\n".to_owned(),
            1 => "[paths.objects]\nrule = \"objects/rules/\"\n".to_owned(),
            else 1 => "[paths.objects]\nrule = \"objects/rules/team/\"\n".to_owned(),
        )
    });
    let sysdig = sysdig_snapshots(draw, &mut entries);
    // From the unread bytes, last first, and without reading them: the index target draws its
    // operations after the workspace, and an input saved before this reads them as it did (#5470).
    if !rules.is_empty() {
        let unread = draw.unread_from_the_end();
        let mut u = Unstructured::new(&unread);
        let mut later = Draw::new(&mut u);
        if later.flip() {
            exclude(&mut later, &mut entries, rules, &mut config);
        }
    }
    Workspace {
        entries,
        config,
        lint,
        paths,
        sysdig,
    }
}

impl Workspace {
    /// The workspace written to the folder `dir` on disk: the same files
    /// [`Self::fs`] holds, relative to it. Errors are ignored: a file not
    /// written is a smaller workspace, which is what a fuzz run wants.
    pub fn write_to(&self, dir: &Path) {
        let put = |relative: &str, bytes: &[u8]| {
            let target = dir.join(relative);
            if let Some(parent) = target.parent() {
                let _created = std::fs::create_dir_all(parent);
            }
            let _written = std::fs::write(target, bytes);
        };
        for (_, folder) in FAMILIES {
            let _created = std::fs::create_dir_all(dir.join("objects").join(folder));
        }
        let _created = std::fs::create_dir_all(dir.join(".opentide/configurations/platforms"));
        for file in &self.config.files {
            put(
                &format!(".opentide/configurations/{}", file.path),
                file.text.as_bytes(),
            );
        }
        if let Some(lint) = &self.lint {
            put(".opentide/configurations/lint.toml", lint.as_bytes());
        }
        if let Some(paths) = &self.paths {
            put(".opentide/configurations/paths.toml", paths.as_bytes());
        }
        for entry in &self.entries {
            put(&entry.path, &entry.bytes);
        }
        for (path, text) in &self.sysdig {
            put(path, text.as_bytes());
        }
    }

    /// The workspace written into a fresh [`MemoryFs`], under [`ROOT`].
    pub fn fs(&self) -> Arc<MemoryFs> {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir(Path::new(ROOT).join(".opentide/configurations/platforms"));
        for (_, folder) in FAMILIES {
            fs.create_dir(Path::new(ROOT).join("objects").join(folder));
        }
        for file in &self.config.files {
            fs.write(
                Path::new(ROOT)
                    .join(".opentide/configurations")
                    .join(&file.path),
                file.text.as_str(),
            );
        }
        if let Some(lint) = &self.lint {
            fs.write(
                Path::new(ROOT).join(".opentide/configurations/lint.toml"),
                lint.as_str(),
            );
        }
        if let Some(paths) = &self.paths {
            fs.write(
                Path::new(ROOT).join(".opentide/configurations/paths.toml"),
                paths.as_str(),
            );
        }
        for entry in &self.entries {
            fs.write(Path::new(ROOT).join(&entry.path), entry.bytes.clone());
        }
        for (path, text) in &self.sysdig {
            fs.write(Path::new(ROOT).join(path), text.as_str());
        }
        fs
    }
}

/// How a workspace opens: the repository is [`ROOT`].
pub fn options() -> Options {
    Options {
        roots: RootOptions {
            repo: Some(PathBuf::from(ROOT)),
            cwd: PathBuf::from(ROOT),
            ..RootOptions::default()
        },
    }
}

/// Opens the workspace over `fs`; `None` when its configuration cannot be
/// read (a generated configuration may have one field wrong).
pub fn open(fs: &Arc<MemoryFs>) -> Option<opentide_workspace::Workspace> {
    opentide_workspace::Workspace::open(Arc::clone(fs) as Arc<dyn FileSystem>, options()).ok()
}

/// The bytes a deterministic spread of inputs is read from: 4 KiB of a
/// multiplicative sequence per `seed`. For the tests of the generators and of
/// the targets that draw from them.
#[cfg(test)]
pub(crate) fn spread(seed: u32) -> Vec<u8> {
    (0..4096u32)
        .map(|i| {
            let mixed = i
                .wrapping_mul(2_654_435_761)
                .wrapping_add(seed.wrapping_mul(40_503));
            u8::try_from((mixed >> 13) & 0xff).unwrap_or(0)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;

    fn drawn(bytes: &[u8]) -> Workspace {
        let mut u = Unstructured::new(bytes);
        workspace(&mut Draw::new(&mut u))
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("workspace.rs"),
            0x3b13_ebef_dcf8_2174,
            |written| {
                for seed in 0..300 {
                    written.add(&drawn(&spread(seed)));
                }
            },
        );
    }

    /// A generated workspace opens at [`ROOT`], as its repository and its
    /// working directory: the paths the targets compare are under it.
    #[test]
    fn a_workspace_opens_at_the_root_as_repository_and_working_directory() {
        let options = options();
        assert_eq!(options.roots.repo.as_deref(), Some(Path::new(ROOT)));
        assert_eq!(options.roots.cwd, Path::new(ROOT));
        let workspace = open(&drawn(&spread(0)).fs()).expect("a spread workspace opens");
        assert_eq!(workspace.cwd(), Path::new(ROOT));
        assert_eq!(workspace.roots().repo, Path::new(ROOT));
    }

    #[test]
    fn a_workspace_on_disk_holds_the_files_of_the_one_in_memory() {
        let workspace = drawn(&spread(7));
        let dir = tempfile::tempdir().expect("a scratch folder");
        workspace.write_to(dir.path());
        let fs = workspace.fs();
        for entry in &workspace.entries {
            assert_eq!(
                std::fs::read(dir.path().join(&entry.path)).ok().as_deref(),
                fs.read(&Path::new(ROOT).join(&entry.path)).ok().as_deref(),
                "{}",
                entry.path
            );
        }
        for file in &workspace.config.files {
            assert!(
                dir.path()
                    .join(".opentide/configurations")
                    .join(&file.path)
                    .is_file()
            );
        }
    }

    fn entry(path: &str, name: &str) -> Entry {
        Entry {
            path: path.to_owned(),
            kind: Some(ObjectKind::RuleV1_0),
            uuid: None,
            bytes: format!("name: {name}\n").into_bytes(),
            fault: false,
        }
    }

    /// The bytes that make `swap_names` act (the chance of one in six) and pick entries `a`, `b`
    /// out of two.
    fn swap(entries: &mut [Entry], a: u8, b: u8) {
        let bytes = [5, a, b];
        let mut u = Unstructured::new(&bytes);
        swap_names(&mut Draw::new(&mut u), entries);
    }

    #[test]
    fn a_file_moves_onto_the_name_another_objects_file_should_have() {
        // Two entries are enough, in one folder, and the file moves whichever way they are drawn.
        for (a, b) in [(0, 1), (1, 0)] {
            let mut entries = [
                entry("objects/rules/one.yaml", "First Rule"),
                entry("objects/rules/two.yaml", "Second Rule"),
            ];
            swap(&mut entries, a, b);
            let wanted = ["first-rule", "second-rule"][usize::from(b)];
            let moved = &entries[usize::from(a)].path;
            assert_eq!(moved, &format!("objects/rules/{wanted}.yaml"), "{a} {b}");
        }
    }

    #[test]
    fn a_file_never_moves_onto_its_own_name() {
        let mut entries = [
            entry("objects/rules/one.yaml", "First Rule"),
            entry("objects/rules/two.yaml", "Second Rule"),
        ];
        swap(&mut entries, 1, 1);
        assert_eq!(entries[0].path, "objects/rules/one.yaml");
        assert_eq!(entries[1].path, "objects/rules/two.yaml");
    }

    #[test]
    fn a_file_stays_in_its_folder() {
        let mut entries = [
            entry("objects/rules/one.yaml", "First Rule"),
            entry("objects/threats/two.yaml", "Second Rule"),
        ];
        swap(&mut entries, 0, 1);
        assert_eq!(entries[0].path, "objects/rules/one.yaml");
        assert_eq!(entries[1].path, "objects/threats/two.yaml");
    }

    #[test]
    fn an_empty_input_is_an_empty_workspace_that_opens() {
        let workspace = drawn(&[]);
        assert!(workspace.entries.is_empty());
        let fs = workspace.fs();
        assert!(open(&fs).is_some());
    }

    #[test]
    fn the_spread_draws_every_family_and_a_reference_of_each_kind() {
        let (mut rules, mut threats, mut objectives) = (0, 0, 0);
        let (mut detection, mut chaining, mut threats_field, mut parent) = (0, 0, 0, 0);
        let mut broken = 0;
        for seed in 0..200 {
            for entry in drawn(&spread(seed)).entries {
                let text = String::from_utf8_lossy(&entry.bytes);
                match entry.kind.map(ObjectKind::family) {
                    Some("rule") => rules += 1,
                    Some("threat") => threats += 1,
                    Some("objective") => objectives += 1,
                    _ => broken += 1,
                }
                detection += usize::from(text.contains("detection_model"));
                chaining += usize::from(text.contains("chaining"));
                threats_field +=
                    usize::from(text.contains("threats:") || text.contains("\"threats\""));
                parent += usize::from(text.contains("parent"));
            }
        }
        for (what, count) in [
            ("rules", rules),
            ("threats", threats),
            ("objectives", objectives),
            ("odd files", broken),
            ("detection_model", detection),
            ("chaining", chaining),
            ("objective threats", threats_field),
            ("signal parent", parent),
        ] {
            assert!(count > 0, "the spread never drew {what}");
        }
    }

    #[test]
    fn a_generated_workspace_opens_unless_its_configuration_is_wrong() {
        let mut opened = 0;
        for seed in 0..100 {
            let workspace = drawn(&spread(seed));
            if open(&workspace.fs()).is_some() {
                opened += 1;
            } else {
                assert!(
                    workspace.config.fault.is_some() || workspace.paths.is_some(),
                    "seed {seed}: it does not open and nothing was broken"
                );
            }
        }
        assert!(opened > 50, "{opened} of 100 open");
    }

    #[test]
    fn a_respelled_word_is_the_same_word() {
        let mut u = Unstructured::new(&[3, 1, 4, 1, 5, 9, 2, 6]);
        let mut draw = Draw::new(&mut u);
        for word in ["High", "Data Breach", "clear"] {
            for _ in 0..8 {
                let spelled = respell(&mut draw, word);
                let fold = |text: &str| {
                    text.chars()
                        .filter(|c| c.is_alphanumeric())
                        .flat_map(char::to_lowercase)
                        .collect::<String>()
                };
                assert_eq!(fold(&spelled), fold(word), "{spelled}");
            }
        }
    }

    #[test]
    fn a_vocabulary_word_is_respelled_in_each_of_five_ways() {
        let respell_with = |arm: u8| {
            let data = [arm, 0, 0];
            let mut u = Unstructured::new(&data);
            respell(&mut Draw::new(&mut u), "Foo Bar_baz")
        };
        assert_eq!(respell_with(0), "foo bar_baz");
        assert_eq!(respell_with(1), "FOO BAR_BAZ");
        assert_eq!(respell_with(2), "Foo_Bar_baz");
        assert_eq!(respell_with(3), "foo-bar-baz");
        assert_eq!(respell_with(4), "FooBar_baz ");
    }

    #[test]
    fn the_files_that_are_not_objects_come_in_all_six_kinds() {
        let mut seen: std::collections::BTreeMap<String, Vec<u8>> =
            std::collections::BTreeMap::new();
        for seed in 0..600 {
            for entry in drawn(&spread(seed))
                .entries
                .into_iter()
                .filter(|e| e.kind.is_none())
            {
                seen.insert(entry.path, entry.bytes);
            }
        }
        let want: [(&str, &[u8]); 6] = [
            ("objects/rules/broken.yaml", b"metadata: [unclosed\n"),
            ("objects/threats/binary.yaml", b"\xff\xfe not text"),
            ("objects/objectives/empty.yaml", b""),
            (
                "objects/rules/no-uuid.yaml",
                b"name: no uuid\nmetadata:\n  name: x\n",
            ),
            ("notes/readme.yaml", b"metadata:\n  uuid: elsewhere\n"),
            ("objects/rules/list.yaml", b"- not\n- a mapping\n"),
        ];
        for (path, bytes) in want {
            assert_eq!(seen.get(path).map(Vec::as_slice), Some(bytes), "{path}");
        }
        assert_eq!(seen.len(), 6);
    }

    #[test]
    fn a_workspace_opens_at_its_root_with_that_root_as_the_working_directory() {
        let roots = options().roots;
        assert_eq!(roots.repo, Some(PathBuf::from(ROOT)));
        assert_eq!(roots.cwd, PathBuf::from(ROOT));
    }

    #[test]
    fn a_colliding_stem_is_the_slug_the_slug_with_a_prefix_or_a_stem_of_its_own() {
        let value = Json::object([
            ("name", Json::str("My Rule")),
            (
                "metadata",
                Json::object([("uuid", Json::str("12345678-aaaa-bbbb-cccc-000000000000"))]),
            ),
        ]);
        let with = |arm: u8| {
            // The second byte is what `stem` would draw from, were it called.
            let data = [arm, 2, 0, 0, 0, 0, 0, 0];
            let mut u = Unstructured::new(&data);
            collision_stem(&mut Draw::new(&mut u), &value)
        };
        assert_eq!(with(0), "my-rule");
        // `stem`'s own draw, from the byte after the arm's, is a slug of words.
        assert_ne!(with(3), "my-rule");
        assert_eq!(with(1), "my-rule-12345678");
        assert_eq!(with(2), "my-rule-12345678-1");
    }

    #[test]
    fn the_spread_draws_each_of_the_three_paths_files() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..600 {
            seen.extend(drawn(&spread(seed)).paths);
        }
        for want in [
            "[paths.objects]\nrule = \"detections/\"\n",
            "[paths.objects]\nrule = \"objects/rules/\"\n",
            "[paths.objects]\nrule = \"objects/rules/team/\"\n",
        ] {
            assert!(seen.contains(want), "never drawn: {want:?}");
        }
        assert_eq!(seen.len(), 3);
    }

    /// The draw of a workspace of one object reads no byte to choose a second
    /// object to give its UUID: the bytes it reads are counted, for two inputs
    /// of the spread. A change to what the generators draw moves these numbers.
    #[test]
    fn a_single_object_draws_no_choice_of_a_second_to_share_its_uuid() {
        for (seed, consumed) in [(52, 545), (65, 244)] {
            let bytes = spread(seed);
            let mut u = Unstructured::new(&bytes);
            let workspace = workspace(&mut Draw::new(&mut u));
            let objects = workspace
                .entries
                .iter()
                .filter(|e| e.kind.is_some())
                .count();
            assert_eq!(objects, 1, "seed {seed}");
            assert_eq!(bytes.len() - u.len(), consumed, "seed {seed}");
        }
    }
}
