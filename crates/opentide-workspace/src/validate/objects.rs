//! The checks of one object: its UUID's format, its schema, its vocabulary
//! values, its configured values, its deprecated fields, its platform
//! blocks, its vendor ids, its references and its chaining relations.

use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::sync::{Arc, OnceLock};

use opentide_schema::node::Document;
use opentide_schema::objects::platform::deprecation::{deprecated_fields, marks_a_field};
use opentide_schema::revisions::dispatch::{self, Rejection, Selection};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{Resolved, Selector, VocabRef, Vocabularies, Vocabulary, quote};
use opentide_schema::{SchemaError, Surface};
use serde_json::Value as Json;

use super::states;
use crate::diagnostic::Diagnostic;
use crate::fs::FileSystem;
mod signals;

use crate::index::{Index, Object, holds_name};

/// The platform blocks a rule may carry.
pub const PLATFORMS: [&str; opentide_schema::platforms::COUNT] = opentide_schema::platforms::IDS;

/// Leaf names of the fields that hold another object's UUID, and the family
/// they name.
const REFERENCE_LEAVES: [(&str, &str); 3] = [
    ("threats", "threat"),
    ("detection_model", "objective"),
    ("vector", "threat"),
];

/// What the per-object checks read about the whole workspace, built once
/// per run.
pub struct Graph<'a> {
    /// The workspace's loaded objects.
    pub index: &'a Index,
    /// The bundled vocabularies and the workspace's object vocabularies.
    pub vocabularies: Vocabularies,
    /// Each object's and signal's name, by UUID, with its family: made on
    /// the first reference that names no object, which a run narrowed to one
    /// file of a large workspace seldom has (#2122).
    names: std::sync::OnceLock<HashMap<String, (String, String)>>,
    /// `[[statuses]]` names of `deployment.toml`.
    pub statuses: Vec<String>,
    /// `[[responders]]` names of `deployment.toml`.
    pub responders: Vec<String>,
    /// The platforms deploy sends to; `None` when no rule is schema-checked.
    pub enabled: Option<BTreeSet<String>>,
    /// Each platform's `[platform]` key that misspells `enabled`.
    pub misspelled_enabled: HashMap<String, String>,
    /// Where each platform's configuration lives, for the messages.
    pub platform_files: HashMap<String, String>,
    /// The configuration's Graylog tenants, which the Graylog advisories read.
    pub graylog_tenants: Vec<opentide_schema::objects::platform::graylog::ConfiguredTenant>,
    /// The enabled platforms' `[[modifiers]]`, which a rule's blocks are
    /// checked under as each tenant receives them ([`super::modified`]).
    pub modifiers: Vec<super::modified::PlatformModifiers>,
    /// What the exclusion checks read: the dates and the configured tenants.
    pub exclusions: super::exclusions::Context,
    /// What each vocabulary selector accepts, resolved once per run
    /// ([`Graph::resolve`]): every object's fields ask the same few.
    resolved: std::sync::Mutex<HashMap<Selector, std::sync::Arc<Resolved>>>,
}

/// The name of `object`, or its UUID when it has none.
pub(crate) fn object_name(object: &Object) -> String {
    object
        .root()
        .and_then(|root| root.get("name"))
        .map_or_else(|| object.uuid.clone(), |name| name.to_string())
}

impl<'a> Graph<'a> {
    /// The graph of `index`, with `vocabularies` and the configuration's
    /// `deployment` table.
    pub fn new(index: &'a Index, vocabularies: Vocabularies, deployment: Option<Node<'_>>) -> Self {
        Self::with_objects(
            index,
            with_object_vocabularies(index, vocabularies),
            deployment,
        )
    }

    /// [`Graph::new`] with `vocabularies` that already hold the object
    /// vocabularies of `index` ([`with_object_vocabularies`]): a workspace
    /// keeps them from one run to the next (#2122).
    pub(crate) fn with_objects(
        index: &'a Index,
        vocabularies: Vocabularies,
        deployment: Option<Node<'_>>,
    ) -> Self {
        let statuses = deployment
            .map(opentide_schema::configuration::checks::status_names)
            .unwrap_or_default();
        let responders = deployment.map(responder_names).unwrap_or_default();
        Self {
            index,
            vocabularies,
            names: std::sync::OnceLock::new(),
            statuses,
            responders,
            enabled: None,
            misspelled_enabled: HashMap::new(),
            platform_files: HashMap::new(),
            graylog_tenants: Vec::new(),
            modifiers: Vec::new(),
            exclusions: super::exclusions::Context::default(),
            resolved: std::sync::Mutex::default(),
        }
    }

    /// The values `selector` accepts ([`Vocabularies::resolve`]), resolved
    /// on the first ask and shared after it: resolving built a set of a
    /// whole vocabulary for every field of every object, a fifth of
    /// `validate` on the heavy workspace (#817).
    pub fn resolve(&self, selector: &Selector) -> std::sync::Arc<Resolved> {
        let cached = self
            .resolved
            .lock()
            .ok()
            .and_then(|cache| cache.get(selector).cloned());
        if let Some(found) = cached {
            return found;
        }
        let resolved = std::sync::Arc::new(self.vocabularies.resolve(selector));
        if let Ok(mut cache) = self.resolved.lock() {
            cache
                .entry(selector.clone())
                .or_insert_with(|| std::sync::Arc::clone(&resolved));
        }
        resolved
    }

    /// Each object's and signal's name, by UUID, with its family.
    fn names(&self) -> &HashMap<String, (String, String)> {
        self.names.get_or_init(|| {
            let mut names: HashMap<String, (String, String)> = HashMap::new();
            for (family, objects) in &self.index.objects {
                for object in objects.values() {
                    names.insert(object.uuid.clone(), (family.clone(), object_name(object)));
                }
            }
            for signal in self.index.signals.values() {
                let name = signal
                    .node
                    .node()
                    .get("name")
                    .map_or_else(|| signal.uuid.clone(), |name| name.to_string());
                names
                    .entry(signal.uuid.clone())
                    .or_insert(("signal".to_owned(), name));
            }
            names
        })
    }

    /// Whether `uuid` is an object of `family` (or a signal, for `signal`), in any case: UUIDs
    /// compare without regard to case (RFC 0011), one folded lookup for an object
    /// ([`Index::object`]) and for a signal ([`Index::signal`]).
    fn has(&self, family: &str, uuid: &str) -> bool {
        if family == "signal" {
            return self.index.signal(uuid).is_some();
        }
        self.index.object(family, uuid).is_some()
    }

    /// The UUID of the object of `family` whose name `value` most likely
    /// means (`suggest_ref`), by the engines' one suggestion rule.
    fn suggest_ref(&self, family: &str, value: &str) -> Option<String> {
        let mut candidates: Vec<(&str, &str)> = self
            .names()
            .iter()
            .filter(|(_, (kind, _))| kind == family)
            .map(|(uuid, (_, name))| (uuid.as_str(), name.as_str()))
            .collect();
        candidates.sort_unstable();
        let name = opentide_core::suggest::closest(value, candidates.iter().map(|(_, n)| *n))?;
        candidates
            .iter()
            .find(|(_, candidate)| *candidate == name)
            .map(|(uuid, _)| (*uuid).to_owned())
    }

    fn format_invalid_ref(&self, family: &str, value: &str) -> String {
        match self.suggest_ref(family, value) {
            Some(uuid) => {
                let label = self
                    .names()
                    .get(uuid.as_str())
                    .map_or_else(|| uuid.clone(), |(_, name)| name.clone());
                format!(
                    "Unknown {family} reference {} — did you mean {} ({uuid})?",
                    quote(value),
                    quote(&label)
                )
            }
            None => format!("Unknown {family} reference {}", quote(value)),
        }
    }
}

/// The `[[responders]]` names of a `deployment` table.
fn responder_names(deployment: Node<'_>) -> Vec<String> {
    let Some(Value::Seq(responders)) = deployment.get("responders").map(Node::value) else {
        return Vec::new();
    };
    responders
        .iter()
        .filter_map(|responder| responder.get("name"))
        .filter(|name| holds_name(*name))
        .map(|name| name.to_string())
        .collect()
}

/// `vocabularies` with the vocabulary of each family's objects of `index`,
/// keyed by UUID and named by each object's name: what they are made of is
/// what [`crate::Invalidation::identity_changed`] says changed.
pub(crate) fn with_object_vocabularies(
    index: &Index,
    mut vocabularies: Vocabularies,
) -> Vocabularies {
    for family in opentide_schema::vocab::OBJECT_TYPES {
        if let Some(vocabulary) = object_vocabulary(index, family) {
            vocabularies.insert(vocabulary);
        }
    }
    vocabularies
}

thread_local! {
    /// [`object_vocabulary_steps`].
    static OBJECT_VOCABULARY_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts the objects put in an object vocabulary on this thread: for the
/// test that holds an edit that keeps every object's name to none (a work
/// count, not a wall clock).
#[cfg(test)]
pub(crate) fn object_vocabulary_steps() -> usize {
    OBJECT_VOCABULARY_STEPS.get()
}

/// The vocabulary of a family's objects, keyed by UUID.
fn object_vocabulary(index: &Index, family: &str) -> Option<Vocabulary> {
    use opentide_core::json::{Json as Ordered, Object as OrderedObject};
    let objects = index.objects.get(family)?;
    OBJECT_VOCABULARY_STEPS.set(OBJECT_VOCABULARY_STEPS.get() + objects.len());
    let keys = objects
        .values()
        .map(|object| {
            Ordered::object([
                ("id", Ordered::Str(object.uuid.clone())),
                ("name", Ordered::Str(object_name(object))),
            ])
        })
        .collect();
    let table = OrderedObject::from([
        ("name".to_owned(), Ordered::str(family)),
        ("field".to_owned(), Ordered::str(family)),
        ("key".to_owned(), Ordered::str("id")),
        ("keys".to_owned(), Ordered::Array(keys)),
    ]);
    Vocabulary::from_object(table, family).ok()
}

/// Parses, ahead of the first check of an object of revision `identifier`,
/// what that check reads once per process and keeps: the revision's schema
/// and every bundled vocabulary its fields name. A long-running host (the
/// language server) calls it on a thread of its own while it loads the
/// workspace, so the first check does not parse them.
pub fn warm_up(identifier: &str) {
    let Some(schema) = revision_schema(identifier) else {
        return;
    };
    let vocabularies = Vocabularies::bundled();
    for field in vocabulary_fields(schema) {
        let _ = vocabularies.get(&field);
    }
}

/// The vocabulary fields the `tide.vocab` keys of `schema` name, at any
/// depth: the one a key names, or for `true`, the property's own name.
fn vocabulary_fields(schema: &Json) -> BTreeSet<String> {
    fn walk(schema: &Json, property: Option<&str>, out: &mut BTreeSet<String>) {
        match schema {
            Json::Object(map) => {
                let vocab = match map.get("tide.vocab") {
                    Some(Json::Bool(true)) => property,
                    Some(Json::String(vocab)) => Some(vocab.as_str()),
                    Some(Json::Array(list)) => list.first().and_then(Json::as_str),
                    _ => None,
                };
                if let Some(reference) = vocab.and_then(|v| v.parse::<VocabRef>().ok()) {
                    out.insert(reference.field);
                }
                for (key, value) in map {
                    match (key.as_str(), value) {
                        ("properties", Json::Object(properties)) => {
                            for (name, value) in properties {
                                walk(value, Some(name), out);
                            }
                        }
                        ("$defs" | "definitions", _) => walk(value, None, out),
                        _ => walk(value, property, out),
                    }
                }
            }
            Json::Array(list) => list.iter().for_each(|value| walk(value, property, out)),
            _ => {}
        }
    }
    let mut out = BTreeSet::new();
    walk(schema, None, &mut out);
    out
}

/// The JSON Schema of an object revision, with its `tide.*` keys and its
/// vocabulary pins applied: what the vocabulary walk reads
/// (`index["metaschemas"]`, `build_schema_source_for_identifier`).
pub fn revision_schema(identifier: &str) -> Option<&'static Json> {
    bundled_revision(identifier).map(|revision| &revision.schema)
}

/// An object revision's schema, and whether it marks a field deprecated.
struct Revision {
    schema: Json,
    deprecates: bool,
}

/// [`revision_schema`], with what one look at the whole schema tells.
fn bundled_revision(identifier: &str) -> Option<&'static Revision> {
    use opentide_schema::objects::fields::{OBJECT_REVISIONS, model_schema};
    // Each made on its first use: a workspace rarely holds every revision.
    static SCHEMAS: [OnceLock<Option<Revision>>; OBJECT_REVISIONS.len()] =
        [const { OnceLock::new() }; OBJECT_REVISIONS.len()];
    let index = OBJECT_REVISIONS.iter().position(|id| *id == identifier)?;
    SCHEMAS[index]
        .get_or_init(|| {
            let mut schema = model_schema(identifier)?.clone();
            if let Some(pins) = opentide_schema::PinTable::bundled().get(identifier) {
                opentide_schema::generate::schema::apply_pins(&mut schema, pins);
            }
            let deprecates = marks_a_field(&schema);
            Some(Revision { schema, deprecates })
        })
        .as_ref()
}

/// The findings of one object: its errors and its warnings.
#[derive(Debug, Default, Clone)]
pub struct Found {
    /// Errors.
    pub issues: Vec<Diagnostic>,
    /// Warnings.
    pub warnings: Vec<Diagnostic>,
}

/// What [`check_object`] runs.
#[derive(Debug, Clone, Copy)]
pub struct ObjectChecks {
    /// `uuid-format`.
    pub uuid_format: bool,
    /// `schema`.
    pub schema: bool,
    /// Whether the run checks each rule's own shard (a narrow run), rather
    /// than the whole state directory once.
    pub check_shard: bool,
}

/// A displaced copy of an object (another file with the same UUID), or an
/// indexed object: what the per-object checks read.
pub struct Subject<'d> {
    /// The UUID the index keys it by.
    pub uuid: &'d str,
    /// Its family.
    pub family: &'d str,
    /// Its file.
    pub path: &'d Path,
    /// Its document.
    pub document: &'d Arc<Document>,
}

/// The finding a run narrowed to rule `subject` (`validate --file`) files on
/// the rule for its own deployment state shard, located in the rule as
/// [`check_object`] locates its findings, before
/// [`annotate`](super::annotate::annotate) places it: none when the shard is
/// missing or usable. A full run reports the shards on themselves instead.
pub fn shard_issue(
    subject: &Subject<'_>,
    fs: &dyn FileSystem,
    workspace: &Path,
) -> Option<Diagnostic> {
    let Err(Some(error)) = states::check_shard(fs, workspace, subject.uuid) else {
        return None;
    };
    let shard = error.path.clone().unwrap_or_default();
    let mut issue = Diagnostic::error(error.code, error.message)
        .object(subject.uuid, subject.family)
        .file(subject.path)
        .with("shard", shard.display().to_string());
    issue.yaml_line = subject.document.locator().yaml_line(&issue.field_path);
    Some(issue)
}

/// Every check of one object.
pub fn check_object(
    subject: &Subject<'_>,
    graph: &Graph<'_>,
    checks: ObjectChecks,
    fs: &dyn FileSystem,
    workspace: &Path,
) -> Found {
    let mut found = Found::default();
    let Some(root) = subject.document.root_node() else {
        return found;
    };
    if checks.uuid_format {
        found.issues.extend(uuid_format_issue(subject, root));
        found
            .issues
            .extend(signal_uuid_issues(subject, root, graph));
    }
    if checks.schema {
        schema_checks(subject, graph, root, &mut found);
        if subject.family == "rule" {
            rule_checks(subject, graph, checks, fs, workspace, &mut found);
            let (issues, warnings) = super::exclusions::issues(subject, root, &graph.exclusions);
            found.issues.extend(issues);
            found.warnings.extend(warnings);
        }
        if subject.family == "rule" {
            use opentide_schema::objects::platform::google_secops::advisories::{
                SECTION_ALIAS, aliased_sections,
            };
            found
                .issues
                .extend(aliased_sections(root).into_iter().map(|alias| {
                    let mut diagnostic = new_issue(subject, SECTION_ALIAS, alias.message())
                        .at(alias.field_path())
                        .suggest(Some(alias.suggestion()));
                    diagnostic.yaml_line = Some(alias.yaml_line);
                    diagnostic
                }));
        }
        found.issues.extend(references(subject, root, graph));
        if subject.family == "threat" {
            let (issues, warnings) = chaining(subject, root, graph);
            found.issues.extend(issues);
            found.warnings.extend(warnings);
        }
    }
    let mut issues = merge_reference_findings(found.issues);
    let mut warnings = found.warnings;
    let locator = subject.document.locator();
    for issue in issues.iter_mut().chain(warnings.iter_mut()) {
        if issue.yaml_line.is_none() {
            issue.yaml_line = locator.yaml_line(&issue.field_path);
        }
    }
    Found { issues, warnings }
}

/// An error on `subject`'s object file.
fn new_issue(subject: &Subject<'_>, code: &str, message: String) -> Diagnostic {
    Diagnostic::error(code, message)
        .object(subject.uuid, subject.family)
        .file(subject.path)
}

/// `invalid_uuid`, when the object's UUID is not a version 4 UUID, or, for a rule, not a UUID of
/// a version from 1 to 8 ([`opentide_core::ids::is_versioned`]): a rule may keep the id it was
/// imported with, as HarfangLab's stock Sigma rules with version 1 UUIDs (#4225). Every other
/// family's objects are written in OpenTide, which mints version 4 UUIDs.
fn uuid_format_issue(subject: &Subject<'_>, root: Node<'_>) -> Option<Diagnostic> {
    let raw = root
        .get("uuid")
        .filter(|node| holds_name(*node))
        .or_else(|| {
            root.get("metadata")
                .filter(|m| matches!(m.value(), Value::Map(_)))
                .and_then(|m| m.get("uuid"))
        });
    let rule = subject.family == "rule";
    let valid = |node: Node<'_>| {
        if rule {
            opentide_core::ids::is_versioned(&node.to_string())
        } else {
            is_uuid_v4(node)
        }
    };
    if raw.is_some_and(valid) {
        return None;
    }
    let shown = raw.map_or_else(|| "null".to_owned(), |node| scalar_shown(node));
    let name = root
        .get("name")
        .map_or_else(String::new, |name| name.to_string());
    Some(
        new_issue(
            subject,
            "invalid_uuid",
            if rule {
                format!("UUID {shown} is not a valid UUID")
            } else {
                format!("UUID {shown} is not a valid UUIDv4")
            },
        )
        .at(["metadata", "uuid"])
        .with("name", name),
    )
}

/// `invalid_uuid` on the `objective.signals` of an `objective::1.1`: a binding's `reuse` and a
/// definition's `uuid` that are not UUIDv4s, which the `uuid-format` check reports (the model
/// finds them; the `schema` check leaves them to it, [`is_signal_uuid_error`]).
///
/// The model's own reading decides which entries are reported, so the precedence is the
/// model's whatever checks run: an entry with an earlier code (a mixed entry, an unknown key,
/// a binding on `objective::1.0`) has no `invalid_uuid`.
fn signal_uuid_issues(subject: &Subject<'_>, root: Node<'_>, graph: &Graph<'_>) -> Vec<Diagnostic> {
    // Only the objective model reports `invalid_uuid` at `objective.signals`: another family's
    // document that holds the key reads to no such error.
    if !has_signal_uuid_candidate(root) {
        return Vec::new();
    }
    let Ok(read) = dispatch::read(subject.document, subject.family) else {
        return Vec::new();
    };
    let Err(errors) = read.result else {
        return Vec::new();
    };
    errors
        .iter()
        .filter(|error| is_signal_uuid_error(error))
        .map(|error| schema_issue(error, subject, graph))
        .collect()
}

/// Whether an `objective.signals` entry may have an `invalid_uuid`: it has a `reuse`, or a
/// `uuid` that is not a UUIDv4. Entries that are plain valid definitions are the common case,
/// and the objective is not read again for them.
fn has_signal_uuid_candidate(root: Node<'_>) -> bool {
    root.get("objective")
        .and_then(|objective| objective.get("signals"))
        .and_then(Node::items)
        .into_iter()
        .flat_map(|items| items.iter())
        .any(|entry| {
            entry.get("reuse").is_some() || entry.get("uuid").is_some_and(|uuid| !is_uuid_v4(uuid))
        })
}

/// Whether a model error is `invalid_uuid` on a signal entry's `reuse` or `uuid`: the
/// `uuid-format` check's, not the `schema` check's.
fn is_signal_uuid_error(error: &SchemaError) -> bool {
    let path = error.field_path();
    error.code(Surface::Object) == opentide_core::codes::INVALID_UUID
        && matches!(
            path.as_slice(),
            [objective, signals, index, key]
                if objective == "objective"
                    && signals == "signals"
                    && index.parse::<usize>().is_ok()
                    && (key == "reuse" || key == "uuid")
        )
}

/// The `schema` check: the model's errors, the vocabulary and platform
/// findings, and the deprecation and platform warnings.
fn schema_checks(subject: &Subject<'_>, graph: &Graph<'_>, root: Node<'_>, found: &mut Found) {
    let mut shape_rejections: BTreeSet<(Vec<String>, String)> = BTreeSet::new();
    let mut schema = None;
    match dispatch::read(subject.document, subject.family) {
        Ok(read) => {
            let mut bindings = Vec::new();
            if let Selection::Registered(revision) = &read.selection {
                schema = bundled_revision(revision.identifier);
                if revision.identifier == "objective::1.0" {
                    bindings = bindings_on_1_0(root);
                    found
                        .issues
                        .extend(binding_requires_1_1(subject, &bindings));
                }
            }
            if let Err(errors) = read.result {
                for error in errors {
                    if let Some(input) = &error.input
                        && error.kind.is_vocabulary_layout()
                    {
                        shape_rejections
                            .insert((without_indexes(&error.field_path()), input.clone()));
                    }
                    if is_superseded_extra_key(&error)
                        || is_under_binding(&error, &bindings)
                        || is_signal_uuid_error(&error)
                    {
                        continue;
                    }
                    found.issues.push(schema_issue(&error, subject, graph));
                }
            }
        }
        Err(Rejection::MetadataNotAMapping(error)) => {
            found.issues.push(schema_issue(&error, subject, graph));
        }
        Err(rejection) => {
            found.issues.push(
                new_issue(subject, rejection.code(), rejection.to_string())
                    .at(["metadata", "schema"]),
            );
        }
    }
    if let Some(Revision { schema, deprecates }) = schema {
        let mut vocab = Vec::new();
        let walk = Walk { graph };
        walk_vocab(root, schema, schema, &mut Vec::new(), &walk, &mut vocab);
        let seen: BTreeSet<Vec<String>> = vocab.iter().map(|(path, _)| path.clone()).collect();
        vocab.extend(
            platform_status_issues(root, graph)
                .into_iter()
                .filter(|(path, _)| !seen.contains(path)),
        );
        // An entry with `reuse` is a binding or an offending entry: its one finding is its own.
        let reusing = bindings_on_1_0(root);
        for (field_path, diagnostic) in vocab {
            if field_path.len() > 2
                && field_path[0] == "objective"
                && field_path[1] == "signals"
                && field_path[2]
                    .parse::<usize>()
                    .is_ok_and(|index| reusing.contains(&index))
            {
                continue;
            }
            if let Some(value) = diagnostic.value()
                && shape_rejections.contains(&(without_indexes(&field_path), value.to_owned()))
            {
                continue;
            }
            found.issues.push(
                diagnostic
                    .object(subject.uuid, subject.family)
                    .file(subject.path)
                    .at(field_path),
            );
        }
        if *deprecates {
            found
                .warnings
                .extend(deprecated_warnings(subject, root, schema));
        }
    }
    if subject.family == "rule" {
        found.issues.extend(super::modified::issues(
            subject,
            root,
            &graph.modifiers,
            &graph.exclusions,
        ));
    }
    if subject.family == "rule"
        && let Some(enabled) = &graph.enabled
    {
        found.warnings.extend(
            platform_not_enabled(root, enabled, graph)
                .into_iter()
                .map(|d| d.object(subject.uuid, "rule").file(subject.path)),
        );
    }
}

/// The `schema` check's findings that only a rule has: the platform blocks'
/// advisories and YAML aliases, the legacy vendor ids and the state shard.
fn rule_checks(
    subject: &Subject<'_>,
    graph: &Graph<'_>,
    checks: ObjectChecks,
    fs: &dyn FileSystem,
    workspace: &Path,
    found: &mut Found,
) {
    let Some(root) = subject.document.root_node() else {
        return;
    };
    let new = |code: &str, message: String| new_issue(subject, code, message);
    let graylog_tenants: Vec<_> = graph
        .graylog_tenants
        .iter()
        .map(opentide_schema::objects::platform::graylog::ConfiguredTenant::view)
        .collect();
    found.warnings.extend(
        opentide_schema::objects::platform::block_advisories(root, &graylog_tenants)
            .into_iter()
            .map(|advisory| {
                Diagnostic::warning(advisory.code, advisory.message)
                    .object(subject.uuid, "rule")
                    .file(subject.path)
                    .at(advisory.field_path)
            }),
    );
    if let Some(anchored) =
        opentide_schema::objects::platform::harfanglab::yara::aliased_signature(root)
    {
        let path = opentide_schema::objects::platform::harfanglab::yara::SIGNATURE_PATH;
        let mut issue = new(
            "yara_signature_alias",
            format!(
                "{} is a YAML alias; what the block deploys must be written in the \
                     block",
                path.join(".")
            ),
        )
        .at(path.map(str::to_owned));
        // Where the aliased text is written: the anchor's node.
        issue.yaml_line = anchored.start().line().checked_sub(1);
        found.issues.push(issue);
    }
    for (platform, key) in states::legacy_external_id_keys(root) {
        found.issues.push(
            new(
                "external_id_in_rule",
                format!(
                    "Vendor rule id key {} is not allowed on the {platform} block; \
                     external ids live in .opentide/states/deployment/<uuid>.json",
                    quote(&key)
                ),
            )
            .at(["configurations".to_owned(), platform, key])
            .suggest(Some(states::MIGRATE_SUGGESTION.to_owned())),
        );
    }
    if carbon_black_sets_report(root) {
        use opentide_schema::objects::platform::carbon_black;
        found.issues.push(
            new(
                opentide_schema::objects::platform::carbon_black::REPORT_REMOVED,
                carbon_black::REPORT_REMOVED_MESSAGE.to_owned(),
            )
            .at([
                "configurations".to_owned(),
                "carbon_black_cloud".to_owned(),
                carbon_black::REMOVED_REPORT_KEY.to_owned(),
            ])
            .suggest(Some(carbon_black::REPORT_REMOVED_SUGGESTION.to_owned())),
        );
    }
    if checks.check_shard {
        found.issues.extend(shard_issue(subject, fs, workspace));
    }
    for (platform, anchored) in
        opentide_schema::objects::platform::bitdefender::checks::signature_aliases(root)
    {
        let mut issue = new(
            opentide_core::codes::YARA_SIGNATURE_ALIAS,
            format!(
                "configurations.{platform}.yara.signature is a YAML alias; \
                 write the YARA signature out in the block"
            ),
        )
        .at([
            "configurations".to_owned(),
            platform.to_owned(),
            "yara".to_owned(),
            "signature".to_owned(),
        ])
        .suggest(Some(
            "Replace the alias (*name) with the signature text".to_owned(),
        ));
        // Where the aliased text is written: the anchor's node, as
        // HarfangLab's above.
        issue.yaml_line = anchored.start().line().checked_sub(1);
        found.issues.push(issue);
    }
}

/// A `deprecated_field` warning for every deprecated field `root` sets, by
/// `schema` (the bundled models (0.23.0) deprecate none).
fn deprecated_warnings(subject: &Subject<'_>, root: Node<'_>, schema: &Json) -> Vec<Diagnostic> {
    deprecated_fields(root, schema)
        .into_iter()
        .map(|deprecated| {
            Diagnostic::warning("deprecated_field", deprecated.message)
                .object(subject.uuid, subject.family)
                .file(subject.path)
                .at(deprecated.field_path)
                .with("deprecation", deprecated.deprecation)
        })
        .collect()
}

/// Whether a node is a version 4 UUID written `8-4-4-4-12`, hex digits in
/// either case ([`opentide_core::ids::is_v4`]).
fn is_uuid_v4(node: Node<'_>) -> bool {
    opentide_core::ids::is_v4(&node.to_string())
}

/// A scalar as the messages that quote a value show it: a string quoted as
/// every message quotes one, anything else as YAML writes it (`null`,
/// `true`, `1.5`).
fn scalar_shown(node: Node<'_>) -> String {
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => quote(text),
        _ => node.to_string(),
    }
}

fn without_indexes(path: &[String]) -> Vec<String> {
    path.iter()
        .filter(|part| !part.chars().all(|c| c.is_ascii_digit()) || part.is_empty())
        .cloned()
        .collect()
}

fn leaf(path: &[String]) -> Option<&str> {
    path.iter()
        .rev()
        .find(|part| !part.chars().all(|c| c.is_ascii_digit()))
        .map(String::as_str)
}

/// The positions of the `objective.signals` entries that carry a `reuse` key: a binding, which
/// only `objective::1.1` takes.
fn bindings_on_1_0(root: Node<'_>) -> Vec<usize> {
    root.get("objective")
        .and_then(|objective| objective.get("signals"))
        .and_then(Node::items)
        .into_iter()
        .flat_map(|items| items.iter().enumerate())
        .filter(|(_, entry)| entry.get("reuse").is_some())
        .map(|(index, _)| index)
        .collect()
}

/// `binding_requires_1_1`: one error on each binding of an `objective::1.0`, at its `reuse`.
fn binding_requires_1_1(subject: &Subject<'_>, bindings: &[usize]) -> Vec<Diagnostic> {
    bindings
        .iter()
        .map(|index| {
            new_issue(
                subject,
                "binding_requires_1_1",
                "`reuse` binds a signal another objective defines, which only `objective::1.1` \
                 allows; this objective is `objective::1.0`"
                    .to_owned(),
            )
            .with("schema", "objective::1.0")
            .at([
                "objective".to_owned(),
                "signals".to_owned(),
                index.to_string(),
                "reuse".to_owned(),
            ])
        })
        .collect()
}

/// Whether a schema error is about a binding's entry (or inside it) of an `objective::1.0`:
/// `binding_requires_1_1` says it, and the entry's missing fields and unknown `reuse` are what
/// the old model makes of it.
fn is_under_binding(error: &SchemaError, bindings: &[usize]) -> bool {
    let path = error.field_path();
    path.len() >= 3
        && path[0] == "objective"
        && path[1] == "signals"
        && path[2]
            .parse::<usize>()
            .is_ok_and(|index| bindings.contains(&index))
}

/// Whether the rule's Carbon Black Cloud block, when it is a mapping, sets
/// the removed `report` key (whatever its value, `null` included).
fn carbon_black_sets_report(root: Node<'_>) -> bool {
    root.get("configurations")
        .and_then(|platforms| platforms.get("carbon_black_cloud"))
        .is_some_and(|block| {
            matches!(block.value(), Value::Map(_))
                && block
                    .get(opentide_schema::objects::platform::carbon_black::REMOVED_REPORT_KEY)
                    .is_some()
        })
}

/// A schema error for a legacy vendor-id key, which `external_id_in_rule`
/// reports instead, or for the Carbon Black Cloud block's removed `report`,
/// which `carbon_black_report_removed` reports
/// ([`opentide_schema::objects::platform::is_superseded`]).
fn is_superseded_extra_key(error: &SchemaError) -> bool {
    error.code(Surface::Object) == "schema_validation"
        && opentide_schema::objects::platform::is_superseded(&error.field_path())
}

/// One schema error as a finding: a dangling UUID
/// in a reference field is `invalid_ref`, a near miss of a vocabulary named
/// like the field is `vocab_unknown`, anything else `schema_validation`.
fn schema_issue(error: &SchemaError, subject: &Subject<'_>, graph: &Graph<'_>) -> Diagnostic {
    let field_path = error.field_path();
    let mut code = error.code(Surface::Object).to_owned();
    let mut suggestion = None;
    let mut context_value = None;
    if let Some(input) = &error.input
        && let Some(last) = leaf(&field_path).or_else(|| field_path.last().map(String::as_str))
    {
        if let Some((_, family)) = REFERENCE_LEAVES
            .iter()
            .find(|(name, _)| Some(*name) == leaf(&field_path))
        {
            suggestion = graph.suggest_ref(family, input);
            "invalid_ref".clone_into(&mut code);
            context_value = Some(input.clone());
        }
        let shape = error.kind.is_vocabulary_layout();
        if suggestion.is_none() && !shape {
            let vocab = graph
                .vocabularies
                .get(last)
                .and_then(|_| last.parse::<VocabRef>().ok())
                .and_then(|vocab| graph.vocabularies.suggest(input, &Selector::new(vocab)));
            if vocab.is_some() {
                suggestion = vocab;
                "vocab_unknown".clone_into(&mut code);
                context_value = None;
            }
        }
    }
    // A model constraint that names the value to write instead
    // (`sysdig_source_unknown`): with the written value, the fix
    // `validate --fix` applies.
    if suggestion.is_none()
        && let Some(named) = error.context.get("suggestion")
    {
        suggestion = Some(named.clone());
        context_value = context_value.or_else(|| error.input.clone());
    }
    let mut diagnostic = Diagnostic::error(code, error.message.clone())
        .object(subject.uuid, subject.family)
        .file(subject.path)
        .at(field_path)
        .suggest(suggestion);
    if let Some(value) = context_value
        && (diagnostic.code == "invalid_ref" || error.context.contains_key("suggestion"))
    {
        diagnostic = diagnostic.with("value", value);
    }
    // The model's own context (RFC 0011's code table): the value `invalid_uuid` refused and the
    // definition fields a `signal_entry_mixed` entry carries beside `reuse`.
    if diagnostic.code == opentide_core::codes::INVALID_UUID
        && let Some(value) = error.context.get("value")
    {
        diagnostic = diagnostic.with("value", value.clone());
    }
    if diagnostic.code == opentide_core::codes::SIGNAL_ENTRY_MIXED
        && let Some(fields) = error.context.get("fields")
    {
        diagnostic = diagnostic.with(
            "fields",
            fields.split(", ").map(str::to_owned).collect::<Vec<_>>(),
        );
    }
    // What a field takes, when its check names it (an enum's or a literal's
    // values, a union's shapes, CrowdStrike's `details.trigger`): annotate's
    // help writes it, spelt as YAML.
    if let Some(expected) = error.context.get("expected") {
        diagnostic = diagnostic.with("expected", yaml_spelling(expected));
    }
    diagnostic.yaml_line = error.yaml_line;
    diagnostic.kind = Some(error.kind);
    diagnostic.codes = error.codes.iter().map(|code| (*code).to_owned()).collect();
    diagnostic
}

/// `expected` as a person writes it in YAML: the models' messages spell
/// values as Python literals (`False, 'Malicious' or 'Suspicious'`), which
/// read `false, "Malicious" or "Suspicious"` here. A double-quoted value
/// is kept as it is.
fn yaml_spelling(expected: &str) -> String {
    let mut out = String::with_capacity(expected.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        out.push_str(match word.as_str() {
            "False" => "false",
            "True" => "true",
            "None" => "null",
            other => other,
        });
        word.clear();
    };
    let mut characters = expected.chars();
    while let Some(character) = characters.next() {
        match character {
            '\'' | '"' => {
                flush(&mut word, &mut out);
                out.push('"');
                for inner in characters.by_ref() {
                    if inner == character {
                        break;
                    }
                    if inner == '"' || (inner == '\\' && character == '\'') {
                        out.push('\\');
                    }
                    out.push(inner);
                }
                out.push('"');
            }
            character if character.is_alphanumeric() || character == '_' => word.push(character),
            other => {
                flush(&mut word, &mut out);
                out.push(other);
            }
        }
    }
    flush(&mut word, &mut out);
    out
}

/// A schema node with its local `$ref` followed.
fn deref<'s>(node: &'s Json, root: &'s Json) -> &'s Json {
    node.get("$ref")
        .and_then(Json::as_str)
        .and_then(|reference| reference.rsplit('/').next())
        .and_then(|name| root.get("$defs").and_then(|defs| defs.get(name)))
        .filter(|target| target.is_object())
        .unwrap_or(node)
}

/// `$ref`, `anyOf` and `oneOf` expanded.
fn branches<'s>(node: &'s Json, root: &'s Json) -> Vec<&'s Json> {
    let resolved = deref(node, root);
    let alternatives = resolved
        .get("anyOf")
        .or_else(|| resolved.get("oneOf"))
        .and_then(Json::as_array);
    if let Some(alternatives) = alternatives {
        let found: Vec<&Json> = alternatives
            .iter()
            .filter(|alt| alt.is_object())
            .map(|alt| deref(alt, root))
            .collect();
        if !found.is_empty() {
            return found;
        }
    }
    vec![resolved]
}

type Located = (Vec<String>, Diagnostic);

/// What the vocabulary walk reads besides the object and its schema (the
/// schema carries its revision's pins: [`revision_schema`]).
struct Walk<'g> {
    graph: &'g Graph<'g>,
}

/// The `tide.vocab` and configured-value fields of `payload`.
fn walk_vocab(
    payload: Node<'_>,
    schema: &Json,
    root: &Json,
    path: &mut Vec<String>,
    walk: &Walk<'_>,
    out: &mut Vec<Located>,
) {
    let graph = walk.graph;
    let properties = schema.get("properties").unwrap_or(schema);
    let Some(properties) = properties.as_object() else {
        return;
    };
    for (name, field) in properties {
        if !field.is_object() {
            continue;
        }
        // A field the object does not write holds nothing to look up, nor does
        // anything below it.
        let Some(value) = payload.get(name) else {
            continue;
        };
        path.push(name.clone());
        let resolved = deref(field, root);
        let vocab_schema = if field.get("tide.vocab").is_some() {
            field
        } else {
            resolved
        };
        if vocab_schema.get("tide.vocab").is_some() {
            out.extend(vocab_values(Some(value), vocab_schema, path, walk));
        }
        let config_schema = if config_keyword(field).is_some() {
            field
        } else {
            resolved
        };
        if config_keyword(config_schema).is_some() {
            out.extend(config_values(Some(value), config_schema, path, graph));
        }
        for branch in branches(field, root) {
            if branch.get("properties").is_some() && matches!(value.value(), Value::Map(_)) {
                walk_vocab(value, branch, root, path, walk, out);
            }
            let Some(items) = branch.get("items").filter(|items| items.is_object()) else {
                continue;
            };
            let Value::Seq(list) = value.value() else {
                continue;
            };
            let item_schema = deref(items, root);
            // An item is one model, or one of several (`objective::1.1`'s definition or
            // binding): a field its alternative does not have is absent, and finds nothing.
            for item_model in branches(items, root) {
                if !item_model.get("properties").is_some_and(Json::is_object) {
                    continue;
                }
                for (index, item) in list.iter().enumerate() {
                    if matches!(item.value(), Value::Map(_)) {
                        path.push(index.to_string());
                        walk_vocab(item, item_model, root, path, walk, out);
                        path.pop();
                    }
                }
            }
            let item_vocab = if items.get("tide.vocab").is_some() {
                items
            } else {
                item_schema
            };
            if item_vocab.get("tide.vocab").is_some() {
                for (index, item) in list.iter().enumerate() {
                    path.push(index.to_string());
                    out.extend(vocab_values(Some(item), item_vocab, path, walk));
                    path.pop();
                }
            }
        }
        path.pop();
    }
}

fn strings(value: Node<'_>) -> Vec<&str> {
    match value.value() {
        Value::Seq(items) => items.iter().filter_map(Node::as_str).collect(),
        _ => value.as_str().into_iter().collect(),
    }
}

/// The `vocab_unknown` findings of a field the schema marks as a vocabulary
/// (`tide.vocab`): each value the vocabulary does not hold.
fn vocab_values(
    value: Option<Node<'_>>,
    schema: &Json,
    path: &[String],
    walk: &Walk<'_>,
) -> Vec<Located> {
    let graph = walk.graph;
    let Some(value) = value.filter(|value| !matches!(value.value(), Value::Null)) else {
        return Vec::new();
    };
    let vocab = match schema.get("tide.vocab") {
        Some(Json::Bool(true)) => leaf(path).unwrap_or("unknown").to_owned(),
        Some(Json::String(vocab)) => vocab.clone(),
        Some(Json::Array(list)) => match list.first().and_then(Json::as_str) {
            Some(vocab) => vocab.to_owned(),
            None => return Vec::new(),
        },
        _ => return Vec::new(),
    };
    let Ok(reference) = vocab.parse::<VocabRef>() else {
        return Vec::new();
    };
    let stages: Vec<String> = match schema.get("tide.vocab.stages") {
        Some(Json::String(stage)) => vec![stage.clone()],
        Some(Json::Array(list)) => list
            .iter()
            .filter_map(Json::as_str)
            .map(str::to_owned)
            .collect(),
        _ => Vec::new(),
    };
    let scoped = schema
        .get("tide.vocab.scoped")
        .is_some_and(|scoped| scoped.as_bool().unwrap_or(!scoped.is_null()));
    let selector = Selector::new(reference).scoped(scoped).stages(stages);
    let resolved = graph.resolve(&selector);
    strings(value)
        .into_iter()
        .filter(|item| !resolved.is_valid(item))
        .map(|item| {
            let suggestion = resolved.suggest(item);
            let diagnostic = Diagnostic::error(
                "vocab_unknown",
                format!(
                    "Value {} is not a valid {} vocabulary entry",
                    quote(item),
                    quote(&vocab)
                ),
            )
            .suggest(suggestion)
            .with("vocab", vocab.as_str())
            .with("value", item);
            (path.to_vec(), diagnostic)
        })
        .collect()
}

/// The configured-value keyword of a field (`tide.config.responders`,
/// `tide.config.statuses`).
fn config_keyword(schema: &Json) -> Option<&'static str> {
    ["tide.config.responders", "tide.config.statuses"]
        .into_iter()
        .find(|keyword| {
            schema
                .get(*keyword)
                .is_some_and(|flag| flag != &Json::Bool(false) && !flag.is_null())
        })
}

/// `_validate_config_enum_value`: a value the workspace's configuration
/// does not declare. A workspace that declares none leaves the field open.
fn config_values(
    value: Option<Node<'_>>,
    schema: &Json,
    path: &[String],
    graph: &Graph<'_>,
) -> Vec<Located> {
    let Some(value) = value.filter(|value| !matches!(value.value(), Value::Null)) else {
        return Vec::new();
    };
    let Some(keyword) = config_keyword(schema) else {
        return Vec::new();
    };
    let declared: Vec<String> = [Some(schema), schema.get("items")]
        .into_iter()
        .flatten()
        .find_map(|candidate| {
            candidate
                .get("enum")
                .and_then(Json::as_array)
                .filter(|list| !list.is_empty())
                .map(|list| {
                    list.iter()
                        .map(|item| {
                            item.as_str()
                                .map_or_else(|| item.to_string(), str::to_owned)
                        })
                        .collect()
                })
        })
        .unwrap_or_else(|| {
            if keyword.ends_with("statuses") {
                graph.statuses.clone()
            } else {
                graph.responders.clone()
            }
        });
    if declared.is_empty() {
        return Vec::new();
    }
    let setting = keyword.rsplit('.').next().unwrap_or(keyword);
    strings(value)
        .into_iter()
        .filter(|item| !declared.iter().any(|allowed| allowed == item))
        .map(|item| {
            let suggestion =
                opentide_core::suggest::closest(item, declared.iter().map(String::as_str))
                    .map(str::to_owned);
            let diagnostic = Diagnostic::error(
                "config_enum_unknown",
                format!(
                    "Value {} is not a configured {setting} value. Declare it in the \
                     [[{setting}]] block of your deployment configuration, or use one of: {}",
                    quote(item),
                    declared.join(", ")
                ),
            )
            .suggest(suggestion)
            .with("setting", setting)
            .with("value", item)
            .with("allowed", declared.clone());
            (path.to_vec(), diagnostic)
        })
        .collect()
}

/// Each platform block's `status` against `[[statuses]]`
/// (`_platform_status_issues`).
fn platform_status_issues(root: Node<'_>, graph: &Graph<'_>) -> Vec<Located> {
    let Some(Value::Map(blocks)) = root.get("configurations").map(Node::value) else {
        return Vec::new();
    };
    let schema = serde_json::json!({"tide.config.statuses": true});
    let mut out = Vec::new();
    for block in blocks {
        if let Some(status) = block.value.get("status") {
            let path = vec![
                "configurations".to_owned(),
                block.key.to_string(),
                "status".to_owned(),
            ];
            out.extend(config_values(Some(status), &schema, &path, graph));
        }
    }
    out
}

/// One warning per known platform block whose platform the workspace has
/// not enabled.
fn platform_not_enabled(
    root: Node<'_>,
    enabled: &BTreeSet<String>,
    graph: &Graph<'_>,
) -> Vec<Diagnostic> {
    let Some(Value::Map(blocks)) = root.get("configurations").map(Node::value) else {
        return Vec::new();
    };
    blocks
        .iter()
        .filter_map(|block| block.key.as_str())
        .filter(|platform| PLATFORMS.contains(platform) && !enabled.contains(*platform))
        .map(|platform| {
            let (message, key) = match graph.misspelled_enabled.get(platform) {
                Some(key) => {
                    let file = graph
                        .platform_files
                        .get(platform)
                        .cloned()
                        .unwrap_or_else(|| {
                            format!(".opentide/configurations/platforms/{platform}.toml")
                        });
                    (
                        format!(
                            "this block will not deploy: {file} sets {key:?} in [platform], not \
                             'enabled', so {platform} is disabled; rename the key to 'enabled'"
                        ),
                        Some(key.clone()),
                    )
                }
                None => (
                    format!(
                        "this block will not deploy while {platform} is disabled in this \
                         workspace; enable {platform} with '{}'",
                        enable_platform_command(platform)
                    ),
                    None,
                ),
            };
            let mut diagnostic = Diagnostic::warning("platform_not_enabled", message)
                .at(["configurations", platform])
                .with("platform", platform);
            if let Some(key) = key {
                diagnostic = diagnostic.with("key", key);
            }
            diagnostic
        })
        .collect()
}

/// The `setup platforms` call that enables `platform`.
pub fn enable_platform_command(platform: &str) -> String {
    format!("opentide setup platforms --{}", platform.replace('_', "-"))
}

/// `check_references_for_object`.
fn references(subject: &Subject<'_>, root: Node<'_>, graph: &Graph<'_>) -> Vec<Diagnostic> {
    let new =
        |field_path: Vec<String>, message: String, suggestion: Option<String>, value: String| {
            Diagnostic::error("invalid_ref", message)
                .object(subject.uuid, subject.family)
                .file(subject.path)
                .at(field_path)
                .suggest(suggestion)
                .with("value", value)
        };
    let block = |key: &str| {
        root.get(key)
            .filter(|node| matches!(node.value(), Value::Map(_)))
    };
    let mut out = Vec::new();
    match subject.family {
        "rule" => {
            if let Some(parent) = root.get("detection_model")
                && holds_name(parent)
                && matches!(parent.value(), Value::Str(_) | Value::Int(_))
            {
                let parent = parent.to_string();
                if !graph.has("objective", &parent) && !graph.has("signal", &parent) {
                    let found = ["objective", "signal"].into_iter().find_map(|family| {
                        graph.suggest_ref(family, &parent).map(|suggestion| {
                            (graph.format_invalid_ref(family, &parent), suggestion)
                        })
                    });
                    let (message, suggestion) = match found {
                        Some((message, suggestion)) => (message, Some(suggestion)),
                        None => (
                            format!("Unknown objective or signal reference {}", quote(&parent)),
                            None,
                        ),
                    };
                    out.push(new(
                        vec!["detection_model".to_owned()],
                        message,
                        suggestion,
                        parent,
                    ));
                }
            }
        }
        "objective" => {
            out.extend(signals::signal_issues(subject, root, graph));
            if let Some(Value::Seq(threats)) = block("objective")
                .and_then(|objective| objective.get("threats"))
                .map(Node::value)
            {
                for threat in threats {
                    let value = threat.to_string();
                    if !graph.has("threat", &value) {
                        out.push(new(
                            vec!["objective".to_owned(), "threats".to_owned()],
                            graph.format_invalid_ref("threat", &value),
                            graph.suggest_ref("threat", &value),
                            value,
                        ));
                    }
                }
            }
        }
        "threat" => {
            for (index, link) in chain_links(root) {
                if let Some(vector) = link.get("vector").filter(|vector| holds_name(*vector)) {
                    let value = vector.to_string();
                    if !graph.has("threat", &value) {
                        out.push(new(
                            vec![
                                "threat".to_owned(),
                                "chaining".to_owned(),
                                index.to_string(),
                                "vector".to_owned(),
                            ],
                            graph.format_invalid_ref("threat", &value),
                            graph.suggest_ref("threat", &value),
                            value,
                        ));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn chain_links(root: Node<'_>) -> Vec<(usize, Node<'_>)> {
    let Some(Value::Seq(links)) = root
        .get("threat")
        .filter(|threat| matches!(threat.value(), Value::Map(_)))
        .and_then(|threat| threat.get("chaining"))
        .map(Node::value)
    else {
        return Vec::new();
    };
    links
        .iter()
        .enumerate()
        .filter(|(_, link)| matches!(link.value(), Value::Map(_)))
        .collect()
}

/// The keys of a `threat.chaining` link opentide reads.
const CHAIN_KEYS: [&str; 2] = ["vector", "relation"];

/// A link's other key 0.28.x reads (the TUI's chains view shows it).
const CHAIN_DESCRIPTION: &str = "description";

/// What a `threat.chaining` link holds besides its relation's name (B15),
/// at the key or the link, `schema_validation`:
/// - an error for a key within two edits of `vector` or `relation`
///   (`vectr`, which the model's open mapping took), and for a `vector`
///   that is the threat itself;
/// - a warning for any other key opentide does not read (`description` is
///   read), and for a link missing `vector` or `relation`.
fn chain_shapes(subject: &Subject<'_>, root: Node<'_>) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let finding = |error: bool, message: String, path: Vec<String>| {
        let diagnostic = if error {
            Diagnostic::error("schema_validation", message)
        } else {
            Diagnostic::warning("schema_validation", message)
        };
        diagnostic
            .object(subject.uuid, "threat")
            .file(subject.path)
            .at(path)
    };
    for (index, link) in chain_links(root) {
        let Value::Map(entries) = link.value() else {
            continue;
        };
        let at = |key: Option<&str>| {
            let mut path = vec![
                "threat".to_owned(),
                "chaining".to_owned(),
                index.to_string(),
            ];
            path.extend(key.map(str::to_owned));
            path
        };
        let mut misspelt = false;
        for entry in entries {
            let key = entry.key.to_string();
            if CHAIN_KEYS.contains(&key.as_str()) || key == CHAIN_DESCRIPTION {
                continue;
            }
            let close = opentide_core::suggest::closest_within(&key, CHAIN_KEYS, 2);
            misspelt |= close.is_some();
            let message = match close {
                Some(meant) => format!(
                    "unknown key {}; did you mean `{meant}`? A link has `vector` and `relation`",
                    quote(&key)
                ),
                None => format!(
                    "opentide does not read the key {}; a link has `vector`, `relation` and an \
                     optional `description`",
                    quote(&key)
                ),
            };
            out.push(
                finding(close.is_some(), message, at(Some(&key))).suggest(close.map(str::to_owned)),
            );
        }
        let missing: Vec<&str> = CHAIN_KEYS
            .iter()
            .copied()
            .filter(|key| link.get(key).is_none())
            .collect();
        if !missing.is_empty() && !misspelt {
            out.push(finding(
                false,
                format!(
                    "a link needs `vector` and `relation`; `{}` is missing",
                    missing.join("` and `")
                ),
                at(None),
            ));
        }
        if let Some(vector) = link.get("vector").filter(|vector| holds_name(*vector))
            && vector.to_string().eq_ignore_ascii_case(subject.uuid)
        {
            out.push(finding(
                true,
                "the threat chains to itself; `vector` names another threat".to_owned(),
                at(Some("vector")),
            ));
        }
    }
    out
}

/// `check_chaining_for_object`: the link shapes and the relations, as the errors and the warnings
/// of the object.
fn chaining(
    subject: &Subject<'_>,
    root: Node<'_>,
    graph: &Graph<'_>,
) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    let mut issues = chain_shapes(subject, root);
    let (unknown, deprecated) = relations(subject, root, graph);
    issues.extend(unknown);
    (issues, deprecated)
}

/// The `chaining_relations` contract the document's schema revision pins for `threat.chaining`
/// (`chaining_relations::1.0` for `threat::1.0`, `::2.0` for `threat::1.1`). A document that
/// names no registered revision is read as the newest one, as the model reads it.
fn chaining_contract(root: Node<'_>) -> VocabRef {
    use opentide_schema::PinTable;
    let written = root
        .get("metadata")
        .and_then(|metadata| metadata.get("schema"))
        .and_then(|schema| schema.as_str().map(str::to_owned));
    let revision = written
        .as_deref()
        .and_then(|identifier| opentide_schema::revisions::lookup(identifier))
        .or_else(|| opentide_schema::revisions::newest("threat"));
    revision
        .and_then(|revision| PinTable::bundled().get(revision.identifier))
        .and_then(|pins| pins.contract("threat.chaining"))
        .map_or_else(
            || VocabRef {
                field: "chaining_relations".to_owned(),
                pin: None,
            },
            |contract| VocabRef {
                field: contract.field.clone(),
                pin: Some(contract.version),
            },
        )
}

/// The newest `chaining_relations` contract: the replacement of a deprecated relation lives
/// there, and a relation only it has belongs to a newer schema revision than the document's.
struct NewestRelations {
    scoped: Option<Resolved>,
    bare: Option<Resolved>,
}

impl NewestRelations {
    fn new(vocabularies: &Vocabularies) -> Self {
        let newest = opentide_schema::PinTable::bundled()
            .newest("chaining_relations")
            .map(|pin| VocabRef {
                field: "chaining_relations".to_owned(),
                pin: Some(pin),
            });
        Self {
            scoped: newest
                .clone()
                .map(|vocab| vocabularies.resolve(&Selector::new(vocab).scoped(true))),
            bare: newest.map(|vocab| vocabularies.resolve(&Selector::new(vocab))),
        }
    }

    /// Whether the newest contract has the relation, written scoped or (bare) as a shorthand.
    fn has(&self, relation: &str) -> bool {
        self.scoped
            .as_ref()
            .is_some_and(|newest| newest.is_valid(relation))
            || (!relation.contains("::")
                && self
                    .bare
                    .as_ref()
                    .is_some_and(|newest| newest.is_valid(relation)))
    }

    /// The scoped value of the relation's name (`precedes`, `sequence::precedes`).
    fn scoped_form(&self, relation: &str) -> Option<String> {
        let key = relation.rsplit("::").next().unwrap_or(relation);
        self.scoped.as_ref().and_then(|newest| {
            newest
                .values()
                .find(|value| value.rsplit_once("::").is_some_and(|(_, name)| name == key))
                .map(str::to_owned)
        })
    }
}

/// `chaining_relation_deprecated`: a relation the pinned contract still holds, spelled
/// as the newer contract removed it.
fn deprecated_relation(
    subject: &Subject<'_>,
    relation: &str,
    at: [String; 4],
    replacement: String,
) -> Diagnostic {
    Diagnostic::warning(
        "chaining_relation_deprecated",
        format!(
            "Chaining relation {} is a misspelling and is deprecated; write {}",
            quote(relation),
            quote(&replacement)
        ),
    )
    .object(subject.uuid, "threat")
    .file(subject.path)
    .at(at)
    .suggest(Some(replacement))
}

/// The chaining relations the pinned contract does not hold (`chaining_relation_unknown`), and
/// the deprecated spellings it still does (`chaining_relation_deprecated`, a warning).
///
/// A relation is written `<stage>::<relation>` (`sequence::precedes`), the canonical form, which
/// a suggestion always is; the bare relation (`precedes`) is accepted as a shorthand, as RFC 0009
/// allows (#4073), because the relations are unique across the vocabulary's stages. A relation
/// of another stage (`support::precedes`) is no relation.
///
/// `preceeds` is a misspelling of `precedes`: `chaining_relations::1.0` has it, so `threat::1.0`
/// accepts it, scoped or bare, with a warning naming `sequence::precedes`; `::2.0` removes it,
/// so on `threat::1.1` it is unknown, with the replacement as the suggestion.
fn relations(
    subject: &Subject<'_>,
    root: Node<'_>,
    graph: &Graph<'_>,
) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    use opentide_schema::objects::threat::replacement_chaining_relation;
    let contract = chaining_contract(root);
    let pinned = contract.to_string();
    let scoped = graph
        .vocabularies
        .resolve(&Selector::new(contract.clone()).scoped(true));
    let bare = graph
        .vocabularies
        .resolve(&Selector::new(contract).scoped(false));
    // Where a relation of the vocabulary lives, for the replacement a finding names.
    let canonical = |key: &str| -> Option<String> {
        scoped
            .values()
            .find(|value| value.rsplit_once("::").is_some_and(|(_, name)| name == key))
            .map(str::to_owned)
    };
    let newest = NewestRelations::new(&graph.vocabularies);
    let in_newest = |relation: &str| newest.has(relation);
    let replacement_of = |relation: &str| -> Option<String> {
        let replacement = replacement_chaining_relation(relation)?;
        Some(newest.scoped_form(&replacement).unwrap_or(replacement))
    };
    let mut unknown = Vec::new();
    let mut deprecated = Vec::new();
    for (index, link) in chain_links(root) {
        let Some(relation) = link
            .get("relation")
            .filter(|relation| holds_name(*relation))
        else {
            continue;
        };
        let relation = relation.to_string();
        let at = || {
            [
                "threat".to_owned(),
                "chaining".to_owned(),
                index.to_string(),
                "relation".to_owned(),
            ]
        };
        let accepted =
            scoped.is_valid(&relation) || (!relation.contains("::") && bare.is_valid(&relation));
        let replacement = replacement_of(&relation);
        if accepted {
            if let Some(replacement) = replacement {
                deprecated.push(deprecated_relation(subject, &relation, at(), replacement));
            }
            continue;
        }
        if replacement.is_none() && in_newest(&relation) {
            // A relation of a newer contract (`sequence::precedes` on `threat::1.0`).
            unknown.push(
                Diagnostic::error(
                    "chaining_relation_unknown",
                    format!(
                        "Unknown chaining relation {}: it is not in {pinned}, which this schema \
                         revision pins; a newer revision (threat::1.1) has it",
                        quote(&relation)
                    ),
                )
                .object(subject.uuid, "threat")
                .file(subject.path)
                .at(at()),
            );
            continue;
        }
        let key = relation.rsplit("::").next().unwrap_or(&relation);
        let suggestion = replacement
            .or_else(|| {
                // The relation's own name, in its stage (`support::precedes`, a relation of
                // another stage), or the closest relation's.
                bare.is_valid(key)
                    .then(|| canonical(key))
                    .flatten()
                    .or_else(|| bare.suggest(key).and_then(|near| canonical(&near)))
            })
            .or_else(|| scoped.suggest(&relation));
        let message = if replacement_chaining_relation(&relation).is_some() {
            format!(
                "Unknown chaining relation {}: the misspelling was removed from the relations this \
                 schema revision pins",
                quote(&relation)
            )
        } else {
            format!("Unknown chaining relation {}", quote(&relation))
        };
        unknown.push(
            Diagnostic::error("chaining_relation_unknown", message)
                .object(subject.uuid, "threat")
                .file(subject.path)
                .at(at())
                .suggest(suggestion),
        );
    }
    (unknown, deprecated)
}

/// `(object, field without list indexes, value)` of a finding about one
/// value.
fn reference_key(diagnostic: &Diagnostic) -> Option<(String, Vec<String>, String)> {
    let value = diagnostic.value()?;
    Some((
        diagnostic.object_uuid.clone(),
        without_indexes(&diagnostic.field_path),
        value.to_owned(),
    ))
}

/// One finding per cause: drop a `vocab_unknown` an `invalid_ref` already
/// reports, giving the reference its suggestion (`merge_reference_findings`).
pub fn merge_reference_findings(issues: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let refs: BTreeSet<_> = issues
        .iter()
        .filter(|issue| issue.code == "invalid_ref")
        .filter_map(reference_key)
        .collect();
    if refs.is_empty() {
        return issues;
    }
    let mut suggestions = HashMap::new();
    let mut kept = Vec::new();
    for issue in issues {
        let key = reference_key(&issue);
        if issue.code == "vocab_unknown"
            && let Some(key) = key.filter(|key| refs.contains(key))
        {
            if let Some(suggestion) = &issue.suggestion {
                suggestions.entry(key).or_insert_with(|| suggestion.clone());
            }
            continue;
        }
        kept.push(issue);
    }
    for issue in &mut kept {
        if issue.code == "invalid_ref"
            && issue.suggestion.is_none()
            && let Some(suggestion) = reference_key(issue).and_then(|key| suggestions.get(&key))
        {
            issue.suggestion = Some(suggestion.clone());
        }
    }
    kept
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::diagnostic::{ContextValue, Severity};

    #[test]
    fn expected_values_are_spelt_as_yaml() {
        assert_eq!(
            yaml_spelling("False, 'Malicious' or 'Suspicious'"),
            "false, \"Malicious\" or \"Suspicious\""
        );
        assert_eq!(yaml_spelling("True or None"), "true or null");
        assert_eq!(
            yaml_spelling("\"NRT\", \"1H\" or \"24H\""),
            "\"NRT\", \"1H\" or \"24H\""
        );
        // Words inside a value and other words are kept.
        assert_eq!(
            yaml_spelling("'False' or a string, \"say \" or Falsey"),
            "\"False\" or a string, \"say \" or Falsey"
        );
        assert_eq!(yaml_spelling("'it\"s'"), "\"it\\\"s\"");
    }

    /// Only an entry with a `reuse`, or a `uuid` that is no UUIDv4, has the objective read again.
    #[test]
    fn a_signal_entry_is_read_again_only_for_a_reuse_or_a_bad_uuid() {
        const V4: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        const V1: &str = "0b4d0e4e-1c33-1f53-8a6b-4c5b6e7f8a9b";
        let candidate = |text: &str| {
            let document = opentide_schema::node::load(text).expect("YAML");
            has_signal_uuid_candidate(document.root_node().expect("a root"))
        };
        for text in [
            "name: x\n".to_owned(),
            "objective: {}\n".to_owned(),
            "objective:\n  signals: []\n".to_owned(),
            format!("objective:\n  signals:\n    - uuid: {V4}\n    - name: s\n"),
        ] {
            assert!(!candidate(&text), "{text}");
        }
        for text in [
            format!("objective:\n  signals:\n    - name: s\n    - reuse: {V4}\n"),
            format!("objective:\n  signals:\n    - uuid: {V4}\n    - uuid: {V1}\n"),
        ] {
            assert!(candidate(&text), "{text}");
        }
    }

    #[test]
    fn a_deprecated_field_is_a_warning_on_the_object_at_its_field() {
        let document = Arc::new(opentide_schema::node::load("name: A\nold: x\nkept: y\n").unwrap());
        let schema = serde_json::json!({
            "type": "object",
            "properties": {
                "old": {"type": "string", "tide.meta.deprecation": "use `new`"},
                "kept": {"type": "string"},
            },
        });
        let subject = Subject {
            uuid: "u",
            family: "rule",
            path: Path::new("/ws/objects/rules/a.yaml"),
            document: &document,
        };
        let found = deprecated_warnings(&subject, document.root_node().unwrap(), &schema);
        assert_eq!(found.len(), 1);
        let warning = &found[0];
        assert_eq!(warning.code, "deprecated_field");
        assert_eq!(warning.severity, Severity::Warning);
        assert_eq!(warning.message, "Field \"old\" is deprecated: use `new`");
        assert_eq!(warning.field_path, ["old"]);
        assert_eq!(
            (warning.object_uuid.as_str(), warning.object_type.as_str()),
            ("u", "rule")
        );
        assert_eq!(warning.file_path.as_deref(), Some(subject.path));
        assert_eq!(
            warning.context.get("deprecation").and_then(|v| v.as_str()),
            Some("use `new`")
        );
    }

    /// The warm-up parses the vocabularies a rule's check reads: the ones
    /// its fields name, each a bundled vocabulary.
    #[test]
    fn a_rule_s_vocabularies_are_the_ones_its_fields_name() {
        let schema = revision_schema("rule::1.1").unwrap();
        let fields = vocabulary_fields(schema);
        for field in ["tlp", "att&ck"] {
            assert!(fields.contains(field), "{field} not in {fields:?}");
        }
        let bundled: BTreeSet<&str> = opentide_schema::vocab::bundled::fields().collect();
        let unknown: Vec<&String> = fields
            .iter()
            .filter(|field| !bundled.contains(field.as_str()))
            .collect();
        assert!(unknown.is_empty(), "not bundled: {unknown:?}");
        assert!(vocabulary_fields(&serde_json::json!({ "a": [1] })).is_empty());
        // `true` names the property's own vocabulary, at any depth.
        let named = vocabulary_fields(&serde_json::json!({
            "properties": {
                "tlp": { "tide.vocab": true },
                "list": { "items": { "tide.vocab": ["stakeholders::1.0"] } },
                "nested": { "properties": { "sectors": { "tide.vocab": true } } },
            },
            "$defs": { "Loose": { "tide.vocab": true } },
        }));
        assert_eq!(
            named.into_iter().collect::<Vec<_>>(),
            ["sectors", "stakeholders", "tlp"]
        );
        // #1614: a definition under a property is not that property's
        // value, so its `true` names nothing; a list (`anyOf`) under a
        // property is, so its `true` names the property.
        let nested = vocabulary_fields(&serde_json::json!({
            "properties": {
                "tlp": { "$defs": { "Loose": { "tide.vocab": true } } },
                "sectors": { "definitions": { "Loose": { "tide.vocab": true } } },
                "pap": { "anyOf": [{ "type": "null" }, { "tide.vocab": true }] },
            },
        }));
        assert_eq!(nested.into_iter().collect::<Vec<_>>(), ["pap"]);
    }

    fn parts(path: &[&str]) -> Vec<String> {
        path.iter().map(|part| (*part).to_owned()).collect()
    }

    /// #1614: a path without its list indexes keeps every name, and an
    /// empty part, which is no index.
    #[test]
    fn a_path_without_indexes_keeps_names_and_empty_parts() {
        for (path, expected) in [
            (&["a", "0", "b", "12"][..], &["a", "b"][..]),
            (&["a", "", "0"][..], &["a", ""][..]),
            (&["x1", "1x"][..], &["x1", "1x"][..]),
            (&["0"][..], &[][..]),
            (&[][..], &[][..]),
        ] {
            assert_eq!(without_indexes(&parts(path)), parts(expected), "{path:?}");
        }
    }

    /// #1614: a path's leaf is its last part that is not a list index.
    #[test]
    fn a_path_s_leaf_is_its_last_name() {
        for (path, expected) in [
            (&["threats", "0"][..], Some("threats")),
            (&["chaining", "1", "vector"][..], Some("vector")),
            (&["a", "b2"][..], Some("b2")),
            (&["0", "1"][..], None),
            (&[][..], None),
        ] {
            assert_eq!(leaf(&parts(path)), expected, "{path:?}");
        }
    }

    /// #1614: a node's branches are its `anyOf` (or `oneOf`) objects, each
    /// with its `$ref` followed, or the node itself when it has none.
    #[test]
    fn a_node_s_branches_are_its_alternatives_or_itself() {
        let root = serde_json::json!({
            "$defs": { "Name": { "type": "string" } },
        });
        let union = serde_json::json!({
            "anyOf": [{ "$ref": "#/$defs/Name" }, { "type": "null" }],
        });
        assert_eq!(
            branches(&union, &root),
            [&root["$defs"]["Name"], &union["anyOf"][1]]
        );
        let one_of = serde_json::json!({ "oneOf": [{ "type": "integer" }] });
        assert_eq!(branches(&one_of, &root), [&one_of["oneOf"][0]]);
        // Alternatives that are not objects leave the node itself.
        let loose = serde_json::json!({ "anyOf": [true, 1] });
        assert_eq!(branches(&loose, &root), [&loose]);
        let plain = serde_json::json!({ "$ref": "#/$defs/Name" });
        assert_eq!(branches(&plain, &root), [&root["$defs"]["Name"]]);
    }

    /// #1614: a field takes configured values when its keyword is set to
    /// anything but `false` or `null`.
    #[test]
    fn a_configured_value_keyword_is_one_set_to_neither_false_nor_null() {
        for (schema, expected) in [
            (
                serde_json::json!({ "tide.config.responders": true }),
                Some("tide.config.responders"),
            ),
            (
                serde_json::json!({ "tide.config.statuses": "deployment" }),
                Some("tide.config.statuses"),
            ),
            (serde_json::json!({ "tide.config.statuses": false }), None),
            (serde_json::json!({ "tide.config.statuses": null }), None),
            (
                serde_json::json!({
                    "tide.config.responders": false,
                    "tide.config.statuses": true,
                }),
                Some("tide.config.statuses"),
            ),
            (serde_json::json!({ "type": "string" }), None),
        ] {
            assert_eq!(config_keyword(&schema), expected, "{schema}");
        }
    }

    /// A document holding `value` (YAML) at key `v`.
    fn value_node(value: &str) -> opentide_schema::node::Document {
        opentide_schema::node::load(&format!("v: {value}\n")).unwrap()
    }

    /// The messages and suggestions of `vocab_values` for `value` under
    /// `schema`, at `tlp`.
    fn vocab_findings(schema: &Json, value: &str) -> Vec<(String, Option<String>)> {
        let index = Index::default();
        let graph = Graph::new(&index, Vocabularies::bundled(), None);
        let document = value_node(value);
        let node = document.root_node().and_then(|root| root.get("v"));
        vocab_values(node, schema, &parts(&["tlp"]), &Walk { graph: &graph })
            .into_iter()
            .map(|(path, diagnostic)| {
                assert_eq!(path, ["tlp"]);
                (diagnostic.message, diagnostic.suggestion)
            })
            .collect()
    }

    /// #1614: a vocabulary field names its vocabulary by `true` (the
    /// field's own name), by name, or by the first name of a list; its
    /// `scoped` flag is on for any value but `false` and `null`; its stages,
    /// one or a list, narrow the values it takes.
    #[test]
    fn a_vocabulary_field_reads_its_vocabulary_scope_and_stages() {
        use serde_json::json;
        let unknown = |value: &str, vocab: &str| {
            format!("Value \"{value}\" is not a valid \"{vocab}\" vocabulary entry")
        };
        let ambr = vec![(unknown("ambr", "tlp"), Some("amber".to_owned()))];
        assert_eq!(vocab_findings(&json!({"tide.vocab": true}), "ambr"), ambr);
        assert_eq!(vocab_findings(&json!({"tide.vocab": "tlp"}), "ambr"), ambr);
        assert_eq!(
            vocab_findings(&json!({"tide.vocab": ["tlp", "x"]}), "ambr"),
            ambr
        );
        assert!(vocab_findings(&json!({"tide.vocab": [1]}), "ambr").is_empty());
        assert!(vocab_findings(&json!({"tide.vocab": true}), "null").is_empty());
        // Scoped, `Windows` is not a surface; unscoped, it is.
        let windows = vec![(unknown("Windows", "surface"), None)];
        for (scoped, expected) in [
            (json!(true), windows.clone()),
            (json!("yes"), windows.clone()),
            (json!(false), Vec::new()),
            (json!(null), Vec::new()),
        ] {
            let schema = json!({"tide.vocab": "surface", "tide.vocab.scoped": scoped});
            assert_eq!(vocab_findings(&schema, "Windows"), expected, "{schema}");
        }
        let os_windows = vec![(unknown("OS::Windows", "surface"), None)];
        for (stages, expected) in [
            (json!("OS"), Vec::new()),
            (json!(["OS"]), Vec::new()),
            (json!("Cloud"), os_windows.clone()),
            (json!(["Cloud"]), os_windows.clone()),
        ] {
            let schema = json!({
                "tide.vocab": "surface",
                "tide.vocab.scoped": true,
                "tide.vocab.stages": stages,
            });
            assert_eq!(vocab_findings(&schema, "OS::Windows"), expected, "{schema}");
        }
    }

    /// The values of `config_values` for `value` under `schema`, with
    /// `statuses` configured: each finding's value, suggestion and allowed
    /// list.
    fn config_findings(
        schema: &Json,
        value: &str,
        statuses: &[&str],
    ) -> Vec<(String, Option<String>, Option<ContextValue>)> {
        let index = Index::default();
        let mut graph = Graph::new(&index, Vocabularies::bundled(), None);
        graph.statuses = parts(statuses);
        let document = value_node(value);
        let node = document.root_node().and_then(|root| root.get("v"));
        config_values(node, schema, &parts(&["status"]), &graph)
            .into_iter()
            .map(|(path, diagnostic)| {
                assert_eq!(path, ["status"]);
                (
                    diagnostic.value().unwrap_or_default().to_owned(),
                    diagnostic.suggestion.clone(),
                    diagnostic.context.get("allowed").cloned(),
                )
            })
            .collect()
    }

    /// #1614: a configured-value field takes its schema's own `enum` when
    /// it lists any, else the configured names; a value outside them is a
    /// finding naming them, and a null value none.
    #[test]
    fn a_configured_value_is_one_of_its_enum_or_the_configured_names() {
        use serde_json::json;
        let statuses = json!({"tide.config.statuses": true});
        let configured = ["LIVE", "STAGING"];
        let allowed = |names: &[&str]| Some(ContextValue::from(parts(names)));
        assert_eq!(
            config_findings(&statuses, "STAGIN", &configured),
            [(
                "STAGIN".to_owned(),
                Some("STAGING".to_owned()),
                allowed(&configured)
            )]
        );
        assert!(config_findings(&statuses, "LIVE", &configured).is_empty());
        assert!(config_findings(&statuses, "STAGING", &configured).is_empty());
        assert!(config_findings(&statuses, "null", &configured).is_empty());
        // Nothing configured leaves the field open.
        assert!(config_findings(&statuses, "anything", &[]).is_empty());
        // A list is checked item by item.
        assert_eq!(
            config_findings(&statuses, "[LIVE, Gone]", &configured)
                .into_iter()
                .map(|(value, ..)| value)
                .collect::<Vec<_>>(),
            ["Gone"]
        );
        // The schema's own `enum` (or its items') wins over the configured names;
        // an empty one does not.
        let own = json!({"tide.config.statuses": true, "enum": ["A", "B"]});
        assert!(config_findings(&own, "A", &configured).is_empty());
        assert_eq!(
            config_findings(&own, "LIVE", &configured),
            [("LIVE".to_owned(), None, allowed(&["A", "B"]))]
        );
        let items = json!({"tide.config.statuses": true, "items": {"enum": ["A"]}});
        assert!(config_findings(&items, "[A]", &configured).is_empty());
        let empty = json!({"tide.config.statuses": true, "enum": []});
        assert!(config_findings(&empty, "LIVE", &configured).is_empty());
        assert_eq!(config_findings(&empty, "A", &configured).len(), 1);
    }

    /// #1614: each platform block's `status` is checked against the
    /// configured statuses, at its own path.
    #[test]
    fn each_platform_block_s_status_is_a_configured_status() {
        let index = Index::default();
        let mut graph = Graph::new(&index, Vocabularies::bundled(), None);
        graph.statuses = parts(&["LIVE", "STAGING"]);
        let document = opentide_schema::node::load(
            "configurations:\n  splunk:\n    status: STAGIN\n  sentinel:\n    status: LIVE\n  \
             elastic:\n    enabled: true\n",
        )
        .unwrap();
        let found = platform_status_issues(document.root_node().unwrap(), &graph);
        let found: Vec<(Vec<String>, Option<&str>)> = found
            .iter()
            .map(|(path, diagnostic)| (path.clone(), diagnostic.value()))
            .collect();
        assert_eq!(
            found,
            [(
                parts(&["configurations", "splunk", "status"]),
                Some("STAGIN")
            )]
        );
    }
}
