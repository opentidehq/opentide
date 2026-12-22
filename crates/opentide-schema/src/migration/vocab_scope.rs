//! `opentide migrate vocab-scope` (UC-3.5c, #928): re-prefix the authored
//! values of stage-scoped vocabulary fields (`Process` -> `Host::Process`).
//!
//! A field declared scoped authors `<stage>::<key>`. When a field becomes
//! scoped, or a vocabulary's stage identifiers change, the objects already
//! on disk carry the earlier form. This module decides, for each authored
//! value, the scoped form the current vocabulary accepts ([`ScopeIndex`]),
//! and rewrites a document's text over the exact span of each value it
//! changes ([`rewrite`]), so comments, key order, quoting and flow sequences
//! stay as they were. Three properties keep it safe on a real corpus:
//!
//! - **Nothing is guessed.** A bare key defined under several stages is
//!   reported ([`Status::Ambiguous`]) and left as it is; only mechanical
//!   outcomes (an implied single stage, a stage's casing) are applied.
//! - **Only the declared field is touched.** Values are found by their path
//!   through the document ([`SCOPED_FIELDS`]), not by a key's name: a
//!   Sentinel block's `entities` holds entity mappings, not vocabulary.
//! - **Every rewrite is checked** ([`verify`]): the rewritten text is read
//!   again, the field's values must be the planned ones, and nothing outside
//!   the field may differ.
//!
//! The text is read with this crate's YAML 1.2 node tree ([`crate::node`]).
//! The command (`opentide-cli`) reads and writes the files.

use std::collections::BTreeMap;

use crate::from_node::Visits;
use crate::node;
use crate::tree::{Node, Value};
use crate::vocab::{KeyKind, Vocabulary, quote};

/// The separator of a scoped value: `Host::Process`.
pub const SCOPE_SEPARATOR: &str = "::";

/// A path segment that matches every item of a sequence.
pub const ANY: &str = "*";

/// A field authored as `<stage>::<key>`: its vocabulary and where it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScopedField {
    /// The field's name on the command line (`--field`).
    pub name: &'static str,
    /// The vocabulary's field (`signal.entities`).
    pub vocab: &'static str,
    /// The path through the document, [`ANY`] for a sequence's items.
    pub path: &'static [&'static str],
}

/// Every field a model declares scoped, by name, in name order. The paths
/// are the vocabulary pins' keys (`data/pins/`).
pub const SCOPED_FIELDS: &[ScopedField] = &[
    ScopedField {
        name: "entities",
        vocab: "signal.entities",
        path: &["objective", "signals", ANY, "entities"],
    },
    ScopedField {
        name: "surface",
        vocab: "surface",
        path: &["threat", "surface"],
    },
];

/// Why a value resolved the way it did.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Status {
    /// Already a valid scoped value: no change.
    Scoped,
    /// A valid scoped value once its casing is normalised
    /// (`host::Process` -> `Host::Process`): applied.
    Rescoped,
    /// A bare key under exactly one stage, which the vocabulary implies:
    /// applied.
    Prefixed,
    /// A bare key under several stages: left for a person.
    Ambiguous,
    /// A real key under a stage it is not defined under: left for a person.
    InvalidStage,
    /// Neither a key nor a scoped value, under any casing.
    Unknown,
}

impl Status {
    /// The status as the report names it (`invalid_stage`).
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Scoped => "scoped",
            Self::Rescoped => "rescoped",
            Self::Prefixed => "prefixed",
            Self::Ambiguous => "ambiguous",
            Self::InvalidStage => "invalid_stage",
            Self::Unknown => "unknown",
        }
    }
}

/// The resolution of one authored value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// The value as written.
    pub authored: String,
    /// Why it resolved this way.
    pub status: Status,
    /// The scoped value to write, for the statuses that have one.
    pub resolved: Option<String>,
    /// The scoped forms a person can choose from (ambiguous, invalid stage).
    pub candidates: Vec<String>,
}

impl Outcome {
    fn new(authored: &str, status: Status) -> Self {
        Self {
            authored: authored.to_owned(),
            status,
            resolved: None,
            candidates: Vec::new(),
        }
    }

    /// Whether a value safe to write back was found.
    pub fn is_resolved(&self) -> bool {
        matches!(
            self.status,
            Status::Scoped | Status::Rescoped | Status::Prefixed
        ) && self.resolved.is_some()
    }

    /// Whether applying it changes the authored text.
    pub fn changed(&self) -> bool {
        self.is_resolved() && self.resolved.as_deref() != Some(self.authored.as_str())
    }

    /// One line on what was found.
    pub fn detail(&self) -> String {
        let authored = quote(&self.authored);
        let resolved = quote(self.resolved.as_deref().unwrap_or_default());
        let options = || {
            self.candidates
                .iter()
                .map(|candidate| quote(candidate))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match self.status {
            Status::Scoped => format!("{authored} is already scoped"),
            Status::Rescoped => format!("{authored} -> {resolved} (stage casing)"),
            Status::Prefixed => format!("{authored} -> {resolved}"),
            Status::Ambiguous => {
                format!("{authored} is defined under several stages: {}", options())
            }
            Status::InvalidStage => format!(
                "{authored} names a stage the key is not defined under; valid: {}",
                options()
            ),
            Status::Unknown => format!("{authored} is not a known vocabulary value"),
        }
    }
}

/// The scoped forms of one staged vocabulary, built as the vocabulary's
/// resolver builds a scoped field's values ([`crate::vocab::Vocabularies::resolve`]):
/// a name-keyed vocabulary gives one value per stage of a key, an id-keyed
/// one a single value with the key's first stage.
#[derive(Debug, Clone, Default)]
pub struct ScopeIndex {
    stage_by_lower: BTreeMap<String, String>,
    scoped_by_key: BTreeMap<String, Vec<String>>,
    key_by_lower: BTreeMap<String, String>,
    key_by_scoped: BTreeMap<String, String>,
    scoped_by_lower: BTreeMap<String, String>,
}

impl ScopeIndex {
    /// The index of `vocabulary`.
    pub fn new(vocabulary: &Vocabulary) -> Self {
        let mut index = Self::default();
        for stage in vocabulary.stage_ids().filter(|stage| !stage.is_empty()) {
            index
                .stage_by_lower
                .insert(stage.to_lowercase(), stage.to_owned());
        }
        let id_keyed = vocabulary.metadata.key == KeyKind::Id;
        for (key, entry) in &vocabulary.entries {
            let stages: Vec<&String> = entry
                .stages
                .iter()
                .filter(|stage| !stage.is_empty())
                .collect();
            if stages.is_empty() {
                continue;
            }
            let emitted = if id_keyed { &stages[..1] } else { &stages[..] };
            let forms: Vec<String> = emitted
                .iter()
                .map(|stage| format!("{stage}{SCOPE_SEPARATOR}{key}"))
                .collect();
            // Two forms or keys that differ only by case: the later one in
            // the vocabulary wins.
            for form in &forms {
                index.key_by_scoped.insert(form.clone(), key.clone());
                index
                    .scoped_by_lower
                    .insert(form.to_lowercase(), form.clone());
            }
            index.key_by_lower.insert(key.to_lowercase(), key.clone());
            index.scoped_by_key.insert(key.clone(), forms);
        }
        index
    }

    /// Whether the vocabulary groups any key under a stage.
    pub fn is_staged(&self) -> bool {
        !self.scoped_by_key.is_empty()
    }

    /// Resolves `authored` to its scoped form, or says why it cannot be.
    ///
    /// The whole value is tried as a key before its first token is read as
    /// a stage: keys hold `::` themselves (`surface`'s `AWS::Compute::EC2`).
    pub fn resolve(&self, authored: &str) -> Outcome {
        let value = authored.trim();
        if value.is_empty() {
            return Outcome::new(authored, Status::Unknown);
        }
        if self.key_by_scoped.contains_key(value) {
            let mut outcome = Outcome::new(authored, Status::Scoped);
            outcome.resolved = Some(value.to_owned());
            return outcome;
        }
        if let Some(outcome) = self.as_key(authored, value) {
            return outcome;
        }
        if let Some(key) = self.key_by_lower.get(&value.to_lowercase())
            && let Some(outcome) = self.as_key(authored, key)
        {
            return outcome;
        }
        if let Some(scoped) = self.scoped_by_lower.get(&value.to_lowercase()) {
            let mut outcome = Outcome::new(authored, Status::Rescoped);
            outcome.resolved = Some(scoped.clone());
            return outcome;
        }
        if let Some((head, tail)) = value.split_once(SCOPE_SEPARATOR)
            && self.stage_by_lower.contains_key(&head.to_lowercase())
            && let Some(key) = self.key_by_lower.get(&tail.to_lowercase())
        {
            let mut outcome = Outcome::new(authored, Status::InvalidStage);
            outcome.candidates = self.scoped_by_key.get(key).cloned().unwrap_or_default();
            return outcome;
        }
        Outcome::new(authored, Status::Unknown)
    }

    fn as_key(&self, authored: &str, key: &str) -> Option<Outcome> {
        let forms = self
            .scoped_by_key
            .get(key)
            .filter(|forms| !forms.is_empty())?;
        if forms.len() > 1 {
            let mut outcome = Outcome::new(authored, Status::Ambiguous);
            outcome.candidates.clone_from(forms);
            return Some(outcome);
        }
        let mut outcome = Outcome::new(authored, Status::Prefixed);
        outcome.resolved = Some(forms[0].clone());
        Some(outcome)
    }
}

/// One authored scalar: its value, and the byte range it occupies in the
/// text the document was read from (quotes included; of a block scalar, its
/// text alone).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scalar {
    /// The value as YAML reads it.
    pub value: String,
    /// Where it starts, in bytes.
    pub start: usize,
    /// Where it ends, in bytes.
    pub end: usize,
    /// Whether it is a block scalar (`|`, `>`), whose header, indentation and
    /// last line breaks are around the range.
    pub block: bool,
}

impl Scalar {
    /// The value once its text is `text`: the blanks and line breaks around a
    /// block scalar's text are outside its range, and stay.
    fn rewritten(&self, text: &str) -> String {
        let old = self.value.trim();
        if self.block && !old.is_empty() {
            self.value.replacen(old, text, 1)
        } else {
            text.to_owned()
        }
    }
}

/// Every scalar at `path` in `document`, in document order. A sequence at
/// the end of the path gives its items.
///
/// The walk enters each node through [`Visits`], with the tree's
/// [`crate::tree::Node::expansion_bound`] as its budget (#2625): at least
/// every node it meets, so nothing the loader read is cut short; past it, the
/// walk stops with the scalars found so far.
pub fn scalars(document: &node::Document, path: &[&str]) -> Vec<Scalar> {
    let Some(root) = document.root_node() else {
        return Vec::new();
    };
    scalars_within(document, root, path, Visits::for_node(root))
}

/// [`scalars`] from `root`, entering at most `visits`' limit of nodes.
fn scalars_within(
    document: &node::Document,
    root: Node<'_>,
    path: &[&str],
    visits: Visits,
) -> Vec<Scalar> {
    let mut scan = Scan {
        source: document.source(),
        offsets: ByteOffsets::new(document.source()),
        found: Vec::new(),
        visits,
    };
    scan.walk(root, path);
    scan.found
}

/// Code-point offsets as byte offsets in one text.
struct ByteOffsets {
    /// The byte offset of each character, and of the end.
    starts: Vec<usize>,
}

impl ByteOffsets {
    fn new(text: &str) -> Self {
        let mut starts: Vec<usize> = text.char_indices().map(|(at, _)| at).collect();
        starts.push(text.len());
        Self { starts }
    }

    fn byte(&self, index: usize) -> usize {
        self.starts
            .get(index)
            .copied()
            .unwrap_or_else(|| self.starts.last().copied().unwrap_or(0))
    }
}

/// One walk of [`scalars`]: the document's text, and what it found.
struct Scan<'s> {
    source: &'s str,
    offsets: ByteOffsets,
    found: Vec<Scalar>,
    visits: Visits,
}

impl Scan<'_> {
    /// Walks `path` down from `node`; `false` once the budget is spent, so
    /// the caller enters no further sibling.
    fn walk(&mut self, node: Node<'_>, path: &[&str]) -> bool {
        if !self.visits.enter() {
            return false;
        }
        let Some((head, tail)) = path.split_first() else {
            return self.emit(node);
        };
        match node.value() {
            Value::Map(entries) => {
                for entry in entries {
                    if entry.key.as_str() == Some(head) && !self.walk(entry.value, tail) {
                        return false;
                    }
                }
            }
            Value::Seq(items) if *head == ANY => {
                for item in items {
                    if !self.walk(item, tail) {
                        return false;
                    }
                }
            }
            _ => {}
        }
        true
    }

    /// The scalars of `node`, entered already: itself, or a sequence's
    /// items; `false` once the budget is spent.
    fn emit(&mut self, node: Node<'_>) -> bool {
        match node.value() {
            Value::Seq(items) => {
                for item in items {
                    if !self.visits.enter() || !self.emit(item) {
                        return false;
                    }
                }
            }
            Value::Map(_) => {}
            value => {
                let (source, offsets) = (self.source, &self.offsets);
                let start = offsets.byte(node.start().index());
                let end = offsets.byte(node.end().index()).max(start);
                // The value alone. Its tag and anchor stay before it, and a quoted
                // one ends at its closing quote: the parser's end runs on over a
                // comment after it, which the rewrite would drop.
                let start = node::value_start(source, start, end);
                // Of a block scalar, the text alone: a comment on its header stays.
                let block = node::block_text(source, start, end);
                let (start, end) =
                    block.unwrap_or_else(|| (start, node::scalar_end(source, start, end)));
                let text = source.get(start..end).unwrap_or_default();
                // A string is its value; another scalar (`null`, `12`, an empty
                // value) is the text it is written as.
                let value = match value {
                    Value::Str(text) => text,
                    _ => text.trim(),
                };
                self.found.push(Scalar {
                    value: value.to_owned(),
                    start,
                    end,
                    block: block.is_some(),
                });
            }
        }
        true
    }
}

/// Each value at `path` with the number of times it is written.
pub fn counts(document: &node::Document, path: &[&str]) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for scalar in scalars(document, path) {
        *counts.entry(scalar.value).or_insert(0) += 1;
    }
    counts
}

/// What to change: for each field's path, the authored values to replace.
pub type Plan<'a> = Vec<(&'a [&'a str], &'a BTreeMap<String, String>)>;

/// Whether `value` must be quoted to be read back as the same string.
fn needs_quoting(value: &str) -> bool {
    if value.is_empty() || value != value.trim() {
        return true;
    }
    if value.starts_with(|c| "!&*?|>%@`,[]{}#\"'-".contains(c)) {
        return true;
    }
    value.ends_with(':') || value.contains(": ")
}

/// `text` (the source of `document`) with every value of `plan` replaced
/// over its exact span, and the number of values replaced. A quoted value
/// keeps its quotes; a plain one is quoted when its new text needs it; a
/// block scalar keeps its header and its line breaks, and is never quoted.
pub fn rewrite(document: &node::Document, plan: &Plan<'_>) -> (String, usize) {
    let text = document.source();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for (path, mapping) in plan {
        if mapping.is_empty() {
            continue;
        }
        for scalar in scalars(document, path) {
            let Some(replacement) = mapping.get(&scalar.value) else {
                continue;
            };
            let Some(original) = text.get(scalar.start..scalar.end) else {
                continue;
            };
            // A quote in a block scalar's text is its text.
            let quote = original
                .chars()
                .next()
                .filter(|c| !scalar.block && matches!(c, '"' | '\''));
            let rendered = match quote {
                Some(quote) if original.len() > 1 && original.ends_with(quote) => {
                    format!("{quote}{replacement}{quote}")
                }
                _ if !scalar.block && needs_quoting(replacement) => format!("\"{replacement}\""),
                _ => replacement.clone(),
            };
            edits.push((scalar.start, scalar.end, rendered));
        }
    }
    if edits.is_empty() {
        return (text.to_owned(), 0);
    }
    edits.sort_by_key(|edit| std::cmp::Reverse(edit.0));
    // An alias is found at its anchor's value: one text, replaced once.
    edits.dedup_by_key(|edit| edit.0);
    let mut out = text.to_owned();
    for (start, end, rendered) in &edits {
        out.replace_range(*start..*end, rendered);
    }
    (out, edits.len())
}

/// Why the rewrite of `original` into `updated` is unsafe, or `None` when
/// it is sound: `updated` reads, each planned field holds the values the
/// plan projects, and nothing outside those fields differs.
pub fn verify(original: &node::Document, updated: &str, plan: &Plan<'_>) -> Option<String> {
    let after = match node::load_keeping_repeated_keys(updated) {
        Ok(after) => after,
        Err(error) => return Some(format!("rewrite produced unparseable YAML: {error}")),
    };
    for (path, mapping) in plan {
        let mut projected: BTreeMap<String, usize> = BTreeMap::new();
        for scalar in scalars(original, path) {
            let value = match mapping.get(&scalar.value) {
                Some(text) => scalar.rewritten(text),
                None => scalar.value,
            };
            *projected.entry(value).or_insert(0) += 1;
        }
        let actual = counts(&after, path);
        if projected != actual {
            let field = SCOPED_FIELDS
                .iter()
                .find(|field| field.path == *path)
                .map_or_else(|| path.join("."), |field| field.name.to_owned());
            return Some(format!(
                "rewrite of {} did not match the plan (expected {}, got {})",
                quote(&field),
                pairs(&projected),
                pairs(&actual)
            ));
        }
    }
    let paths: Vec<&[&str]> = plan.iter().map(|(path, _)| *path).collect();
    let blank = |document: &node::Document| {
        document
            .root_node()
            .map(|root| without(root, &paths))
            .unwrap_or(serde_json::Value::Null)
    };
    (blank(original) != blank(&after))
        .then(|| "rewrite altered a value outside the migration plan".to_owned())
}

/// Each value and how often it occurs, as the map's own `Debug` writes it.
fn pairs(counts: &BTreeMap<String, usize>) -> String {
    format!("{counts:?}")
}

/// The document as JSON with the value at each of `paths` removed.
fn without(root: Node<'_>, paths: &[&[&str]]) -> serde_json::Value {
    let mut value = crate::configuration::merge::to_json(root);
    for path in paths {
        strip(&mut value, path);
    }
    value
}

fn strip(value: &mut serde_json::Value, path: &[&str]) {
    let Some((head, tail)) = path.split_first() else {
        return;
    };
    match value {
        serde_json::Value::Object(map) => {
            if tail.is_empty() {
                map.remove(*head);
            } else if let Some(child) = map.get_mut(*head) {
                strip(child, tail);
            }
        }
        serde_json::Value::Array(items) if *head == ANY => {
            for item in items {
                strip(item, tail);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vocab::Vocabulary;

    const VOCAB: &str = r#"
name = "Entities"
field = "signal.entities"
description = "d"
key = "name"
[[stages]]
id = "Host"

[[stages]]
id = "Cloud"

[[keys]]
version = "1.0"
name = "Process"
"tide.vocab.stages" = "Host"

[[keys]]
version = "1.0"
name = "Account"
"tide.vocab.stages" = ["Host", "Cloud"]

[[keys]]
version = "1.0"
name = "Security::Kerberos"
"tide.vocab.stages" = ["Host"]
"#;

    fn index() -> ScopeIndex {
        let vocabulary = Vocabulary::from_file("signal.entities.vocab.toml", VOCAB).unwrap();
        ScopeIndex::new(&vocabulary)
    }

    #[test]
    fn resolves_each_status() {
        let index = index();
        let status = |value: &str| index.resolve(value).status;
        assert_eq!(status("Host::Process"), Status::Scoped);
        assert_eq!(status("host::process"), Status::Rescoped);
        assert_eq!(status("Process"), Status::Prefixed);
        assert_eq!(status("process"), Status::Prefixed);
        assert_eq!(status("Account"), Status::Ambiguous);
        assert_eq!(status("Cloud::Process"), Status::InvalidStage);
        assert_eq!(status("Gizmo"), Status::Unknown);
        assert_eq!(status("  "), Status::Unknown);
        // Raw first: a key holding `::` is not read as a stage and a key.
        assert_eq!(
            index.resolve("Security::Kerberos").resolved.as_deref(),
            Some("Host::Security::Kerberos")
        );
        assert_eq!(
            index.resolve("host::process").resolved.as_deref(),
            Some("Host::Process")
        );
        assert!(index.is_staged());
    }

    #[test]
    fn a_case_collision_keeps_the_later_key() {
        // Two keys, and two scoped forms, that differ only by case: the
        // later one is kept.
        let vocabulary = Vocabulary::from_file(
            "signal.entities.vocab.toml",
            r#"
name = "Entities"
field = "signal.entities"
description = "d"
key = "name"
[[stages]]
id = "Host"

[[keys]]
version = "1.0"
name = "Pipe"
"tide.vocab.stages" = "Host"

[[keys]]
version = "1.0"
name = "PIPE"
"tide.vocab.stages" = "Host"
"#,
        )
        .unwrap();
        let index = ScopeIndex::new(&vocabulary);
        assert_eq!(
            index.resolve("pipe").resolved.as_deref(),
            Some("Host::PIPE")
        );
        assert_eq!(
            index.resolve("host::pipe").resolved.as_deref(),
            Some("Host::PIPE")
        );
        // An exact key or form is never folded.
        assert_eq!(
            index.resolve("Pipe").resolved.as_deref(),
            Some("Host::Pipe")
        );
        assert_eq!(index.resolve("Host::Pipe").status, Status::Scoped);
    }

    #[test]
    fn details_name_the_choices() {
        let index = index();
        assert_eq!(
            index.resolve("Account").detail(),
            "\"Account\" is defined under several stages: \"Host::Account\", \"Cloud::Account\""
        );
        assert_eq!(
            index.resolve("Cloud::Process").detail(),
            "\"Cloud::Process\" names a stage the key is not defined under; valid: \"Host::Process\""
        );
        assert_eq!(
            index.resolve("Process").detail(),
            "\"Process\" -> \"Host::Process\""
        );
        assert_eq!(
            index.resolve("host::Process").detail(),
            "\"host::Process\" -> \"Host::Process\" (stage casing)"
        );
        assert_eq!(
            index.resolve("Gizmo").detail(),
            "\"Gizmo\" is not a known vocabulary value"
        );
        assert!(!index.resolve("Host::Process").changed());
        assert!(index.resolve("Process").changed());
    }

    const OBJECT: &str = "\
name: x  # a comment
objective:
  signals:
    - name: a
      entities: [Process, 'host::process', \"Account\"]
    - entities:
        - Process   # kept comment
        - Host::Process
platforms:
  sentinel:
    entities: Process
";

    fn plan_of(mapping: &BTreeMap<String, String>) -> Plan<'_> {
        vec![(SCOPED_FIELDS[0].path, mapping)]
    }

    #[test]
    fn a_walk_past_its_budget_stops_at_the_budget() {
        // A list of lists of aliases at the end of a path.
        let document = node::load(
            "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
             b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
             c: [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]\n",
        )
        .unwrap();
        let root = document.root_node().unwrap();
        let found = scalars_within(&document, root, &["c"], Visits::new(50));
        // The root, `c`, one `b` and five `a`s, then the 42 strings they
        // reach first.
        assert_eq!(found.len(), 50 - 8);
        // Within the tree's own bound, every scalar is found.
        assert_eq!(scalars(&document, &["c"]).len(), 1000);
    }

    #[test]
    fn finds_values_by_path_only() {
        let document = node::load(OBJECT).unwrap();
        let found = scalars(&document, SCOPED_FIELDS[0].path);
        let values: Vec<&str> = found.iter().map(|s| s.value.as_str()).collect();
        assert_eq!(
            values,
            [
                "Process",
                "host::process",
                "Account",
                "Process",
                "Host::Process"
            ]
        );
        // Quotes are part of the span.
        let span = |at: usize| OBJECT.get(found[at].start..found[at].end);
        assert_eq!(span(1), Some("'host::process'"));
        assert_eq!(span(2), Some("\"Account\""));
        assert_eq!(span(3), Some("Process"));
    }

    #[test]
    fn rewrites_spans_and_keeps_the_rest() {
        let document = node::load(OBJECT).unwrap();
        let mapping = BTreeMap::from([
            ("Process".to_owned(), "Host::Process".to_owned()),
            ("host::process".to_owned(), "Host::Process".to_owned()),
        ]);
        let plan = plan_of(&mapping);
        let (updated, changes) = rewrite(&document, &plan);
        assert_eq!(changes, 3);
        assert_eq!(
            updated,
            OBJECT
                .replace(
                    "[Process, 'host::process',",
                    "[Host::Process, 'Host::Process',"
                )
                .replace("- Process   #", "- Host::Process   #")
        );
        // The Sentinel block's `entities` is not the field.
        assert!(updated.contains("    entities: Process\n"));
        assert_eq!(verify(&document, &updated, &plan), None);
    }

    #[test]
    fn a_comment_after_a_quoted_value_stays() {
        // The parser's end mark for a quoted scalar runs on over a comment
        // that follows it on the line; the span stops at the closing quote.
        let text = "\
objective:
  signals:
    - entities:
        - 'host::process'  # single
        - \"Process\" # double
        - 'it''s'   # escaped quote
        - \"a \\\" b\"  # escaped double
";
        let document = node::load(text).unwrap();
        let found = scalars(&document, SCOPED_FIELDS[0].path);
        let spans: Vec<&str> = found
            .iter()
            .map(|s| text.get(s.start..s.end).unwrap())
            .collect();
        assert_eq!(
            spans,
            ["'host::process'", "\"Process\"", "'it''s'", "\"a \\\" b\""]
        );
        let mapping = BTreeMap::from([
            ("host::process".to_owned(), "Host::Process".to_owned()),
            ("Process".to_owned(), "Host::Process".to_owned()),
        ]);
        let plan = plan_of(&mapping);
        let (updated, changes) = rewrite(&document, &plan);
        assert_eq!(changes, 2);
        assert_eq!(
            updated,
            text.replace("'host::process'  #", "'Host::Process'  #")
                .replace("\"Process\" #", "\"Host::Process\" #")
        );
        assert_eq!(verify(&document, &updated, &plan), None);
    }

    /// The rewrite replaces the value alone: its tag, its anchor and every comment stay, on one
    /// line or two, and an anchored value is replaced once however many aliases read it (#4302).
    #[test]
    fn a_tagged_or_anchored_value_keeps_what_is_around_it() {
        let mapping = BTreeMap::from([("Process".to_owned(), "Host::Process".to_owned())]);
        let plan: Plan<'_> = vec![(&["e"], &mapping)];
        for text in [
            "e: !!str 'Process' # keep\nz: 1\n",
            "e: !!str\n  'Process' # keep\nz: 1\n",
            "e: !!str # why\n  \"Process\" # keep\nz: 1\n",
            "e: &a !!str\r\n  Process # keep\r\nz: 1\r\n",
            "e: [&a 'Process', *a] # keep\n",
        ] {
            let document = node::load(text).unwrap();
            let (updated, changes) = rewrite(&document, &plan);
            assert_eq!(updated, text.replace("Process", "Host::Process"));
            assert_eq!(changes, 1, "{text:?}");
            assert_eq!(verify(&document, &updated, &plan), None, "{text:?}");
        }
        // An alias outside the field would change with it: refused.
        let document = node::load("e: &a Process\nf: *a\n").unwrap();
        let (updated, _) = rewrite(&document, &plan);
        assert_eq!(
            verify(&document, &updated, &plan).as_deref(),
            Some("rewrite altered a value outside the migration plan")
        );
    }

    /// A block scalar's text is replaced alone: its header, the comment there, its indentation and
    /// its line breaks stay, wherever it is in the file (#4324).
    #[test]
    fn a_block_scalar_keeps_its_header_and_line_breaks() {
        for (header, value) in [
            ("|", "Process\n"),
            ("| # keep", "Process\n"),
            ("|- # keep", "Process"),
            (">-", "Process"),
            ("|+", "Process\n"),
            ("|2- # keep", "Process"),
            ("!!str # why\n  &a |- # keep", "Process"),
        ] {
            for rest in ["", "\n", "\nz: 1\n", "\n# after\nz: 1\n"] {
                // Without a last line break there is none in the value.
                let value = if rest.is_empty() { "Process" } else { value };
                for eol in ["\n", "\r\n"] {
                    let text = format!("e: {header}\n  Process{rest}").replace('\n', eol);
                    let document = node::load(&text).unwrap();
                    let mapping = BTreeMap::from([(value.to_owned(), "Host::Process".to_owned())]);
                    let plan: Plan<'_> = vec![(&["e"], &mapping)];
                    let (updated, changes) = rewrite(&document, &plan);
                    assert_eq!(updated, text.replace("Process", "Host::Process"));
                    assert_eq!(changes, 1, "{text:?}");
                    assert_eq!(verify(&document, &updated, &plan), None, "{text:?}");
                }
            }
        }
    }

    /// Blank lines and spaces of a block's text are part of its value and stay; a text over
    /// several lines becomes one; nothing is quoted inside a block.
    #[test]
    fn a_block_scalar_is_rewritten_as_its_value_reads() {
        for (text, value, new, expected) in [
            (
                "e: |\n\n  Process  \n\nz: 1\n",
                "\nProcess  \n",
                "Host::Process",
                "e: |\n\n  Host::Process  \n\nz: 1\n",
            ),
            (
                "e: >-\n  A\n  key\nz: 1\n",
                "A key",
                "Host::A key",
                "e: >-\n  Host::A key\nz: 1\n",
            ),
            ("e: |-\n  a\n", "a", "b: c", "e: |-\n  b: c\n"),
            ("e: |-\n  'a'\n", "'a'", "b", "e: |-\n  b\n"),
            // The same value quoted: the whole scalar is the new value.
            (
                "e: [\"Process\\n\"]\n",
                "Process\n",
                "Host::Process",
                "e: [\"Host::Process\"]\n",
            ),
        ] {
            let document = node::load(text).unwrap();
            let mapping = BTreeMap::from([(value.to_owned(), new.to_owned())]);
            let plan: Plan<'_> = vec![(&["e"], &mapping)];
            let (updated, _) = rewrite(&document, &plan);
            assert_eq!(updated, expected);
            assert_eq!(verify(&document, &updated, &plan), None, "{text:?}");
        }
    }

    #[test]
    fn quotes_a_replacement_that_needs_it() {
        assert!(needs_quoting("- a"));
        assert!(needs_quoting("a: b"));
        assert!(needs_quoting("a:"));
        assert!(needs_quoting(" a"));
        assert!(needs_quoting(""));
        assert!(!needs_quoting("Host::Process"));
        let text = "threat:\n  surface: [OS]\n";
        let document = node::load(text).unwrap();
        let mapping = BTreeMap::from([("OS".to_owned(), "- odd".to_owned())]);
        let plan = vec![(SCOPED_FIELDS[1].path, &mapping)];
        let (updated, _) = rewrite(&document, &plan);
        assert_eq!(updated, "threat:\n  surface: [\"- odd\"]\n");
    }

    #[test]
    fn verify_refuses_a_rewrite_off_the_plan() {
        let document = node::load(OBJECT).unwrap();
        let mapping = BTreeMap::from([("Process".to_owned(), "Host::Process".to_owned())]);
        let plan = plan_of(&mapping);
        let outside = OBJECT.replace("name: x", "name: y");
        assert_eq!(
            verify(&document, &outside, &plan).as_deref(),
            Some(
                "rewrite of \"entities\" did not match the plan (expected {\"Account\": 1, \"Host::Process\": 3, \"host::process\": 1}, got {\"Account\": 1, \"Host::Process\": 1, \"Process\": 2, \"host::process\": 1})"
            )
        );
        let (updated, _) = rewrite(&document, &plan);
        let altered = updated.replace("name: x", "name: y");
        assert_eq!(
            verify(&document, &altered, &plan).as_deref(),
            Some("rewrite altered a value outside the migration plan")
        );
        assert!(
            verify(&document, "a: [", &plan)
                .unwrap()
                .starts_with("rewrite produced unparseable YAML")
        );
    }

    #[test]
    fn keeps_crlf_and_multibyte_text() {
        let text = "# é\r\nthreat:\r\n  surface:\r\n    - Windows # ü\r\n";
        let document = node::load(text).unwrap();
        let mapping = BTreeMap::from([("Windows".to_owned(), "OS::Windows".to_owned())]);
        let plan = vec![(SCOPED_FIELDS[1].path, &mapping)];
        let (updated, changes) = rewrite(&document, &plan);
        assert_eq!(changes, 1);
        assert_eq!(updated, text.replace("- Windows", "- OS::Windows"));
    }

    #[test]
    fn each_status_has_its_report_name() {
        // #1614: the names the migration report prints.
        for (status, name) in [
            (Status::Scoped, "scoped"),
            (Status::Rescoped, "rescoped"),
            (Status::Prefixed, "prefixed"),
            (Status::Ambiguous, "ambiguous"),
            (Status::InvalidStage, "invalid_stage"),
            (Status::Unknown, "unknown"),
        ] {
            assert_eq!(status.as_str(), name);
        }
    }

    #[test]
    fn resolved_takes_a_resolving_status_and_a_value() {
        // #1614: both halves: a status that resolves with no value, and a
        // value under a status that leaves it for a person, are not resolved.
        let outcome = |status: Status, resolved: Option<&str>| Outcome {
            authored: "Process".to_owned(),
            status,
            resolved: resolved.map(str::to_owned),
            candidates: Vec::new(),
        };
        for status in [Status::Scoped, Status::Rescoped, Status::Prefixed] {
            assert!(
                outcome(status, Some("Host::Process")).is_resolved(),
                "{status:?}"
            );
            assert!(!outcome(status, None).is_resolved(), "{status:?}");
        }
        for status in [Status::Ambiguous, Status::InvalidStage, Status::Unknown] {
            assert!(
                !outcome(status, Some("Host::Process")).is_resolved(),
                "{status:?}"
            );
        }
        assert!(!index().resolve("Account").is_resolved());
        assert!(index().resolve("Process").is_resolved());
    }

    #[test]
    fn a_vocabulary_without_stages_is_not_staged() {
        // #1614
        let vocabulary = Vocabulary::from_file(
            "signal.entities.vocab.toml",
            r#"
name = "Entities"
field = "signal.entities"
description = "d"
key = "name"

[[keys]]
version = "1.0"
name = "Process"
"#,
        )
        .unwrap();
        assert!(!ScopeIndex::new(&vocabulary).is_staged());
    }

    /// A document whose `objective` is a list of lists: no segment of the
    /// field's path but `*` crosses a list.
    const LISTS: &str = "objective:\n  - - entities: [Process]\n";

    #[test]
    fn only_a_wildcard_segment_reads_into_a_list() {
        // #1614: `objective` is a list where the path expects the `signals`
        // key, so nothing is found there.
        let document = node::load(LISTS).unwrap();
        assert!(scalars(&document, SCOPED_FIELDS[0].path).is_empty());
        let mapping = BTreeMap::from([("Process".to_owned(), "Host::Process".to_owned())]);
        assert_eq!(
            rewrite(&document, &plan_of(&mapping)),
            (LISTS.to_owned(), 0)
        );
    }

    #[test]
    fn verify_strips_a_list_only_at_a_wildcard_segment() {
        // #1614: a value off the field's path, under a list where the path
        // names a key, is outside the plan: changing it is refused.
        let document = node::load(LISTS).unwrap();
        let mapping = BTreeMap::from([("Process".to_owned(), "Host::Process".to_owned())]);
        let altered = LISTS.replace("Process", "Account");
        let refusal = verify(&document, &altered, &plan_of(&mapping));
        assert!(
            refusal
                .as_deref()
                .is_some_and(|why| why.starts_with("rewrite altered a value")),
            "{refusal:?}"
        );
    }
}
