//! Where each finding points and the step it suggests: `path`, `line`,
//! `column`, `end_line`, `end_column`, `help` and `fix`, read from the file
//! the finding is about, and the frame's label and notes ([`annotate`]).

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_schema::node::{self, Document, LoadErrorKind, Span};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::quote;

use crate::diagnostic::{ContextValue, Diagnostic, Fix, TextEdit};
use crate::fs::FileSystem;
use crate::index::{Index, posix};
use crate::load::{FailureKind, Parsed};

/// Codes whose `suggestion` is a replacement for the value at fault.
const VALUE_SUGGESTION_CODES: [&str; 5] = [
    "vocab_unknown",
    "invalid_ref",
    "chaining_relation_unknown",
    "config_enum_unknown",
    "sysdig_source_unknown",
];

/// Codes whose fix may be `safe`. A reference fix never is: its suggestion
/// is a near match on an object's name.
const SAFE_FIX_CODES: [&str; 4] = [
    "vocab_unknown",
    "chaining_relation_unknown",
    "config_enum_unknown",
    "sysdig_source_unknown",
];

/// Help for codes whose finding carries no suggestion, so the frame still
/// ends in a step to take.
fn default_help(code: &str) -> Option<&'static str> {
    Some(match code {
        "invalid_uuid" => {
            "replace it with a UUID v4 from any generator (`uuidgen`; PowerShell \
             `[guid]::NewGuid()`)"
        }
        "missing_uuid" => "add metadata.uuid with a fresh UUID v4",
        "duplicate_id" => {
            "give one of them a fresh UUID v4; keep the UUID on the object that is deployed or \
             referenced"
        }
        "yaml_parse" => {
            "look at the indentation, a missing ':' or an unclosed quote at or just before this \
             position"
        }
        "schema_validation" => {
            "the template in .opentide/templates/ shows the field and its values"
        }
        "binding_requires_1_1" => {
            "set metadata.schema to objective::1.1, which takes bindings, or write the signal out \
             as a definition"
        }
        "signal_entry_mixed" => {
            "a signal entry is a binding (`reuse` alone) or a definition, never both and never \
             neither: to reuse a signal keep `reuse` alone, to define one write its fields \
             (`name`, `uuid`, `description`, ...) and no `reuse`"
        }
        "search_language" => {
            "keep `language` on a search with `system: elastic` alone, as `kuery`, `lucene`, \
             `eql` or `esql`; remove it from any other, whose `system` names the language"
        }
        "self_signal" => {
            "this objective defines the signal itself: remove the binding, the definition counts"
        }
        "duplicate_signal" => "remove the repeated binding: a signal counts once per objective",
        "signal_tlp" => {
            "set metadata.tlp to the owner's level or a stricter one, or define the signal here \
             instead of reusing it"
        }
        _ => return None,
    })
}

/// What to do with a `composition` at the root of an objective, which older
/// templates wrote there; it is read only under `objective:`.
const ROOT_COMPOSITION_HELP: &str = "move it under `objective:`, or delete the root copy if \
    `objective.composition` already holds it (merge by hand if they differ)";

/// An objective's top-level `composition`: an unknown key since 0.21.
fn is_root_composition(diagnostic: &Diagnostic) -> bool {
    diagnostic.code == "schema_validation"
        && diagnostic.object_type == "objective"
        && diagnostic.field_path == ["composition"]
        && diagnostic.kind == Some(opentide_schema::ErrorKind::UnknownKey)
}

/// The step for a `yaml_parse` problem that is not a syntax error of the
/// text's indentation or quoting, where the general hint would mislead: what
/// the file's failure ([`FailureKind`]) says, never the words it is reported
/// in. `None` for the rest, which take the general hint.
fn yaml_parse_help(kind: FailureKind) -> Option<&'static str> {
    Some(match kind {
        FailureKind::Yaml(LoadErrorKind::DuplicateKey) => {
            "keep one of the two: a mapping holds each key once"
        }
        FailureKind::Yaml(LoadErrorKind::TabIndentation) => {
            "indent with spaces: YAML does not allow a tab in indentation"
        }
        // A root that is not a mapping and has no line to place it on is a
        // file with nothing in it ([`Sources::yaml_problem`] places the rest).
        FailureKind::NotMapping => "fill it in from a template with opentide new, or delete it",
        FailureKind::NotUtf8 => {
            "re-save it as UTF-8; most editors offer the encoding under Save As"
        }
        _ => return None,
    })
}

/// The step for a root that is not one mapping.
const OBJECT_FILE_HELP: &str =
    "an object file is one mapping of keys such as name, metadata and description";

/// The command that lists what a reference field may point at.
fn reference_listing(field: &str) -> Option<&'static str> {
    match field {
        "detection_model" => Some("opentide info objectives"),
        "threats" | "vector" => Some("opentide info threats"),
        _ => None,
    }
}

/// Whether replacing `value` with `suggestion` is certainly what the author
/// meant: the two spell the same word (case, whitespace, `-` and `_`
/// aside), and neither holds a digit, which is how identifiers look.
pub fn is_safe_replacement(code: &str, value: &str, suggestion: &str) -> bool {
    if !SAFE_FIX_CODES.contains(&code) || value == suggestion {
        return false;
    }
    if value
        .chars()
        .chain(suggestion.chars())
        .any(char::is_numeric)
    {
        return false;
    }
    fold(value) == fold(suggestion)
}

/// `value` without whitespace, `-` or `_`, case-folded.
fn fold(value: &str) -> String {
    value
        .chars()
        .filter(|c| !c.is_whitespace() && *c != '-' && *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// A file that does not parse: the problem, where, and the frame's notes.
pub(crate) type Problem = (String, Span, Vec<(String, String)>);

/// What makes two findings about one written value the same occurrence.
type OccurrenceKey = (String, Option<PathBuf>, Vec<String>, Option<String>);

/// Each file's document, read once for every finding in it.
pub struct Sources<'a> {
    fs: &'a dyn FileSystem,
    /// The index whose documents stand for their files, looked up on the
    /// first finding in a file ([`Self::indexed`]).
    index: Option<&'a Index>,
    /// How many files were looked for in [`Self::index`] one by one.
    looked_up: usize,
    by_path: HashMap<PathBuf, Option<Arc<Document>>>,
    texts: HashMap<PathBuf, Option<String>>,
    /// The parse of a file the caller holds, whose text is not read again
    /// ([`Self::held_by`]).
    held: Option<Held<'a>>,
}

/// The parse a caller holds of the file at a path, if it holds one.
type Held<'a> = &'a dyn Fn(&Path) -> Option<&'a Document>;

/// The documents `index` holds for the files `keep` takes, by path: a
/// duplicate's displaced file's over its object's, the last of each when
/// several name a file, as [`Sources`] reads the index.
pub fn documents(
    index: &Index,
    keep: &dyn Fn(&Path) -> bool,
) -> HashMap<PathBuf, Option<Arc<Document>>> {
    let mut by_path = HashMap::new();
    let objects = index.objects.values().flat_map(|objects| objects.values());
    for (path, document) in objects
        .map(|object| (&object.path, &object.document))
        .chain(
            index
                .duplicates
                .iter()
                .map(|duplicate| (&duplicate.path, &duplicate.document)),
        )
    {
        if keep(path) {
            by_path.insert(path.clone(), Some(Arc::clone(document)));
        }
    }
    by_path
}

impl<'a> Sources<'a> {
    /// `documents` ([`documents`]) for their files, and `fs` for any other
    /// file: no index is read (`validate` once it released the index).
    pub fn with_documents(
        fs: &'a dyn FileSystem,
        documents: HashMap<PathBuf, Option<Arc<Document>>>,
    ) -> Self {
        Self {
            fs,
            index: None,
            looked_up: 0,
            by_path: documents,
            texts: HashMap::new(),
            held: None,
        }
    }

    /// The documents the index holds, and `fs` for any other file.
    ///
    /// Nothing is read or hashed before a finding asks for its file: a run
    /// narrowed to one file of a large workspace (an editor's, on each
    /// keystroke) places its few findings without a table of every object
    /// (#2122).
    pub fn new(fs: &'a dyn FileSystem, index: &'a Index) -> Self {
        Self {
            fs,
            index: Some(index),
            looked_up: 0,
            by_path: HashMap::new(),
            texts: HashMap::new(),
            held: None,
        }
    }

    /// No document read yet: every file is read through `fs` when a
    /// finding needs it (lint, which reads no index).
    pub fn files(fs: &'a dyn FileSystem) -> Self {
        Self {
            fs,
            index: None,
            looked_up: 0,
            by_path: HashMap::new(),
            texts: HashMap::new(),
            held: None,
        }
    }

    /// These, reading the text of a file `held` has a parse of from there.
    pub(crate) fn held_by(self, held: Held<'a>) -> Self {
        Self {
            held: Some(held),
            ..self
        }
    }

    /// The text of line `number` (from 1) of `path`, lines broken where YAML
    /// breaks them.
    pub(crate) fn line(&mut self, path: &Path, number: usize) -> Option<String> {
        let text = self.text(path)?;
        crate::fix::split_keeping_breaks(text)
            .get(number.checked_sub(1)?)
            .map(|line| line.trim_end_matches(['\r', '\n']).to_owned())
    }

    fn text(&mut self, path: &Path) -> Option<&str> {
        if let Some(document) = self.held.and_then(|held| held(path)) {
            return Some(document.source());
        }
        self.texts
            .entry(path.to_path_buf())
            .or_insert_with(|| {
                let bytes = self.fs.read(path).ok()?;
                let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
                String::from_utf8(body.to_vec()).ok()
            })
            .as_deref()
    }

    /// How many files are looked for in the index one by one before every
    /// object's file is put in [`Self::by_path`] at once.
    const LOOKED_UP_ONE_BY_ONE: usize = 8;

    /// The document the index holds for `path`, if it holds one: a
    /// duplicate's displaced file's, else its object's, the last of each
    /// when several name the file (as a table of every object's file, then
    /// every duplicate's, holds it). The first few files are looked for one
    /// by one; then the table of every file is made once, so that a run with
    /// findings in many files reads the index once. `None`: the index holds
    /// no document of `path`.
    fn indexed(&mut self, path: &Path) -> Option<Arc<Document>> {
        let index = self.index?;
        if self.looked_up < Self::LOOKED_UP_ONE_BY_ONE {
            self.looked_up += 1;
            let duplicate = index
                .duplicates
                .iter()
                .rev()
                .find(|duplicate| duplicate.path == path)
                .map(|duplicate| &duplicate.document);
            let document = duplicate.or_else(|| {
                index
                    .objects
                    .values()
                    .flat_map(|objects| objects.values())
                    .rfind(|object| object.path == path)
                    .map(|object| &object.document)
            })?;
            let found = Arc::clone(document);
            self.by_path
                .insert(path.to_path_buf(), Some(Arc::clone(&found)));
            return Some(found);
        }
        self.index = None;
        let mut table: HashMap<&Path, &Arc<Document>> = HashMap::new();
        for object in index.objects.values().flat_map(|objects| objects.values()) {
            table.insert(&object.path, &object.document);
        }
        for duplicate in &index.duplicates {
            table.insert(&duplicate.path, &duplicate.document);
        }
        // What `by_path` holds already is either the table's own entry or a
        // file the index does not hold.
        for (file, document) in table {
            self.by_path
                .entry(file.to_path_buf())
                .or_insert_with(|| Some(Arc::clone(document)));
        }
        self.by_path.get(path).cloned().flatten()
    }

    fn document(&mut self, path: &Path) -> Option<Arc<Document>> {
        if let Some(found) = self.by_path.get(path) {
            return found.clone();
        }
        if let Some(found) = self.indexed(path) {
            return Some(found);
        }
        let toml = path
            .extension()
            .is_some_and(|extension| extension == "toml");
        let document = self
            .text(path)
            .and_then(|text| {
                if toml {
                    // A configuration file: its keys keep their positions in
                    // the same node tree (#1659).
                    opentide_schema::configuration::toml::parse(text)
                        .ok()
                        .map(|root| Document::from_tree(text, &root))
                } else {
                    node::load(text).ok()
                }
            })
            .map(Arc::new);
        self.by_path.insert(path.to_path_buf(), document.clone());
        document
    }

    /// Where a finding about `field_path` points: the
    /// value, its key for a block, the deepest key that exists for a
    /// missing one; `value` picks the list item when the path names a whole
    /// list, its `occurrence`-th one when it repeats.
    fn span(
        &mut self,
        path: &Path,
        field_path: &[String],
        value: Option<&str>,
        occurrence: usize,
        at_key: bool,
    ) -> Option<Span> {
        let document = self.document(path)?;
        let mut target: Vec<String> = field_path.to_vec();
        if let Some(value) = value
            && let Some(node) = walk(&document, field_path)
            && let Value::Seq(items) = node.value()
        {
            let hits: Vec<usize> = items
                .iter()
                .enumerate()
                .filter(|(_, item)| item.as_str() == Some(value))
                .map(|(index, _)| index)
                .collect();
            if let Some(last) = hits.last() {
                target.push(hits.get(occurrence).unwrap_or(last).to_string());
            }
        }
        document.span(&target, at_key)
    }

    /// Where a `yara_signature_alias` on `field_path` is written: the node
    /// the alias names (`aliased_yara_signature`), from where it starts (its
    /// anchor, or its tag) to its end when it ends on that line, else to the
    /// end of that line (a block scalar's `&name |`).
    fn alias_anchor(&mut self, path: &Path, field_path: &[String]) -> Option<Span> {
        let document = self.document(path)?;
        let platform = field_path.get(1)?;
        let node = opentide_schema::objects::platform::aliased_yara_signature(
            document.root_node()?,
            platform,
        )?;
        let start = node.start();
        // The node's line is YAML's: `\n`, `\r\n` or a lone `\r`.
        let line =
            opentide_core::text::lines(document.source()).nth(start.line().checked_sub(1)?)?;
        let chars: Vec<char> = line.chars().collect();
        let end = if node.end().line() == start.line() {
            node.end().column()
        } else {
            chars
                .iter()
                .rposition(|c| !c.is_whitespace())
                .map_or(start.column(), |at| at + 2)
        };
        let from = start.column().checked_sub(1)?;
        let text: String = chars
            .get(from..end.checked_sub(1)?.max(from))?
            .iter()
            .collect();
        Some(Span {
            line: start.line(),
            column: start.column(),
            end_line: start.line(),
            end_column: end.max(start.column() + 1),
            text,
            found: true,
        })
    }

    /// Why the object file `path` does not load, when it does not: what
    /// [`crate::load::parse`] makes of its bytes.
    pub(crate) fn yaml_failure(&mut self, path: &Path) -> Option<FailureKind> {
        let bytes = self.fs.read(path).ok()?;
        match crate::load::parse(&bytes) {
            Parsed::Failed(failure) => Some(failure.kind),
            Parsed::Document(_) => None,
        }
    }

    /// The problem of a file that does not parse, with its position.
    pub(crate) fn yaml_problem(&mut self, path: &Path) -> Option<Problem> {
        let text = self.text(path)?;
        match node::load(text) {
            Err(error) => {
                let mark = error.mark?;
                Some((
                    format!(
                        "Could not parse object YAML: {} at line {}, column {}",
                        error.problem,
                        mark.line(),
                        mark.column()
                    ),
                    Span {
                        line: mark.line(),
                        column: mark.column(),
                        end_line: mark.line(),
                        end_column: mark.column() + 1,
                        text: String::new(),
                        found: true,
                    },
                    // What the parser was reading: an unclosed `[` or `{`.
                    error
                        .note
                        .map(|note| vec![("note".to_owned(), note)])
                        .unwrap_or_default(),
                ))
            }
            Ok(document) => {
                let message = crate::load::root_mapping_problem(&document)?;
                let (line, column, end_column) = first_content_span(text)?;
                Some((
                    message,
                    Span {
                        line,
                        column,
                        end_line: line,
                        end_column,
                        text: String::new(),
                        found: true,
                    },
                    vec![("help".to_owned(), OBJECT_FILE_HELP.to_owned())],
                ))
            }
        }
    }
}

/// The node at `field_path`.
fn walk<'d>(document: &'d Document, field_path: &[String]) -> Option<Node<'d>> {
    let mut current = document.root_node()?;
    for part in field_path {
        current = match current.value() {
            Value::Map(_) => current.get(part)?,
            Value::Seq(items) => items.get(part.parse::<usize>().ok()?)?,
            _ => return None,
        };
    }
    Some(current)
}

/// `(line, column, end_column)` of the first line holding YAML content.
fn first_content_span(text: &str) -> Option<(usize, usize, usize)> {
    for (number, raw) in opentide_core::text::lines(text).enumerate() {
        let content = raw.split(" #").next().unwrap_or("").trim_end();
        let stripped = content.trim_start();
        if stripped.is_empty() || stripped.starts_with(['#', '%']) || stripped == "---" {
            continue;
        }
        let column = content.chars().count() - stripped.chars().count() + 1;
        return Some((number + 1, column, content.chars().count() + 1));
    }
    None
}

/// `path` relative to `workspace`, `/`-separated, or as given outside it.
pub fn relative_path(fs: &dyn FileSystem, path: &Path, workspace: &Path) -> String {
    if let Ok(rest) = path.strip_prefix(workspace) {
        return posix(rest);
    }
    if let Ok(rest) = fs.resolve(path).strip_prefix(fs.resolve(workspace)) {
        return posix(rest);
    }
    posix(path)
}

/// A rule file a run reads itself (`deploy`) that does not load as one
/// mapping, as `validate` reports it: the `yaml_parse` finding with its place
/// (`path`, `line`, `column`), its help and its frame, and the problem in
/// words without the place (`while parsing a node, did not find expected node
/// content`). `None` when the file loads.
pub fn object_file_diagnostic(
    fs: &dyn FileSystem,
    workspace: &Path,
    file: &Path,
) -> Option<(Diagnostic, String)> {
    let bytes = fs.read(file).ok()?;
    let crate::load::Parsed::Failed(failure) = crate::load::parse(&bytes) else {
        return None;
    };
    let problem = match failure.error.rsplit_once(" at line ") {
        Some((problem, place)) if place.contains(", column ") => problem.to_owned(),
        _ => failure.error.clone(),
    };
    let mut found = [Diagnostic::error(
        "yaml_parse",
        format!("Could not parse object YAML: {}", failure.error),
    )
    .file(file)];
    annotate(&mut found, &mut Sources::files(fs), workspace);
    let [diagnostic] = found;
    Some((diagnostic, problem))
}

/// Adds the place and the step to each finding of `diagnostics`, in order.
/// A value repeated in a list is found each time it is written.
pub fn annotate(diagnostics: &mut [Diagnostic], sources: &mut Sources<'_>, workspace: &Path) {
    let mut seen: HashMap<OccurrenceKey, usize> = HashMap::new();
    for diagnostic in diagnostics {
        let key = (
            diagnostic.code.clone(),
            diagnostic.file_path.clone(),
            diagnostic.field_path.clone(),
            diagnostic.value().map(str::to_owned),
        );
        let occurrence = *seen.get(&key).unwrap_or(&0);
        seen.insert(key, occurrence + 1);
        annotate_one(diagnostic, sources, workspace, occurrence);
    }
}

fn annotate_one(
    diagnostic: &mut Diagnostic,
    sources: &mut Sources<'_>,
    workspace: &Path,
    occurrence: usize,
) {
    if diagnostic.line.is_some() {
        // The engine placed it (the queries check).
        return;
    }
    let value = diagnostic.value().map(str::to_owned);
    let mut notes: Vec<(String, String)> = Vec::new();
    let mut label = label(diagnostic);
    let mut line = diagnostic.yaml_line.map(|line| line + 1);
    let mut message = diagnostic.message.clone();
    let span = locate(
        diagnostic,
        sources,
        value.as_deref(),
        occurrence,
        &mut message,
        &mut notes,
    );
    if let Some(missing) = missing_field_label(diagnostic, span.as_ref()) {
        label = Some(missing);
    }
    restate_message(diagnostic, value.as_ref(), &mut message);
    if let Some(place) = &span {
        line = Some(place.line);
    }
    // A value written before its vocabulary had stages (`Windows` for
    // `OS::Windows`): the scoped value is the suggestion, and the note names
    // the command that rewrites them all (B18).
    if diagnostic.code == "vocab_unknown"
        && let Some(scoped) = value
            .as_deref()
            .and_then(|value| scoped_value(diagnostic, value))
    {
        diagnostic.suggestion = Some(scoped);
        notes.push((
            "note".to_owned(),
            "written before the vocabulary's stages: `opentide migrate vocab-scope --apply` \
             rewrites every such value"
                .to_owned(),
        ));
    }
    let mut help = diagnostic.suggestion.clone();
    if diagnostic.code == "platform_not_enabled"
        && help.is_none()
        && let Some((sentence, step)) = message.clone().rsplit_once("; ")
    {
        help = Some(step.to_owned());
        sentence.clone_into(&mut message);
    }
    let fix = suggestion_help(diagnostic, value.as_ref(), span.as_ref(), &mut help);
    fallback_help(diagnostic, sources, &notes, &mut help);
    code_notes(
        diagnostic,
        value.as_deref(),
        sources,
        workspace,
        &mut message,
        &mut notes,
    );
    diagnostic.path = diagnostic
        .file_path
        .as_ref()
        .map(|file| relative_path(sources.fs, file, workspace));
    diagnostic.line = line;
    diagnostic.column = span.as_ref().map(|place| place.column);
    diagnostic.end_line = line;
    diagnostic.end_column = span.as_ref().map(|place| place.end_column);
    diagnostic.help = help;
    diagnostic.fix = fix;
    diagnostic.label = label;
    diagnostic.notes = notes;
    diagnostic.headline = (message != diagnostic.message).then_some(message);
}

/// Where the diagnostic's field is in its file; a YAML parse error also
/// replaces `message` with the parser's problem and adds its notes.
fn locate(
    diagnostic: &Diagnostic,
    sources: &mut Sources<'_>,
    value: Option<&str>,
    occurrence: usize,
    message: &mut String,
    notes: &mut Vec<(String, String)>,
) -> Option<Span> {
    let mut span = None;
    if let Some(file) = diagnostic.file_path.clone() {
        if diagnostic.code == "yaml_parse" {
            if let Some((problem, place, parse_notes)) = sources.yaml_problem(&file) {
                *message = problem;
                span = Some(place);
                notes.extend(parse_notes);
            }
        } else if !diagnostic.field_path.is_empty() {
            let at_key = (diagnostic.code == "schema_validation"
                && diagnostic.kind == Some(opentide_schema::ErrorKind::UnknownKey))
                // A configuration key nobody reads: the key is the fault.
                || (diagnostic.code == "unknown_key"
                    && diagnostic.object_type == "configuration");
            span = if diagnostic.code == opentide_core::codes::YARA_SIGNATURE_ALIAS {
                sources.alias_anchor(&file, &diagnostic.field_path)
            } else {
                None
            }
            .or_else(|| sources.span(&file, &diagnostic.field_path, value, occurrence, at_key));
        }
    }
    span
}

/// The label of a required field the file lacks: where to add it.
fn missing_field_label(diagnostic: &Diagnostic, span: Option<&Span>) -> Option<String> {
    if diagnostic.code == "schema_validation"
        && let Some(missing) = diagnostic.field_path.last()
        && let Some(place) = span
        && !place.found
    {
        let parent = diagnostic.field_path.len() > 1;
        return Some(format!(
            "add {} {}",
            quote(missing),
            if parent {
                "under this key"
            } else {
                "at the top level"
            }
        ));
    }
    None
}

/// The headline a schema violation or a value's own message gives.
fn restate_message(diagnostic: &Diagnostic, value: Option<&String>, message: &mut String) {
    if diagnostic.code == "schema_validation"
        && let Some((missing, parents)) = diagnostic.field_path.split_last()
    {
        if diagnostic.kind == Some(opentide_schema::ErrorKind::Missing) {
            let place = if parents.is_empty() {
                String::new()
            } else {
                format!(" in {}", parents.join("."))
            };
            *message = format!("missing required field {}{place}", quote(missing));
        } else {
            *message = format!("{}: {message}", diagnostic.field_path.join("."));
        }
    } else if let Some(value) = value
        && let Some(own) = value_message(diagnostic, value)
    {
        *message = own;
    }
}

/// The help for a value with a suggestion (or a reference that names none),
/// and the fix that rewrites the value to the suggestion, when it is safe to
/// offer.
fn suggestion_help(
    diagnostic: &Diagnostic,
    value: Option<&String>,
    span: Option<&Span>,
    help: &mut Option<String>,
) -> Option<Fix> {
    let mut fix = None;
    if VALUE_SUGGESTION_CODES.contains(&diagnostic.code.as_str())
        && let Some(suggestion) = &diagnostic.suggestion
    {
        *help = Some(format!("did you mean {}?", quote(suggestion)));
        if let Some(value) = value
            && let Some(place) =
                span.filter(|place| place.found && &place.text == value && value != suggestion)
        {
            fix = Some(Fix {
                safe: is_safe_replacement(&diagnostic.code, value, suggestion),
                edits: vec![TextEdit {
                    line: place.line,
                    column: place.column,
                    end_line: place.line,
                    end_column: place.end_column,
                    replacement: suggestion.clone(),
                }],
            });
        }
    } else if diagnostic.code == "invalid_ref" && help.is_none() {
        let field = diagnostic
            .field_path
            .iter()
            .rev()
            .find(|part| !part.chars().all(|c| c.is_ascii_digit()))
            .map_or("", String::as_str);
        if let Some(listing) = reference_listing(field) {
            *help = Some(format!("{listing} lists the ones that exist"));
        }
    }
    fix
}

/// The help a diagnostic without one gets: the parser's, the expected
/// value's, the root composition's or its code's default.
fn fallback_help(
    diagnostic: &Diagnostic,
    sources: &mut Sources<'_>,
    notes: &[(String, String)],
    help: &mut Option<String>,
) {
    if help.is_none() && diagnostic.code == "yaml_parse" {
        if !notes.iter().any(|(kind, _)| kind == "help") {
            let kind = diagnostic
                .file_path
                .as_deref()
                .and_then(|file| sources.yaml_failure(file));
            *help = Some(
                kind.and_then(yaml_parse_help)
                    .or_else(|| default_help("yaml_parse"))
                    .unwrap_or_default()
                    .to_owned(),
            );
        }
    } else if help.is_none()
        && let Some(expected) = diagnostic
            .context
            .get("expected")
            .and_then(ContextValue::as_str)
    {
        *help = Some(format!("write {expected}"));
    } else if help.is_none() && is_root_composition(diagnostic) {
        *help = Some(ROOT_COMPOSITION_HELP.to_owned());
    } else if help.is_none() {
        *help = default_help(&diagnostic.code).map(str::to_owned);
    }
}

/// The notes (and a duplicate's message) only some codes make.
fn code_notes(
    diagnostic: &Diagnostic,
    value: Option<&str>,
    sources: &mut Sources<'_>,
    workspace: &Path,
    message: &mut String,
    notes: &mut Vec<(String, String)>,
) {
    if diagnostic.code == "duplicate_id" {
        if let Some(own) = duplicate_message(diagnostic, value) {
            *message = own;
        }
        if let Some(also) = duplicate_also(diagnostic, value, sources, workspace) {
            notes.push(("also".to_owned(), also));
        }
    }
    if diagnostic.code == "config_enum_unknown"
        && let Some(ContextValue::List(allowed)) = diagnostic.context.get("allowed")
        && !allowed.is_empty()
    {
        let allowed: Vec<&str> = allowed.iter().filter_map(ContextValue::as_str).collect();
        notes.push((
            "expected".to_owned(),
            format!("one of {}", allowed.join(", ")),
        ));
    }
}

/// The stage-scoped value `value` stands for when it was written before
/// its vocabulary had stages (`Windows` for `OS::Windows`), as
/// `opentide migrate vocab-scope` resolves it: `None` for a value it
/// cannot place on its own.
fn scoped_value(diagnostic: &Diagnostic, value: &str) -> Option<String> {
    use opentide_schema::migration::vocab_scope::{SCOPED_FIELDS, ScopeIndex, Status};
    if value.contains("::") {
        return None;
    }
    let vocab = diagnostic
        .context
        .get("vocab")
        .and_then(ContextValue::as_str)?;
    let vocab = vocab.split("::").next().unwrap_or(vocab);
    let field = SCOPED_FIELDS.iter().find(|field| field.vocab == vocab)?;
    let vocabulary = opentide_schema::vocab::bundled::get(field.vocab)?;
    let outcome = ScopeIndex::new(&vocabulary).resolve(value);
    matches!(outcome.status, Status::Prefixed | Status::Rescoped)
        .then_some(outcome.resolved)
        .flatten()
}

/// `"clearr" is not a TLP value`, `"x" is not a configured status`: the
/// sentence a person reads for a finding about one value.
fn value_message(diagnostic: &Diagnostic, value: &str) -> Option<String> {
    let context = |key: &str| diagnostic.context.get(key).and_then(ContextValue::as_str);
    match diagnostic.code.as_str() {
        "vocab_unknown" => {
            let vocab = context("vocab")?;
            let name = vocab.split("::").next().unwrap_or(vocab);
            let noun = if ["tlp", "pap", "rsit"].contains(&name) {
                name.to_uppercase()
            } else {
                name.split(['.', '_'])
                    .filter(|part| !part.is_empty())
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            Some(format!(
                "{} is not {} {noun} value",
                quote(value),
                indefinite_article(&noun)
            ))
        }
        "config_enum_unknown" => {
            let setting = context("setting")?;
            let noun = match setting {
                "statuses" => "status",
                "responders" => "responder",
                other => other,
            };
            Some(format!("{} is not a configured {noun}", quote(value)))
        }
        _ => None,
    }
}

/// `a` or `an` before `noun`, by how it is said: an upper-case acronym is
/// spelled out ("an RSIT", "a TLP"), any other word by its first letter.
fn indefinite_article(noun: &str) -> &'static str {
    let mut chars = noun.chars();
    let Some(first) = chars.next() else {
        return "a";
    };
    let acronym = noun.chars().all(|c| c.is_ascii_uppercase());
    let vowel_sound = if acronym {
        // Letters whose name starts with a vowel sound: A E F H I L M N O R S X.
        "AEFHILMNORSX".contains(first)
    } else {
        "aeiouAEIOU".contains(first)
    };
    if vowel_sound { "an" } else { "a" }
}

/// `UUID … is also used by 'Name'` (or `another object`).
fn duplicate_message(diagnostic: &Diagnostic, value: Option<&str>) -> Option<String> {
    let ContextValue::Map(original) = diagnostic.context.get("original")? else {
        return None;
    };
    let value = value?;
    let other = original
        .get("name")
        .and_then(ContextValue::as_str)
        .filter(|name| !name.is_empty())
        .map_or_else(|| "another object".to_owned(), quote);
    Some(format!("UUID {value} is also used by {other}"))
}

fn label(diagnostic: &Diagnostic) -> Option<String> {
    let context = |key: &str| diagnostic.context.get(key).and_then(ContextValue::as_str);
    match diagnostic.code.as_str() {
        "vocab_unknown" => context("vocab").map(|vocab| format!("not in {vocab}")),
        "invalid_ref" if context("family") == Some("signal") => {
            Some("no signal definition has this id".to_owned())
        }
        "invalid_ref" => Some("no object has this id".to_owned()),
        "config_enum_unknown" => context("setting").map(|setting| format!("not in [[{setting}]]")),
        "chaining_relation_unknown" => Some("not a chaining relation".to_owned()),
        _ => None,
    }
}

/// Where the object a duplicate UUID is also used by writes it.
fn duplicate_also(
    diagnostic: &Diagnostic,
    value: Option<&str>,
    sources: &mut Sources<'_>,
    workspace: &Path,
) -> Option<String> {
    let ContextValue::Map(original) = diagnostic.context.get("original")? else {
        return None;
    };
    let raw = original.get("file_path")?.as_str()?;
    let other = PathBuf::from(raw);
    let mut place = relative_path(sources.fs, &other, workspace);
    if let Some(ContextValue::List(field)) = original.get("field_path") {
        let field: Vec<String> = field
            .iter()
            .filter_map(ContextValue::as_str)
            .map(str::to_owned)
            .collect();
        if let Some(span) = sources.span(&other, &field, value, 0, false)
            && span.found
        {
            place = format!("{place}:{}:{}", span.line, span.column);
        }
    }
    Some(place)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_safe_replacement_is_the_same_word() {
        assert!(is_safe_replacement("vocab_unknown", "AMBER", "amber"));
        assert!(is_safe_replacement(
            "config_enum_unknown",
            "soc_tier",
            "SOC Tier"
        ));
        assert!(!is_safe_replacement("invalid_ref", "AMBER", "amber"));
        assert!(!is_safe_replacement("vocab_unknown", "ambr", "amber"));
        assert!(!is_safe_replacement("vocab_unknown", "t1059", "T1059"));
        assert!(!is_safe_replacement("vocab_unknown", "amber", "amber"));
    }

    fn vocab(vocab: &str) -> Diagnostic {
        Diagnostic::error("vocab_unknown", "x").with("vocab", vocab)
    }

    #[test]
    fn a_value_headline_names_the_vocabulary_as_a_person_reads_it() {
        // The acronyms are upper-case, every other name is words.
        for (name, article, noun) in [
            ("tlp", "a", "TLP"),
            ("pap", "a", "PAP"),
            ("rsit", "an", "RSIT"),
        ] {
            assert_eq!(
                value_message(&vocab(&format!("{name}::1.0")), "x").as_deref(),
                Some(format!("\"x\" is not {article} {noun} value").as_str())
            );
        }
        assert_eq!(
            value_message(&vocab("signal.entities::1.0"), "Host::Gizmo").as_deref(),
            Some("\"Host::Gizmo\" is not a signal entities value")
        );
        assert_eq!(
            value_message(&vocab("alert_severity"), "high").as_deref(),
            Some("\"high\" is not an alert severity value")
        );
        assert_eq!(
            value_message(&Diagnostic::error("vocab_unknown", "x"), "v"),
            None
        );
        let setting =
            |name: &str| Diagnostic::error("config_enum_unknown", "x").with("setting", name);
        assert_eq!(
            value_message(&setting("statuses"), "LIVE").as_deref(),
            Some("\"LIVE\" is not a configured status")
        );
        assert_eq!(
            value_message(&setting("responders"), "soc").as_deref(),
            Some("\"soc\" is not a configured responder")
        );
        assert_eq!(
            value_message(&setting("tiers"), "t9").as_deref(),
            Some("\"t9\" is not a configured tiers")
        );
        assert_eq!(
            value_message(&Diagnostic::error("invalid_ref", "x"), "v"),
            None
        );
    }

    #[test]
    fn a_duplicate_names_the_other_object_or_says_another() {
        let duplicate = |original: serde_json::Value| {
            Diagnostic::error("duplicate_id", "x").with("original", original)
        };
        let uuid = "00000000-0000-4000-8003-000000000001";
        assert_eq!(
            duplicate_message(&duplicate(serde_json::json!({"name": "First"})), Some(uuid))
                .as_deref(),
            Some(format!("UUID {uuid} is also used by \"First\"").as_str())
        );
        for original in [serde_json::json!({"name": ""}), serde_json::json!({})] {
            assert_eq!(
                duplicate_message(&duplicate(original), Some(uuid)).as_deref(),
                Some(format!("UUID {uuid} is also used by another object").as_str())
            );
        }
        // Without the value or the original, the engine's sentence stays.
        assert_eq!(
            duplicate_message(&duplicate(serde_json::json!({"name": "First"})), None),
            None
        );
        assert_eq!(
            duplicate_message(&Diagnostic::error("duplicate_id", "x"), Some(uuid)),
            None
        );
    }

    #[test]
    fn labels_say_where_a_value_is_missing_from() {
        assert_eq!(
            label(&vocab("tlp::1.0")).as_deref(),
            Some("not in tlp::1.0")
        );
        assert_eq!(
            label(&Diagnostic::error("invalid_ref", "x")).as_deref(),
            Some("no object has this id")
        );
        assert_eq!(
            label(&Diagnostic::error("config_enum_unknown", "x").with("setting", "statuses"))
                .as_deref(),
            Some("not in [[statuses]]")
        );
        assert_eq!(
            label(&Diagnostic::error("chaining_relation_unknown", "x")).as_deref(),
            Some("not a chaining relation")
        );
        assert_eq!(label(&Diagnostic::error("yaml_parse", "x")), None);
    }

    #[test]
    fn the_first_content_line_skips_comments_and_markers() {
        assert_eq!(first_content_span("# c\n---\n  - a # x\n"), Some((3, 3, 6)));
        assert_eq!(first_content_span("\n# only\n"), None);
    }

    /// #3359: a lone `\r` ends a line, so the first content line is the one
    /// the editor shows.
    #[test]
    fn the_first_content_line_counts_lone_cr_and_crlf_breaks() {
        assert_eq!(first_content_span("# c\r---\r  - a # x\r"), Some((3, 3, 6)));
        assert_eq!(
            first_content_span("# c\r\n---\r\n  - a # x\r\n"),
            Some((3, 3, 6))
        );
        assert_eq!(first_content_span("\r# only\r"), None);
    }

    use crate::fs::MemoryFs;
    use opentide_schema::ErrorKind;

    const FILE: &str = "/ws/objects/rules/a.yaml";

    /// A workspace in memory holding `text` at [`FILE`].
    fn holding(text: &str) -> MemoryFs {
        let fs = MemoryFs::new();
        fs.write(FILE, text);
        fs
    }

    /// `diagnostics` annotated against `text` at [`FILE`].
    fn annotated(text: &str, mut diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
        let fs = holding(text);
        annotate(&mut diagnostics, &mut Sources::files(&fs), Path::new("/ws"));
        diagnostics
    }

    fn place(diagnostic: &Diagnostic) -> (Option<usize>, Option<usize>, Option<usize>) {
        (diagnostic.line, diagnostic.column, diagnostic.end_column)
    }

    /// #1614: each code without a suggestion has its own step; a code with
    /// none takes no default.
    #[test]
    fn a_code_without_a_suggestion_has_its_own_default_step() {
        assert_eq!(
            default_help("missing_uuid"),
            Some("add metadata.uuid with a fresh UUID v4")
        );
        assert_eq!(
            default_help("duplicate_id"),
            Some(
                "give one of them a fresh UUID v4; keep the UUID on the object that is deployed \
                 or referenced"
            )
        );
        assert_eq!(
            default_help("schema_validation"),
            Some("the template in .opentide/templates/ shows the field and its values")
        );
        assert!(default_help("invalid_uuid").is_some_and(|help| help.contains("uuidgen")));
        assert!(default_help("yaml_parse").is_some_and(|help| help.contains("indentation")));
        assert_eq!(default_help("invalid_ref"), None);
        assert!(
            default_help("binding_requires_1_1")
                .is_some_and(|help| help.contains("metadata.schema to objective::1.1"))
        );
        assert!(
            default_help("signal_entry_mixed")
                .is_some_and(|help| help.starts_with("a signal entry is a binding")
                    && help.contains("never neither"))
        );
        for (code, start) in [
            (
                "search_language",
                "keep `language` on a search with `system: elastic` alone",
            ),
            ("self_signal", "this objective defines the signal itself"),
            ("duplicate_signal", "remove the repeated binding"),
            ("signal_tlp", "set metadata.tlp to the owner's level"),
        ] {
            assert!(
                default_help(code).is_some_and(|help| help.starts_with(start)),
                "{code}"
            );
        }
        assert_eq!(
            label(&Diagnostic::error("invalid_ref", "x").with("family", "signal")).as_deref(),
            Some("no signal definition has this id")
        );
    }

    /// #1614: each reference field names the listing of what it may point at.
    #[test]
    fn a_reference_field_names_its_listing() {
        for (field, listing) in [
            ("detection_model", Some("opentide info objectives")),
            ("threats", Some("opentide info threats")),
            ("vector", Some("opentide info threats")),
            ("name", None),
        ] {
            assert_eq!(reference_listing(field), listing, "{field}");
        }
    }

    /// #1614: a parse error is a one-column span at the parser's mark.
    #[test]
    fn a_parse_error_spans_the_one_column_at_its_mark() {
        let fs = holding("name: A\nmetadata: [unclosed\n");
        let (problem, span, _) = Sources::files(&fs).yaml_problem(Path::new(FILE)).unwrap();
        assert!(
            problem.starts_with("Could not parse object YAML: ")
                && problem.ends_with(" at line 3, column 1"),
            "{problem}"
        );
        assert_eq!(
            (span.line, span.column, span.end_line, span.end_column),
            (3, 1, 3, 2)
        );
    }

    /// #1614: a value repeated in a list under another list's item is
    /// found where each occurrence is written: the path walks through the
    /// outer list's index.
    #[test]
    fn a_value_in_a_list_under_a_list_item_is_found_by_its_occurrence() {
        let fs = holding("items:\n  - tags: [a, b, a]\n");
        let mut sources = Sources::files(&fs);
        let path = ["items".to_owned(), "0".to_owned(), "tags".to_owned()];
        let at = |sources: &mut Sources<'_>, occurrence: usize| {
            let span = sources
                .span(Path::new(FILE), &path, Some("a"), occurrence, false)
                .unwrap();
            (span.line, span.column, span.end_column, span.text)
        };
        assert_eq!(at(&mut sources, 0), (2, 12, 13, "a".to_owned()));
        assert_eq!(at(&mut sources, 1), (2, 18, 19, "a".to_owned()));
        // Past the last occurrence, the last one.
        assert_eq!(at(&mut sources, 5), (2, 18, 19, "a".to_owned()));
    }

    /// #1614: two findings about one value written twice are placed on
    /// each occurrence, in order.
    #[test]
    fn a_value_written_twice_is_found_each_time() {
        let finding = || {
            Diagnostic::error("vocab_unknown", "unknown")
                .file(FILE)
                .at(["tags"])
                .with("value", "x")
        };
        let found = annotated("tags: [x, y, x]\n", vec![finding(), finding()]);
        assert_eq!(
            found.iter().map(place).collect::<Vec<_>>(),
            [(Some(1), Some(8), Some(9)), (Some(1), Some(14), Some(15))]
        );
    }

    /// #1614: a finding the file does not place is put on the line after its
    /// `yaml_line` (which counts from 0).
    #[test]
    fn a_finding_without_a_place_is_on_its_yaml_line_from_one() {
        let mut finding = Diagnostic::error("compile_error", "m");
        finding.yaml_line = Some(4);
        let [found] = <[Diagnostic; 1]>::try_from(annotated("", vec![finding])).unwrap();
        assert_eq!(
            (found.line, found.end_line, found.column),
            (Some(5), Some(5), None)
        );
    }

    /// #1614: a key the model does not take is the fault, so the finding
    /// spans the key; any other schema finding spans the value.
    #[test]
    fn an_unknown_key_spans_the_key_and_a_wrong_value_the_value() {
        let text = "name: A\nextra: hello\n";
        let schema = |kind: ErrorKind| {
            let mut finding = Diagnostic::error("schema_validation", "m")
                .object("u", "rule")
                .file(FILE)
                .at(["extra"]);
            finding.kind = Some(kind);
            finding
        };
        let found = annotated(
            text,
            vec![
                schema(ErrorKind::UnknownKey),
                schema(ErrorKind::InvalidType(
                    opentide_schema::ExpectedType::Integer,
                )),
                // Another code with the unknown key's kind spans the value.
                {
                    let mut other = Diagnostic::error("invalid_ref", "m")
                        .file(FILE)
                        .at(["extra"]);
                    other.kind = Some(ErrorKind::UnknownKey);
                    other
                },
            ],
        );
        assert_eq!(
            found.iter().map(place).collect::<Vec<_>>(),
            [
                (Some(2), Some(1), Some(6)),
                (Some(2), Some(8), Some(13)),
                (Some(2), Some(8), Some(13)),
            ]
        );
    }

    /// #1614: a required field the file lacks is added at the top level or
    /// under the deepest key that exists; a field that is there, or another
    /// code, has no such label.
    #[test]
    fn a_missing_field_is_labelled_where_to_add_it() {
        let text = "name: A\nmetadata:\n  schema: rule::1.1\n";
        let missing = |code: &str, path: &[&str]| {
            let mut finding = Diagnostic::error(code, "Field required")
                .object("u", "rule")
                .file(FILE)
                .at(path.iter().copied());
            finding.kind = Some(ErrorKind::Missing);
            finding
        };
        let found = annotated(
            text,
            vec![
                missing("schema_validation", &["description"]),
                missing("schema_validation", &["metadata", "uuid"]),
                missing("schema_validation", &["name"]),
                missing("compile_error", &["description"]),
            ],
        );
        let labels: Vec<Option<&str>> = found.iter().map(|d| d.label.as_deref()).collect();
        assert_eq!(
            labels,
            [
                Some("add \"description\" at the top level"),
                Some("add \"uuid\" under this key"),
                None,
                None,
            ]
        );
    }

    /// #1614: a schema finding's headline says the field is missing, or
    /// prefixes the model's sentence with the field's path.
    #[test]
    fn a_schema_finding_is_restated_from_its_kind() {
        let schema = |kind: ErrorKind, path: &[&str]| {
            let mut finding = Diagnostic::error("schema_validation", "Input should be a string")
                .at(path.iter().copied());
            finding.kind = Some(kind);
            finding
        };
        let headline = |diagnostic: &Diagnostic| {
            let mut message = diagnostic.message.clone();
            restate_message(diagnostic, None, &mut message);
            message
        };
        assert_eq!(
            headline(&schema(ErrorKind::Missing, &["name"])),
            "missing required field \"name\""
        );
        assert_eq!(
            headline(&schema(ErrorKind::Missing, &["metadata", "uuid"])),
            "missing required field \"uuid\" in metadata"
        );
        assert_eq!(
            headline(&schema(ErrorKind::UnknownKey, &["metadata", "x"])),
            "metadata.x: Input should be a string"
        );
        // Another code keeps its sentence.
        let mut other = Diagnostic::error("compile_error", "kept").at(["name"]);
        other.kind = Some(ErrorKind::Missing);
        assert_eq!(headline(&other), "kept");
    }

    fn span_of(text: &str, found: bool) -> Span {
        Span {
            line: 3,
            column: 7,
            end_line: 3,
            end_column: 7 + text.chars().count(),
            text: text.to_owned(),
            found,
        }
    }

    /// #1614: a suggestion is a fix only where the span holds the value as
    /// written and the suggestion differs from it.
    #[test]
    fn a_suggestion_is_a_fix_only_on_the_written_value() {
        let finding = Diagnostic::error("vocab_unknown", "m")
            .with("value", "ambr")
            .suggest(Some("AMBER".to_owned()));
        let value = "ambr".to_owned();
        let fix = |span: Span| {
            let mut help = finding.suggestion.clone();
            let fix = suggestion_help(&finding, Some(&value), Some(&span), &mut help);
            assert_eq!(help.as_deref(), Some("did you mean \"AMBER\"?"));
            fix
        };
        let edit = fix(span_of("ambr", true)).unwrap();
        assert!(!edit.safe, "not the same word");
        assert_eq!(
            edit.edits,
            [TextEdit {
                line: 3,
                column: 7,
                end_line: 3,
                end_column: 11,
                replacement: "AMBER".to_owned(),
            }]
        );
        // A span that holds something else, or stopped short of the value.
        assert_eq!(fix(span_of("other", true)), None);
        assert_eq!(fix(span_of("ambr", false)), None);
        assert_eq!(fix(span_of("other", false)), None);
        // A suggestion that is the value is no fix.
        let same = Diagnostic::error("vocab_unknown", "m").suggest(Some("ambr".to_owned()));
        let mut help = None;
        assert_eq!(
            suggestion_help(&same, Some(&value), Some(&span_of("ambr", true)), &mut help),
            None
        );
    }

    /// #1614: only an unknown reference without a suggestion is helped to
    /// the listing of what its field may point at.
    #[test]
    fn only_an_unknown_reference_is_helped_to_its_listing() {
        let help_of = |code: &str| {
            let finding = Diagnostic::error(code, "m").at(["detection_model"]);
            let mut help = None;
            assert_eq!(suggestion_help(&finding, None, None, &mut help), None);
            help
        };
        assert_eq!(
            help_of("invalid_ref").as_deref(),
            Some("opentide info objectives lists the ones that exist")
        );
        assert_eq!(help_of("schema_validation"), None);
        assert_eq!(help_of("vocab_unknown"), None);
    }

    /// #1614: a configured value outside its list names the list; an empty
    /// list, or another code, adds no note.
    #[test]
    fn a_configured_value_outside_its_list_names_the_list() {
        let notes_of = |code: &str, allowed: Vec<String>| {
            let finding = Diagnostic::error(code, "m").with("allowed", allowed);
            let fs = MemoryFs::new();
            let mut message = finding.message.clone();
            let mut notes = Vec::new();
            code_notes(
                &finding,
                None,
                &mut Sources::files(&fs),
                Path::new("/ws"),
                &mut message,
                &mut notes,
            );
            notes
        };
        let both = vec!["LIVE".to_owned(), "STAGING".to_owned()];
        assert_eq!(
            notes_of("config_enum_unknown", both.clone()),
            [("expected".to_owned(), "one of LIVE, STAGING".to_owned())]
        );
        assert!(notes_of("config_enum_unknown", Vec::new()).is_empty());
        assert!(notes_of("vocab_unknown", both).is_empty());
    }

    /// #1614: a finding whose sentence annotation keeps has no headline;
    /// one it restates has the new sentence as its headline.
    #[test]
    fn a_headline_is_set_only_when_the_sentence_changed() {
        let kept = Diagnostic::error("compile_error", "as the engine said");
        let mut missing = Diagnostic::error("schema_validation", "Field required").at(["name"]);
        missing.kind = Some(ErrorKind::Missing);
        let found = annotated("", vec![kept, missing]);
        assert_eq!(found[0].headline, None);
        assert_eq!(
            found[1].headline.as_deref(),
            Some("missing required field \"name\"")
        );
    }

    /// #1614: an aliased signature that is an empty value (its block is the
    /// alias, so the signature node itself is placed) still spans one
    /// column, in block and in flow form.
    #[test]
    fn an_empty_aliased_signature_spans_one_column() {
        for (text, expected) in [
            (
                "configurations:\n  crowdstrike:\n    yara: &y\n      signature:\n  bitdefender:\n    \
                 enabled: true\n    yara: *y\n",
                (Some(4), Some(16), Some(17)),
            ),
            (
                "configurations:\n  crowdstrike:\n    yara: &y {signature: }\n  bitdefender:\n    \
                 enabled: true\n    yara: *y\n",
                (Some(3), Some(24), Some(25)),
            ),
        ] {
            let alias = Diagnostic::error(opentide_core::codes::YARA_SIGNATURE_ALIAS, "m")
                .file(FILE)
                .at(["configurations", "bitdefender", "yara", "signature"]);
            let found = annotated(text, vec![alias]);
            assert_eq!(place(&found[0]), expected, "{text}");
        }
    }
}
