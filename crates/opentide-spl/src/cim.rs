//! CIM data model checks: the data model and dataset a search reads, and the
//! `<Dataset>.<field>` names it uses (#115, tier 1 of #110).
//!
//! `| tstats ... from datamodel=Endpoint.Processes`, `| datamodel Endpoint
//! Processes`, `| from datamodel:Endpoint.Processes` and `| pivot Endpoint
//! Processes` name a data model and dataset. After them, `Processes.<field>`
//! names a field of the dataset's root, until
//! `` `drop_dm_object_name(Processes)` `` (or `rename Processes.* as *`)
//! strips the prefix.
//!
//! The catalog (`data/catalogs/spl/datamodels.toml`) lists every CIM data model,
//! dataset and field. Sites extend their CIM models with fields and datasets
//! of their own, and Enterprise Security and apps add data models, so a name
//! the catalog lacks is not an error by itself. Precision over recall: a
//! name is an error only when the catalog lacks it **and** it is a near miss
//! of one the catalog has (`proces_name` for `process_name`, `Endpont` for
//! `Endpoint`). CIM has no strict types, and its expected values are
//! recommendations that real add-ons do not always follow
//! (`reply_code=NXDOMAIN`), so values are offered as completions, never
//! checked.

use super::scan::{
    HiddenRule, Order, base_search, command_word, end_of_brackets, skip_ws_and_comments,
    split_segments, walk_pipelines,
};
use super::{Catalog, DatamodelRow};
use opentide_core::text::cut;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes};
use std::collections::{BTreeSet, HashMap};
use std::sync::OnceLock;

mod tags;
mod values;

/// Fields every dataset has: the CIM base event's, and the default fields a
/// search can read on any event.
const BASE_FIELDS: &[&str] = &[
    "_time",
    "_raw",
    "_indextime",
    "host",
    "source",
    "sourcetype",
    "index",
    "splunk_server",
    "linecount",
    "punct",
    "eventtype",
    "tag",
];

/// The data models the catalog knows, built once from [`Catalog::cached`].
pub(crate) struct Cim {
    models: Vec<Model>,
}

pub(crate) struct Model {
    pub name: String,
    /// Every dataset row is `complete`: its datasets and fields are checked.
    pub complete: bool,
    pub datasets: Vec<&'static DatamodelRow>,
    /// [`Model::tree_fields`] for each root, built on first use: a search
    /// checks each prefixed field against it, and it depends on the catalog
    /// alone (ADR 0014, rule 2).
    trees: OnceLock<Trees>,
    /// The datasets' object names, sorted, built on first use: each prefixed
    /// field of a stage asks [`Model::has_object`], whose scan of the rows
    /// (each cut from its lineage) cost more than the check it served.
    objects: OnceLock<Vec<&'static str>>,
}

/// The field sets of a model's dataset trees.
struct Trees {
    /// A root's set, by the root (a dataset's `prefix`).
    by_root: HashMap<&'static str, BTreeSet<&'static str>>,
    /// The set of a root no dataset has: the base fields.
    base: BTreeSet<&'static str>,
}

#[cfg(test)]
thread_local! {
    /// Field sets built on this thread ([`Model::tree_fields`]).
    pub(crate) static TREE_SETS_BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Model {
    fn dataset(&self, object: &str) -> Option<&'static DatamodelRow> {
        self.datasets
            .iter()
            .copied()
            .find(|d| d.object().eq_ignore_ascii_case(object))
    }

    /// Whether any dataset of the model lists values for a field.
    fn lists_values(&self) -> bool {
        self.datasets.iter().any(|d| !d.values.is_empty())
    }

    fn has_object(&self, object: &str) -> bool {
        let objects = self.objects.get_or_init(|| {
            let mut names: Vec<&'static str> = self
                .datasets
                .iter()
                .copied()
                .map(DatamodelRow::object)
                .collect();
            names.sort_unstable();
            names
        });
        objects.binary_search(&object).is_ok()
    }

    fn roots(&self) -> impl Iterator<Item = &'static DatamodelRow> + '_ {
        self.datasets
            .iter()
            .copied()
            .filter(|d| !d.lineage().contains('.'))
    }

    /// Every field the datasets under `root` define, with the base fields.
    fn tree_fields(&self, root: &str) -> &BTreeSet<&'static str> {
        let trees = self.trees.get_or_init(|| {
            let mut by_root = HashMap::new();
            for d in &self.datasets {
                by_root
                    .entry(d.prefix.as_str())
                    .or_insert_with(|| self.build_tree_fields(&d.prefix));
            }
            Trees {
                by_root,
                base: BASE_FIELDS.iter().copied().collect(),
            }
        });
        trees.by_root.get(root).unwrap_or(&trees.base)
    }

    /// [`Model::tree_fields`], built.
    fn build_tree_fields(&self, root: &str) -> BTreeSet<&'static str> {
        #[cfg(test)]
        TREE_SETS_BUILT.set(TREE_SETS_BUILT.get() + 1);
        let mut out: BTreeSet<&'static str> = BASE_FIELDS.iter().copied().collect();
        for d in &self.datasets {
            if d.prefix == root {
                out.extend(d.fields.iter().map(String::as_str));
            }
        }
        out
    }
}

impl Cim {
    pub(crate) fn cached() -> &'static Self {
        static CIM: OnceLock<Cim> = OnceLock::new();
        CIM.get_or_init(|| Self::build(Catalog::cached()))
    }

    fn build(catalog: &'static Catalog) -> Self {
        let mut models: Vec<Model> = Vec::new();
        for row in &catalog.datamodels {
            let name = row.model_name();
            match models.iter_mut().find(|m| m.name == name) {
                Some(m) => {
                    m.complete &= row.complete;
                    m.datasets.push(row);
                }
                None => models.push(Model {
                    name: name.to_string(),
                    complete: row.complete,
                    datasets: vec![row],
                    trees: OnceLock::new(),
                    objects: OnceLock::new(),
                }),
            }
        }
        for name in &catalog.extra_models {
            if !models.iter().any(|m| m.name.eq_ignore_ascii_case(name)) {
                models.push(Model {
                    name: name.clone(),
                    complete: false,
                    datasets: Vec::new(),
                    trees: OnceLock::new(),
                    objects: OnceLock::new(),
                });
            }
        }
        Self { models }
    }

    pub(crate) fn model(&self, name: &str) -> Option<&Model> {
        self.models
            .iter()
            .find(|m| m.name.eq_ignore_ascii_case(name))
    }

    /// The dataset a `Model.Dataset` reference names (`Endpoint` alone: its
    /// first root dataset).
    pub(crate) fn dataset(&self, reference: &str) -> Option<&'static DatamodelRow> {
        let (model, path) = match reference.split_once('.') {
            Some((model, path)) => (self.model(model)?, Some(path)),
            None => (self.model(reference)?, None),
        };
        match path.and_then(|p| p.rsplit('.').next()) {
            Some(object) => model.dataset(object),
            None => model.roots().next(),
        }
    }
}

/// A data model a search reads: `text` is `Model.Dataset`; the authored
/// span separates the model from the dataset with `sep` (`.`, or a space in
/// `| datamodel Endpoint Processes`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct DatamodelRef {
    start: usize,
    end: usize,
    text: String,
    sep: char,
}

/// A prefix the search's field names carry, and the model it belongs to.
struct Prefix<'a> {
    alias: String,
    root: String,
    model: &'a Model,
}

/// What one pipeline's walk carries from stage to stage.
struct Scope<'c> {
    /// The prefixes the stages before activated.
    prefixes: Vec<Prefix<'c>>,
    /// The stage that reads the index, for [`tags`].
    base: Option<(usize, usize)>,
    /// The dataset a tag-scoped raw search reads, while its fields are known.
    tagged: tags::TagScope<'c>,
}

pub(crate) fn collect(
    source: &str,
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    if source.is_empty() {
        return;
    }
    let cim = Cim::cached();
    // A search that never writes `tag=` has no tag scope: skip the base
    // search's lookup and scan, which every pipeline would pay for nothing.
    let tagged = tags::mentions_tags(source);
    walk_pipelines(
        source,
        (0, source.len()),
        HiddenRule::Scan,
        Order::SubsearchesFirst,
        |segments| Scope {
            prefixes: Vec::new(),
            base: if tagged {
                base_search(source, segments, catalog)
            } else {
                None
            },
            tagged: if tagged {
                tags::TagScope::Unset
            } else {
                tags::TagScope::Closed
            },
        },
        |scope, _, (seg_start, seg_end)| {
            stage(source, (seg_start, seg_end), cim, lines, scope, out);
        },
    );
}

/// One stage of a pipeline, after its subsearches, with the prefixes the
/// stages before it activated.
fn stage<'c>(
    source: &str,
    (seg_start, seg_end): (usize, usize),
    cim: &'c Cim,
    lines: &LineIndex<'_>,
    scope: &mut Scope<'c>,
    out: &mut Vec<Diagnostic>,
) {
    let word = command(source, seg_start, seg_end);
    let is_base = scope.base == Some((seg_start, seg_end));
    tags::stage(
        source,
        (seg_start, seg_end),
        &word,
        is_base,
        cim,
        &mut scope.tagged,
        lines,
        out,
    );
    let prefixes = &mut scope.prefixes;
    let refs = refs_in_segment(source, seg_start, seg_end, &word);
    for r in &refs {
        if let Some(diag) = check_ref(r, cim, lines) {
            out.push(diag);
            continue;
        }
        activate(r, cim, prefixes);
    }
    if let Some(dropped) = dropped_prefix(source, seg_start, seg_end) {
        prefixes.retain(|p| p.alias != dropped);
        return;
    }
    if prefixes.is_empty() {
        return;
    }
    // The tokens that are not a data model reference, read by both checks.
    let mut tokens = field_tokens(source, seg_start, seg_end, &word);
    tokens.retain(|&(s, e)| !refs.iter().any(|r| s < r.end && r.start < e));
    for &token in &tokens {
        if let Some(diag) = check_field(source, token, prefixes, lines) {
            out.push(diag);
        }
    }
    values::collect(source, seg_end, &tokens, prefixes, lines, out);
    if word == "rename" {
        let text = cut(source, seg_start, seg_end);
        prefixes.retain(|p| !text.contains(&format!("{}.*", p.alias)));
    }
}

/// The lowercase command word of a segment (`tstats`), empty for a search.
fn command(source: &str, start: usize, end: usize) -> String {
    command_word(source, start, end).0.to_ascii_lowercase()
}

/// The data models a segment reads: `tstats ... from datamodel=X`,
/// `datamodel X Y`, `from datamodel:X` and `pivot X Y`.
fn refs_in_segment(source: &str, start: usize, end: usize, word: &str) -> Vec<DatamodelRef> {
    match word {
        "tstats" => tstats_refs(source, start, end),
        "datamodel" | "pivot" => {
            let words = plain_words(source, start, end, 3);
            // words[0] is the command itself.
            match words.as_slice() {
                [_, model, dataset, ..] if is_name(source, *model) && is_name(source, *dataset) => {
                    vec![DatamodelRef {
                        start: model.0,
                        end: dataset.1,
                        text: format!(
                            "{}.{}",
                            cut(source, model.0, model.1),
                            cut(source, dataset.0, dataset.1)
                        ),
                        sep: ' ',
                    }]
                }
                [_, model, ..] if is_name(source, *model) => vec![DatamodelRef {
                    start: model.0,
                    end: model.1,
                    text: cut(source, model.0, model.1).to_string(),
                    sep: ' ',
                }],
                _ => Vec::new(),
            }
        }
        "from" => from_refs(source, start, end),
        _ => Vec::new(),
    }
}

fn is_name(source: &str, (start, end): (usize, usize)) -> bool {
    let text = cut(source, start, end);
    !text.is_empty()
        && text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        && !matches!(
            text.to_ascii_lowercase().as_str(),
            "search" | "flat" | "acceleration_search" | "summariesonly"
        )
}

/// Whitespace-separated words of a segment, at most `limit`, stopping at the
/// first word that is not a plain name (an option `x=y`, a string, a macro).
fn plain_words(source: &str, start: usize, end: usize, limit: usize) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let mut i = start;
    while i < end && out.len() < limit {
        while i < end && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            continue;
        }
        let word_start = i;
        while i < end && !bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if word_start == i {
            break;
        }
        let word = cut(source, word_start, i);
        if !word
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        {
            break;
        }
        out.push((word_start, i));
    }
    out
}

/// `datamodel=X` (with optional spaces and quotes) anywhere in a tstats
/// segment.
fn tstats_refs(source: &str, start: usize, end: usize) -> Vec<DatamodelRef> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let mut i = start;
    while i < end {
        if let Some(next) = crate::hidden::skip_hidden_at(source, i, end) {
            i = next;
            continue;
        }
        if bytes[i] == b'[' {
            i = end_of_brackets(source, i, end);
            continue;
        }
        if keyword_at(source, i, end, "datamodel") {
            let mut j = skip_ws_and_comments(source, i + "datamodel".len(), end);
            if j < end && bytes[j] == b'=' {
                j = skip_ws_and_comments(source, j + 1, end);
                if let Some(r) = value_at(source, j, end) {
                    i = r.end;
                    out.push(r);
                    continue;
                }
            }
            i += "datamodel".len();
            continue;
        }
        i += 1;
    }
    out
}

/// `from datamodel:X`, `from datamodel X`, `from datamodel="X"`.
fn from_refs(source: &str, start: usize, end: usize) -> Vec<DatamodelRef> {
    let bytes = source.as_bytes();
    let words = plain_words(source, start, end, 1);
    let Some(&(_, after_from)) = words.first() else {
        return Vec::new();
    };
    let i = skip_ws_and_comments(source, after_from, end);
    if !keyword_at(source, i, end, "datamodel") {
        return Vec::new();
    }
    let mut j = i + "datamodel".len();
    if j < end && (bytes[j] == b':' || bytes[j] == b'=') {
        j += 1;
    } else if j < end
        && !bytes[j].is_ascii_whitespace()
        && crate::hidden::comment_end_at(source, j, end).is_none()
    {
        // The keyword runs on into more text (`datamodelx`), not into a blank or a comment.
        return Vec::new();
    }
    let j = skip_ws_and_comments(source, j, end);
    value_at(source, j, end).into_iter().collect()
}

/// A data model name at `i`: quoted or bare.
fn value_at(source: &str, i: usize, end: usize) -> Option<DatamodelRef> {
    let bytes = source.as_bytes();
    if i >= end {
        return None;
    }
    let (start, stop) = if bytes[i] == b'"' || bytes[i] == b'\'' {
        let close = crate::hidden::quote_end_at(source, i, end);
        (i + 1, close.saturating_sub(1).max(i + 1))
    } else {
        let mut j = i;
        while j < end && (bytes[j].is_ascii_alphanumeric() || matches!(bytes[j], b'_' | b'.')) {
            j += 1;
        }
        (i, j)
    };
    let text = source.get(start..stop)?.trim_end_matches('.');
    if text.is_empty()
        || !text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
    {
        return None;
    }
    Some(DatamodelRef {
        start,
        end: start + text.len(),
        text: text.to_string(),
        sep: '.',
    })
}

fn keyword_at(source: &str, i: usize, end: usize, keyword: &str) -> bool {
    let bytes = source.as_bytes();
    let stop = i + keyword.len();
    if stop > end || !bytes[i..stop].eq_ignore_ascii_case(keyword.as_bytes()) {
        return false;
    }
    let ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    (i == 0 || !ident(bytes[i - 1])) && (stop >= bytes.len() || !ident(bytes[stop]))
}

/// The candidate `name` most likely means, when `name` is a near miss of
/// one: within one edit for names of up to five characters, two for longer
/// ones (strsim's optimal string alignment distance, a swapped pair one
/// edit), nothing for names shorter than four. Exact matches are not misses.
///
/// The threshold decides whether a CIM diagnostic is reported at all, so it
/// is this check's own; among the candidates within it, the shared rule
/// ([`opentide_core::suggest::best`]) chooses.
pub(crate) fn near_miss<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    fold_case: bool,
) -> Option<&'a str> {
    let len = name.chars().count();
    if len < 4 {
        return None;
    }
    let budget = if len <= 5 { 1 } else { 2 };
    let norm = |s: &str| {
        if fold_case {
            s.to_ascii_lowercase()
        } else {
            s.to_string()
        }
    };
    let wanted = norm(name);
    let mut near = Vec::new();
    for candidate in candidates {
        if candidate.chars().count() < 4 {
            continue;
        }
        let dist = strsim::osa_distance(&wanted, &norm(candidate));
        if dist == 0 {
            return None;
        }
        if dist <= budget {
            near.push(candidate);
        }
    }
    opentide_core::suggest::best(name, near)
}

fn range(lines: &LineIndex<'_>, start: usize, end: usize) -> opentide_core::Range {
    lines.range(ByteSpan::new(start, end.max(start + 1)))
}

/// An error when the reference names a data model or dataset that is a near
/// miss of a CIM one.
fn check_ref(r: &DatamodelRef, cim: &Cim, lines: &LineIndex<'_>) -> Option<Diagnostic> {
    let mut parts = r.text.split('.');
    let model_name = parts.next()?;
    let path: Vec<&str> = parts.collect();
    // The reference as authored, with the model and path replaced.
    let fixed = |model: &str, path: &[&str]| {
        if path.is_empty() {
            model.to_string()
        } else {
            format!("{model}{}{}", r.sep, path.join("."))
        }
    };
    let Some(model) = cim.model(model_name) else {
        let best = near_miss(model_name, cim.models.iter().map(|m| m.name.as_str()), true)?;
        return Some(
            Diagnostic::error(
                codes::SPL_UNKNOWN_DATAMODEL,
                format!("`{model_name}` is not a CIM data model; did you mean `{best}`?"),
                range(lines, r.start, r.end),
            )
            .with_suggestion(fixed(best, &path)),
        );
    };
    if !model.complete {
        return None;
    }
    for (i, segment) in path.iter().enumerate() {
        if model.dataset(segment).is_some() {
            continue;
        }
        let best = near_miss(segment, model.datasets.iter().map(|d| d.object()), true)?;
        let mut corrected = path.clone();
        corrected[i] = best;
        return Some(
            Diagnostic::error(
                codes::SPL_UNKNOWN_DATAMODEL,
                format!(
                    "`{segment}` is not a dataset of the CIM {} data model; did you mean `{best}`?",
                    model.name
                ),
                range(lines, r.start, r.end),
            )
            .with_suggestion(fixed(model_name, &corrected)),
        );
    }
    None
}

/// The prefixes a data model reference brings into scope: the root dataset
/// (`Processes`), and the dataset's own name and lineage for a child dataset.
fn activate<'a>(r: &DatamodelRef, cim: &'a Cim, prefixes: &mut Vec<Prefix<'a>>) {
    let mut parts = r.text.split('.');
    let Some(model) = parts.next().and_then(|m| cim.model(m)) else {
        return;
    };
    if !model.complete {
        return;
    }
    let path: Vec<&str> = parts.collect();
    let mut add = |alias: &str, root: &str| {
        if !prefixes.iter().any(|p| p.alias == alias) {
            prefixes.push(Prefix {
                alias: alias.to_string(),
                root: root.to_string(),
                model,
            });
        }
    };
    if path.is_empty() {
        for d in model.roots() {
            add(&d.prefix, &d.prefix);
        }
        return;
    }
    let Some(dataset) = path.last().and_then(|object| model.dataset(object)) else {
        return;
    };
    for segment in dataset.lineage().split('.') {
        add(segment, &dataset.prefix);
    }
}

/// `drop_dm_object_name(X)` alone in a segment strips the `X.` prefix.
fn dropped_prefix(source: &str, start: usize, end: usize) -> Option<String> {
    let text = cut(source, start, end).trim();
    let inner = text.strip_prefix('`')?.strip_suffix('`')?;
    let args = inner
        .strip_prefix("drop_dm_object_name(")?
        .strip_suffix(')')?;
    Some(
        args.trim()
            .trim_matches(|c| c == '"' || c == '\'')
            .trim()
            .to_string(),
    )
}

/// Dotted names in a segment that can be field references: not in a string,
/// macro, comment or subsearch, not a value (`x=Processes.y`), not the target
/// of `as` or of an `eval` assignment, and not a wildcard or a call.
fn field_tokens(source: &str, start: usize, end: usize, word: &str) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let assigns = matches!(word, "eval" | "fieldformat");
    let mut out = Vec::new();
    let mut i = start;
    let mut prev_sig = b' ';
    let mut prev_word_as = false;
    // Where the last comment ended: a comment is a blank, and changes nothing else.
    let mut comment_end = None;
    let is_tok = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'.';
    while i < end {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            comment_end = Some(next);
            continue;
        }
        if b == b'"' || b == b'\'' {
            i = crate::hidden::quote_end_at(source, i, end);
            prev_sig = b'"';
            prev_word_as = false;
            continue;
        }
        if b == b'`' {
            // A macro, or (where the lexer reads none) a stray backtick: nothing.
            if let Some(next) = crate::hidden::macro_end_at(source, i, end) {
                i = next;
                prev_sig = b'`';
                prev_word_as = false;
            } else {
                i += 1;
            }
            continue;
        }
        if b == b'[' {
            i = end_of_brackets(source, i, end);
            prev_sig = b']';
            prev_word_as = false;
            continue;
        }
        if !is_tok(b) {
            prev_sig = b;
            prev_word_as = false;
            i += 1;
            continue;
        }
        let tok_start = i;
        while i < end && is_tok(bytes[i]) {
            i += 1;
        }
        let tok = cut(source, tok_start, i);
        let adjacent = if tok_start > start && comment_end != Some(tok_start) {
            bytes[tok_start - 1]
        } else {
            b' '
        };
        let next = if i < end { bytes[i] } else { b' ' };
        let after = skip_ws_and_comments(source, i, end);
        let assignment = assigns
            && after < end
            && bytes[after] == b'='
            && bytes.get(after + 1).copied() != Some(b'=');
        let candidate = tok.contains('.')
            && (adjacent.is_ascii_whitespace() || matches!(adjacent, b'(' | b',' | b'|'))
            && !matches!(prev_sig, b'=' | b'<' | b'>' | b'!')
            && !matches!(next, b'*' | b'(' | b':')
            && !prev_word_as
            && !assignment;
        if candidate {
            out.push((tok_start, i));
        }
        prev_word_as = tok.eq_ignore_ascii_case("as");
        prev_sig = bytes[i - 1];
    }
    out
}

/// A dotted name read against the prefixes in scope. The segments between the
/// prefix and the field are child dataset names
/// (`All_Changes.Account_Management.src_user`).
struct Split<'t, 'p, 'c> {
    prefix: &'p Prefix<'c>,
    /// The name's text before the field, with the dot (`All_Changes.`).
    before_field: &'t str,
    field: &'t str,
    /// The segment before the field: the last child dataset it names, or the
    /// prefix.
    parent: &'t str,
}

/// `Prefix.[Dataset.]*field`: the prefix, the child datasets and the field,
/// or `None` for a name that is not that (a dataset path such as
/// `nodename=All_Traffic.Traffic_By_Action`, a dotted name the model does not
/// define, a prefix not in scope). Allocates nothing, and reads the prefix
/// first: most field tokens of a stage are not under one.
fn split_field<'t, 'p, 'c>(
    token: &'t str,
    prefixes: &'p [Prefix<'c>],
) -> Option<Split<'t, 'p, 'c>> {
    let (alias, rest) = token.split_once('.')?;
    let prefix = prefixes.iter().find(|p| p.alias == alias)?;
    // Every segment but the last is a child dataset; the last is the field,
    // which is not empty and not a dataset.
    let mut parent = alias;
    let mut segments = rest.split('.');
    let mut field = segments.next()?;
    for next in segments {
        if !prefix.model.has_object(field) {
            return None;
        }
        parent = field;
        field = next;
    }
    if field.is_empty() || prefix.model.has_object(field) {
        return None;
    }
    Some(Split {
        prefix,
        before_field: token.get(..token.len() - field.len()).unwrap_or_default(),
        field,
        parent,
    })
}

/// An error when `Prefix.field` names a near miss of a field the dataset has.
fn check_field(
    source: &str,
    (start, end): (usize, usize),
    prefixes: &[Prefix],
    lines: &LineIndex<'_>,
) -> Option<Diagnostic> {
    let token = cut(source, start, end);
    let split = split_field(token, prefixes)?;
    let (prefix, field) = (split.prefix, split.field);
    let model = prefix.model;
    let known = model.tree_fields(&prefix.root);
    if known.contains(field) {
        return None;
    }
    let best = near_miss(field, known.iter().copied(), false)?;
    let mut fixed = split.before_field.to_owned();
    fixed.push_str(best);
    let dataset = model
        .datasets
        .iter()
        .find(|d| d.prefix == prefix.root)
        .map(|d| d.name.as_str())
        .unwrap_or(model.name.as_str());
    Some(
        Diagnostic::error(
            codes::SPL_UNKNOWN_DATAMODEL_FIELD,
            format!(
                "`{field}` is not a field of the CIM {dataset} dataset; did you mean `{fixed}`?"
            ),
            range(lines, start, end),
        )
        .with_suggestion(fixed),
    )
}

/// The first data model the search reads, for completion and hover.
pub(crate) fn first_dataset(source: &str) -> Option<&'static DatamodelRow> {
    let cim = Cim::cached();
    first_ref(source, 0, source.len()).and_then(|r| cim.dataset(&r.text))
}

fn first_ref(source: &str, start: usize, end: usize) -> Option<DatamodelRef> {
    for (seg_start, seg_end) in split_segments(source, start, end) {
        let word = command(source, seg_start, seg_end);
        if let Some(r) = refs_in_segment(source, seg_start, seg_end, &word)
            .into_iter()
            .next()
        {
            return Some(r);
        }
    }
    None
}

/// The values CIM expects for the `Prefix.field` that `before` ends with an
/// `=` after (`Authentication.action=`), for completion.
pub(crate) fn expected_values(source: &str, before: &str) -> Option<&'static [String]> {
    let trimmed = before.trim_end();
    let left = trimmed.strip_suffix('=')?;
    if left.ends_with(['=', '!', '<', '>']) {
        return None;
    }
    let left = left.trim_end();
    let token = left
        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .next()?;
    let (alias, field) = token.split_once('.')?;
    let field = field.rsplit('.').next()?;
    let dataset = first_dataset(source)?;
    let model = Cim::cached().model(dataset.model_name())?;
    let mut rows: Vec<&&'static DatamodelRow> = model
        .datasets
        .iter()
        .filter(|d| d.prefix == alias || d.lineage().split('.').any(|s| s == alias))
        .collect();
    rows.sort_by_key(|d| d.lineage().matches('.').count());
    rows.into_iter()
        .find_map(|d| d.values.get(field))
        .map(Vec::as_slice)
}

/// The fields a search can name on `dataset`: its root's and ancestors'
/// fields under the root prefix, its own under its lineage.
pub(crate) fn visible_fields(dataset: &DatamodelRow) -> Vec<(String, &'static str)> {
    let cim = Cim::cached();
    let Some(model) = cim.model(dataset.model_name()) else {
        return Vec::new();
    };
    let lineage = dataset.lineage();
    let mut out = Vec::new();
    for d in &model.datasets {
        let l = d.lineage();
        let ancestor = lineage == l || lineage.starts_with(&format!("{l}."));
        if ancestor {
            for f in &d.fields {
                out.push((format!("{l}.{f}"), f.as_str()));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze;
    use opentide_core::Severity;

    fn diags(src: &str, code: &str) -> Vec<Diagnostic> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == code)
            .collect()
    }

    fn field_errors(src: &str) -> Vec<Diagnostic> {
        diags(src, codes::SPL_UNKNOWN_DATAMODEL_FIELD)
    }

    /// A comment is a blank: a field name reads the same after one, whether
    /// it is a new name, a value or a field, and whatever it touches (#4667).
    #[test]
    fn a_comment_before_a_field_changes_no_finding() {
        let head = "| tstats count from datamodel=Endpoint.Processes by Processes.process_name | ";
        for (tail, findings) in [
            ("stats count as {c} Processes.proces_name", 0),
            ("where x={c} Processes.proces_name", 0),
            ("where x={c}Processes.proces_name", 0),
            ("stats count by {c} Processes.proces_name", 1),
            ("stats count by {c}Processes.proces_name", 1),
            ("stats count by a, {c}Processes.proces_name", 1),
        ] {
            for comment in [" ", "``` c ```", "``` c ``` ``` d ```"] {
                let src = format!("{head}{}", tail.replace("{c}", comment));
                assert_eq!(field_errors(&src).len(), findings, "{src}");
            }
        }
    }

    /// A dataset tree's fields are gathered once per model, not for each
    /// field a search names (ADR 0014, rule 7), and they are what gathering
    /// them per field gave.
    #[test]
    fn tree_fields_are_built_once_per_model() {
        let search = "| tstats count from datamodel=Endpoint.Processes where \
                      Processes.process_name=cmd.exe Processes.user=x Processes.dest=y \
                      Processes.parent_process_nam=z by Processes.process Processes.dest";
        let first = field_errors(search);
        assert_eq!(first.len(), 1, "{first:?}");
        let built = TREE_SETS_BUILT.get();
        let again = field_errors(search);
        assert_eq!(TREE_SETS_BUILT.get() - built, 0);
        assert_eq!(first, again);
        for model in &Cim::cached().models {
            for d in &model.datasets {
                assert_eq!(
                    model.tree_fields(&d.prefix),
                    &model.build_tree_fields(&d.prefix)
                );
            }
            assert_eq!(
                model.tree_fields("NoSuchRoot"),
                &model.build_tree_fields("NoSuchRoot")
            );
        }
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn misspelled_field_is_an_error_with_a_suggestion() {
        let src = "| tstats count from datamodel=Endpoint.Processes by Processes.proces_name";
        let found = field_errors(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(
            found[0].suggestion.as_deref(),
            Some("Processes.process_name")
        );
        let at = src.find("Processes.proces_name").unwrap() as u32;
        assert_eq!(found[0].range.start.character, at);
        assert_eq!(
            found[0].range.end.character,
            at + "Processes.proces_name".len() as u32
        );
    }

    #[test]
    fn real_fields_and_custom_fields_are_not_errors() {
        for src in [
            "| tstats count from datamodel=Endpoint.Processes where Processes.process_name=cmd.exe by Processes.dest Processes.user Processes.parent_process_name _time span=1h",
            // A field a site adds to its model is not a near miss of a CIM one.
            "| tstats count from datamodel=Endpoint.Processes by Processes.my_custom_field",
            // Asset and identity fields Enterprise Security adds.
            "| tstats count from datamodel=Endpoint.Processes by Processes.dest_bunit Processes.user_category",
            // Child dataset lineage.
            "| tstats count from datamodel=Change.All_Changes by All_Changes.Account_Management.src_user All_Changes.user",
            "| tstats count from datamodel=Email.All_Email by All_Email.Filtering.filter_action",
            // nodename is a dataset path, not a field.
            "| tstats count from datamodel=Network_Traffic.All_Traffic where nodename=All_Traffic.Traffic_By_Action.Blocked_Traffic by All_Traffic.src",
            // Prefix of a model the search does not read.
            "index=main | stats count by Processes.proces_name",
            // A value, not a field.
            "| tstats count from datamodel=Web where Web.url=Web.confg by Web.src",
        ] {
            assert!(
                field_errors(src).is_empty(),
                "{src}: {:?}",
                field_errors(src)
            );
        }
    }

    #[test]
    fn drop_dm_object_name_ends_the_prefix() {
        let src = "| tstats count from datamodel=Endpoint.Processes by Processes.process_name | `drop_dm_object_name(Processes)` | where process_name=\"cmd.exe\" | table process_name Processes.proces_name";
        assert!(field_errors(src).is_empty(), "{:?}", field_errors(src));
        let quoted = "| tstats count from datamodel=Web by Web.src | `drop_dm_object_name(\"Web\")` | stats count by Web.srcc";
        assert!(
            field_errors(quoted).is_empty(),
            "{:?}",
            field_errors(quoted)
        );
        let before = "| tstats count from datamodel=Endpoint.Processes by Processes.process_name | where Processes.proces_name=\"x\" | `drop_dm_object_name(Processes)`";
        assert_eq!(field_errors(before).len(), 1);
    }

    #[test]
    fn model_only_reference_checks_every_root() {
        let src = "| tstats count from datamodel=Network_Resolution by DNS.qeury";
        let found = field_errors(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].suggestion.as_deref(), Some("DNS.query"));
        let upper = "| tstats count FROM datamodel = \"Web\" WHERE Web.url_domian!=\"\" BY Web.src";
        let found = field_errors(upper);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].suggestion.as_deref(), Some("Web.url_domain"));
    }

    #[test]
    fn unknown_datamodel_only_for_near_misses() {
        let typo = diags(
            "| tstats count from datamodel=Endpont.Processes by Processes.dest",
            codes::SPL_UNKNOWN_DATAMODEL,
        );
        assert_eq!(typo.len(), 1, "{typo:?}");
        assert_eq!(typo[0].severity, Severity::Error);
        assert_eq!(typo[0].suggestion.as_deref(), Some("Endpoint.Processes"));
        let dataset = diags(
            "| tstats count from datamodel=Endpoint.Process by Processes.dest",
            codes::SPL_UNKNOWN_DATAMODEL,
        );
        assert_eq!(dataset.len(), 1, "{dataset:?}");
        assert_eq!(dataset[0].suggestion.as_deref(), Some("Endpoint.Processes"));
        for src in [
            // Enterprise Security and site data models.
            "| tstats count from datamodel=Risk.All_Risk by All_Risk.risk_object",
            "| tstats count from datamodel=Threat_Intelligence.Threat_Activity by Threat_Activity.threat_match_field",
            "| tstats count from datamodel=My_Custom_Model.Things by Things.whatever",
            "| tstats count from datamodel=Authentication.Failed_Authentication by Authentication.user",
            "| tstats count from datamodel=Network_Traffic.All_Traffic.Traffic_By_Action.Blocked_Traffic by All_Traffic.dest",
            "| datamodel Endpoint Processes search | stats count by Processes.process_name",
            "| from datamodel:\"Endpoint.Registry\" | stats count by registry_path",
            "| from datamodel Risk.All_Risk | search risk_score>0",
            "| tstats count from datamodel=Splunk_Audit.Search_Activity by Search_Activity.user Search_Activity.search_type",
            "| tstats count from datamodel=Splunk_Audit.Modular_Actions.Modular_Action_Invocations by Modular_Actions.action_status",
            "| tstats count from datamodel=Assets_And_Identities.All_Assets by All_Assets.priority",
            "| tstats count from datamodel=Incident_Management.Notable_Events by Notable_Events.urgency",
        ] {
            let found = analyze(src)
                .diagnostics
                .into_iter()
                .filter(|d| {
                    d.code == codes::SPL_UNKNOWN_DATAMODEL
                        || d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD
                })
                .collect::<Vec<_>>();
            assert!(found.is_empty(), "{src}: {found:?}");
        }
    }

    #[test]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions in a test document of a few lines"
    )]
    fn datamodel_and_from_commands_are_checked() {
        let found = field_errors(
            "| datamodel Endpoint Processes search | stats count by Processes.parent_proces_name",
        );
        assert_eq!(found.len(), 1, "{found:?}");
        let found = diags(
            "| from datamodel:Endpoint.Registy | stats count",
            codes::SPL_UNKNOWN_DATAMODEL,
        );
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].suggestion.as_deref(), Some("Endpoint.Registry"));
        // The suggestion keeps the authored separator.
        let src = "| datamodel Endpont Processes search";
        let found = diags(src, codes::SPL_UNKNOWN_DATAMODEL);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].suggestion.as_deref(), Some("Endpoint Processes"));
        let at = src.find("Endpont").unwrap() as u32;
        assert_eq!(found[0].range.start.character, at);
        assert_eq!(
            found[0].range.end.character,
            at + "Endpont Processes".len() as u32
        );
    }

    #[test]
    fn subsearches_have_their_own_data_model() {
        let src = "| tstats count from datamodel=Web by Web.src | append [| tstats count from datamodel=Endpoint.Processes by Processes.proces_name] | stats count by Web.srcc";
        let found = field_errors(src);
        let names: Vec<_> = found.iter().map(|d| d.suggestion.clone()).collect();
        assert_eq!(names.len(), 1, "{found:?}");
        assert_eq!(names[0].as_deref(), Some("Processes.process_name"));
    }

    #[test]
    fn eval_targets_and_aliases_are_not_checked() {
        let src = "| tstats values(Processes.process) as Processes.proces from datamodel=Endpoint.Processes by Processes.dest | eval Processes.proces_nam=1";
        assert!(field_errors(src).is_empty(), "{:?}", field_errors(src));
    }

    #[test]
    fn non_ascii_text_before_a_keyword_does_not_panic() {
        // Comparing `datamodel` against the next nine bytes once sliced
        // through a Cyrillic character.
        let src = "| tstats count from datamodel=Endpoint.Processes where Processes.process=\"*администратор*\" by Processes.proces_name";
        assert_eq!(field_errors(src).len(), 1);
        let src = "index=x \"администраторы\" | from datamodel:Endpoint.Processes";
        assert!(diags(src, codes::SPL_UNKNOWN_DATAMODEL).is_empty());
        let src = "| tstats count FROM datamodel=Endpoint.Processes WHERE Processes.process IN (\"*Rendszergazda*\", \"*Администратор*\", \"*Administratör*\") BY Processes.dest";
        assert!(field_errors(src).is_empty());
    }

    #[test]
    fn completion_offers_lineage_fields_and_expected_values() {
        let src = "| tstats count from datamodel=Email.Filtering by ";
        let labels: Vec<String> = crate::completions(src, src.len())
            .into_iter()
            .map(|i| i.label)
            .collect();
        assert!(
            labels
                .iter()
                .any(|l| l == "All_Email.Filtering.filter_action"),
            "{labels:?}"
        );
        assert!(
            labels.iter().any(|l| l == "All_Email.recipient"),
            "{labels:?}"
        );
        let src = "| tstats count from datamodel=Authentication where Authentication.action=";
        let labels: Vec<String> = crate::completions(src, src.len())
            .into_iter()
            .map(|i| i.label)
            .collect();
        assert!(labels.iter().any(|l| l == "success"), "{labels:?}");
        assert!(labels.iter().any(|l| l == "failure"), "{labels:?}");
    }

    #[test]
    fn near_miss_thresholds() {
        let c = ["process_name", "user", "dest"];
        assert_eq!(near_miss("proces_name", c, false), Some("process_name"));
        assert_eq!(near_miss("users", c, false), Some("user"));
        assert_eq!(near_miss("usr", c, false), None);
        assert_eq!(near_miss("process_name", c, false), None);
        assert_eq!(near_miss("totally_different", c, false), None);
        assert_eq!(near_miss("Endpont", ["Endpoint"], true), Some("Endpoint"));
    }

    /// A name the catalogue lists by name only (`models`) has no dataset row,
    /// and every dataset row cites the page it was typed from over https. A
    /// model that gains rows must leave `models`, or `Cim::build` would hold
    /// both. The engine matches model names case-insensitively and finds a
    /// dataset by its name, so neither may collide ignoring case.
    #[test]
    fn name_only_models_have_no_rows_and_every_row_cites() {
        let catalog = Catalog::cached();
        let mut extra = std::collections::HashSet::new();
        for name in &catalog.extra_models {
            assert!(
                extra.insert(name.to_lowercase()),
                "{name} is listed twice in `models`"
            );
            let rows: Vec<&str> = catalog
                .datamodels
                .iter()
                .filter(|d| d.model_name().eq_ignore_ascii_case(name))
                .map(|d| d.name.as_str())
                .collect();
            assert!(rows.is_empty(), "{name} is name-only but has rows {rows:?}");
            let model = Cim::cached().model(name).unwrap();
            assert!(!model.complete, "{name}");
            assert!(model.datasets.is_empty(), "{name}");
        }
        assert!(!catalog.datamodels.is_empty());
        let mut names = std::collections::HashSet::new();
        let mut spelling: std::collections::HashMap<String, &str> =
            std::collections::HashMap::new();
        for d in &catalog.datamodels {
            assert!(
                names.insert(d.name.to_lowercase()),
                "{} is listed twice",
                d.name
            );
            let model = d.model_name();
            let first = spelling.entry(model.to_lowercase()).or_insert(model);
            assert_eq!(*first, model, "{} spells its model differently", d.name);
            let citation = d.citation.as_deref().unwrap_or("");
            assert!(!citation.trim().is_empty(), "{} has no citation", d.name);
            assert!(
                citation.starts_with("https://"),
                "{} cites {citation:?}",
                d.name
            );
        }
    }

    #[test]
    fn catalog_covers_every_cim_model() {
        let cim = Cim::cached();
        for name in [
            "Alerts",
            "Authentication",
            "Certificates",
            "Change",
            "Compute_Inventory",
            "DLP",
            "Data_Access",
            "Databases",
            "Email",
            "Endpoint",
            "Event_Signatures",
            "Interprocess_Messaging",
            "Intrusion_Detection",
            "JVM",
            "Malware",
            "Network_Resolution",
            "Network_Sessions",
            "Network_Traffic",
            "Performance",
            "Ticket_Management",
            "Updates",
            "Vulnerabilities",
            "Web",
        ] {
            let model = cim.model(name).unwrap_or_else(|| panic!("{name}"));
            assert!(model.complete, "{name}");
        }
        let processes = cim.dataset("Endpoint.Processes").unwrap();
        for f in [
            "process_name",
            "process_integrity_level",
            "parent_process_exec",
            "original_file_name",
        ] {
            assert!(processes.fields.iter().any(|x| x == f), "{f}");
        }
        assert!(!cim.model("Risk").unwrap().complete);
    }

    #[test]
    fn tstats_refs_read_the_model_after_datamodel() {
        let src = "tstats count datamodel = Endpoint.Processes by x";
        let refs = tstats_refs(src, 0, src.len());
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].text, "Endpoint.Processes");
        // Text that ends in the keyword, or just after it, is read without going past its end.
        for s in [
            "tstats datamodel",
            "tstats datamodel ",
            "tstats datamodel=",
            "tstats datamodel= ",
        ] {
            assert!(tstats_refs(s, 0, s.len()).is_empty(), "{s}");
        }
        // A `datamodel` with no `=` is stepped over, not past the next one.
        let s = "tstats datamodel x datamodel=Endpoint.Processes";
        let refs = tstats_refs(s, 0, s.len());
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].text, "Endpoint.Processes");
        // A segment that ends before the `=` does not see it.
        let s = "tstats datamodel=Endpoint";
        assert!(tstats_refs(s, 0, "tstats datamodel".len()).is_empty());
    }

    #[test]
    fn from_refs_read_the_model_after_from_datamodel() {
        let one = |s: &str| {
            from_refs(s, 0, s.len())
                .into_iter()
                .map(|r| r.text)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            one("from datamodel:Endpoint.Processes"),
            ["Endpoint.Processes"]
        );
        assert_eq!(
            one("from datamodel=Endpoint.Processes"),
            ["Endpoint.Processes"]
        );
        assert_eq!(
            one("from datamodel Endpoint.Processes"),
            ["Endpoint.Processes"]
        );
        assert_eq!(
            one("from datamodel```c```Endpoint.Processes"),
            ["Endpoint.Processes"]
        );
        assert!(one("from datamodelx").is_empty());
        // The keyword runs on into a quote, not into a blank or a comment.
        assert!(one("from datamodel\"Endpoint.Processes\"").is_empty());
        assert!(one("from datamodel'Endpoint.Processes'").is_empty());
        assert!(one("from datamodelx:Endpoint").is_empty());
        for s in ["from datamodel", "from datamodel:", "from datamodel "] {
            assert!(one(s).is_empty(), "{s}");
        }
        let s = "from datamodel:Endpoint";
        assert!(from_refs(s, 0, "from datamodel".len()).is_empty());
    }

    #[test]
    fn field_tokens_pick_dotted_names_by_what_surrounds_them() {
        fn toks<'a>(s: &'a str, w: &str) -> Vec<&'a str> {
            field_tokens(s, 0, s.len(), w)
                .into_iter()
                .map(|(a, b)| cut(s, a, b))
                .collect()
        }
        assert_eq!(toks("f(x.a,y.b|z.c", "by"), ["x.a", "y.b", "z.c"]);
        assert_eq!(toks("a.b* c.d(x) e.f:g h.i", "by"), ["h.i"]);
        assert_eq!(toks("x.y", "by"), ["x.y"]);
        assert_eq!(
            toks("`m` a.b ```c``` d.e \"s\" f.g", "by"),
            ["a.b", "d.e", "f.g"]
        );
        assert_eq!(toks("x=a.b a.c", "by"), ["a.c"]);
        assert_eq!(toks("'a.b' c.d", "by"), ["c.d"]);
        assert_eq!(toks("\"a.b\" c.d", "by"), ["c.d"]);
        assert_eq!(toks("a.b as c.d e.f", "by"), ["a.b", "e.f"]);
        assert!(toks("a.b = c.d", "eval").is_empty());
        assert_eq!(toks("` stray a.b", "by"), ["a.b"]);
        assert_eq!(toks("[ a.b ] c.d", "by"), ["c.d"]);
    }

    #[test]
    fn field_tokens_skip_quoted_text_and_comparisons() {
        fn toks<'a>(s: &'a str, w: &str) -> Vec<&'a str> {
            field_tokens(s, 0, s.len(), w)
                .into_iter()
                .map(|(a, b)| cut(s, a, b))
                .collect()
        }
        assert_eq!(toks("\"x a.b\" c.d", "by"), ["c.d"]);
        assert_eq!(toks("'x a.b' c.d", "by"), ["c.d"]);
        assert_eq!(toks("x-a.b c.d", "by"), ["c.d"]);
        assert_eq!(toks("x.y == 1", "eval"), ["x.y"]);
        assert!(toks("x.y=1", "eval").is_empty());
        assert!(toks("x.y = 1", "fieldformat").is_empty());
        // A token at the start of a later part of the text is judged by that part's start.
        let s = "ab c.d";
        let got = field_tokens(s, 3, s.len(), "by");
        assert_eq!(got, [(3, 6)]);
    }

    /// `(text under the range, suggestion)` of the `code` findings of `src`
    /// at `severity`.
    fn found(src: &str, code: &str, severity: Severity) -> Vec<(String, Option<String>)> {
        diags(src, code)
            .into_iter()
            .map(|d| {
                assert_eq!(d.severity, severity, "{d:?}");
                assert_eq!(d.range.start.line, d.range.end.line);
                let line = src.lines().nth(d.range.start.line as usize).unwrap();
                let text = line
                    .get(d.range.start.character as usize..d.range.end.character as usize)
                    .unwrap()
                    .to_string();
                (text, d.suggestion)
            })
            .collect()
    }

    fn hints(src: &str) -> Vec<(String, Option<String>)> {
        found(src, codes::SPL_DATAMODEL_VALUE, Severity::Hint)
    }

    fn tagged(src: &str) -> Vec<(String, Option<String>)> {
        found(src, codes::SPL_UNKNOWN_DATAMODEL_FIELD, Severity::Warning)
    }

    fn some(text: &str, fix: &str) -> Vec<(String, Option<String>)> {
        vec![(text.to_string(), Some(fix.to_string()))]
    }

    #[test]
    fn a_near_miss_of_an_expected_value_is_a_hint_with_the_value() {
        let src = "| tstats count from datamodel=Authentication where Authentication.action=sucess by Authentication.user";
        assert_eq!(hints(src), some("sucess", "success"));
        // Quoted: the range is the text inside the quotes.
        let src =
            "| tstats count from datamodel=Authentication where Authentication.action=\"failur\"";
        assert_eq!(hints(src), some("failur", "failure"));
        // Not narrow, but one edit from a listed value.
        let src = "| tstats count from datamodel=Email where All_Email.protocol=smpt";
        assert_eq!(hints(src), some("smpt", "smtp"));
        // `!=` is a comparison too; `search` and `where` stages after tstats.
        let src =
            "| tstats count from datamodel=Authentication where Authentication.action!=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
        let src = "| tstats count from datamodel=Authentication by Authentication.action | search Authentication.action=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
        // A comment, a line break or no space between the field and `=`.
        let src = "| tstats count from datamodel=Authentication where Authentication.action ```c``` = sucess";
        assert_eq!(hints(src), some("sucess", "success"));
        let src =
            "| tstats count from datamodel=Authentication where Authentication.action\n=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
        // The message names the field, the dataset and the values.
        let d = &diags(
            "| tstats count from datamodel=Authentication where Authentication.action=sucess",
            codes::SPL_DATAMODEL_VALUE,
        )[0];
        assert!(d.message.contains("Authentication.Authentication"), "{d:?}");
        assert!(
            d.message.contains("success, failure, pending, error"),
            "{d:?}"
        );
        // `datamodel` and `from datamodel:` read the same.
        let src =
            "| from datamodel:Authentication.Authentication | search Authentication.action=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
    }

    #[test]
    fn a_narrow_enumeration_hints_at_any_other_value_without_a_suggestion() {
        let src = "| tstats count from datamodel=Authentication where Authentication.action=denied";
        assert_eq!(hints(src), vec![("denied".to_string(), None)]);
        let src = "| tstats count from datamodel=Network_Traffic where All_Traffic.action=dropped";
        assert_eq!(hints(src), vec![("dropped".to_string(), None)]);
        let src = "| tstats count from datamodel=Alerts where Alerts.severity=urgent";
        assert_eq!(hints(src), vec![("urgent".to_string(), None)]);
        let src =
            "| tstats count from datamodel=Intrusion_Detection where IDS_Attacks.severity=bad";
        assert_eq!(hints(src), vec![("bad".to_string(), None)]);
        // A field that is not one of the narrow ones needs a near miss.
        let src = "| tstats count from datamodel=Email where All_Email.protocol=gopher";
        assert!(hints(src).is_empty());
        let src = "| tstats count from datamodel=Web where Web.http_method=FETCH";
        assert!(hints(src).is_empty());
        // Nor is a field narrow by its name alone: `action` is of other datasets.
        let src = "| tstats count from datamodel=Email where All_Email.action=zzzzzzzz";
        assert!(hints(src).is_empty());
        let src = "| tstats count from datamodel=Email where All_Email.action=blockd";
        assert_eq!(hints(src), some("blockd", "blocked"));
    }

    #[test]
    fn listed_values_wildcards_and_other_forms_are_not_hinted() {
        for src in [
            "| tstats count from datamodel=Authentication where Authentication.action=success",
            // Case apart.
            "| tstats count from datamodel=Authentication where Authentication.action=SUCCESS",
            "| tstats count from datamodel=Authentication where Authentication.action=\"Failure\"",
            // A wildcard, a token, a macro, a list, an operator that is not `=`.
            "| tstats count from datamodel=Authentication where Authentication.action=suc*",
            "| tstats count from datamodel=Authentication where Authentication.action=$act$",
            "| tstats count from datamodel=Authentication where Authentication.action=`act`",
            "| tstats count from datamodel=Authentication where Authentication.action IN (\"sucess\")",
            "| tstats count from datamodel=Authentication where Authentication.action==sucess",
            "| tstats count from datamodel=Authentication where Authentication.action>sucess",
            "| tstats count from datamodel=Authentication where Authentication.action ```c``` >sucess",
            // A field with no values; a name that is not a field.
            "| tstats count from datamodel=Authentication where Authentication.user=sucess",
            "| tstats count from datamodel=Authentication where Authentication.nothing=sucess",
            // No prefix in scope: another model's prefix, the prefix dropped.
            "| tstats count from datamodel=Web where Authentication.action=sucess",
            "| tstats count from datamodel=Authentication | `drop_dm_object_name(Authentication)` | search action=sucess",
            // An empty and an unterminated value.
            "| tstats count from datamodel=Authentication where Authentication.action=",
            "| tstats count from datamodel=Authentication where Authentication.action=\"sucess",
            // Not the left side of a comparison.
            "| tstats count from datamodel=Authentication where x=Authentication.action",
        ] {
            assert!(hints(src).is_empty(), "{src}");
        }
        // The same literal is not a hint in a plain search either.
        assert!(hints("index=x action=sucess").is_empty());
    }

    #[test]
    fn a_child_dataset_reads_the_values_of_its_ancestors() {
        // `Failed_Authentication` has no values of its own: the root's apply.
        let src = "| tstats count from datamodel=Authentication.Failed_Authentication where Authentication.action=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
        // A field a child dataset defines is read in that dataset.
        let src = "| tstats count from datamodel=Email.Filtering where All_Email.Filtering.filter_action=x";
        assert!(hints(src).is_empty());
        // A child dataset that shares its root's prefix reads its own values, not the root's
        // (`Timesync` lists `action`; `All_Performance` does not).
        let src = "| tstats count from datamodel=Performance.Timesync where All_Performance.OS.Timesync.action=sucess";
        assert_eq!(hints(src), some("sucess", "success"));
    }

    #[test]
    fn values_are_a_hint_never_a_warning() {
        let src = "| tstats count from datamodel=Authentication where Authentication.action=denied";
        for d in diags(src, codes::SPL_DATAMODEL_VALUE) {
            assert_eq!(d.severity, Severity::Hint);
        }
        // And it is no error or warning of the field check.
        assert!(field_errors(src).is_empty());
    }

    #[test]
    fn a_tag_selects_the_dataset_whose_fields_a_near_miss_names() {
        let src = "index=main tag=authentication reason_idd=alice";
        assert_eq!(tagged(src), some("reason_idd", "reason_id"));
        let d = &diags(src, codes::SPL_UNKNOWN_DATAMODEL_FIELD)[0];
        assert!(d.message.contains("Authentication.Authentication"), "{d:?}");
        assert!(d.message.contains("tag=authentication"), "{d:?}");
        // Two tags select Endpoint.Processes; quoting and case do not matter.
        let src = "tag=process tag=\"Report\" process_nam=cmd.exe";
        assert_eq!(tagged(src), some("process_nam", "process_name"));
        let src = "tag=network tag=resolution tag=dns query_typ=x";
        assert_eq!(tagged(src), some("query_typ", "query_type"));
        // A leading `search`, a comparison other than `=`, `IN`, a group.
        assert_eq!(
            tagged("| search tag=authentication reason_idd=alice"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication reason_idd!=alice"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication reason_idd IN (a, b)"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication (action=success OR reason_idd=alice)"),
            some("reason_idd", "reason_id")
        );
    }

    #[test]
    fn fields_of_the_dataset_and_default_fields_are_not_misses() {
        for src in [
            "tag=authentication user=alice action=success src=1.2.3.4 dest=x app=y",
            "tag=authentication index=main sourcetype=x source=y host=z earliest=-1d latest=now",
            "tag=authentication eventtype=x splunk_server=y date_hour=1 _time>1",
            // A miss of no field of the dataset is a field of the sourcetype.
            "tag=authentication TargetUserName=x EventCode=4624 reason_code=x",
            // Short names are never misses; neither is a different case.
            "tag=authentication usr=x User=y USER=z",
            // A raw sourcetype's own field, a near miss of another dataset's.
            "tag=authentication process_name=x",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn a_raw_name_is_a_miss_only_one_edit_from_a_field() {
        // Six letters is the shortest: `users` and `reasen` are both one edit away.
        assert!(tagged("tag=authentication users=alice").is_empty());
        assert_eq!(
            tagged("tag=authentication reasen=x"),
            some("reasen", "reason")
        );
        // Two edits are one too many for a raw search (a prefixed name gets two).
        assert!(tagged("tag=authentication reasenn_i=x").is_empty());
        assert_eq!(
            tagged("tag=authentication reason_idd=x"),
            some("reason_idd", "reason_id")
        );
        // A plural, a field spelt without its underscore, a field every event
        // has, a field in another case: other names, not typos.
        for src in [
            "tag=authentication reasons=x",
            "tag=authentication reasonid=x",
            "tag=authentication useragent=x",
            "tag=authentication eventtyp=x",
            "tag=authentication sourcetyp=x",
            "tag=authentication Reasen=x",
            "tag=authentication reasen-x=x",
            "tag=authentication reasen.x=x",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn a_raw_field_that_is_another_word_is_not_a_miss() {
        // Real raw fields one edit from a CIM field, each its own name: the
        // singular of a plural field, a setting beside its state, the HTTP
        // header's own spelling, a word one letter from another.
        for src in [
            "tag=ticketing comment=x",
            "tag=inventory enable=true",
            "tag=web http_referer=x",
            "tag=web | stats count by http_referer_domain",
            "tag=network tag=communicate role_id=x",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
        // The same rules leave the typos around them.
        assert_eq!(
            tagged("tag=web http_referer=x http_refferrer=y"),
            some("http_refferrer", "http_referrer")
        );
        assert_eq!(
            tagged("tag=ticketing comments=x commments=y"),
            some("commments", "comments")
        );
        // A dropped `d` that is no participle (`reason_id` does not end in `e`).
        assert_eq!(
            tagged("tag=authentication reason_i=x"),
            some("reason_i", "reason_id")
        );
        // A swapped pair inside a short word is a typo, a replaced letter is not.
        assert_eq!(
            tagged("tag=authentication src_user_tpye=x"),
            some("src_user_tpye", "src_user_type")
        );
        assert!(tagged("tag=authentication src_user_tape=x").is_empty());
        // A replaced letter in a word of five letters is a typo.
        assert_eq!(
            tagged("tag=network tag=resolution tag=dns quary_count=x"),
            some("quary_count", "query_count")
        );
    }

    #[test]
    fn every_narrow_enumeration_has_values_in_the_catalog() {
        let cim = Cim::cached();
        for &(dataset, field) in values::NARROW {
            let row = cim
                .models
                .iter()
                .flat_map(|m| m.datasets.iter())
                .find(|d| d.name == dataset)
                .unwrap_or_else(|| panic!("{dataset}"));
            assert!(
                row.values.get(field).is_some_and(|v| !v.is_empty()),
                "{dataset} {field}"
            );
        }
    }

    #[test]
    fn only_the_tags_that_are_anded_select_a_dataset() {
        for src in [
            // No tag; a tag that selects nothing alone.
            "reason_idd=alice",
            "tag=network reason_idd=alice",
            // OR, NOT, `!=`, a group, a wildcard, an indexed tag.
            "tag=authentication OR tag=web reason_idd=alice",
            "tag=web OR tag=authentication reason_idd=alice",
            "NOT tag=authentication reason_idd=alice",
            "tag!=authentication reason_idd=alice",
            "(tag=authentication) reason_idd=alice",
            "tag=auth* reason_idd=alice",
            "tag::host=authentication reason_idd=alice",
            // Two datasets fit.
            "tag=change tag=ticketing reason_idd=alice",
            "tag=malware tag=attack tag=operations quarantine=x",
            // Not the search that reads the index.
            "| tstats count from datamodel=Web | search tag=authentication reason_idd=alice",
            // A tag inside a string, a macro or a comment.
            "\"tag=authentication\" reason_idd=alice",
            "`tag=authentication` reason_idd=alice",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
        // The same query with the tags ANDed reports.
        assert_eq!(
            tagged("tag=change tag=ticketing reason_idd=alice tag=authentication"),
            Vec::new()
        );
        assert_eq!(
            tagged("tag=authentication tag=web reason_idd=alice"),
            Vec::new()
        );
        assert_eq!(
            tagged("tag=authentication tag=privileged reason_idd=alice"),
            some("reason_idd", "reason_id")
        );
    }

    /// A name in another case, or that starts with a digit, is no field name, and a field of
    /// the dataset is never a miss of another one edit away (`xdelay`, `delay`).
    #[test]
    fn only_a_plain_name_that_is_no_field_is_a_miss() {
        for src in [
            "tag=authentication Reason_id=x",
            "tag=authentication reasoN_id=x",
            "tag=authentication 1eason_id=x",
            "tag=email xdelay=1",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
        assert_eq!(tagged("tag=email xdelayy=1"), some("xdelayy", "xdelay"));
    }

    /// A data model reference is not read as a field of a prefix in scope: the dataset of
    /// `from datamodel Authentication.reason_idd` is unknown, not a near miss of `reason_id`.
    #[test]
    fn a_data_model_reference_is_no_field_of_a_prefix() {
        let src = "| tstats count from datamodel=Authentication by Authentication.user \
                   | from datamodel Authentication.reason_idd";
        assert_eq!(field_errors(src), Vec::new());
        // The same name outside the reference is.
        let src = "| tstats count from datamodel=Authentication by Authentication.user \
                   | search Authentication.reason_idd";
        assert_eq!(field_errors(src).len(), 1);
    }

    /// Only the base search's tags set the scope: a command after a leading `|` reads no
    /// index, and its `tag=` selects nothing. With no `|` the word is a search term (#5592).
    #[test]
    fn a_tag_of_a_first_command_selects_no_dataset() {
        assert!(tagged("| makeresults tag=authentication reason_idd=alice").is_empty());
        assert!(!tagged("makeresults tag=authentication reason_idd=alice").is_empty());
        assert!(
            !Cim::cached()
                .models
                .iter()
                .any(|m| m.name == "DLP" && m.lists_values())
        );
        assert!(
            Cim::cached()
                .models
                .iter()
                .any(|m| m.name == "Authentication" && m.lists_values())
        );
    }

    #[test]
    fn the_scope_lasts_until_a_stage_could_make_a_field() {
        assert_eq!(
            tagged("tag=authentication | search reason_idd=alice"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication | head 5 | where reason_idd=\"alice\""),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication | where like(reason_idd, \"a%\")"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication | stats count by reason_idd"),
            some("reason_idd", "reason_id")
        );
        assert_eq!(
            tagged("tag=authentication | timechart span=1h count by reason_idd limit=5"),
            some("reason_idd", "reason_id")
        );
        // Functions, strings and operators of an expression are not names.
        assert!(
            tagged(
                "tag=authentication | where isnull(user) AND action=\"reason_idd\" OR user IN (\"x\")"
            )
            .is_empty()
        );
        assert!(tagged("tag=authentication | where match(user, \"^reason_idd$\")").is_empty());
        // After a stage that makes or renames fields, nothing is checked.
        for src in [
            "tag=authentication | eval reason_idd=1 | search reason_idd=alice",
            "tag=authentication | rename user as reason_idd | where reason_idd=1",
            "tag=authentication | rex field=_raw \"(?<reason_idd>x)\" | search reason_idd=alice",
            "tag=authentication | lookup l x OUTPUT reason_idd | search reason_idd=alice",
            "tag=authentication | `macro` | search reason_idd=alice",
            "tag=authentication | stats count by user | search reason_idd=alice",
            "tag=authentication | stats count by user | stats count by reason_idd",
            "tag=authentication | foo | search reason_idd=alice",
        ] {
            assert!(tagged(src).is_empty(), "{src}");
        }
        // `table`, `fields`, `sort` and `dedup` keep the scope but are not read.
        assert_eq!(
            tagged("tag=authentication | table reason_idd | search reason_idd=alice"),
            some("reason_idd", "reason_id")
        );
    }

    #[test]
    fn a_subsearch_is_its_own_search() {
        let src =
            "index=x [ search tag=authentication reason_idd=alice | fields user ] reason_idd=bob";
        assert_eq!(tagged(src), some("reason_idd", "reason_id"));
        // The outer search has no tag: its fields are not checked.
        let src = "index=x reason_idd=bob [ search tag=web | fields user ]";
        assert!(tagged(src).is_empty());
        // A tag inside a subsearch does not scope the outer search.
        let src = "[ search tag=authentication | fields user ] reason_idd=bob";
        assert!(tagged(src).is_empty());
    }

    #[test]
    fn a_declared_column_is_never_a_miss() {
        let visibility = "[[logsources]]\nname = \"x:y\"\nsystem = \"splunk\"\n\n[logsources.columns]\nreason_idd = { type = \"string\" }\n";
        let src = "tag=authentication reason_idd=alice";
        assert_eq!(tagged(src), some("reason_idd", "reason_id"));
        let datasets =
            opentide_core::datasets::DeclaredDatasets::from_visibility(visibility).unwrap();
        let _scope = opentide_core::datasets::scope_thread(Some(datasets));
        assert!(tagged(src).is_empty());
        // Another near miss is still one.
        assert_eq!(
            tagged("tag=authentication reason_ide=alice"),
            some("reason_ide", "reason_id")
        );
    }

    /// The Splunk_Audit roots that have no documented tag: the CIM manual's
    /// tag table lists one for Modular_Actions only.
    const UNTAGGED_SPLUNK_AUDIT_ROOTS: [&str; 5] = [
        "Splunk_Audit.Datamodel_Acceleration",
        "Splunk_Audit.Scheduler_Activity",
        "Splunk_Audit.Search_Activity",
        "Splunk_Audit.View_Activity",
        "Splunk_Audit.Web_Service_Errors",
    ];

    #[test]
    fn tags_of_the_catalog_select_one_root_each() {
        let cim = Cim::cached();
        let mut seen = 0;
        for model in &cim.models {
            for root in model.roots() {
                // Every root of a model with a field list has tags, but the
                // CIM 4.x `Signatures` root the catalogue keeps for old searches,
                // and the Splunk_Audit roots the CIM manual's tag table does not
                // list: only Modular_Actions has a tag (`modaction`).
                assert!(
                    !root.tags().is_empty()
                        || !root.complete
                        || root.name == "Event_Signatures.Signatures"
                        || UNTAGGED_SPLUNK_AUDIT_ROOTS.contains(&root.name.as_str()),
                    "{}",
                    root.name
                );
                if root.tags().is_empty() {
                    continue;
                }
                seen += 1;
                let named: BTreeSet<String> = root.tags().iter().cloned().collect();
                let (m, r) = cim
                    .dataset_of_tags(&named)
                    .unwrap_or_else(|| panic!("{}", root.name));
                assert_eq!(
                    (m.name.as_str(), r.name.as_str()),
                    (model.name.as_str(), root.name.as_str())
                );
                // A child dataset has no tags.
            }
            for d in &model.datasets {
                if d.lineage().contains('.') {
                    assert!(d.tags().is_empty(), "{}", d.name);
                }
            }
        }
        assert!(seen >= 25, "{seen}");
        assert!(cim.dataset_of_tags(&BTreeSet::new()).is_none());
    }

    #[test]
    fn splunk_audit_is_complete_and_the_other_doc_models_are_not() {
        let cim = Cim::cached();
        let audit = cim.model("Splunk_Audit").unwrap();
        assert!(audit.complete);
        assert_eq!(audit.datasets.len(), 7);
        for name in ["Assets_And_Identities", "Incident_Management"] {
            let model = cim.model(name).unwrap();
            assert!(!model.complete, "{name}");
            assert!(!model.datasets.is_empty(), "{name}");
        }
        assert_eq!(
            cim.model("Assets_And_Identities").unwrap().datasets.len(),
            2
        );
        assert_eq!(cim.model("Incident_Management").unwrap().datasets.len(), 1);
        for name in [
            "Domain_Analysis",
            "Identity_Management",
            "Splunk_CIM_Validation",
            "Threat_Intelligence",
            "UEBA",
        ] {
            let model = cim.model(name).unwrap();
            assert!(!model.complete, "{name}");
            assert!(model.datasets.is_empty(), "{name}");
        }
    }

    #[test]
    fn splunk_audit_field_typo_is_an_error_with_a_suggestion() {
        let src = "| tstats count from datamodel=Splunk_Audit.Search_Activity by Search_Activity.search_typ";
        let found = field_errors(src);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(
            found[0].suggestion.as_deref(),
            Some("Search_Activity.search_type")
        );
    }

    #[test]
    fn splunk_audit_real_fields_are_not_errors() {
        for src in [
            "| tstats count from datamodel=Splunk_Audit by Modular_Actions.action_status",
            "| tstats count from datamodel=Splunk_Audit by View_Activity.view",
            "| tstats count from datamodel=Splunk_Audit by Datamodel_Acceleration.summary_id",
            "| tstats count from datamodel=Splunk_Audit by Scheduler_Activity.savedsearch_name",
            "| tstats count from datamodel=Splunk_Audit by Web_Service_Errors.event_id",
        ] {
            assert!(
                field_errors(src).is_empty(),
                "{src}: {:?}",
                field_errors(src)
            );
        }
    }

    #[test]
    fn splunk_audit_dataset_near_miss_and_child_dataset() {
        let src =
            "| tstats count from datamodel=Splunk_Audit.Search_Activty by Search_Activity.user";
        let found = diags(src, codes::SPL_UNKNOWN_DATAMODEL);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(
            found[0].suggestion.as_deref(),
            Some("Splunk_Audit.Search_Activity")
        );
        let child = "| tstats count from datamodel=Splunk_Audit.Modular_Actions.Modular_Action_Invocations by Modular_Actions.action_status";
        assert!(diags(child, codes::SPL_UNKNOWN_DATAMODEL).is_empty());
        assert!(field_errors(child).is_empty());
        // The child is a dataset of its own: a near miss of it is suggested.
        let typo = "| tstats count from datamodel=Splunk_Audit.Modular_Actions.Modular_Action_Invocation by Modular_Actions.sid";
        let found = diags(typo, codes::SPL_UNKNOWN_DATAMODEL);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(
            found[0].suggestion.as_deref(),
            Some("Splunk_Audit.Modular_Actions.Modular_Action_Invocations")
        );
    }

    #[test]
    fn the_modaction_tag_checks_fields_of_modular_actions() {
        assert_eq!(
            tagged("index=_internal tag=modaction action_staus=success"),
            some("action_staus", "action_status")
        );
        assert!(tagged("index=_internal tag=modaction action_status=success").is_empty());
    }

    #[test]
    fn incomplete_enterprise_security_models_are_never_checked() {
        for src in [
            "| tstats count from datamodel=Incident_Management.Notable_Events by Notable_Events.anything_at_all",
            "| tstats count from datamodel=Assets_And_Identities.All_Asets by All_Assets.anything_at_all",
        ] {
            let found = analyze(src)
                .diagnostics
                .into_iter()
                .filter(|d| {
                    d.code == codes::SPL_UNKNOWN_DATAMODEL
                        || d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD
                })
                .collect::<Vec<_>>();
            assert!(found.is_empty(), "{src}: {found:?}");
        }
    }

    #[test]
    fn a_root_dataset_reads_its_tags_from_the_catalog() {
        let cim = Cim::cached();
        let tags = |name: &str| {
            cim.dataset(name)
                .unwrap_or_else(|| panic!("{name}"))
                .tags()
                .to_vec()
        };
        assert_eq!(tags("Endpoint.Processes"), ["process", "report"]);
        assert_eq!(tags("Authentication"), ["authentication"]);
        // A child dataset has none of its own, nor a model by name only.
        assert!(tags("Authentication.Failed_Authentication").is_empty());
    }

    #[test]
    fn a_dotted_name_splits_into_prefix_datasets_and_field() {
        let cim = Cim::cached();
        let model = cim.model("Change").unwrap();
        let prefixes = [Prefix {
            alias: "All_Changes".to_owned(),
            root: "All_Changes".to_owned(),
            model,
        }];
        let split = |t| split_field(t, &prefixes);
        let s = split("All_Changes.user").unwrap();
        assert_eq!(
            (s.field, s.before_field, s.parent),
            ("user", "All_Changes.", "All_Changes")
        );
        let s = split("All_Changes.Account_Management.src_user").unwrap();
        assert_eq!(s.field, "src_user");
        assert_eq!(s.before_field, "All_Changes.Account_Management.");
        assert_eq!(s.parent, "Account_Management");
        for none in [
            "All_Changes",
            "All_Changes.",
            "All_Changes.Account_Management",
            "All_Changes.nothing.user",
            "Other.user",
            "All_Changes.Account_Management.",
        ] {
            assert!(split(none).is_none(), "{none}");
        }
    }

    #[test]
    fn a_search_without_the_text_tag_equals_has_no_tag_scope() {
        assert!(tags::mentions_tags("tag=a"));
        assert!(tags::mentions_tags("index=x TAG=a"));
        assert!(tags::mentions_tags("index=x | search tag=a"));
        for src in [
            "", "index=x", "tag a", "tag =a", "tag", "ta=g", "tg=a", "=", "ag=",
        ] {
            assert!(!tags::mentions_tags(src), "{src}");
        }
        // The `=` is the first byte after a short text, and the last of the source.
        assert!(tags::mentions_tags("tag="));
        assert!(tags::mentions_tags("a=b tag=c"));
        // After any length of text, and not in other cases of the three letters.
        for pad in 0..20 {
            let spaces = " ".repeat(pad);
            assert!(tags::mentions_tags(&format!("{spaces}tag=x")), "{pad}");
            assert!(tags::mentions_tags(&format!("{spaces}TAG=")), "{pad}");
            assert!(!tags::mentions_tags(&format!("{spaces}tab=x")), "{pad}");
            assert!(!tags::mentions_tags(&format!("{spaces}TaG=")), "{pad}");
            assert!(!tags::mentions_tags(&format!("{spaces}=")), "{pad}");
        }
        // Every search `named_tags` reads a tag from mentions one.
        for src in ["tag=a x=y", "TAG=a", "[search tag=a] tag=b"] {
            assert!(tags::mentions_tags(src), "{src}");
            assert!(!tags::named_tags(src, 0, src.len()).is_empty(), "{src}");
        }
    }

    #[test]
    fn named_tags_reads_the_top_level_terms() {
        let named = |s: &str| {
            tags::named_tags(s, 0, s.len())
                .into_iter()
                .collect::<Vec<_>>()
        };
        assert_eq!(named("tag=a tag=\"B\" x=y"), ["a", "b"]);
        assert_eq!(named("tag=a OR tag=b"), Vec::<String>::new());
        assert_eq!(named("tag=a or tag=b"), Vec::<String>::new());
        assert_eq!(named("NOT tag=a tag=b"), ["b"]);
        assert_eq!(named("(tag=a) tag=b"), ["b"]);
        assert_eq!(named("tag=a (x OR y) tag=b"), ["a", "b"]);
        assert_eq!(named("tag=a* tag=b"), ["b"]);
        assert_eq!(named("tag= tag=b"), ["b"]);
        assert_eq!(named("[search tag=a] tag=b"), ["b"]);
        assert_eq!(named("`m` tag=b"), ["b"]);
        assert_eq!(named("x tag=b y"), ["b"]);
    }
}
