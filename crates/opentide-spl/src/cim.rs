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
    let is_tok = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'.';
    while i < end {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            prev_sig = b'`';
            prev_word_as = false;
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
        let adjacent = if tok_start > start {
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
mod tests;
