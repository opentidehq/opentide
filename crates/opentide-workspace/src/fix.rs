//! `validate --fix`: the safe edits of the findings, applied as text splices
//! (UC-2.3, #818).
//!
//! An edit replaces the text from (`line`, `column`) up to (`end_line`,
//! `end_column`) and keeps every other byte of the file: comments, quoting,
//! key order, indentation and line endings survive. The YAML is never
//! written back from a parsed tree.
//!
//! Each edit is checked before it is kept. The text it replaces, read again
//! now, must still be a safe replacement for the fix's value
//! ([`is_safe_replacement`]), so a value saved over the typo since the
//! finding was made is never overwritten. The file must still parse, and the
//! parsed document must differ from the one before in exactly that value. An
//! edit that fails a check is left out, and its finding stays reported.
//!
//! [`FixPlan::write`] writes each file through [`WriteFs::replace`]: to a
//! temporary file beside it, renamed into place, and only while the file
//! still holds the text the plan was made from.
//!
//! `--fix --dry-run` prints [`FixPlan::diff`]: the `similar` crate's unified
//! diff, `a/<path>` against `b/<path>` with three lines of context, the lines
//! split where YAML breaks them (`\r\n`, `\r`, `\n`). It is the crate's own
//! output, not a copy of difflib's: where a changed line sits next to an
//! identical one, the hunk can show the change against the other copy, and
//! applies to the same file.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::node;
use opentide_schema::tree::{Node, Value};
use opentide_spec::SpliceEdit;
// The specs and lemmas are ghost code, which a normal build erases.
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    applied, apply_edit, covers, cut_from, descending_apart, lemma_applied_is_cut, lemma_cut_len,
    lemma_no_overlap, lemma_outside_kept, shift, splice,
};
use serde::Serialize;
use similar::{Algorithm, TextDiff};
use vstd::prelude::*;

use crate::diagnostic::{Diagnostic, TextEdit};
use crate::fs::{FileSystem, WriteFs};
use crate::validate::annotate::is_safe_replacement;

/// One value a fix replaces: where, which finding, and the text before and
/// after.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixChange {
    /// The file, relative to the workspace (the finding's `path`).
    pub path: String,
    /// The file, as the finding names it.
    pub file_path: PathBuf,
    /// 1-based.
    pub line: usize,
    /// 1-based, code points.
    pub column: usize,
    /// The finding's code.
    pub code: String,
    /// The text replaced.
    pub before: String,
    /// The text written.
    pub after: String,
}

impl Serialize for FixChange {
    /// An entry of `fixed` (`would_fix` under `--dry-run`): `path`, `line`,
    /// `code`, `before`, `after`.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct as _;
        let mut out = serializer.serialize_struct("FixChange", 5)?;
        out.serialize_field("path", &self.path)?;
        out.serialize_field("line", &self.line)?;
        out.serialize_field("code", &self.code)?;
        out.serialize_field("before", &self.before)?;
        out.serialize_field("after", &self.after)?;
        out.end()
    }
}

/// One file a plan changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedFile {
    /// The file, relative to the workspace.
    pub path: String,
    /// Its text as read (a byte order mark included).
    pub before: String,
    /// Its text with the edits applied.
    pub after: String,
}

/// The edits that apply, file by file, with each file's text before and
/// after.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FixPlan {
    /// Every value replaced, sorted by path, line and column.
    pub changes: Vec<FixChange>,
    /// The files, in the order their first finding came.
    pub files: IndexMap<PathBuf, PlannedFile>,
}

impl FixPlan {
    /// How many files change.
    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    /// Whether nothing changes.
    pub fn is_empty(&self) -> bool {
        self.changes.is_empty()
    }

    /// A unified diff of every file, `a/<path>` against `b/<path>`; empty when
    /// nothing changes.
    pub fn diff(&self) -> String {
        let mut out = String::new();
        for file in self.files.values() {
            out.push_str(&unified_diff(&file.path, &file.before, &file.after));
        }
        out
    }

    /// Writes each changed file through `fs`; every byte outside the edits is
    /// written back unchanged. A file that no longer holds the text the plan
    /// was made from, or that cannot be written, is left alone.
    ///
    /// Returns the plan of the files written, and one line per file that was
    /// not (`objects/rules/x.yaml: it changed since it was read; ...`).
    pub fn write(&self, fs: &dyn WriteFs) -> (Self, Vec<String>) {
        let mut written = IndexMap::new();
        let mut failed = Vec::new();
        for (file_path, file) in &self.files {
            match fs.replace(file_path, file.before.as_bytes(), file.after.as_bytes()) {
                Ok(()) => {
                    written.insert(file_path.clone(), file.clone());
                }
                Err(error) => failed.push(format!("{}: {error}", file.path)),
            }
        }
        let changes = self
            .changes
            .iter()
            .filter(|change| written.contains_key(&change.file_path))
            .cloned()
            .collect();
        (
            Self {
                changes,
                files: written,
            },
            failed,
        )
    }
}

/// `before` against `after` as a unified diff with `a/<path>` and `b/<path>`
/// headers and three lines of context (`similar`'s default, Myers, diff and
/// its unified format); empty when they are the same.
pub fn unified_diff(path: &str, before: &str, after: &str) -> String {
    let old = split_keeping_breaks(before);
    let new = split_keeping_breaks(after);
    let diff = TextDiff::configure()
        .algorithm(Algorithm::Myers)
        .newline_terminated(true)
        .diff_slices(&old, &new);
    diff.unified_diff()
        .context_radius(3)
        .missing_newline_hint(true)
        .header(&format!("a/{path}"), &format!("b/{path}"))
        .to_string()
}

/// `text` split where YAML breaks a line (`\r\n`, a lone `\r`, `\n`), each
/// line with its break.
pub fn split_keeping_breaks(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut lines = Vec::new();
    let mut start = 0;
    let mut index = 0;
    while index < bytes.len() {
        let end = match bytes[index] {
            b'\n' => index + 1,
            b'\r' if bytes.get(index + 1) == Some(&b'\n') => index + 2,
            b'\r' => index + 1,
            _ => {
                index += 1;
                continue;
            }
        };
        // Each line ends after an ASCII line break.
        lines.push(crate::cut(text, start, end));
        start = end;
        index = end;
    }
    if start < text.len() {
        lines.push(crate::cut(text, start, text.len()));
    }
    lines
}

/// The byte range of each line's content (without its break), numbered as
/// YAML numbers lines: a text ending in a break has no empty last line.
fn line_spans(text: &str) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let mut start = 0;
    for line in split_keeping_breaks(text) {
        let content = line.trim_end_matches(['\r', '\n']).len();
        spans.push((start, start + content));
        start += line.len();
    }
    if text.is_empty() {
        spans.push((0, 0));
    }
    spans
}

/// The byte offset of 1-based `line` and `column` (in code points); the
/// column may be one past the line's last character.
fn offset(text: &str, spans: &[(usize, usize)], line: usize, column: usize) -> Option<usize> {
    let (start, end) = *spans.get(line.checked_sub(1)?)?;
    // A line's span ends before its ASCII line break.
    let content = crate::cut(text, start, end);
    let column = column.checked_sub(1)?;
    if column == content.chars().count() {
        return Some(end);
    }
    content
        .char_indices()
        .nth(column)
        .map(|(position, _)| start + position)
}

/// `text` with `edit` applied, and the text it replaced; `None` when the
/// edit does not fit the text. The edit may span lines; line breaks outside
/// it are left as they are, so a CRLF file keeps its endings.
#[cfg(test)]
fn apply(text: &str, edit: &TextEdit) -> Option<(String, String)> {
    let spans = line_spans(text);
    let (start, end) = byte_range(text, &spans, edit)?;
    let spliced = Splicer::new(text.as_bytes()).replace(start, end, edit.replacement.as_bytes())?;
    let updated = String::from_utf8(spliced.into_text()).ok()?;
    Some((updated, crate::cut(text, start, end).to_owned()))
}

verus! {

/// The text of one file being fixed, and the edits kept so far: each edit
/// ends at or before the start of the one kept before it, so the edits go in
/// right to left and an edit never moves the bytes another one targets
/// (#2619).
///
/// Proved: the text is always the original with the kept edits applied one
/// by one (`applied`); the kept edits are pairwise apart (`descending_apart`:
/// spans that only touch are not overlapping); the text is the original cut
/// at all the edits at once (`cut_from`); and every byte outside every edit
/// is in it, in order, moved by the growth of the edits before it.
pub(crate) struct Splicer {
    /// The text with the kept edits applied.
    text: Vec<u8>,
    /// Where the last kept edit starts, the end of the text before any: the
    /// next edit must end at or before it.
    limit: usize,
    /// The file as read.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "ghost: only the proofs read it")
    )]
    original: Ghost<Seq<u8>>,
    /// The kept edits, in the order they were applied: right to left.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "ghost: only the proofs read it")
    )]
    kept: Ghost<Seq<SpliceEdit<u8>>>,
}

impl Splicer {
    /// The text is the original with the kept edits applied, and every kept
    /// edit lies in the original, ends where the edit before it starts or
    /// earlier, and leaves the text left of the last one as it was.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& descending_apart(self.kept@)
        &&& forall|i: int|
            0 <= i < self.kept@.len() ==> (#[trigger] self.kept@[i]).end <= self.original@.len()
        &&& self.text@ == applied(self.original@, self.kept@)
        &&& self.limit as int == (if self.kept@.len() == 0 {
            self.original@.len() as int
        } else {
            self.kept@.last().start
        })
        &&& self.limit <= self.text@.len()
        &&& self.limit <= self.original@.len()
        &&& self.text@.take(self.limit as int) == self.original@.take(self.limit as int)
    }

    /// The file as it was read.
    pub closed spec fn original(self) -> Seq<u8> {
        self.original@
    }

    /// The edits kept, in the order they were applied.
    pub closed spec fn kept(self) -> Seq<SpliceEdit<u8>> {
        self.kept@
    }

    /// The text now.
    pub closed spec fn view(self) -> Seq<u8> {
        self.text@
    }

    /// Where the next edit must end by: where the last kept one starts.
    pub closed spec fn limit(self) -> int {
        self.limit as int
    }

    /// A splicer of `original`, with no edit kept.
    pub fn new(original: &[u8]) -> (r: Self)
        ensures
            r.original() == original@,
            r.kept() == Seq::<SpliceEdit<u8>>::empty(),
            r@ == original@,
            r.limit() == original@.len(),
    {
        let mut text: Vec<u8> = Vec::with_capacity(original.len());
        text.extend_from_slice(original);
        proof {
            assert(text@ =~= original@);
            assert(original@.take(original@.len() as int) =~= original@);
            assert(applied(original@, Seq::<SpliceEdit<u8>>::empty()) == original@);
        }
        Self {
            text,
            limit: original.len(),
            original: Ghost(original@),
            kept: Ghost(Seq::empty()),
        }
    }

    /// The text now: the original with the kept edits applied one by one,
    /// which is the original cut at all of them at once, with every byte
    /// outside them kept.
    pub fn text(&self) -> (r: &[u8])
        ensures
            r@ == self@,
            self@ == cut_from(self.original(), self.kept(), 0),
    {
        proof {
            use_type_invariant(self);
            let es = self.kept@;
            let t = self.original@;
            assert(t.take(0) =~= Seq::<u8>::empty());
            lemma_applied_is_cut(t, es, 0);
            assert(Seq::<u8>::empty() + cut_from(t, es, 0) =~= cut_from(t, es, 0));
        }
        self.text.as_slice()
    }

    /// The text now, given up: no copy (`plan_file`'s last step).
    pub fn into_text(self) -> (r: Vec<u8>)
        ensures
            r@ == self@,
            r@ == cut_from(self.original(), self.kept(), 0),
    {
        proof {
            use_type_invariant(&self);
            let es = self.kept@;
            let t = self.original@;
            assert(t.take(0) =~= Seq::<u8>::empty());
            lemma_applied_is_cut(t, es, 0);
            assert(Seq::<u8>::empty() + cut_from(t, es, 0) =~= cut_from(t, es, 0));
        }
        self.text
    }

    /// The text with `start..end` replaced by `insert`, kept as an edit;
    /// `None`, and nothing kept, when the edit is empty or inside out, or
    /// ends past where the last kept edit starts (it overlaps that edit, or
    /// is a left of an edit to its right that would move it).
    pub fn replace(&self, start: usize, end: usize, insert: &[u8]) -> (r: Option<Self>)
        ensures
            (r is Some) == (start < end && end <= self.limit()),
            r is Some ==> r->Some_0.original() == self.original(),
            r is Some ==> r->Some_0.kept() == self.kept().push(
                SpliceEdit { start: start as int, end: end as int, insert: insert@ },
            ),
            r is Some ==> r->Some_0@ == splice(self@, start as int, end as int, insert@),
            r is Some ==> r->Some_0.limit() == start,
    {
        proof {
            use_type_invariant(self);
        }
        if start >= end || end > self.limit {
            return None;
        }
        let whole = self.text.as_slice();
        let mut text: Vec<u8> = Vec::new();
        text.extend_from_slice(&whole[..start]);
        text.extend_from_slice(insert);
        text.extend_from_slice(&whole[end..]);
        let ghost edit = SpliceEdit { start: start as int, end: end as int, insert: insert@ };
        let ghost kept = self.kept@.push(edit);
        proof {
            let old = self.kept@;
            let t = self.original@;
            assert(text@ =~= splice(self.text@, start as int, end as int, insert@));
            // `kept` stays right to left and apart.
            assert(kept.drop_last() =~= old);
            assert(kept.last() == edit);
            assert forall|i: int| 0 <= i < kept.len() implies 0 <= (#[trigger] kept[i]).start
                <= kept[i].end by {
                if i < old.len() {
                    assert(kept[i] == old[i]);
                }
            }
            assert forall|i: int| 0 <= i < kept.len() - 1 implies (#[trigger] kept[i + 1]).end
                <= kept[i].start by {
                if i + 1 < old.len() {
                    assert(kept[i] == old[i] && kept[i + 1] == old[i + 1]);
                } else {
                    assert(kept[i + 1] == edit);
                    assert(kept[i] == old[old.len() - 1]);
                }
            }
            assert forall|i: int| 0 <= i < kept.len() implies (#[trigger] kept[i]).end
                <= t.len() by {
                if i < old.len() {
                    assert(kept[i] == old[i]);
                }
            }
            assert(applied(t, kept) == apply_edit(applied(t, old), edit));
            assert(text@.take(start as int) =~= self.text@.take(start as int));
            assert(self.text@.take(start as int) =~= self.text@.take(self.limit as int).take(
                start as int,
            ));
            assert(t.take(start as int) =~= t.take(self.limit as int).take(start as int));
        }
        Some(
            Self {
                text,
                limit: start,
                original: Ghost(self.original@),
                kept: Ghost(kept),
            },
        )
    }
}

/// Every byte of the original outside every kept edit is in the text: at
/// its own place, moved by the growth of the edits that end at or before it.
pub(crate) proof fn lemma_outside_bytes_kept(tracked s: &Splicer, p: int)
    requires
        0 <= p < s.original().len(),
        forall|i: int| 0 <= i < s.kept().len() ==> !covers(#[trigger] s.kept()[i], p),
    ensures
        0 <= p + shift(s.kept(), p) < s@.len(),
        s@[p + shift(s.kept(), p)] == s.original()[p],
{
    use_type_invariant(s);
    let es = s.kept();
    let t = s.original();
    assert(t.take(0) =~= Seq::<u8>::empty());
    lemma_applied_is_cut(t, es, 0);
    assert(s@ == cut_from(t, es, 0)) by {
        assert(Seq::<u8>::empty() + cut_from(t, es, 0) =~= cut_from(t, es, 0));
    }
    lemma_cut_len(t, es, 0);
    lemma_outside_kept(t, es, 0, p);
}

/// The kept edits never overlap, and ones that only touch are not
/// overlapping: no byte is in two of them.
pub(crate) proof fn lemma_kept_never_overlap(tracked s: &Splicer, i: int, j: int, p: int)
    requires
        0 <= i < j < s.kept().len(),
    ensures
        !(covers(s.kept()[i], p) && covers(s.kept()[j], p)),
{
    use_type_invariant(s);
    lemma_no_overlap(s.kept(), i, j, p);
}

} // verus!

/// `edit`'s byte range in `text` (`spans` its [`line_spans`]), `None` when
/// the edit does not fit the text. The byte offset of its start is
/// before the one of its end.
fn byte_range(text: &str, spans: &[(usize, usize)], edit: &TextEdit) -> Option<(usize, usize)> {
    let start = offset(text, spans, edit.line, edit.column)?;
    let end = offset(text, spans, edit.end_line, edit.end_column)?;
    (start < end).then_some((start, end))
}

/// The edits `--fix` may apply for `diagnostic`: none unless its fix is safe
/// and it names a file.
pub fn safe_edits(diagnostic: &Diagnostic) -> &[TextEdit] {
    match (&diagnostic.fix, &diagnostic.file_path) {
        (Some(fix), Some(_)) if fix.safe => &fix.edits,
        _ => &[],
    }
}

/// Reads each file with a safe fix once (through `fs`) and works out which
/// edits apply. Nothing is written: [`FixPlan::write`] does that. Two
/// findings with the same edit apply it once; an edit that overlaps one
/// already kept is left out.
pub fn plan<'a>(
    fs: &dyn FileSystem,
    diagnostics: impl IntoIterator<Item = &'a Diagnostic>,
) -> FixPlan {
    let mut by_file: IndexMap<PathBuf, Vec<(&TextEdit, &Diagnostic)>> = IndexMap::new();
    for diagnostic in diagnostics {
        let Some(file) = &diagnostic.file_path else {
            continue;
        };
        for edit in safe_edits(diagnostic) {
            by_file
                .entry(file.clone())
                .or_default()
                .push((edit, diagnostic));
        }
    }
    let mut plan = FixPlan::default();
    for (file_path, edits) in by_file {
        if let Some((file, kept)) = plan_file(fs, &file_path, &edits) {
            plan.files.insert(file_path, file);
            plan.changes.extend(kept);
        }
    }
    plan.changes.sort_by(|a, b| {
        (a.path.as_str(), a.line, a.column).cmp(&(b.path.as_str(), b.line, b.column))
    });
    plan
}

fn plan_file(
    fs: &dyn FileSystem,
    file_path: &Path,
    edits: &[(&TextEdit, &Diagnostic)],
) -> Option<(PlannedFile, Vec<FixChange>)> {
    let original = String::from_utf8(fs.read(file_path).ok()?).ok()?;
    // Positions count from after a byte order mark, as the parser counts them.
    let (bom, body) = match original.strip_prefix('\u{feff}') {
        Some(rest) => ("\u{feff}", rest),
        None => ("", original.as_str()),
    };
    let mut document = node::load(body).ok()?;
    let mut seen: HashSet<&TextEdit> = HashSet::new();
    let mut ordered: Vec<(&TextEdit, &Diagnostic)> = edits
        .iter()
        .filter(|(edit, _)| seen.insert(edit))
        .copied()
        .collect();
    // Right to left, so an edit never moves the columns of one still to apply.
    ordered.sort_by_key(|(edit, _)| std::cmp::Reverse((edit.line, edit.column)));
    // Every edit is placed in the file as read: the edits go in right to left,
    // so the text left of the last one kept is the text as read ([`Splicer`]).
    let spans = line_spans(body);
    let mut splicer = Splicer::new(body.as_bytes());
    let mut kept = Vec::new();
    for (edit, diagnostic) in ordered {
        let Some((start, end)) = byte_range(body, &spans, edit) else {
            continue;
        };
        // An edit that overlaps one already kept is left out.
        let Some(next) = splicer.replace(start, end, edit.replacement.as_bytes()) else {
            continue;
        };
        // `byte_range` reads both from `char_indices` or a line's end.
        let before = crate::cut(body, start, end).to_owned();
        // The file may have been saved since the finding was made: replace
        // only a value this fix is still a safe replacement for.
        if !is_safe_replacement(&diagnostic.code, &before, &edit.replacement) {
            continue;
        }
        let Ok(updated) = std::str::from_utf8(next.text()) else {
            continue;
        };
        let Ok(new_document) = node::load(updated) else {
            continue;
        };
        if !only_change(
            document.root_node(),
            new_document.root_node(),
            &before,
            &edit.replacement,
        ) {
            continue;
        }
        splicer = next;
        document = new_document;
        kept.push(FixChange {
            path: diagnostic
                .path
                .clone()
                .unwrap_or_else(|| file_path.to_string_lossy().replace('\\', "/")),
            file_path: file_path.to_path_buf(),
            line: edit.line,
            column: edit.column,
            code: diagnostic.code.clone(),
            before,
            after: edit.replacement.clone(),
        });
    }
    let text = String::from_utf8(splicer.into_text()).ok()?;
    let first = kept.first()?;
    let file = PlannedFile {
        path: first.path.clone(),
        after: if bom.is_empty() {
            text
        } else {
            format!("{bom}{text}")
        },
        before: original,
    };
    Some((file, kept))
}

/// Whether `after` is `before` with exactly one string `old` replaced by
/// `new`. `old` and `new` are the text as written: a plain scalar written over
/// several lines reads back with its line breaks folded into spaces.
fn only_change(before: Option<Node<'_>>, after: Option<Node<'_>>, old: &str, new: &str) -> bool {
    let old = [old.to_owned(), folded(old)];
    let new = [new.to_owned(), folded(new)];
    changed_scalars(before, after, &old, &new) == Some(1)
}

/// `text` as YAML folds a plain scalar's lines: each trimmed, joined by a
/// space; `\n`, `\r\n` and a lone `\r` all break a line.
fn folded(text: &str) -> String {
    opentide_core::text::universal_newlines(text)
        .split('\n')
        .map(str::trim)
        .collect::<Vec<_>>()
        .join(" ")
}

/// How many strings changed from `old` to `new`; `None` on any other
/// difference.
fn changed_scalars(
    before: Option<Node<'_>>,
    after: Option<Node<'_>>,
    old: &[String; 2],
    new: &[String; 2],
) -> Option<usize> {
    let (before, after) = match (before, after) {
        (None, None) => return Some(0),
        (Some(before), Some(after)) => (before, after),
        _ => return None,
    };
    match (before.value(), after.value()) {
        (Value::Map(a), Value::Map(b)) => {
            if a.len() != b.len() || a.iter().zip(b).any(|(x, y)| x.key.value() != y.key.value()) {
                return None;
            }
            a.iter().zip(b).try_fold(0, |total, (x, y)| {
                Some(total + changed_scalars(Some(x.value), Some(y.value), old, new)?)
            })
        }
        (Value::Seq(a), Value::Seq(b)) => {
            if a.len() != b.len() {
                return None;
            }
            a.iter().zip(b).try_fold(0, |total, (x, y)| {
                Some(total + changed_scalars(Some(x), Some(y), old, new)?)
            })
        }
        (a, b) if a == b => Some(0),
        (Value::Str(a), Value::Str(b))
            if old.iter().any(|o| o == a) && new.iter().any(|n| n == b) =>
        {
            Some(1)
        }
        _ => None,
    }
}

/// What `validate --fix` (or `--fix --dry-run`) did.
#[derive(Debug)]
pub struct FixRun {
    /// The validation the result reports: after the fixes were written, or
    /// the one that found them under `--dry-run`.
    pub validation: crate::validate::Validation,
    /// The values replaced (`fixed`), or that would be (`would_fix`).
    pub changes: Vec<FixChange>,
    /// The files written, or that would be.
    pub files: usize,
    /// `--dry-run`'s unified diff (`diff`); `None` when the fixes were
    /// written.
    pub diff: Option<String>,
    /// One line per file not written (`<path>: <why>`); the CLI warns
    /// `Could not write the fix to <line>`.
    pub unwritten: Vec<String>,
    /// How many planned fixes those files held.
    pub unwritten_fixes: usize,
}

impl crate::Workspace {
    /// `validate --fix`: validates, applies every safe fix through `writer`,
    /// reloads the files it wrote and validates again. With `dry_run`
    /// nothing is written: the result is the first validation, with the
    /// diff of what would change.
    ///
    /// # Errors
    ///
    /// The configuration no longer resolves when the written files are
    /// reloaded.
    pub fn validate_fix(
        &mut self,
        writer: &dyn WriteFs,
        options: &crate::validate::Options<'_>,
        dry_run: bool,
    ) -> Result<FixRun, crate::OpenError> {
        let validation = self.validate(options);
        let planned = plan(
            self.fs().as_ref(),
            validation
                .report
                .issues
                .iter()
                .chain(&validation.report.warnings),
        );
        if dry_run {
            return Ok(FixRun {
                diff: Some(planned.diff()),
                files: planned.file_count(),
                changes: planned.changes,
                validation,
                unwritten: Vec::new(),
                unwritten_fixes: 0,
            });
        }
        if planned.is_empty() {
            return Ok(FixRun {
                validation,
                changes: Vec::new(),
                files: 0,
                diff: None,
                unwritten: Vec::new(),
                unwritten_fixes: 0,
            });
        }
        let (written, unwritten) = planned.write(writer);
        let changes: Vec<crate::Change> = written
            .files
            .keys()
            .map(|path| crate::Change::changed(path.clone()))
            .collect();
        self.invalidate(&changes)?;
        let validation = self.validate(options);
        Ok(FixRun {
            validation,
            unwritten_fixes: planned.changes.len() - written.changes.len(),
            files: written.file_count(),
            changes: written.changes,
            diff: None,
            unwritten,
        })
    }
}

/// `opentide validate --fix` with the scope of the run that found the fixes
/// (`fix_command`), quoted as a shell reads it.
pub fn fix_command(
    check: Option<&str>,
    queries: Option<&str>,
    selection: &crate::validate::Selection,
) -> String {
    validate_command(&["--fix"], check, queries, selection)
}

/// `opentide validate` again with the scope of a run (`--check`, `--queries`,
/// `--file`, `--uuid`, `--type`), after the `flags` that decide how it
/// judges (`--fix`, `--strict`, `--allow-empty`), quoted as a shell reads it.
pub fn validate_command(
    flags: &[&str],
    check: Option<&str>,
    queries: Option<&str>,
    selection: &crate::validate::Selection,
) -> String {
    let mut words: Vec<&str> = vec!["opentide", "validate"];
    words.extend(flags);
    if let Some(check) = check {
        words.extend(["--check", check]);
    }
    if let Some(queries) = queries {
        words.extend(["--queries", queries]);
    }
    for (flag, values) in [
        ("--file", &selection.files),
        ("--uuid", &selection.uuids),
        ("--type", &selection.types),
    ] {
        for value in values {
            words.extend([flag, value.as_str()]);
        }
    }
    opentide_core::text::shell_line(words)
}

/// `apply 1 safe fix`, `apply 3 safe fixes`.
pub fn apply_reason(count: usize) -> String {
    if count == 1 {
        "apply 1 safe fix".to_owned()
    } else {
        format!("apply {count} safe fixes")
    }
}

/// `Fixed 3 values in 2 files`, `Would fix 1 value in 1 file`, `No safe fix
/// to apply`; `unwritten` counts the fixes whose file could not be written.
pub fn fix_phrase(count: usize, files: usize, dry_run: bool, unwritten: usize) -> String {
    let failed = if unwritten == 1 {
        format!("could not write {unwritten} fix")
    } else {
        format!("could not write {unwritten} fixes")
    };
    if count == 0 {
        if unwritten > 0 {
            let mut chars = failed.chars();
            return chars.next().map_or_else(String::new, |first| {
                first.to_uppercase().collect::<String>() + chars.as_str()
            });
        }
        return "No safe fix to apply".to_owned();
    }
    let verb = if dry_run { "Would fix" } else { "Fixed" };
    let done = format!(
        "{verb} {} in {}",
        plural(count, "value"),
        plural(files, "file")
    );
    if unwritten > 0 {
        format!("{done} · {failed}")
    } else {
        done
    }
}

/// `1 value`, `2 values`.
pub fn plural(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("{count} {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::Fix;
    use crate::fs::MemoryFs;

    fn edit(line: usize, column: usize, end_column: usize, replacement: &str) -> TextEdit {
        TextEdit {
            line,
            column,
            end_line: line,
            end_column,
            replacement: replacement.to_owned(),
        }
    }

    fn finding(file: &str, safe: bool, edits: Vec<TextEdit>) -> Diagnostic {
        let mut diagnostic = Diagnostic::error("vocab_unknown", "m").file(file);
        diagnostic.path = Some(file.trim_start_matches("/w/").to_owned());
        diagnostic.fix = Some(Fix { safe, edits });
        diagnostic
    }

    /// An edit whose start is not before its end has no byte range: `byte_range` says so itself,
    /// without leaning on the splicer's own refusal of an empty range.
    #[test]
    fn a_range_is_a_byte_range_only_when_it_starts_before_it_ends() {
        let text = "a: b\nc: d\n";
        let spans = line_spans(text);
        assert_eq!(byte_range(text, &spans, &edit(1, 3, 4, "x")), Some((2, 3)));
        assert_eq!(byte_range(text, &spans, &edit(1, 3, 3, "x")), None);
        assert_eq!(byte_range(text, &spans, &edit(1, 4, 3, "x")), None);
        // Across lines, and an empty range at a line's end.
        let across = TextEdit {
            line: 1,
            column: 4,
            end_line: 2,
            end_column: 1,
            replacement: String::new(),
        };
        assert_eq!(byte_range(text, &spans, &across), Some((3, 5)));
        assert_eq!(byte_range(text, &spans, &edit(1, 5, 5, "x")), None);
    }

    #[test]
    fn lines_split_where_yaml_breaks_them() {
        assert_eq!(
            split_keeping_breaks("a\r\nb\rc\nd"),
            ["a\r\n", "b\r", "c\n", "d"]
        );
        assert!(split_keeping_breaks("").is_empty());
        // U+2028 and U+0085 stay inside a line, as YAML keeps them.
        assert_eq!(
            split_keeping_breaks("a\u{2028}b\u{85}\n"),
            ["a\u{2028}b\u{85}\n"]
        );
    }

    #[test]
    fn an_edit_replaces_its_span_by_code_points_and_keeps_crlf() {
        let text = "é: high\r\nb: x\r\n";
        let (updated, before) = apply(text, &edit(1, 4, 8, "High")).unwrap();
        assert_eq!(before, "high");
        assert_eq!(updated, "é: High\r\nb: x\r\n");
        // At the end of a line, and past it.
        assert_eq!(apply("a: b", &edit(1, 4, 5, "c")).unwrap().0, "a: c");
        assert!(apply("a: b", &edit(1, 4, 7, "c")).is_none());
        assert!(apply("a: b", &edit(2, 1, 2, "c")).is_none());
        assert!(apply("a: b", &edit(1, 3, 3, "c")).is_none());
        assert!(apply("a: b", &edit(1, 0, 2, "c")).is_none());
        // Across lines.
        let across = TextEdit {
            line: 1,
            column: 4,
            end_line: 2,
            end_column: 3,
            replacement: "z".to_owned(),
        };
        assert_eq!(
            apply("a: b\nc d\n", &across).unwrap(),
            ("a: zd\n".to_owned(), "b\nc ".to_owned())
        );
    }

    #[test]
    fn a_safe_fix_is_planned_and_an_unsafe_one_is_not() {
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "tlp: AMBER\nseverity: high # keep\n");
        let findings = [
            finding("/w/r.yaml", true, vec![edit(2, 11, 15, "High")]),
            finding("/w/r.yaml", false, vec![edit(1, 6, 11, "amber")]),
        ];
        let plan = plan(&fs, &findings);
        assert_eq!(plan.changes.len(), 1);
        assert_eq!(plan.changes[0].before, "high");
        assert_eq!(plan.changes[0].after, "High");
        assert_eq!(
            plan.files[Path::new("/w/r.yaml")].after,
            "tlp: AMBER\nseverity: High # keep\n"
        );
        assert_eq!(
            serde_json::to_string(&plan.changes[0]).unwrap(),
            r#"{"path":"r.yaml","line":2,"code":"vocab_unknown","before":"high","after":"High"}"#
        );
    }

    #[test]
    fn edits_apply_right_to_left_once_and_never_overlap() {
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "a: [high, low]\n");
        let high = edit(1, 5, 9, "High");
        let findings = [
            finding("/w/r.yaml", true, vec![high.clone()]),
            finding("/w/r.yaml", true, vec![high]),
            finding("/w/r.yaml", true, vec![edit(1, 11, 14, "Low")]),
            // Overlaps the `low` edit, which applies first (right to left).
            finding("/w/r.yaml", true, vec![edit(1, 12, 14, "OW")]),
        ];
        let plan = plan(&fs, &findings);
        assert_eq!(plan.files[Path::new("/w/r.yaml")].after, "a: [High, Low]\n");
        assert_eq!(plan.changes.len(), 2);
        assert_eq!(plan.changes[0].column, 5);
    }

    #[test]
    fn a_fix_that_changes_the_length_never_moves_the_next_one_on_its_line() {
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "a: [high-x, low]\n");
        // `high-x` -> `HighX` is one character shorter. Applied left to
        // right, it would move `low` one column to the left, the re-check
        // would read `ow]` at the recorded span and the second fix would be
        // dropped.
        let findings = [
            finding("/w/r.yaml", true, vec![edit(1, 5, 11, "HighX")]),
            finding("/w/r.yaml", true, vec![edit(1, 13, 16, "Low")]),
        ];
        let plan = plan(&fs, &findings);
        assert_eq!(
            plan.files[Path::new("/w/r.yaml")].after,
            "a: [HighX, Low]\n"
        );
        assert_eq!(plan.changes.len(), 2);
        let changes: Vec<(usize, &str, &str)> = plan
            .changes
            .iter()
            .map(|change| (change.line, change.before.as_str(), change.after.as_str()))
            .collect();
        assert!(changes.contains(&(1, "high-x", "HighX")));
        assert!(changes.contains(&(1, "low", "Low")));
    }

    #[test]
    fn a_value_saved_since_the_finding_is_not_overwritten() {
        let fs = MemoryFs::new();
        // The finding was made on `high`; the file now holds `medium`.
        fs.write("/w/r.yaml", "severity: medium\n");
        let plan = plan(
            &fs,
            &[finding("/w/r.yaml", true, vec![edit(1, 11, 15, "High")])],
        );
        assert!(plan.is_empty());
    }

    #[test]
    fn an_edit_that_breaks_the_yaml_or_changes_more_is_left_out() {
        let fs = MemoryFs::new();
        fs.write("/w/a.yaml", "a: x_y\n");
        // `x_y` and `x: y` fold the same, but the result is a mapping.
        let plan_a = plan(
            &fs,
            &[finding("/w/a.yaml", true, vec![edit(1, 4, 7, "x: y")])],
        );
        assert!(plan_a.is_empty());
        fs.write("/w/b.yaml", "a: x-y\n");
        let plan_b = plan(
            &fs,
            &[finding("/w/b.yaml", true, vec![edit(1, 4, 7, "[x y")])],
        );
        assert!(plan_b.is_empty());
    }

    #[test]
    fn the_diff_is_unified_with_three_lines_of_context() {
        let before = "a\nb\nc\nd\nseverity: high\ne\nf\ng\nh\n";
        let after = before.replace("high", "High");
        assert_eq!(
            unified_diff("r.yaml", before, &after),
            "--- a/r.yaml\n+++ b/r.yaml\n@@ -2,7 +2,7 @@\n b\n c\n d\n-severity: high\n+severity: High\n e\n f\n g\n"
        );
        assert_eq!(unified_diff("r.yaml", before, before), "");
    }

    #[test]
    fn the_diff_marks_a_missing_last_line_break() {
        assert_eq!(
            unified_diff("r.yaml", "a: high", "a: High"),
            "--- a/r.yaml\n+++ b/r.yaml\n@@ -1 +1 @@\n-a: high\n\\ No newline at end of file\n+a: High\n\\ No newline at end of file\n"
        );
        // An unchanged last line without its break is context.
        assert_eq!(
            unified_diff("r.yaml", "a: high\nb: c", "a: High\nb: c"),
            "--- a/r.yaml\n+++ b/r.yaml\n@@ -1,2 +1,2 @@\n-a: high\n+a: High\n b: c\n\\ No newline at end of file\n"
        );
        // A lone CR ends a line.
        assert_eq!(
            unified_diff("r.yaml", "a: high\rb: c\r", "a: High\rb: c\r"),
            "--- a/r.yaml\n+++ b/r.yaml\n@@ -1,2 +1,2 @@\n-a: high\r+a: High\r b: c\r"
        );
    }

    #[test]
    fn a_byte_order_mark_is_kept_and_not_counted() {
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "\u{feff}severity: high\n");
        let plan = plan(
            &fs,
            &[finding("/w/r.yaml", true, vec![edit(1, 11, 15, "High")])],
        );
        assert_eq!(
            plan.files[Path::new("/w/r.yaml")].after,
            "\u{feff}severity: High\n"
        );
    }

    #[test]
    fn a_file_that_changed_after_it_was_read_is_not_written() {
        let fs = MemoryFs::new();
        fs.write("/w/a.yaml", "severity: high\n");
        fs.write("/w/b.yaml", "severity: low\n");
        let findings = [
            finding("/w/a.yaml", true, vec![edit(1, 11, 15, "High")]),
            finding("/w/b.yaml", true, vec![edit(1, 11, 14, "Low")]),
        ];
        let plan = plan(&fs, &findings);
        assert_eq!(plan.file_count(), 2);
        // Saved by someone else between the plan and the write.
        fs.write("/w/b.yaml", "severity: lowest\n");
        let (written, failed) = plan.write(&fs);
        assert_eq!(written.changes.len(), 1);
        assert_eq!(written.changes[0].path, "a.yaml");
        assert_eq!(
            failed,
            ["b.yaml: it changed since it was read; run opentide validate --fix again"]
        );
        assert_eq!(
            fs.read(Path::new("/w/a.yaml")).unwrap(),
            b"severity: High\n"
        );
        assert_eq!(
            fs.read(Path::new("/w/b.yaml")).unwrap(),
            b"severity: lowest\n"
        );
        assert_eq!(
            fix_phrase(written.changes.len(), written.file_count(), false, 1),
            "Fixed 1 value in 1 file · could not write 1 fix"
        );
    }

    #[test]
    fn the_rerun_command_keeps_the_scope_and_drops_fix() {
        let selection = crate::validate::Selection {
            files: vec!["objects/rules/my rule.yaml".to_owned()],
            types: vec!["rule".to_owned()],
            ..crate::validate::Selection::default()
        };
        assert_eq!(
            validate_command(&[], Some("schema"), None, &selection),
            "opentide validate --check schema --file 'objects/rules/my rule.yaml' --type rule"
        );
        assert_eq!(
            validate_command(&[], None, None, &crate::validate::Selection::default()),
            "opentide validate"
        );
        assert_eq!(
            validate_command(
                &["--strict", "--allow-empty"],
                None,
                None,
                &crate::validate::Selection::default()
            ),
            "opentide validate --strict --allow-empty"
        );
    }

    #[test]
    fn the_fix_command_keeps_the_scope_quoted() {
        let selection = crate::validate::Selection {
            files: vec!["objects/rules/my rule.yaml".to_owned()],
            uuids: vec!["u".to_owned()],
            types: vec!["rule".to_owned()],
        };
        assert_eq!(
            fix_command(Some("schema"), Some("warn"), &selection),
            "opentide validate --fix --check schema --queries warn --file 'objects/rules/my rule.yaml' --uuid u --type rule"
        );
        assert_eq!(
            fix_command(None, None, &crate::validate::Selection::default()),
            "opentide validate --fix"
        );
        // A value no shell can carry (a NUL, from an MCP call) is shown, not
        // dropped with the rest of the command (#1957).
        let selection = crate::validate::Selection {
            files: vec!["é 😀.yaml".to_owned(), "a\0b.yaml".to_owned()],
            ..crate::validate::Selection::default()
        };
        assert_eq!(
            fix_command(None, None, &selection),
            "opentide validate --fix --file 'é 😀.yaml' --file \"a\\0b.yaml\""
        );
        assert_eq!(apply_reason(1), "apply 1 safe fix");
        assert_eq!(apply_reason(2), "apply 2 safe fixes");
    }

    #[test]
    fn the_phrase_counts_values_files_and_failures() {
        assert_eq!(fix_phrase(0, 0, false, 0), "No safe fix to apply");
        assert_eq!(fix_phrase(0, 0, false, 2), "Could not write 2 fixes");
        assert_eq!(fix_phrase(3, 2, false, 0), "Fixed 3 values in 2 files");
        assert_eq!(fix_phrase(1, 1, true, 0), "Would fix 1 value in 1 file");
    }

    #[test]
    fn an_edit_on_multi_byte_text_replaces_whole_characters() {
        let text = "é😀x\r\n😀é\n";
        assert_eq!(
            apply(text, &edit(1, 2, 3, "ab")),
            Some(("éabx\r\n😀é\n".to_owned(), "😀".to_owned()))
        );
        assert_eq!(
            apply(text, &edit(2, 2, 3, "")),
            Some(("é😀x\r\n😀\n".to_owned(), "é".to_owned()))
        );
        assert_eq!(apply(text, &edit(1, 3, 2, "")), None);
        assert_eq!(apply(text, &edit(1, 1, 9, "")), None);
        for column in 1..=4 {
            for end in column..=5 {
                let _ = apply(text, &edit(1, column, end, "é"));
                let _ = apply(text, &edit(2, column, end, "😀"));
            }
        }
    }

    /// Whether the splicer keeps both of two edits of `text`, right to left:
    /// the left one is kept unless it overlaps the right one.
    fn keeps_both(text: &str, a: &TextEdit, b: &TextEdit) -> bool {
        let spans = line_spans(text);
        let mut ranges: Vec<((usize, usize), &TextEdit)> = [a, b]
            .into_iter()
            .map(|e| (byte_range(text, &spans, e).unwrap(), e))
            .collect();
        ranges.sort_by_key(|((start, _), _)| std::cmp::Reverse(*start));
        let mut splicer = Splicer::new(text.as_bytes());
        let mut kept = 0;
        for ((start, end), e) in ranges {
            if let Some(next) = splicer.replace(start, end, e.replacement.as_bytes()) {
                splicer = next;
                kept += 1;
            }
        }
        kept == 2
    }

    #[test]
    fn spans_that_only_touch_do_not_overlap() {
        // #1614: spans are half open, each way round.
        let text = "0123456789abcdef\nxyz\n";
        for (a, b, expected) in [
            (edit(1, 5, 9, ""), edit(1, 9, 12, ""), false),
            (edit(1, 5, 9, ""), edit(1, 8, 12, ""), true),
            (edit(1, 5, 9, ""), edit(1, 5, 9, ""), true),
            (edit(1, 5, 9, ""), edit(1, 6, 7, ""), true),
            (edit(1, 5, 9, ""), edit(2, 1, 3, ""), false),
        ] {
            assert_eq!(!keeps_both(text, &a, &b), expected, "{a:?} {b:?}");
            assert_eq!(!keeps_both(text, &b, &a), expected, "{b:?} {a:?}");
        }
    }

    #[test]
    fn a_replacement_that_joins_lines_does_not_move_an_edit_to_its_left() {
        // The right edit starts a line and writes a line break; the left edit
        // ends where it starts, after a lone `\r`. Placed in the file as read,
        // each edit is where its finding said, whatever the others wrote.
        let text = "a: x\rb: y\n";
        let left = TextEdit::new(1, 4, 2, 1, "Q");
        let right = TextEdit::new(2, 1, 2, 2, "\nZ");
        let spans = line_spans(text);
        let (rs, re) = byte_range(text, &spans, &right).unwrap();
        let (ls, le) = byte_range(text, &spans, &left).unwrap();
        let splicer = Splicer::new(text.as_bytes())
            .replace(rs, re, right.replacement.as_bytes())
            .unwrap()
            .replace(ls, le, left.replacement.as_bytes())
            .unwrap();
        assert_eq!(splicer.text(), b"a: Q\nZ: y\n");
    }

    #[test]
    fn a_plan_places_every_edit_in_the_file_as_read() {
        // #2619: the edits go in right to left, each placed at its finding's
        // position in the file as read, whatever the edits to its right
        // wrote; line breaks outside the edits (a lone `\r`, a CRLF) stay.
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "a: [high,\r low]\r\nb: Mid\r\n");
        let plan = plan(
            &fs,
            &[
                finding("/w/r.yaml", true, vec![edit(1, 5, 9, "High")]),
                finding("/w/r.yaml", true, vec![edit(2, 2, 5, "LO\n W")]),
            ],
        );
        assert_eq!(plan.changes.len(), 2);
        let file = &plan.files[Path::new("/w/r.yaml")];
        assert_eq!(file.after, "a: [High,\r LO\n W]\r\nb: Mid\r\n");
    }

    #[test]
    fn a_plain_scalar_over_lines_folds_into_spaces() {
        // #1614: each line trimmed, joined by one space.
        assert_eq!(folded("a\n  b \nc"), "a b c");
        assert_eq!(folded("one"), "one");
    }

    #[test]
    fn only_the_strings_named_may_change() {
        let old = ["high".to_owned(), "high".to_owned()];
        let new = ["High".to_owned(), "High".to_owned()];
        let changed = |before: &str, after: &str| {
            let (before, after) = (node::load(before).unwrap(), node::load(after).unwrap());
            changed_scalars(before.root_node(), after.root_node(), &old, &new)
        };
        // #1614: nothing on either side is no change; anything but a named
        // string's change is none of the kind.
        assert_eq!(changed_scalars(None, None, &old, &new), Some(0));
        assert_eq!(changed("a: high\n", "a: High\n"), Some(1));
        assert_eq!(changed("a: [high, high]\n", "a: [High, High]\n"), Some(2));
        assert_eq!(changed("a: high\n", "b: high\n"), None);
        assert_eq!(changed("a: high\n", "a: low\n"), None);
        assert_eq!(changed("a: low\n", "a: High\n"), None);
        assert_eq!(changed("a: high\n", "a: high\nb: 1\n"), None);
    }

    #[test]
    fn a_plan_with_changes_is_not_empty_and_has_a_diff() {
        let fs = MemoryFs::new();
        fs.write("/w/r.yaml", "severity: high\n");
        let plan = plan(
            &fs,
            &[finding("/w/r.yaml", true, vec![edit(1, 11, 15, "High")])],
        );
        // #1614: one change, and the diff of its file.
        assert!(!plan.is_empty());
        assert_eq!(
            plan.diff(),
            unified_diff("r.yaml", "severity: high\n", "severity: High\n")
        );
        assert!(plan.diff().contains("+severity: High\n"));
    }

    /// #3359: a plain scalar written over lines ending in `\n`, `\r\n` or a
    /// lone `\r` reads back with the breaks folded to spaces, so the fix that
    /// replaces it is kept, not refused.
    #[test]
    fn a_multi_line_plain_scalar_folds_at_every_line_break() {
        for break_ in ["\n", "\r\n", "\r"] {
            let old = format!("a{break_}  b");
            assert_eq!(folded(&old), "a b", "{break_:?}");
            let before = node::load(&format!("k: {old}{break_}")).unwrap();
            let after = node::load(&format!("k: c{break_}  d{break_}")).unwrap();
            assert!(
                only_change(
                    before.root_node(),
                    after.root_node(),
                    &old,
                    &format!("c{break_}  d")
                ),
                "{break_:?}"
            );
        }
        // A final break keeps its (trimmed) empty line, as `\n` does.
        assert_eq!(folded("a\r"), "a ");
    }
}
