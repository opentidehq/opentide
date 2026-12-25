//! Status promotion (UC-4.6c, #979): a RELEASE
//! deploy on a push in CI moves the platform blocks of the rule files the push
//! changed to the promotion target (`[promotion]` in `deployment.toml`),
//! before it plans.
//!
//! The text is edited in place: each `configurations.<platform>.status` the
//! promotion moves is replaced over the characters it occupies, located
//! through the node tree, never by line, so comments, quoting, key order and
//! line endings survive. The result is read back and must differ from the
//! original by exactly those values. A status written as an anchor, an alias
//! or under a merge key is not rewritten ([`Error::Refused`]); a rewrite
//! that cannot be checked ([`Error::Unreadable`], [`Error::NonStringKey`])
//! fails the run.
//!
//! This module reads no file: the host reads the rule files, logs, and
//! writes what [`promote_block_statuses`] returns.

use std::sync::OnceLock;

use opentide_core::node::CharOffsets;
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node::{self, Document};
use opentide_schema::tree::{Node, Value};
use regex::Regex;

use crate::Json;
use crate::strategy::{StatusStrategy, Statuses};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    lemma_sorted_disjoint_from_neighbours, lemma_splice_undo, sorted_disjoint, splice,
};
use vstd::prelude::*;

/// The advice of a rule a promotion leaves as it is (`rule_not_promoted`).
pub const NOT_PROMOTED_ADVICE: &str =
    "Write each platform block's status as a plain value, then deploy again";

/// `[promotion]` of `deployment.toml`, with the statuses it is checked against.
#[derive(Debug, Clone, PartialEq)]
pub struct Settings {
    /// `enabled`: on only when it is the boolean `true`.
    pub enabled: bool,
    /// `promotion_target`, when it is a string.
    pub target: Option<String>,
    /// `promotion_target` as written, whatever its type, `null` when it is
    /// not set: what an invalid target's event reports.
    pub target_value: Json,
    /// Every configured status name, in order.
    pub valid: Vec<String>,
    /// The statuses a promotion never moves: those whose strategy is
    /// RELEASE, DELETION or DISABLEMENT.
    pub non_promotable: Vec<String>,
}

impl Settings {
    /// The settings of the resolved configuration `config` (its
    /// `deployment.promotion`) and its `statuses`.
    pub fn new(config: &crate::config::Config, statuses: &Statuses) -> Self {
        let promotion = &config.deployment.promotion;
        Self {
            enabled: promotion.enabled,
            target: promotion.target.as_str().map(str::to_owned),
            target_value: promotion.target.clone(),
            valid: statuses.0.iter().map(|(name, _)| name.clone()).collect(),
            non_promotable: statuses
                .0
                .iter()
                .filter(|(_, strategy)| {
                    matches!(
                        strategy,
                        StatusStrategy::Release
                            | StatusStrategy::Deletion
                            | StatusStrategy::Disablement
                    )
                })
                .map(|(name, _)| name.clone())
                .collect(),
        }
    }

    /// The target, when it names a configured status.
    pub fn valid_target(&self) -> Option<&str> {
        self.target
            .as_deref()
            .filter(|target| self.valid.iter().any(|name| name == target))
    }

    /// The status a promotion gives a block of `status`, when it moves it:
    /// `None` when promotion is off, has no valid target, or never moves that
    /// status.
    pub fn promoted(&self, status: &str) -> Option<&str> {
        if !self.enabled || self.non_promotable.iter().any(|held| held == status) {
            return None;
        }
        self.valid_target()
    }
}

/// Why a rule file was not promoted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The promotion cannot rewrite it without changing what else it says: the file is left as it
    /// is, with a warning.
    Refused(String),
    /// The target, or the promoted text, does not read as YAML: the run
    /// fails, with the loader's words and where.
    Unreadable(String),
    /// A promoted platform block's key is not a string (`1:`, `null:`, or a
    /// plain `yes:` YAML 1.1 reads as a boolean): the promotion cannot check
    /// the block it rewrote, and the run fails. This holds the key as written.
    NonStringKey(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Refused(detail) | Self::Unreadable(detail) => f.write_str(detail),
            Self::NonStringKey(key) => write!(
                f,
                "configurations.{key} is not a string key (quote the platform name)"
            ),
        }
    }
}

/// A rule file that is not a mapping with a `name` ([`name_error`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum NameError {
    /// The file holds no document.
    #[error("rule file is empty, not a mapping with a name")]
    Empty,
    /// A mapping without `name`.
    #[error("rule has no name")]
    NoName,
    /// Not a mapping: what it holds instead (`sequence`, `string`, ...).
    #[error("rule file holds {} {kind}, not a mapping with a name", article(kind))]
    NotMapping {
        /// What the root holds, as [`Node::type_name`] names it.
        kind: &'static str,
    },
}

/// The indefinite article of `word`.
fn article(word: &str) -> &'static str {
    if word.starts_with(['a', 'e', 'i', 'o', 'u']) {
        "an"
    } else {
        "a"
    }
}

/// Whether a rule file read as `root` is a mapping with a `name`, the error
/// saying what it is instead.
pub fn name_error(root: Option<Node<'_>>) -> Result<(), NameError> {
    match root.map(|root| (root, root.value())) {
        None => Err(NameError::Empty),
        Some((root, Value::Map(_))) if root.get("name").is_some() => Ok(()),
        Some((_, Value::Map(_))) => Err(NameError::NoName),
        Some((root, _)) => Err(NameError::NotMapping {
            kind: root.type_name(),
        }),
    }
}

/// The platform blocks a promotion moves in a rule:
/// each platform whose block's `status` is a string that is not one of
/// `non_promotable`, with that status, in the file's order.
pub fn promotable(root: Node<'_>, non_promotable: &[String]) -> Vec<(String, String)> {
    let Some(Value::Map(platforms)) = root.get("configurations").map(Node::value) else {
        return Vec::new();
    };
    platforms
        .iter()
        .filter_map(|entry| {
            let status = entry.value.get("status")?.as_str()?;
            if non_promotable.iter().any(|name| name == status) {
                return None;
            }
            Some((key_text(entry.key), status.to_owned()))
        })
        .collect()
}

/// A key as text: a string as it is, anything else as YAML writes it
/// (`null`, `true`, `1`).
fn key_text(key: Node<'_>) -> String {
    match key.value() {
        Value::Str(text) => text.to_owned(),
        _ => key.to_string(),
    }
}

/// Whether `key` is YAML 1.1's merge key: `<<`, written plain.
fn is_merge(key: Node<'_>, source: &str, offsets: &CharOffsets) -> bool {
    key.as_str() == Some("<<") && span(source, offsets, key) == "<<"
}

/// The text of `node`: both ends are char boundaries (`CharOffsets::byte`,
/// proved with Verus, #2612), so the slice is always there.
fn span<'s>(source: &'s str, offsets: &CharOffsets, node: Node<'_>) -> &'s str {
    let start = offsets.byte(node.start().index());
    let end = offsets.byte(node.end().index()).max(start);
    source.get(start..end).unwrap_or_default()
}

/// Where the scalar written from byte `start` ends: after its closing quote
/// for a quoted one (the parser's end runs on over a comment after it), else
/// at `end`, the parser's, without trailing blanks.
#[cfg(test)]
fn scalar_end(source: &str, start: usize, end: usize) -> usize {
    let end = end.max(start);
    scalar_end_at(source.as_bytes(), start, end, plain_end(source, start, end))
}

/// Where the text from `start` to `end` ends without trailing blanks.
fn plain_end(source: &str, start: usize, end: usize) -> usize {
    start + source.get(start..end).unwrap_or_default().trim_end().len()
}

/// The bytes a run ([`run_end_at`]) is made of.
#[verus_verify]
#[derive(Clone, Copy)]
enum Run {
    /// A tag: up to a blank or a line break.
    Tag,
    /// Blanks and line breaks.
    Space,
    /// The rest of a line, its break left out.
    Line,
    /// The rest of a line up to a `#`: a block scalar's header without its comment.
    Header,
}

/// Where the run of `run` from `i` ends, no further than `stop` (`run_end`).
#[verus_spec(r =>
    requires
        stop <= s@.len(),
    ensures
        r == run_end(s@, i as int, stop as int, run),
        i <= r,
        i <= stop ==> r <= stop,
)]
fn run_end_at(s: &[u8], i: usize, stop: usize, run: Run) -> usize {
    let mut at = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stop <= s@.len(),
            i <= at,
            i <= stop ==> at <= stop,
            run_end(s@, i as int, stop as int, run) == run_end(s@, at as int, stop as int, run),
        decreases stop - at,
    ))]
    while at < stop {
        let b = s[at];
        let line_break = b == b'\r' || b == b'\n';
        let space = line_break || b == b' ' || b == b'\t';
        let more = match run {
            Run::Tag => !space,
            Run::Space => space,
            Run::Line => !line_break,
            Run::Header => !line_break && b != b'#',
        };
        if !more {
            return at;
        }
        at += 1;
    }
    at
}

/// Where the value written from `start` starts (`value_start`): past a tag
/// and the blanks, line breaks and comments after it, no further than `stop`.
#[verus_spec(r =>
    requires
        stop <= s@.len(),
    ensures
        r == value_start(s@, start as int, stop as int),
        start <= r,
        start <= stop ==> r <= stop,
)]
fn value_start_at(s: &[u8], start: usize, stop: usize) -> usize {
    if start >= stop || s[start] != b'!' {
        return start;
    }
    let mut at = run_end_at(s, start, stop, Run::Tag);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stop <= s@.len(),
            start <= at <= stop,
            value_start(s@, start as int, stop as int) == gap_end(s@, at as int, stop as int),
        decreases stop - at,
    ))]
    loop {
        let next = run_end_at(s, at, stop, Run::Space);
        if next >= stop || s[next] != b'#' {
            return next;
        }
        // A `#` here follows a blank or a line break: a comment.
        proof! { lemma_run_end(s@, next as int, stop as int, Run::Line); }
        at = run_end_at(s, next, stop, Run::Line);
    }
}

/// Where the rewrite of the status written from `start` starts
/// (`edit_start`), so that no comment is replaced: at its value, a tag on the
/// same line included, or at the text of a block scalar whose header has a
/// comment (#4325).
#[verus_spec(r =>
    requires
        stop <= s@.len(),
    ensures
        r == edit_start(s@, start as int, stop as int),
)]
fn edit_start_at(s: &[u8], start: usize, stop: usize) -> usize {
    let at = value_start_at(s, start, stop);
    if at < stop && (s[at] == b'|' || s[at] == b'>') {
        let header = run_end_at(s, at, stop, Run::Header);
        if header < stop && s[header] == b'#' {
            let line = run_end_at(s, header, stop, Run::Line);
            return run_end_at(s, line, stop, Run::Space);
        }
    }
    if run_end_at(s, start, stop, Run::Line) < at {
        at
    } else {
        start
    }
}

/// Whether the node written from `start`, which ends no further than
/// `stop`, is an anchor or an alias (`anchored_at`): a `&` or a `*` once a
/// tag is passed (#2620), on its line or a later one (#4325).
#[verus_spec(r =>
    requires
        stop <= s@.len(),
    ensures
        r == anchored_at(s@, start as int, stop as int),
)]
pub fn anchored(s: &[u8], start: usize, stop: usize) -> bool {
    let at = value_start_at(s, start, stop);
    at < stop && (s[at] == b'&' || s[at] == b'*')
}

/// `scalar_end` over the source's bytes, `plain` the parser's end without
/// trailing blanks.
///
/// Proved (#2620): it is `scalar_end_spec`, the reference scan, so the
/// replacement covers the whole scalar, quotes included: a quoted
/// one up to its closing quote (the byte before the end), which is the
/// first that closes it, and nothing past it. A byte scan finds what the
/// character scan found: no byte of a multi-byte character is a quote, a
/// backslash, a blank or `!`.
#[verus_spec(r =>
    ensures
        r == scalar_end_spec(s@, start as int, end as int, plain as int),
        (r != end && r != plain) ==> start < r <= s@.len() && (s@[r - 1] == 0x22 || s@[r - 1] == 0x27),
)]
pub fn scalar_end_at(s: &[u8], start: usize, end: usize, plain: usize) -> usize {
    let stop = std::cmp::min(end, s.len());
    let at = value_start_at(s, start, stop);
    if at < stop && s[at] == b'"' {
        proof! {
            lemma_double_close(s@, at + 1);
        }
        let mut i = at + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at < i <= s@.len(),
                start <= at,
                at == value_start(s@, start as int, stop as int),
                at < stop,
                stop == if end < s@.len() { end as int } else { s@.len() as int },
                s@[at as int] == 0x22,
                double_close(s@, at + 1) == double_close(s@, i as int),
            decreases s@.len() + 1 - i,
        ))]
        while i < s.len() {
            if s[i] == b'\\' {
                if i + 1 < s.len() {
                    i += 2;
                } else {
                    proof! { assert(double_close(s@, i as int + 2) is None); }
                    proof! { assert(double_close(s@, s@.len() as int) is None); }
                    i = s.len();
                }
            } else if s[i] == b'"' {
                proof! { assert(double_close(s@, i as int) == Some(i as int + 1)); }
                return i + 1;
            } else {
                i += 1;
            }
        }
        end
    } else if at < stop && s[at] == b'\'' {
        proof! {
            lemma_single_close(s@, at + 1);
        }
        let mut i = at + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at < i <= s@.len(),
                start <= at,
                at == value_start(s@, start as int, stop as int),
                at < stop,
                stop == if end < s@.len() { end as int } else { s@.len() as int },
                s@[at as int] == 0x27,
                s@[at as int] != 0x22,
                single_close(s@, at + 1) == single_close(s@, i as int),
            decreases s@.len() + 1 - i,
        ))]
        while i < s.len() {
            if s[i] == b'\'' {
                if i + 1 < s.len() && s[i + 1] == b'\'' {
                    i += 2;
                } else {
                    proof! { assert(single_close(s@, i as int) == Some(i as int + 1)); }
                    return i + 1;
                }
            } else {
                i += 1;
            }
        }
        end
    } else {
        plain
    }
}

/// `s` with each of `spans` replaced by `insert` (`promote_block_statuses`);
/// `None` when the spans are not in order or overlap.
///
/// Proved (#2620), over the shared specs of `opentide-spec`: `Some` exactly
/// for spans sorted and disjoint (`sorted_disjoint`) whose last ends within
/// `s` (`spans_within`), and then it is `spliced`: each span replaced by
/// `insert` with `splice`, every other byte kept, in order. None can panic.
#[verus_spec(r =>
    ensures
        r is Some <==> spans_within(spans@, s@.len() as int),
        r matches Some(out) ==> out@ == spliced(s@, spans@, insert@),
)]
pub fn splice_spans(s: &[u8], spans: &[(usize, usize)], insert: &[u8]) -> Option<Vec<u8>> {
    let r = splice_in_order(s, spans, insert);
    proof! {
        lemma_in_order_sorted_disjoint(spans@, s@.len() as int);
        if r is Some {
            lemma_rebuilt_spliced(s@, spans@, insert@);
        }
    }
    r
}

/// `splice_spans` as one pass: `Some` exactly for spans `in_order` within
/// `s`, and then `rebuilt`, every byte outside the spans kept, in order, and
/// each span replaced by `insert`.
#[verus_spec(r =>
    ensures
        r is Some <==> in_order(spans@, s@.len() as int, 0),
        r matches Some(out) ==> out@ == rebuilt(s@, spans@, insert@, 0),
)]
fn splice_in_order(s: &[u8], spans: &[(usize, usize)], insert: &[u8]) -> Option<Vec<u8>> {
    // The text's length: a status's replacement is about as long as it.
    let mut out: Vec<u8> = Vec::with_capacity(s.len());
    let mut from: usize = 0;
    let mut i = 0;
    proof! { assert(spans@.skip(0) =~= spans@); }
    proof! { assert(out@ + rebuilt(s@, spans@, insert@, 0) =~= rebuilt(s@, spans@, insert@, 0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= spans@.len(),
            from <= s@.len(),
            in_order(spans@, s@.len() as int, 0) == in_order(spans@.skip(i as int), s@.len() as int, from as int),
            in_order(spans@.skip(i as int), s@.len() as int, from as int) ==> rebuilt(s@, spans@, insert@, 0)
                == out@ + rebuilt(s@, spans@.skip(i as int), insert@, from as int),
        decreases spans@.len() - i,
    ))]
    while i < spans.len() {
        let (start, end) = spans[i];
        proof_decl! { let ghost rest = spans@.skip(i as int); }
        proof! { assert(rest[0] == spans@[i as int]); }
        proof! { assert(rest.skip(1) =~= spans@.skip(i + 1)); }
        if !(from <= start && start <= end && end <= s.len()) {
            return None;
        }
        proof_decl! { let ghost before = out@; }
        let mut k = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= k <= start,
                start <= s@.len(),
                out@ == before + s@.subrange(from as int, k as int),
            decreases start - k,
        ))]
        while k < start {
            out.push(s[k]);
            k += 1;
            proof! { assert(out@ =~= before + s@.subrange(from as int, k as int)); }
        }
        let mut m = 0;
        proof_decl! { let ghost middle = out@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= m <= insert@.len(),
                out@ == middle + insert@.subrange(0, m as int),
            decreases insert@.len() - m,
        ))]
        while m < insert.len() {
            out.push(insert[m]);
            m += 1;
            proof! { assert(out@ =~= middle + insert@.subrange(0, m as int)); }
        }
        proof! { assert(insert@.subrange(0, insert@.len() as int) =~= insert@); }
        proof! { assert(out@ =~= before + (s@.subrange(from as int, start as int) + insert@)); }
        from = end;
        i += 1;
    }
    proof! { assert(spans@.skip(i as int).len() == 0); }
    proof_decl! { let ghost before = out@; }
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= k <= s@.len(),
            out@ == before + s@.subrange(from as int, k as int),
        decreases s@.len() - k,
    ))]
    while k < s.len() {
        out.push(s[k]);
        k += 1;
        proof! { assert(out@ =~= before + s@.subrange(from as int, k as int)); }
    }
    Some(out)
}

/// What the scan reads of one field of a platform block (the YAML node
/// tree is out of Verus's reach; reading it is trusted, see
/// docs/internal/proofs.md): its value's bytes and whether it is a status
/// to promote, met before as the same node.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatusFacts {
    /// Where the value's node starts.
    pub start: usize,
    /// Where the parser's node ends.
    pub node_end: usize,
    /// That end without trailing blanks.
    pub plain: usize,
    /// Whether the field is a `status` to promote.
    pub promoted: bool,
    /// Whether a status promoted before is this same node (an alias).
    pub repeated: bool,
}

/// Why a platform block's statuses are not rewritten.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// The block uses a merge key (`<<`).
    Merge,
    /// A status to promote is an anchor or an alias.
    AnchorOrAlias,
}

/// The spans to rewrite in one platform block whose fields are `facts`
/// (`merge` when it uses a merge key).
///
/// Proved (#2620): `Err(Merge)` exactly when the block uses a merge key;
/// else `Err(AnchorOrAlias)` exactly when a status to promote is an alias
/// or an anchor (past its tag: `!!str &a STAGING`); else the spans are
/// exactly the promoted statuses', in order, each to the end of its scalar
/// (`promoted_spans`). An anchor, an alias or a merge key is never
/// rewritten.
#[verus_spec(r =>
    ensures
        match r {
            Ok(spans) => !merge && admitted(src@, facts@) && spans@ == promoted_spans(src@, facts@),
            Err(Refusal::Merge) => merge,
            Err(Refusal::AnchorOrAlias) => !merge && !admitted(src@, facts@),
        },
)]
pub fn plan_spans(
    src: &[u8],
    facts: &[StatusFacts],
    merge: bool,
) -> Result<Vec<(usize, usize)>, Refusal> {
    if merge {
        return Err(Refusal::Merge);
    }
    let mut spans: Vec<(usize, usize)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= facts@.len(),
            !merge,
            spans@ == promoted_spans(src@, facts@.take(i as int)),
            admitted(src@, facts@.take(i as int)),
        decreases facts@.len() - i,
    ))]
    while i < facts.len() {
        let fact = facts[i];
        proof_decl! { let ghost before = facts@.take(i as int); }
        proof_decl! { let ghost after = facts@.take(i + 1); }
        proof! { assert(after.drop_last() =~= before); }
        proof! { assert(after.last() == fact); }
        if fact.promoted {
            let end = std::cmp::max(fact.start, fact.node_end);
            let stop = std::cmp::min(end, src.len());
            if fact.repeated || anchored(src, fact.start, stop) {
                proof! {
                    assert(!admitted(src@, facts@)) by {
                        assert(facts@[i as int] == fact);
                    }
                }
                return Err(Refusal::AnchorOrAlias);
            }
            spans.push((
                edit_start_at(src, fact.start, stop),
                scalar_end_at(src, fact.start, end, fact.plain),
            ));
        }
        proof! {
            assert forall|j: int| 0 <= j < after.len() && (#[trigger] after[j]).promoted implies !after[j].repeated
                && !anchored_at(src@, after[j].start as int, stop_of(src@, after[j])) by {
                if j < i {
                    assert(after[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(facts@.take(facts@.len() as int) =~= facts@); }
    Ok(spans)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `b` ends a tag: a blank or a line break.
pub open spec fn ends_tag(b: u8) -> bool {
    b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a
}

/// Whether `b` is a line break's byte.
pub open spec fn is_break(b: u8) -> bool {
    b == 0x0d || b == 0x0a
}

/// Whether `b` belongs to a run of `run`.
spec fn in_run(run: Run, b: u8) -> bool {
    match run {
        Run::Tag => !ends_tag(b),
        Run::Space => ends_tag(b),
        Run::Line => !is_break(b),
        Run::Header => !is_break(b) && b != 0x23,
    }
}

/// Where the run of `run` from `i` ends: at the first byte that is not of
/// it, or `stop`.
spec fn run_end(s: Seq<u8>, i: int, stop: int, run: Run) -> int
    decreases stop - i,
{
    if i < stop && in_run(run, s[i]) {
        run_end(s, i + 1, stop, run)
    } else {
        i
    }
}

/// A run never goes back, nor past `stop`, and goes on over a byte of it.
proof fn lemma_run_end(s: Seq<u8>, i: int, stop: int, run: Run)
    ensures
        i <= run_end(s, i, stop, run),
        i <= stop ==> run_end(s, i, stop, run) <= stop,
        i < stop && in_run(run, s[i]) ==> i < run_end(s, i, stop, run),
    decreases stop - i,
{
    if i < stop && in_run(run, s[i]) {
        lemma_run_end(s, i + 1, stop, run);
    }
}

/// Where the blanks, line breaks and comments from `i` end.
spec fn gap_end(s: Seq<u8>, i: int, stop: int) -> int
    decreases stop - i,
    via gap_end_decreases
{
    let next = run_end(s, i, stop, Run::Space);
    if next < stop && s[next] == 0x23 {
        gap_end(s, run_end(s, next, stop, Run::Line), stop)
    } else {
        next
    }
}

#[via_fn]
proof fn gap_end_decreases(s: Seq<u8>, i: int, stop: int) {
    let next = run_end(s, i, stop, Run::Space);
    lemma_run_end(s, i, stop, Run::Space);
    lemma_run_end(s, next, stop, Run::Line);
}

/// Where a double-quoted scalar whose text starts at `i` ends: after the
/// first `"` no backslash escapes; `None` when none does.
pub open spec fn double_close(s: Seq<u8>, i: int) -> Option<int>
    decreases s.len() + 1 - i,
{
    if i < 0 || i >= s.len() {
        None
    } else if s[i] == 0x5c {
        double_close(s, i + 2)
    } else if s[i] == 0x22 {
        Some(i + 1)
    } else {
        double_close(s, i + 1)
    }
}

/// Where a single-quoted scalar whose text starts at `i` ends: after the
/// first `'` that is not doubled (`''` is a quote in the text).
pub open spec fn single_close(s: Seq<u8>, i: int) -> Option<int>
    decreases s.len() + 1 - i,
{
    if i < 0 || i >= s.len() {
        None
    } else if s[i] == 0x27 {
        if i + 1 < s.len() && s[i + 1] == 0x27 {
            single_close(s, i + 2)
        } else {
            Some(i + 1)
        }
    } else {
        single_close(s, i + 1)
    }
}

/// Where the value written from `start` starts, no further than `stop`, once
/// a tag and the blanks, line breaks and comments after it are passed.
spec fn value_start(s: Seq<u8>, start: int, stop: int) -> int {
    if start < stop && s[start] == 0x21 {
        gap_end(s, run_end(s, start, stop, Run::Tag), stop)
    } else {
        start
    }
}

/// Whether the node written from `start` is an anchor or an alias: past its
/// tag and what separates them (`!!str &a STAGING`), a `&` or a `*`.
pub closed spec fn anchored_at(s: Seq<u8>, start: int, stop: int) -> bool {
    let at = value_start(s, start, stop);
    at < stop && (s[at] == 0x26 || s[at] == 0x2a)
}

/// Where the rewrite of the status written from `start` starts, so that it
/// replaces no comment: at the first line of its text for a block scalar
/// whose header has one; at its value when that is on a later line than its
/// tag; else at `start`, the tag included.
spec fn edit_start(s: Seq<u8>, start: int, stop: int) -> int {
    let at = value_start(s, start, stop);
    let header = run_end(s, at, stop, Run::Header);
    if at < stop && (s[at] == 0x7c || s[at] == 0x3e) && header < stop && s[header] == 0x23 {
        run_end(s, run_end(s, header, stop, Run::Line), stop, Run::Space)
    } else if run_end(s, start, stop, Run::Line) < at {
        at
    } else {
        start
    }
}

/// Where the scalar written from `start` ends (`scalar_end`): past its tag,
/// a double-quoted one after its closing `"`, a single-quoted one after its
/// closing `'`, either `end` when it never closes; a plain one at `plain`
/// (the parser's end without trailing blanks).
pub closed spec fn scalar_end_spec(s: Seq<u8>, start: int, end: int, plain: int) -> int {
    let stop = if end < s.len() {
        end
    } else {
        s.len() as int
    };
    let at = value_start(s, start, stop);
    if 0 <= at < stop && s[at] == 0x22 {
        match double_close(s, at + 1) {
            Some(close) => close,
            None => end,
        }
    } else if 0 <= at < stop && s[at] == 0x27 {
        match single_close(s, at + 1) {
            Some(close) => close,
            None => end,
        }
    } else {
        plain
    }
}

/// A closing quote is in the text, at the byte before where it ends.
proof fn lemma_double_close(s: Seq<u8>, i: int)
    ensures
        double_close(s, i) matches Some(close) ==> i < close <= s.len() && s[close - 1] == 0x22,
    decreases s.len() + 1 - i,
{
    if 0 <= i < s.len() {
        if s[i] == 0x5c {
            lemma_double_close(s, i + 2);
        } else if s[i] != 0x22 {
            lemma_double_close(s, i + 1);
        }
    }
}

/// A closing quote is in the text, at the byte before where it ends.
proof fn lemma_single_close(s: Seq<u8>, i: int)
    ensures
        single_close(s, i) matches Some(close) ==> i < close <= s.len() && s[close - 1] == 0x27,
    decreases s.len() + 1 - i,
{
    if 0 <= i < s.len() {
        if s[i] == 0x27 {
            if i + 1 < s.len() && s[i + 1] == 0x27 {
                lemma_single_close(s, i + 2);
            }
        } else {
            lemma_single_close(s, i + 1);
        }
    }
}

/// `s` with each span `[start, end)` of `spans` (in order, from `from`)
/// replaced by `insert`, and every other byte as it was: the gaps between
/// the spans, in order.
pub open spec fn rebuilt(s: Seq<u8>, spans: Seq<(usize, usize)>, insert: Seq<u8>, from: int) -> Seq<
    u8,
>
    decreases spans.len(),
{
    if spans.len() == 0 {
        s.subrange(from, s.len() as int)
    } else {
        s.subrange(from, spans[0].0 as int) + insert + rebuilt(
            s,
            spans.skip(1),
            insert,
            spans[0].1 as int,
        )
    }
}

/// Whether `spans` are in order from `from`, none overlapping the next,
/// within `len` bytes.
pub open spec fn in_order(spans: Seq<(usize, usize)>, len: int, from: int) -> bool
    decreases spans.len(),
{
    spans.len() == 0 || (from <= spans[0].0 <= spans[0].1 <= len && in_order(
        spans.skip(1),
        len,
        spans[0].1 as int,
    ))
}

/// `spans` as the shared specs write spans: pairs of naturals.
pub open spec fn nat_spans(spans: Seq<(usize, usize)>) -> Seq<(nat, nat)> {
    spans.map_values(|span: (usize, usize)| (span.0 as nat, span.1 as nat))
}

/// Whether `spans` are sorted and disjoint (`opentide_spec::sorted_disjoint`)
/// and end within `len` bytes.
pub open spec fn spans_within(spans: Seq<(usize, usize)>, len: int) -> bool {
    &&& sorted_disjoint(nat_spans(spans))
    &&& spans.len() > 0 ==> spans.last().1 <= len
}

/// `s` with each of `spans` replaced by `insert`, one `opentide_spec::splice`
/// at a time from the last, so each splice's offsets are still `s`'s.
pub open spec fn spliced(s: Seq<u8>, spans: Seq<(usize, usize)>, insert: Seq<u8>) -> Seq<u8>
    decreases spans.len(),
{
    if spans.len() == 0 {
        s
    } else {
        spliced(
            splice(s, spans.last().0 as int, spans.last().1 as int, insert),
            spans.drop_last(),
            insert,
        )
    }
}

/// Whether each of `spans` is well formed and ends where the next may
/// start, the first starting from `from` and the last ending within `len`.
pub open spec fn chained(spans: Seq<(usize, usize)>, len: int, from: int) -> bool {
    &&& forall|i: int| 0 <= i < spans.len() ==> #[trigger] spans[i].0 <= spans[i].1
    &&& forall|i: int| 0 <= i < spans.len() - 1 ==> #[trigger] spans[i].1 <= spans[i + 1].0
    &&& spans.len() > 0 ==> from <= spans[0].0 && spans.last().1 <= len
}

/// `in_order` is `chained`: each span checked against its neighbours.
proof fn lemma_in_order_neighbours(spans: Seq<(usize, usize)>, len: int, from: int)
    ensures
        in_order(spans, len, from) <==> chained(spans, len, from),
    decreases spans.len(),
{
    if spans.len() > 0 {
        let rest = spans.skip(1);
        let next = spans[0].1 as int;
        lemma_in_order_neighbours(rest, len, next);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == spans[i + 1] by {}
        if rest.len() > 0 {
            assert(rest.last() == spans.last());
            assert(rest[0] == spans[1]);
        }
        if in_order(spans, len, from) {
            assert(chained(rest, len, next));
            assert forall|i: int| 0 <= i < spans.len() implies #[trigger] spans[i].0
                <= spans[i].1 by {
                if i > 0 {
                    assert(rest[i - 1] == spans[i]);
                }
            }
            assert forall|i: int| 0 <= i < spans.len() - 1 implies #[trigger] spans[i].1 <= spans[i
                + 1].0 by {
                if i > 0 {
                    assert(rest[i - 1] == spans[i]);
                    assert(rest[i] == spans[i + 1]);
                }
            }
        }
        if chained(spans, len, from) {
            assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i].0 <= rest[i].1 by {
                assert(rest[i] == spans[i + 1]);
            }
            assert forall|i: int| 0 <= i < rest.len() - 1 implies #[trigger] rest[i].1 <= rest[i
                + 1].0 by {
                assert(rest[i] == spans[i + 1]);
                assert(rest[i + 1] == spans[i + 2]);
            }
            if spans.len() > 1 {
                assert(spans[0].1 <= spans[1].0);
            }
            assert(chained(rest, len, next));
        }
    }
}

/// Spans in order up to `len` are in order up to any longer length.
proof fn lemma_in_order_longer(spans: Seq<(usize, usize)>, len: int, longer: int, from: int)
    requires
        in_order(spans, len, from),
        len <= longer,
    ensures
        in_order(spans, longer, from),
    decreases spans.len(),
{
    if spans.len() > 0 {
        lemma_in_order_longer(spans.skip(1), len, longer, spans[0].1 as int);
    }
}

/// The spans before the last are in order up to where the last starts.
proof fn lemma_in_order_init(spans: Seq<(usize, usize)>, len: int, from: int)
    requires
        in_order(spans, len, from),
        spans.len() > 0,
    ensures
        in_order(spans.drop_last(), spans.last().0 as int, from),
        from <= spans[0].0,
        spans[0].0 <= spans.last().0 <= spans.last().1 <= len,
{
    let init = spans.drop_last();
    lemma_in_order_neighbours(spans, len, from);
    lemma_in_order_neighbours(init, spans.last().0 as int, from);
    assert forall|i: int| 0 <= i < init.len() implies #[trigger] init[i] == spans[i] by {}
    assert forall|i: int| 0 <= i < spans.len() implies spans[0].0 <= #[trigger] spans[i].0 by {
        lemma_starts_rise(spans, i);
    }
    assert forall|i: int| 0 <= i < init.len() implies #[trigger] init[i].0 <= init[i].1 by {
        assert(spans[i].0 <= spans[i].1);
    }
    assert forall|i: int| 0 <= i < init.len() - 1 implies #[trigger] init[i].1 <= init[i + 1].0 by {
        assert(spans[i].1 <= spans[i + 1].0);
    }
    if init.len() > 0 {
        let k = init.len() - 1;
        assert(init.last() == spans[k]);
        assert(spans[k].1 <= spans[k + 1].0);
        assert(spans[k + 1] == spans.last());
    }
    assert(chained(init, spans.last().0 as int, from));
}

/// In chained spans, starts rise: none starts before the first.
proof fn lemma_starts_rise(spans: Seq<(usize, usize)>, i: int)
    requires
        forall|j: int| 0 <= j < spans.len() ==> #[trigger] spans[j].0 <= spans[j].1,
        forall|j: int| 0 <= j < spans.len() - 1 ==> #[trigger] spans[j].1 <= spans[j + 1].0,
        0 <= i < spans.len(),
    ensures
        spans[0].0 <= spans[i].0,
    decreases i,
{
    if i > 0 {
        lemma_starts_rise(spans, i - 1);
        assert(spans[i - 1].0 <= spans[i - 1].1);
        assert(spans[i - 1].1 <= spans[i].0);
    }
}

/// Rebuilding with the last span already spliced in is rebuilding with it.
proof fn lemma_rebuilt_last(s: Seq<u8>, spans: Seq<(usize, usize)>, insert: Seq<u8>, from: int)
    requires
        in_order(spans, s.len() as int, from),
        spans.len() > 0,
        0 <= from,
    ensures
        rebuilt(s, spans, insert, from) == rebuilt(
            splice(s, spans.last().0 as int, spans.last().1 as int, insert),
            spans.drop_last(),
            insert,
            from,
        ),
    decreases spans.len(),
{
    let last = spans.last();
    let t = splice(s, last.0 as int, last.1 as int, insert);
    lemma_in_order_init(spans, s.len() as int, from);
    lemma_splice_undo(s, last.0 as int, last.1 as int, insert);
    if spans.len() == 1 {
        assert(spans[0] == last);
        assert(spans.skip(1).len() == 0);
        assert(spans.drop_last().len() == 0);
        assert(rebuilt(s, spans.skip(1), insert, last.1 as int) == s.subrange(
            last.1 as int,
            s.len() as int,
        ));
        assert(rebuilt(t, spans.drop_last(), insert, from) == t.subrange(from, t.len() as int));
        assert(t.subrange(from, t.len() as int) =~= s.subrange(from, last.0 as int) + insert
            + s.subrange(last.1 as int, s.len() as int));
    } else {
        let first = spans[0];
        let rest = spans.skip(1);
        let init = spans.drop_last();
        assert(in_order(rest, s.len() as int, first.1 as int));
        lemma_rebuilt_last(s, rest, insert, first.1 as int);
        assert(rest.last() == last);
        assert(rest.drop_last() =~= init.skip(1));
        assert(init[0] == first);
        assert(first.0 <= last.0);
        assert(t.subrange(from, first.0 as int) =~= s.subrange(from, first.0 as int));
        assert(init.len() > 0);
        assert(rebuilt(t, init, insert, from) == t.subrange(from, first.0 as int) + insert
            + rebuilt(t, init.skip(1), insert, first.1 as int));
        assert(rebuilt(s, spans, insert, from) == s.subrange(from, first.0 as int) + insert
            + rebuilt(s, rest, insert, first.1 as int));
    }
}

/// The bridge to the shared specs: spans `in_order` within `len` are
/// exactly spans sorted and disjoint (`sorted_disjoint`) whose last ends
/// within `len`.
pub proof fn lemma_in_order_sorted_disjoint(spans: Seq<(usize, usize)>, len: int)
    ensures
        in_order(spans, len, 0) <==> spans_within(spans, len),
{
    let n = nat_spans(spans);
    lemma_in_order_neighbours(spans, len, 0);
    assert forall|i: int| 0 <= i < spans.len() implies #[trigger] n[i] == (
        spans[i].0 as nat,
        spans[i].1 as nat,
    ) by {}
    if in_order(spans, len, 0) {
        assert forall|i: int| 0 <= i < n.len() implies #[trigger] n[i].0 <= n[i].1 by {
            assert(spans[i].0 <= spans[i].1);
        }
        assert forall|i: int| 0 <= i < n.len() - 1 implies #[trigger] n[i].1 <= n[i + 1].0 by {
            assert(spans[i].1 <= spans[i + 1].0);
        }
        lemma_sorted_disjoint_from_neighbours(n);
    }
    if spans_within(spans, len) {
        assert forall|i: int| 0 <= i < spans.len() implies #[trigger] spans[i].0 <= spans[i].1 by {
            assert(n[i].0 <= n[i].1);
        }
        assert forall|i: int| 0 <= i < spans.len() - 1 implies #[trigger] spans[i].1 <= spans[i
            + 1].0 by {
            assert(n[i].1 <= n[i + 1].0);
        }
    }
}

/// The bridge to the shared specs: `rebuilt` from the start is the spans
/// spliced one at a time (`spliced`, over `opentide_spec::splice`).
pub proof fn lemma_rebuilt_spliced(s: Seq<u8>, spans: Seq<(usize, usize)>, insert: Seq<u8>)
    requires
        in_order(spans, s.len() as int, 0),
    ensures
        rebuilt(s, spans, insert, 0) == spliced(s, spans, insert),
    decreases spans.len(),
{
    if spans.len() == 0 {
        assert(s.subrange(0, s.len() as int) =~= s);
    } else {
        let last = spans.last();
        let t = splice(s, last.0 as int, last.1 as int, insert);
        lemma_rebuilt_last(s, spans, insert, 0);
        lemma_in_order_init(spans, s.len() as int, 0);
        assert(t.len() >= last.0) by {
            lemma_splice_undo(s, last.0 as int, last.1 as int, insert);
        }
        lemma_in_order_longer(spans.drop_last(), last.0 as int, t.len() as int, 0);
        lemma_rebuilt_spliced(t, spans.drop_last(), insert);
    }
}

/// Where the parser's node of `fact` ends, never before it starts.
spec fn end_of(fact: StatusFacts) -> int {
    if fact.node_end < fact.start {
        fact.start as int
    } else {
        fact.node_end as int
    }
}

/// `end_of`, within `src`.
spec fn stop_of(src: Seq<u8>, fact: StatusFacts) -> int {
    if end_of(fact) < src.len() {
        end_of(fact)
    } else {
        src.len() as int
    }
}

/// The bytes a promoted status's rewrite replaces: from `edit_start` to the
/// end of its scalar (`scalar_end_spec`), quotes included.
spec fn span_of(src: Seq<u8>, fact: StatusFacts) -> (usize, usize) {
    (
        edit_start(src, fact.start as int, stop_of(src, fact)) as usize,
        scalar_end_spec(src, fact.start as int, end_of(fact), fact.plain as int) as usize,
    )
}

/// The spans of the promoted statuses among `facts`, in order.
pub closed spec fn promoted_spans(src: Seq<u8>, facts: Seq<StatusFacts>) -> Seq<(usize, usize)>
    decreases facts.len(),
{
    if facts.len() == 0 {
        Seq::empty()
    } else if facts.last().promoted {
        promoted_spans(src, facts.drop_last()).push(span_of(src, facts.last()))
    } else {
        promoted_spans(src, facts.drop_last())
    }
}

/// Whether no status to promote among `facts` is an alias (`repeated`) or
/// an anchor (`anchored_at`, past a tag).
pub closed spec fn admitted(src: Seq<u8>, facts: Seq<StatusFacts>) -> bool {
    forall|i: int|
        0 <= i < facts.len() && (#[trigger] facts[i]).promoted ==> !facts[i].repeated
            && !anchored_at(src, facts[i].start as int, stop_of(src, facts[i]))
}

} // verus!

/// `text` (the source of `document`, without its byte order mark) with each
/// platform block `status` that is one of `statuses` set to `target`
/// (`promote_block_statuses`); `None` when no status is one of them.
///
/// # Errors
///
/// [`Error::Refused`] when a status is an anchor or an alias, a merge key
/// reaches a platform block, or the rewrite would change anything else;
/// [`Error::Unreadable`] for a target or a promoted text that does not
/// read as YAML, and [`Error::NonStringKey`] for a promoted block whose key
/// is not a string: the target first, then the keys, then the promoted text.
pub fn promote_block_statuses(
    document: &Document,
    statuses: &[String],
    target: &str,
) -> Result<Option<String>, Error> {
    let source = document.source();
    let offsets = CharOffsets::new(source);
    let mut spans: Vec<StatusSpan> = Vec::new();
    let mut seen: Vec<Node<'_>> = Vec::new();
    if let Some(Value::Map(entries)) = document.root_node().map(Node::value) {
        for entry in entries {
            let Value::Map(platforms) = entry.value.value() else {
                continue;
            };
            if entry.key.as_str() != Some("configurations") {
                continue;
            }
            for platform in platforms {
                let scan = Scan {
                    source,
                    offsets: &offsets,
                    statuses,
                };
                platform_status_spans(
                    &scan,
                    (platform.key, platform.value),
                    &mut seen,
                    &mut spans,
                )?;
            }
        }
    }
    if spans.is_empty() {
        return Ok(None);
    }
    let replacement = replacement(target)?;
    let expected = expected_after(document, &spans, target)?;
    let mut ordered: Vec<(usize, usize)> = spans.iter().map(|span| (span.0, span.1)).collect();
    ordered.sort_unstable();
    // Proved: every byte outside the statuses is kept (`splice_spans`).
    let promoted = splice_spans(source.as_bytes(), &ordered, replacement.as_bytes())
        .and_then(|bytes| String::from_utf8(bytes).ok())
        .ok_or_else(|| {
            Error::Refused("promotion would change more than the platform statuses".to_owned())
        })?;
    let after = node::load(&promoted).map_err(|error| Error::Unreadable(placed(&error)))?;
    let actual = after.root_node().map_or(serde_json::Value::Null, to_json);
    if actual != expected {
        return Err(Error::Refused(
            "promotion would change more than the platform statuses".to_owned(),
        ));
    }
    Ok((promoted != source).then_some(promoted))
}

/// Each status to rewrite: its bytes, its platform's name as written, and
/// whether that key is a string.
type StatusSpan = (usize, usize, String, bool);

/// What a scan of the document's platform blocks reads.
struct Scan<'a> {
    source: &'a str,
    offsets: &'a CharOffsets,
    statuses: &'a [String],
}

/// The statuses of one platform block (`key`, `value`) that are to be
/// rewritten, pushed onto `spans`.
fn platform_status_spans<'d>(
    scan: &Scan<'_>,
    (key, value): (Node<'d>, Node<'d>),
    seen: &mut Vec<Node<'d>>,
    spans: &mut Vec<StatusSpan>,
) -> Result<(), Error> {
    let Scan {
        source,
        offsets,
        statuses,
    } = *scan;
    if is_merge(key, source, offsets) {
        return Err(Error::Refused(
            "configurations uses a merge key (<<)".to_owned(),
        ));
    }
    let Value::Map(fields) = value.value() else {
        return Ok(());
    };
    // A plain key that YAML 1.1 reads as another type (`yes`,
    // `1_0`) is not a string key: promoting a status under it is
    // `Error::NonStringKey`.
    let plain = !span(source, offsets, key)
        .trim_start()
        .starts_with(['"', '\'', '!']);
    let (name, string_key) = match key.value() {
        Value::Str(name) if !(plain && yaml11_non_string(name)) => (name.to_string(), true),
        _ => (span(source, offsets, key).trim().to_owned(), false),
    };
    // What each field reads (trusted: the node tree is out of Verus's
    // reach); which spans to rewrite, and whether to refuse, is
    // `plan_spans`' (proved).
    let merge = fields
        .iter()
        .any(|field| is_merge(field.key, source, offsets));
    let mut facts: Vec<StatusFacts> = Vec::new();
    if !merge {
        for field in fields {
            let value = field.value;
            let promoted = field.key.as_str() == Some("status")
                && value
                    .as_str()
                    .is_some_and(|status| statuses.iter().any(|s| s == status));
            let start = offsets.byte(value.start().index());
            let (node_end, plain, repeated) = if promoted {
                // An alias is its anchor's node: the same node met twice.
                let repeated = seen.iter().any(|taken| taken.is_same(value));
                seen.push(value);
                let node_end = offsets.byte(value.end().index());
                (
                    node_end,
                    plain_end(source, start, node_end.max(start)),
                    repeated,
                )
            } else {
                (start, start, false)
            };
            facts.push(StatusFacts {
                start,
                node_end,
                plain,
                promoted,
                repeated,
            });
        }
    }
    match plan_spans(source.as_bytes(), &facts, merge) {
        Err(Refusal::Merge) => Err(Error::Refused(format!(
            "configurations.{name} uses a merge key (<<)"
        ))),
        Err(Refusal::AnchorOrAlias) => Err(Error::Refused(format!(
            "configurations.{name}.status is an anchor or an alias"
        ))),
        Ok(found) => {
            for (start, end) in found {
                spans.push((start, end, name.clone(), string_key));
            }
            Ok(())
        }
    }
}

/// The document as JSON with each promoted block's status set to `target`;
/// [`Error::NonStringKey`] for a promoted block whose key is not a string.
fn expected_after(
    document: &Document,
    spans: &[StatusSpan],
    target: &str,
) -> Result<serde_json::Value, Error> {
    let mut expected = document
        .root_node()
        .map_or(serde_json::Value::Null, to_json);
    for (_, _, platform, string_key) in spans {
        if !string_key {
            return Err(Error::NonStringKey(platform.clone()));
        }
        if let Some(block) = expected
            .get_mut("configurations")
            .and_then(|configurations| configurations.get_mut(platform))
            .and_then(serde_json::Value::as_object_mut)
        {
            block.insert(
                "status".into(),
                serde_json::Value::String(target.to_owned()),
            );
        }
    }
    Ok(expected)
}

/// The text a status becomes: `target` as it is when YAML (1.2, and the
/// YAML 1.1 resolvers older readers apply) reads it back as that string,
/// else as a YAML double-quoted scalar.
///
/// # Errors
///
/// [`Error::Unreadable`] for a target that does not read as YAML.
pub fn replacement(target: &str) -> Result<String, Error> {
    let document = node::load(target).map_err(|error| Error::Unreadable(placed(&error)))?;
    let plain = document.root_node().is_some_and(|root| match root.value() {
        Value::Str(text) => text == target,
        // A null, boolean or number (YAML 1.2's `1e3`, `0o7`, `-.5` included) is not
        // the string.
        _ => false,
    }) && !target.starts_with(['"', '\'', '&'])
        // `,` `[` `]` `{` `}` end or open a node in a flow collection, where the
        // block's status may be written (#2877): quoted, the text is a string in both.
        && !target.contains([',', '[', ']', '{', '}'])
        && !yaml11_non_string(target);
    Ok(if plain {
        target.to_owned()
    } else {
        node::double_quoted(target)
    })
}

/// A load error and where it is (`… (line 3, column 27)`).
pub fn placed(error: &node::LoadError) -> String {
    match &error.mark {
        Some(mark) => format!("{error} (line {}, column {})", mark.line(), mark.column()),
        None => error.to_string(),
    }
}

/// Whether YAML 1.1's implicit resolvers read the plain scalar
/// `text` as something other than a string: a boolean, an integer, a float,
/// null, a timestamp, the merge key or the value key.
fn yaml11_non_string(text: &str) -> bool {
    static PATTERNS: OnceLock<Vec<Regex>> = OnceLock::new();
    let patterns = PATTERNS.get_or_init(|| {
        [
            r"^(?:yes|Yes|YES|no|No|NO|true|True|TRUE|false|False|FALSE|on|On|ON|off|Off|OFF)$",
            r"^(?:[-+]?(?:[0-9][0-9_]*)\.[0-9_]*(?:[eE][-+][0-9]+)?|\.[0-9][0-9_]*(?:[eE][-+][0-9]+)?|[-+]?[0-9][0-9_]*(?::[0-5]?[0-9])+\.[0-9_]*|[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$",
            r"^(?:[-+]?0b[0-1_]+|[-+]?0[0-7_]+|[-+]?(?:0|[1-9][0-9_]*)|[-+]?0x[0-9a-fA-F_]+|[-+]?[1-9][0-9_]*(?::[0-5]?[0-9])+)$",
            r"^(?:<<)$",
            r"^(?:~|null|Null|NULL|)$",
            r"^(?:[0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]|[0-9][0-9][0-9][0-9]-[0-9][0-9]?-[0-9][0-9]?(?:[Tt]|[ \t]+)[0-9][0-9]?:[0-9][0-9]:[0-9][0-9](?:\.[0-9]*)?(?:[ \t]*(?:Z|[-+][0-9][0-9]?(?::[0-9][0-9])?))?)$",
            r"^(?:=)$",
        ]
        .iter()
        .filter_map(|pattern| Regex::new(pattern).ok())
        .collect()
    });
    patterns.iter().any(|pattern| pattern.is_match(text))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #2620: the byte scan (`scalar_end_at`) ends a scalar where the
    /// character scan did, multi-byte characters and escapes included.
    #[test]
    fn a_scalar_ends_after_its_closing_quote() {
        let source =
            "status: !!str \"\u{e9}\\\"\u{fc}\" # note\nother: 'a''\u{e9}' # c\nplain: x  # c\n";
        let at = source.find('!').unwrap();
        let end = scalar_end(source, at, source.len());
        assert_eq!(source.get(at..end).unwrap(), "!!str \"\u{e9}\\\"\u{fc}\"");
        let at = source.find('\'').unwrap();
        let end = scalar_end(source, at, source.len());
        assert_eq!(source.get(at..end).unwrap(), "'a''\u{e9}'");
        let at = source.find("x ").unwrap();
        assert_eq!(scalar_end(source, at, at + 3), at + 1);
    }

    /// #2620: spans that overlap or run past the text are refused; others
    /// are replaced and every other byte kept.
    #[test]
    fn a_splice_keeps_every_byte_outside_the_spans() {
        assert_eq!(splice_spans(b"abcdef", &[(1, 3), (2, 4)], b"X"), None);
        assert_eq!(splice_spans(b"abcdef", &[(1, 7)], b"X"), None);
        assert_eq!(
            splice_spans(b"abcdef", &[(1, 3), (4, 5)], b"XY").unwrap(),
            b"aXYdXYf"
        );
    }

    /// Only a status a promotion may move gets the target, and only while
    /// promotion is on.
    #[test]
    fn a_promotion_moves_only_a_movable_status_while_it_is_on() {
        let settings = |enabled| Settings {
            enabled,
            target: Some("PRODUCTION".to_owned()),
            target_value: Json::Null,
            valid: vec!["PRODUCTION".to_owned()],
            non_promotable: vec!["REMOVED".to_owned()],
        };
        assert_eq!(settings(true).promoted("STAGING"), Some("PRODUCTION"));
        assert_eq!(settings(true).promoted("REMOVED"), None);
        assert_eq!(settings(false).promoted("STAGING"), None);
    }

    fn promote(text: &str, statuses: &[&str], target: &str) -> Result<Option<String>, Error> {
        let document = node::load(text).unwrap();
        let statuses: Vec<String> = statuses.iter().map(|s| (*s).to_owned()).collect();
        promote_block_statuses(&document, &statuses, target)
    }

    const RULE: &str = "name: R\n# configurations: status: STAGING\ndescription: |\n  status: STAGING\nconfigurations:\n  splunk:\n    status: STAGING  # a comment\n    query: x\n    nested:\n      status: STAGING\n  sentinel:\n    status: 'DEVELOPMENT'\n  elastic:\n    status: PRODUCTION\n";

    #[test]
    fn only_the_block_statuses_change() {
        let promoted = promote(RULE, &["STAGING", "DEVELOPMENT"], "PRODUCTION")
            .unwrap()
            .unwrap();
        assert_eq!(
            promoted,
            RULE.replace("    status: STAGING  #", "    status: PRODUCTION  #")
                .replace("'DEVELOPMENT'", "PRODUCTION")
        );
    }

    #[test]
    fn a_comment_after_a_quoted_status_stays() {
        for (status, rest) in [
            ("\"STAGING\"", " # keep\n"),
            ("'STAGING'", "   # keep\n"),
            ("'STA''GING'", " # keep\n"),
            ("\"STA\\\"GING\"", " # keep\n"),
            ("!!str STAGING", " # keep\n"),
            ("!!str 'STAGING'", " # keep\n"),
            ("STAGING", "   # keep\n"),
        ] {
            let text = format!(
                "name: R\nconfigurations:\n  splunk:\n    status: {status}{rest}    query: x\n"
            );
            let document = node::load(&text).unwrap();
            let value = document
                .root_node()
                .unwrap()
                .get("configurations")
                .unwrap()
                .get("splunk")
                .unwrap()
                .get("status")
                .unwrap()
                .as_str()
                .unwrap()
                .to_owned();
            let promoted = promote(&text, &[value.as_str()], "PRODUCTION")
                .unwrap()
                .unwrap();
            assert_eq!(promoted, text.replace(status, "PRODUCTION"), "{status}");
        }
    }

    /// #4325: a status on a later line than its tag is replaced alone, so the comments after the
    /// tag and after the status stay, and so does the tag; the comment of a block scalar's header
    /// stays with the header.
    #[test]
    fn a_comment_around_a_status_on_a_later_line_stays() {
        for (status, after) in [
            (
                "!!str\n      'STAGING' # keep",
                "!!str\n      PRODUCTION # keep",
            ),
            (
                "!!str # why\n      'STAGING' # keep",
                "!!str # why\n      PRODUCTION # keep",
            ),
            (
                "!!str # why\n      STAGING # keep",
                "!!str # why\n      PRODUCTION # keep",
            ),
            (
                "!!str\t# &one\n\n      # 'two'\n      \"STAGING\"",
                "!!str\t# &one\n\n      # 'two'\n      PRODUCTION",
            ),
            ("|- # keep\n      STAGING", "|- # keep\n      PRODUCTION"),
            (
                "!!str >- # keep\n      STAGING",
                "!!str >- # keep\n      PRODUCTION",
            ),
            (
                "!!str # why\n      |- # keep\n      STAGING",
                "!!str # why\n      |- # keep\n      PRODUCTION",
            ),
            ("!!str |-\n      STAGING", "PRODUCTION"),
        ] {
            for eol in ["\n", "\r\n"] {
                let text = format!(
                    "name: R\nconfigurations:\n  splunk:\n    status: {status}\n    # next\n    query: x\n"
                );
                let promoted = promote(&text.replace('\n', eol), &["STAGING"], "PRODUCTION");
                let expected = text.replace(status, after).replace('\n', eol);
                assert_eq!(promoted, Ok(Some(expected)), "{status:?} {eol:?}");
            }
        }
    }

    /// A block scalar kept for the comment on its header is refused where its text would not read
    /// as the target: a target written quoted, or a status that a line break starts or ends. One
    /// without a comment is replaced whole.
    #[test]
    fn a_block_scalar_with_a_comment_that_cannot_hold_the_target_is_refused() {
        let rule = |status: &str| format!("configurations:\n  splunk:\n    status: {status}\n");
        assert_eq!(
            promote(&rule("|- # keep\n      STAGING"), &["STAGING"], "yes"),
            Err(Error::Refused(
                "promotion would change more than the platform statuses".into()
            ))
        );
        assert_eq!(
            promote(&rule("|-\n      STAGING"), &["STAGING"], "yes"),
            Ok(Some(rule("\"yes\"")))
        );
        for (header, status) in [
            ("|", "STAGING\n"),
            (">", "STAGING\n"),
            ("|+", "STAGING\n"),
            ("!!str |", "STAGING\n"),
            ("|-", "\nSTAGING"),
        ] {
            let blank = if status.starts_with('\n') { "\n" } else { "" };
            let commented = rule(&format!("{header} # keep\n{blank}      STAGING"));
            assert_eq!(
                promote(&commented, &[status], "PRODUCTION"),
                Err(Error::Refused(
                    "promotion would change more than the platform statuses".into()
                )),
                "{commented}"
            );
            assert_eq!(
                promote(&commented.replace(" # keep", ""), &[status], "PRODUCTION"),
                Ok(Some(rule("PRODUCTION"))),
                "{commented}"
            );
        }
    }

    /// The scan stops at the node's end: the key after an empty tagged status is not its value.
    #[test]
    fn an_empty_tagged_status_is_not_the_next_key() {
        for next in ["\"query\": x", "'query': x", "&a query: x", "*a : x"] {
            let rule = |status: &str| {
                format!("a: &a k\nconfigurations:\n  splunk:\n    status: {status}\n    {next}\n")
            };
            assert_eq!(
                promote(&rule("!!str"), &[""], "PRODUCTION"),
                Ok(Some(rule("PRODUCTION"))),
                "{next}"
            );
        }
    }

    #[test]
    fn crlf_and_unicode_survive() {
        let text = "name: Règle 🦀\r\nconfigurations:\r\n  splunk:\r\n    status: STAGING\r\n    query: \"é\"\r\n";
        let promoted = promote(text, &["STAGING"], "PRODUCTION").unwrap().unwrap();
        assert_eq!(promoted, text.replace("STAGING", "PRODUCTION"));
    }

    #[test]
    fn nothing_to_promote_is_none() {
        assert_eq!(promote(RULE, &["IMPROVING"], "PRODUCTION"), Ok(None));
        assert_eq!(promote("[a]\n", &["STAGING"], "PRODUCTION"), Ok(None));
        // A target equal to the status changes nothing.
        assert_eq!(promote(RULE, &["STAGING"], "STAGING"), Ok(None));
    }

    #[test]
    fn anchors_aliases_and_merge_keys_are_refused() {
        let anchored = "name: R\nconfigurations:\n  splunk:\n    status: &s STAGING\n";
        assert_eq!(
            promote(anchored, &["STAGING"], "PRODUCTION"),
            Err(Error::Refused(
                "configurations.splunk.status is an anchor or an alias".into()
            ))
        );
        let alias = "name: R\nx: &s STAGING\nconfigurations:\n  splunk:\n    status: *s\n";
        assert!(matches!(
            promote(alias, &["STAGING"], "PRODUCTION"),
            Err(Error::Refused(_))
        ));
        let merged = "name: R\nbase: &b {query: x}\nconfigurations:\n  splunk:\n    <<: *b\n    status: STAGING\n";
        assert_eq!(
            promote(merged, &["STAGING"], "PRODUCTION"),
            Err(Error::Refused(
                "configurations.splunk uses a merge key (<<)".into()
            ))
        );
        let top = "name: R\nbase: &b {splunk: {status: X}}\nconfigurations:\n  <<: *b\n";
        assert_eq!(
            promote(top, &["STAGING"], "PRODUCTION"),
            Err(Error::Refused(
                "configurations uses a merge key (<<)".into()
            ))
        );
        // A quoted `<<` is a plain key.
        let quoted = "name: R\nconfigurations:\n  splunk:\n    '<<': 1\n    status: STAGING\n";
        assert!(
            promote(quoted, &["STAGING"], "PRODUCTION")
                .unwrap()
                .is_some()
        );
    }

    /// #2620: an anchor after a tag (`!!str &s STAGING`) is an anchor too:
    /// the rewrite would drop it (and break an alias to it), so it is
    /// refused, as an anchor before the tag is.
    #[test]
    fn a_tagged_anchor_is_refused() {
        let refused = Err(Error::Refused(
            "configurations.splunk.status is an anchor or an alias".into(),
        ));
        for status in [
            "!!str &s STAGING",
            "!!str  &s 'STAGING'",
            "&s !!str STAGING",
            // On a later line than the tag, past its comment (#4325).
            "!!str\n      &s STAGING # keep",
            "!!str # why\n      &s 'STAGING'",
        ] {
            let alone = format!("name: R\nconfigurations:\n  splunk:\n    status: {status}\n");
            assert_eq!(
                promote(&alone, &["STAGING"], "PRODUCTION"),
                refused,
                "{status}"
            );
            let aliased = format!("{alone}other: *s\n");
            assert_eq!(
                promote(&aliased, &["STAGING"], "PRODUCTION"),
                refused,
                "{status}"
            );
        }
    }

    #[test]
    fn a_flow_unsafe_target_is_quoted_in_a_flow_mapping() {
        // In a flow mapping, a plain target with a comma would become two keys:
        // it is written quoted, so the block reads back with one status (#2877).
        let flow = "name: R\nconfigurations:\n  splunk: {status: STAGING, query: x}\n";
        for target in ["A, B", "LIVE}", "[x]"] {
            let promoted = promote(flow, &["STAGING"], target).unwrap().unwrap();
            assert!(
                promoted.contains(&format!("status: {}", node::double_quoted(target))),
                "{target}: {promoted}"
            );
        }
    }

    /// A promoted block whose key is no string fails, named as written; one
    /// left as it is does not.
    #[test]
    fn a_promoted_block_whose_key_is_no_string_fails() {
        for (key, written) in [
            ("1", "1"),
            ("01", "01"),
            ("~", "~"),
            ("null", "null"),
            ("true", "true"),
            ("1.5", "1.5"),
            ("!!int 2", "!!int 2"),
            ("yes", "yes"),
            ("On", "On"),
        ] {
            let text = format!(
                "name: R\nconfigurations:\n  splunk:\n    status: STAGING\n  {key}:\n    status: STAGING\n"
            );
            assert_eq!(
                promote(&text, &["STAGING"], "PRODUCTION"),
                Err(Error::NonStringKey(written.to_owned())),
                "{key}"
            );
            // Not promoted: nothing looks it up.
            let kept = text.replace(
                &format!("  {key}:\n    status: STAGING\n"),
                &format!("  {key}:\n    status: PRODUCTION\n"),
            );
            assert!(
                promote(&kept, &["STAGING"], "PRODUCTION")
                    .unwrap()
                    .is_some()
            );
        }
        // A quoted or tagged key is a string, whatever it reads as.
        for key in ["'1'", "\"yes\"", "!!str 1"] {
            let text = format!("name: R\nconfigurations:\n  {key}:\n    status: STAGING\n");
            assert!(
                promote(&text, &["STAGING"], "PRODUCTION")
                    .unwrap()
                    .is_some(),
                "{key}"
            );
        }
        // A refusal wins over a non-string key: every block is checked
        // before a status is looked up.
        let refused =
            "name: R\nconfigurations:\n  1:\n    status: STAGING\n  s:\n    status: &a STAGING\n";
        assert!(matches!(
            promote(refused, &["STAGING"], "PRODUCTION"),
            Err(Error::Refused(_))
        ));
    }

    /// A target that closes a flow mapping reads back, in a flow mapping and
    /// in a block one (#2877).
    #[test]
    fn a_target_that_closes_a_flow_mapping_reads_back() {
        let flow = "name: R\nconfigurations:\n  splunk: {status: STAGING, query: x}\n";
        assert!(promote(flow, &["STAGING"], "LIVE}").unwrap().is_some());
        assert!(promote(RULE, &["STAGING"], "LIVE}").unwrap().is_some());
    }

    /// The YAML node of a block scalar starts at its header (saphyr 0.4,
    /// #3357): a stripped block status is replaced whole, header and text; a
    /// kept one (`|`) holds `STAGING\n`, no status, and is left alone.
    #[test]
    fn a_block_scalar_status_is_replaced_whole() {
        for header in ["|-", ">-"] {
            let rule = format!(
                "name: R\nconfigurations:\n  splunk:\n    status: {header}\n      STAGING\n    query: x\n"
            );
            assert_eq!(
                promote(&rule, &["STAGING"], "PRODUCTION").unwrap().unwrap(),
                "name: R\nconfigurations:\n  splunk:\n    status: PRODUCTION\n    query: x\n",
                "{header}"
            );
        }
        let kept =
            "name: R\nconfigurations:\n  splunk:\n    status: |\n      STAGING\n    query: x\n";
        assert_eq!(promote(kept, &["STAGING"], "PRODUCTION").unwrap(), None);
    }

    #[test]
    fn a_target_yaml_reads_otherwise_is_json_quoted() {
        assert_eq!(replacement("PRODUCTION").unwrap(), "PRODUCTION");
        assert_eq!(replacement("Pre Production").unwrap(), "Pre Production");
        for target in [
            "yes",
            "On",
            "1_000",
            "0b1",
            "1:20",
            "1.5",
            ".inf",
            "~",
            "2026-01-01",
            "<<",
            "=",
            "12",
            "true",
            "a: b",
            "- a",
            "x #y",
            " x",
            "'x'",
            "a, b",
            "w}",
            "[x]",
            "{x}",
            // An anchor with no node reads as null, not as the text (#2875).
            "&x",
            "&3>",
            "&x y",
            // The other YAML indicators that can start a scalar and are text:
            // quoted already by the plain check (#2875's review).
            "!",
            "|",
            ">",
            "? x",
            // A lone `?` is an explicit empty key in YAML 1.2 (saphyr 0.4 reads
            // it so): a mapping, not the text.
            "?",
            "- ",
            ": x",
            "#x",
            // Numbers YAML 1.2 reads and the 1.1 patterns do not.
            "1e3",
            "1E5",
            "1e+3",
            "0o7",
            "-.5",
            "+.5",
        ] {
            assert!(replacement(target).unwrap().starts_with('"'), "{target}");
        }
        // Text YAML reads back as itself stays as it is, non-ASCII included.
        assert_eq!(replacement("Prod\u{e9}").unwrap(), "Prod\u{e9}");
        // Quoted text keeps its characters: only YAML's escapes are escaped.
        assert_eq!(replacement("a: \u{e9}").unwrap(), "\"a: \u{e9}\"");
        assert_eq!(
            replacement("a\"\\\n\u{1f980}").unwrap(),
            "\"a\\\"\\\\\\n\u{1f980}\""
        );
        // A target that starts an anchor, tag, alias, directive, block scalar or
        // reserved indicator without being one is no YAML: the loader says so.
        for target in ["&", "!x", "*x", "%x", "@x", "`x", "|x", ">x"] {
            assert!(
                matches!(replacement(target), Err(Error::Unreadable(_))),
                "{target}"
            );
        }
    }

    #[test]
    fn promotable_blocks_and_names() {
        let document = node::load(RULE).unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(
            promotable(root, &["PRODUCTION".to_owned()]),
            vec![
                ("splunk".to_owned(), "STAGING".to_owned()),
                ("sentinel".to_owned(), "DEVELOPMENT".to_owned()),
            ]
        );
        assert_eq!(name_error(Some(root)), Ok(()));
        let empty = name_error(None).unwrap_err();
        assert_eq!(empty, NameError::Empty);
        assert_eq!(
            empty.to_string(),
            "rule file is empty, not a mapping with a name"
        );
        let nameless = node::load("a: 1\n").unwrap();
        let nameless = name_error(nameless.root_node()).unwrap_err();
        assert_eq!(nameless, NameError::NoName);
        assert_eq!(nameless.to_string(), "rule has no name");
        // A root that is no mapping: what it holds instead.
        for (text, kind) in [
            ("- a\n", "a sequence"),
            ("x\n", "a string"),
            ("'1'\n", "a string"),
            ("1\n", "an integer"),
            ("1.5\n", "a float"),
            ("true\n", "a boolean"),
            ("~\n", "a null"),
        ] {
            let document = node::load(text).unwrap();
            let error = name_error(document.root_node()).unwrap_err();
            assert!(matches!(error, NameError::NotMapping { .. }), "{text:?}");
            assert_eq!(
                error.to_string(),
                format!("rule file holds {kind}, not a mapping with a name"),
                "{text:?}"
            );
        }
    }

    #[test]
    fn settings_read_the_promotion_table() {
        let statuses = Statuses(
            vec![
                ("STAGING".into(), StatusStrategy::Preview),
                ("PRODUCTION".into(), StatusStrategy::Release),
                ("REMOVED".into(), StatusStrategy::Deletion),
            ],
            None,
        );
        let config = crate::config::Config::from_tree(&Json::from_node(
            node::load(
                "deployment:\n  promotion:\n    enabled: true\n    promotion_target: LIVE\n",
            )
            .unwrap()
            .root_node()
            .unwrap(),
        ))
        .unwrap();
        let settings = Settings::new(&config, &statuses);
        assert!(settings.enabled);
        assert_eq!(settings.valid_target(), None);
        assert_eq!(settings.non_promotable, ["PRODUCTION", "REMOVED"]);
        let off = Settings::new(&crate::config::Config::default(), &statuses);
        assert!(!off.enabled);
        assert_eq!(off.target, None);
    }

    #[test]
    fn a_tagged_multi_byte_status_is_replaced_whole() {
        // #1946: the tag and the blanks after it are measured on characters.
        let text =
            "name: é\nconfigurations:\n  splunk:\n    status: !!str ÉTAPE😀  # é\n    query: 😀\n";
        let promoted = promote(text, &["ÉTAPE😀"], "PRODUCTION").unwrap().unwrap();
        assert_eq!(promoted, text.replace("!!str ÉTAPE😀", "PRODUCTION"));
    }
}
