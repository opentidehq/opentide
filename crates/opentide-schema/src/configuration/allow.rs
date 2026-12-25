//! The comment that accepts one finding of a lint, `# opentide:allow <code> --
//! <reason>` (`specs/linting.md`, "Allow comments").
//!
//! [`read`] gives a document's comments, [`judge`] says which findings they
//! allow and what is wrong with the comments themselves, and [`insertion`]
//! writes one. Whether a comment allows a finding is [`split`]'s answer, which
//! is proved as RFC 0048, section 6.1, writes it out.

use opentide_core::suggest;
use vstd::prelude::*;

use super::lint::RETIRED_CODES;
use super::lints::{CATALOGUE, GROUPS};
use super::repr;
use crate::node::Document;
use crate::tree::{Node, Value};

/// What an allow comment starts with, after its `#`.
pub const MARKER: &str = "opentide:allow";

/// The lints about the comments themselves, which no comment allows.
pub const FAULTS: [&str; 3] = [
    super::codes::ALLOW_REASON_MISSING,
    super::codes::ALLOW_CODE_UNKNOWN,
    super::codes::ALLOW_UNUSED,
];

/// What stands between the codes and the reason.
const DASHES: &str = "--";

/// A finding, as a comment sees it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Finding {
    /// Its code.
    pub code: u32,
    /// The line it points at.
    pub line: u32,
    /// Whether a comment may allow it.
    pub allow: bool,
}

/// One code of an allow comment.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comment {
    /// The code.
    pub code: u32,
    /// The first line it covers.
    pub first: u32,
    /// The last line it covers.
    pub last: u32,
    /// The length of its reason: a comment without one allows nothing.
    pub reason_len: u32,
}

/// Whether `c` allows `f`.
#[verus_spec(r =>
    ensures
        r == covers(*c, *f),
)]
fn covering(c: &Comment, f: &Finding) -> bool {
    f.allow && c.reason_len > 0 && c.code == f.code && c.first <= f.line && f.line <= c.last
}

/// For each finding, the first comment that allows it, or `None` when it is
/// reported.
#[must_use]
#[verus_spec(r =>
    ensures
        r@.len() == fs@.len(),
        forall|i: int| 0 <= i < fs@.len() ==> (#[trigger] r@[i] is Some <==> allowed(cs@, fs@[i])),
        forall|i: int| 0 <= i < fs@.len() && #[trigger] r@[i] is Some
            ==> r@[i]->0 < cs@.len() && covers(cs@[r@[i]->0 as int], fs@[i]),
)]
pub fn split(fs: &[Finding], cs: &[Comment]) -> Vec<Option<usize>> {
    let mut out: Vec<Option<usize>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= fs@.len(),
            forall|i: int| 0 <= i < out@.len()
                ==> (#[trigger] out@[i] is Some <==> allowed(cs@, fs@[i])),
            forall|i: int| 0 <= i < out@.len() && #[trigger] out@[i] is Some
                ==> out@[i]->0 < cs@.len() && covers(cs@[out@[i]->0 as int], fs@[i]),
        decreases fs@.len() - out@.len(),
    ))]
    while out.len() < fs.len() {
        let f = &fs[out.len()];
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= cs@.len(),
                forall|j: int| 0 <= j < k ==> !covers(#[trigger] cs@[j], *f),
            decreases cs@.len() - k,
        ))]
        while k < cs.len() && !covering(&cs[k], f) {
            k += 1;
        }
        out.push(if k < cs.len() { Some(k) } else { None });
    }
    out
}

// The contract: what `split` is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `c` has the finding's code, its line and a reason.
pub open spec fn covers(c: Comment, f: Finding) -> bool {
    f.allow && c.reason_len > 0 && c.code == f.code && c.first <= f.line <= c.last
}

/// Whether one of the comments allows the finding.
pub open spec fn allowed(cs: Seq<Comment>, f: Finding) -> bool {
    exists|k: int| 0 <= k < cs.len() && covers(#[trigger] cs[k], f)
}

} // verus!

/// An allow comment of a document.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Allow {
    /// Its line, from 1.
    pub line: usize,
    /// The column of its `#`, from 1, in characters.
    pub column: usize,
    /// The column after its last character.
    pub end_column: usize,
    /// The first line it covers.
    pub first: usize,
    /// The last line it covers.
    pub last: usize,
    /// The codes it names, as written.
    pub codes: Vec<String>,
    /// Its reason; empty when it gives none.
    pub reason: String,
    /// The platform of the block that its first line is in.
    pub platform: Option<String>,
    /// The column after its last code, or after the marker.
    codes_end: usize,
    /// Whether nothing else is on its line.
    alone: bool,
}

/// The allow comments of `document`, in order.
// unproved(library): the comments are read between saphyr-parser's scalars
// (`Document::comments`); what one says is `parse`'s
#[must_use]
pub fn read(document: &Document) -> Vec<Allow> {
    // Most files have none: nothing of theirs is read.
    if !document.source().contains(MARKER) {
        return Vec::new();
    }
    let blocks = blocks(document);
    document
        .comments()
        .into_iter()
        .filter_map(|comment| {
            let (at, written) = parse(comment.text)?;
            let chars = |text: &str| text.chars().count();
            let column = comment.column + chars(comment.text.get(..at)?);
            Some(Allow {
                line: comment.line,
                column,
                end_column: comment.column + chars(comment.text.trim_end()),
                first: comment.first,
                last: comment.last,
                codes_end: column + chars(comment.text.get(at..written.codes_end)?),
                codes: written.codes,
                reason: written.reason,
                platform: blocks
                    .iter()
                    .rev()
                    .find(|(first, _)| *first <= comment.first)
                    .and_then(|(_, platform)| platform.clone()),
                alone: comment.alone,
            })
        })
        .collect()
}

/// The lines where the platform blocks of a rule start, each with its platform,
/// and the line of each key after them, with none.
// unproved(no-decision): the lines of the document's keys, listed in its order
fn blocks(document: &Document) -> Vec<(usize, Option<String>)> {
    let mut lines = Vec::new();
    let Some(Value::Map(keys)) = document.root_node().map(Node::value) else {
        return lines;
    };
    for top in keys.iter() {
        lines.push((top.key.start().line(), None));
        if top.key.as_str() == Some("configurations")
            && let Value::Map(blocks) = top.value.value()
        {
            lines.extend(
                blocks
                    .iter()
                    .map(|block| (block.key.start().line(), Some(block.key.to_string()))),
            );
        }
    }
    lines
}

/// What an allow comment says.
struct Written {
    codes: Vec<String>,
    reason: String,
    /// The byte after its last code, or after the marker.
    codes_end: usize,
}

/// The allow comment in `comment`, a comment's text from its `#`, and the byte
/// of its own `#`: it may follow another comment on the line.
// unproved(library): the marker, the dashes and the codes are found by `str`'s own searches
fn parse(comment: &str) -> Option<(usize, Written)> {
    comment.match_indices('#').find_map(|(at, _)| {
        let after = comment.get(at + 1..)?.trim_start();
        let rest = after.strip_prefix(MARKER)?;
        if rest.starts_with(|next: char| next.is_alphanumeric() || next == '_') {
            return None;
        }
        let (codes, reason) = rest.split_once(DASHES).unwrap_or((rest, ""));
        let separator = |sign: char| sign == ',' || sign.is_whitespace();
        Some((
            at,
            Written {
                codes: codes
                    .split(separator)
                    .filter(|code| !code.is_empty())
                    .map(str::to_owned)
                    .collect(),
                reason: reason.trim().to_owned(),
                codes_end: comment.len() - rest.len() + codes.trim_end_matches(separator).len(),
            },
        ))
    })
}

/// A finding of a lint, for [`judge`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Found<'a> {
    /// Its code.
    pub code: &'a str,
    /// The line it points at, from 1; one without a line is never allowed.
    pub line: Option<usize>,
    /// Whether a comment may allow it
    /// ([`Resolution::allow`](super::resolver::Resolution)).
    pub allow: bool,
}

/// What is wrong with an allow comment.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Fault {
    /// `allow_reason_missing`, `allow_code_unknown` or `allow_unused`.
    pub code: &'static str,
    /// The comment's place in the list.
    pub comment: usize,
    /// The problem, as a sentence without its full stop.
    pub message: String,
    /// What to do about it.
    pub help: String,
}

/// What the allow comments of a document do to its findings.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Judged {
    /// For each finding, the comment that allows it, or `None` when it is
    /// reported.
    pub allowed: Vec<Option<usize>>,
    /// The faults of the comments, in their order.
    pub faults: Vec<Fault>,
}

fn number(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

/// The number of a lint's code: its place in the catalogue.
fn code_number(code: &str) -> Option<u32> {
    CATALOGUE.lints.get_index_of(code).map(number)
}

/// The codes a comment on `code` counts for: its own, and those of the lints
/// that take it over.
// unproved(library): the catalogue is an `IndexMap`
fn stands_for(code: &str) -> impl Iterator<Item = &'static str> {
    CATALOGUE
        .lints
        .values()
        .filter(move |lint| {
            lint.code == code || lint.replaces.values().flatten().any(|old| old == code)
        })
        .map(|lint| lint.code.as_str())
}

/// What `comments` do to `findings`, all of one document.
///
/// `looked_for` says whether the run looked for a code where a comment is: a
/// comment on a code that is off, or whose check did not run, is not called
/// unused.
// unproved(library): the codes are looked up in the catalogue, an `IndexMap`; which findings are
// allowed is `split`'s, which is proved
#[must_use]
pub fn judge(
    comments: &[Allow],
    findings: &[Found<'_>],
    looked_for: impl Fn(&str, &Allow) -> bool,
) -> Judged {
    let mut faults = Vec::new();
    // Each code a comment counts for, and the comment it is of.
    let mut each: Vec<(Comment, usize)> = Vec::new();
    for (at, comment) in comments.iter().enumerate() {
        if let Some((message, help)) = incomplete(comment) {
            faults.push(Fault {
                code: super::codes::ALLOW_REASON_MISSING,
                comment: at,
                message,
                help,
            });
            continue;
        }
        for code in &comment.codes {
            if CATALOGUE.lint(code).is_none() {
                let (message, help) = unknown(code);
                faults.push(Fault {
                    code: super::codes::ALLOW_CODE_UNKNOWN,
                    comment: at,
                    message,
                    help,
                });
                continue;
            }
            let covers = |found: &Found<'_>| {
                found
                    .line
                    .is_some_and(|line| comment.first <= line && line <= comment.last)
                    && stands_for(code).any(|name| name == found.code)
            };
            if !findings.iter().any(covers)
                && stands_for(code).any(|name| looked_for(name, comment))
            {
                faults.push(Fault {
                    code: super::codes::ALLOW_UNUSED,
                    comment: at,
                    message: format!("The allow comment on {code} covers no finding of it"),
                    help: format!("delete {code} from the comment"),
                });
            }
            each.extend(stands_for(code).filter_map(code_number).map(|code| {
                let own = Comment {
                    code,
                    first: number(comment.first),
                    last: number(comment.last),
                    reason_len: number(comment.reason.len()),
                };
                (own, at)
            }));
        }
    }
    // A finding without a line, or of no lint, is one that no comment allows.
    let numbered: Vec<Finding> = findings
        .iter()
        .map(|found| match (code_number(found.code), found.line) {
            (Some(code), Some(line)) => Finding {
                code,
                line: number(line),
                allow: found.allow,
            },
            _ => Finding {
                code: 0,
                line: 0,
                allow: false,
            },
        })
        .collect();
    let own: Vec<Comment> = each.iter().map(|(comment, _)| *comment).collect();
    Judged {
        allowed: split(&numbered, &own)
            .into_iter()
            .map(|found| Some(each.get(found?)?.1))
            .collect(),
        faults,
    }
}

/// Why `comment` has no effect at all: it names no code, or gives no reason.
// unproved(no-promise): the wording of a message, by which part is missing
fn incomplete(comment: &Allow) -> Option<(String, String)> {
    let form = |codes: &str| format!("write # {MARKER} {codes} {DASHES} <reason>");
    if comment.codes.is_empty() {
        return Some((
            "The allow comment names no code, so it allows nothing".to_owned(),
            form("<code>"),
        ));
    }
    comment.reason.is_empty().then(|| {
        (
            "The allow comment gives no reason, so it allows nothing".to_owned(),
            form(&comment.codes.join(", ")),
        )
    })
}

/// Why a comment on `code`, which is no lint's, allows nothing.
// unproved(no-promise): the wording of a message, by what the name is
fn unknown(code: &str) -> (String, String) {
    let quoted = repr::quote(code);
    if GROUPS.contains(&code) {
        return (
            format!("The allow comment names the group {quoted}, and allows only codes"),
            "name each code it is about".to_owned(),
        );
    }
    if CATALOGUE.validate_only.contains(code) {
        return (
            format!("The allow comment names {quoted}, which only opentide validate reports"),
            "correct what validate reports: no comment allows it".to_owned(),
        );
    }
    if let Some((_, replacement)) = RETIRED_CODES.iter().find(|(old, _)| *old == code) {
        return (
            format!("The allow comment names {quoted}, which is retired: {replacement}"),
            "name a code that lint reports".to_owned(),
        );
    }
    let near = suggest::closest(code, CATALOGUE.lints.keys().map(String::as_str));
    (
        format!("The allow comment names {quoted}, which is no code of a lint"),
        near.map_or_else(
            || "name the code as the finding shows it".to_owned(),
            |near| format!("did you mean {near}?"),
        ),
    )
}

/// Text to insert in a document.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Insertion {
    /// The line, from 1.
    pub line: usize,
    /// The column it goes before, from 1, in characters.
    pub column: usize,
    /// The text.
    pub text: String,
}

/// What to write so that a comment names `code` for a finding on `line`: the
/// comment, for the author to end with a reason, or the code alone where the
/// line has one already. `None` where no comment can cover the line, or one
/// that does names the code.
// unproved(library): where a comment can stand is saphyr-parser's answer
// (`Document::comment_line`)
#[must_use]
pub fn insertion(document: &Document, line: usize, code: &str) -> Option<Insertion> {
    let comments = read(document);
    let names = |comment: &Allow| comment.codes.iter().any(|name| name == code);
    if comments
        .iter()
        .any(|comment| comment.first <= line && line <= comment.last && names(comment))
    {
        return None;
    }
    let line = document.comment_line(line)?;
    if let Some(comment) = comments
        .iter()
        .find(|comment| comment.line == line && !comment.alone)
    {
        let sign = if comment.codes.is_empty() { "" } else { "," };
        return Some(Insertion {
            line,
            column: comment.codes_end,
            text: format!("{sign} {code}"),
        });
    }
    let text = opentide_core::text::lines(document.source()).nth(line - 1)?;
    Some(Insertion {
        line,
        column: text.trim_end().chars().count() + 1,
        text: format!("  # {MARKER} {code} {DASHES} "),
    })
}
