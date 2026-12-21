//! Text helpers every section shares.
//!
//! Values reach a page from YAML, vocabularies and platform models. These
//! turn them into Markdown that renders the same on every flavour: no raw
//! newlines inside table cells, no unescaped pipes, code spans that hold
//! backticks.
//!
//! [`code_span`] and [`markdown_lines`] are the one copy for every place
//! that writes Markdown, the command line's job summaries included (#1957).

mod blocks;
mod containers;
mod html;
mod markdown;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Whitespace runs collapsed to one space, the ends trimmed.
pub(crate) fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A name (an object's, a signal's) as Markdown text that renders as
/// itself: `\\`, `[`, `]`, `<`, `>`, `*` and `~` backslash-escaped, and `_`
/// unless it sits between two letters or digits, so a name cannot open a link
/// (`[x](javascript:…)`), an image, raw HTML (`<b>`) or emphasis (`*x*`,
/// `_x_`, `~~x~~`, #2873).
///
/// A code span (a backtick run, the text, a closing run of the same length)
/// is kept as it is when it is on one line: nothing in it is Markdown, and a
/// backslash there would show. One that holds a line break is not kept (#2800):
/// a blank line, or a line that starts a block, ends the paragraph and the
/// span with it, so the "code" would be live Markdown. Its backticks are
/// escaped and what is between them is escaped like any text.
///
/// Callers collapse multi-line text to one line first; the escaping covers
/// inline structure only (a line that starts a block, such as `#` or a list
/// marker, is not escaped).
pub fn markdown_text(text: &str) -> String {
    // The bytes are the text's characters and ASCII, so UTF-8; `markdown`
    // proves what they say, not their encoding, so the conversion keeps a
    // fallback that is never taken.
    String::from_utf8(markdown::markdown_bytes(text))
        .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
}

/// `text` cut after the first run of exactly `length` backticks: the code and
/// that closing run, then what follows; `None` when no run closes the span.
/// The cut is [`closing_cut`], proved (#2923): a char boundary, and the end of
/// the first maximal run of `length` backticks, found in one pass.
#[cfg(test)]
fn closing_code_span(text: &str, length: usize) -> Option<(&str, &str)> {
    let cut = closing_cut(text, length)?;
    text.split_at_checked(cut)
}

/// One table cell of free text: one line, pipes escaped, `-` when empty.
pub fn table_cell(text: &str) -> String {
    let out = escape_pipes(&collapse(text));
    if out.is_empty() { "-".to_owned() } else { out }
}

/// `text` as a code span, its white space collapsed ([`code_span`]); empty
/// when the text is.
pub fn inline_code(text: &str) -> String {
    let text = collapse(text);
    if text.is_empty() {
        return String::new();
    }
    code_span(&text)
}

/// `text` as a code span on one line: fenced with a run of backticks longer
/// than any it holds. Nothing in it is escaped; empty when the text is, as
/// CommonMark has no empty code span (`` `` `` is two backticks as text).
///
/// Each line ending (`\n`, `\r\n`, a lone `\r`) becomes a space, which is how
/// a code span renders it. A line ending cannot stay: a blank line, or a line
/// that starts a block (`>`, `#`, a list marker, a fence), ends the paragraph
/// and the span with it, and what follows is Markdown (#2801).
///
/// It is padded with a space inside the fence when it starts or ends with a
/// backtick, which would otherwise join the fence, and when it starts and
/// ends with a space, of which CommonMark strips one from each end.
pub fn code_span(text: &str) -> String {
    if text.is_empty() {
        return String::new();
    }
    let text = line_endings_as_spaces(text);
    let text = text.as_str();
    // One pass (`fence_len`, proved): growing the fence a backtick at a time
    // with a search of the whole text for each was quadratic (#2922).
    let fence = "`".repeat(fence_len(text));
    let stripped = text.starts_with(' ') && text.ends_with(' ') && !text.chars().all(|c| c == ' ');
    let padding = if stripped || text.starts_with('`') || text.ends_with('`') {
        " "
    } else {
        ""
    };
    format!("{fence}{padding}{text}{padding}{fence}")
}

/// The byte just after the first maximal run of exactly `length` backticks in
/// `text` (CommonMark's closing fence of a code span opened by a run of
/// `length`); `None` when no run has that length.
///
/// Proved (#2923): the result is `close_end` from the start, in one pass; it
/// is a char boundary of `text` (a backtick stands before it), the `length`
/// bytes before it are backticks, and a backtick does not follow them. The
/// scan reads each byte once.
#[verus_spec(r =>
    ensures
        r matches Some(e) ==> {
            &&& close_end(text.spec_bytes(), 0, 0, length as int) == Some(e as int)
            &&& e <= text.spec_bytes().len()
            &&& vstd::utf8::is_char_boundary(text.spec_bytes(), e as int)
            &&& e >= length
            &&& forall|k: int|
                e - length <= k < e ==> text.spec_bytes()[k] == 96u8
            &&& e == text.spec_bytes().len() || text.spec_bytes()[e as int] != 96u8
        },
        r is None ==> close_end(text.spec_bytes(), 0, 0, length as int) is None,
)]
pub(crate) fn closing_cut(text: &str, length: usize) -> Option<usize> {
    let t = text.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(text@);
    }
    let mut i: usize = 0;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == text.spec_bytes(),
            len == t@.len(),
            vstd::utf8::valid_utf8(t@),
            i <= len,
            run <= i,
            close_end(t@, 0, 0, length as int) == close_end(t@, i as int, run as int, length as int),
            forall|k: int| i - run <= k < i ==> t@[k] == 96u8,
        decreases len - i,
    ))]
    while i < len {
        if t[i] == b'`' {
            run += 1;
        } else {
            if run == length && length > 0 {
                proof! {
                    opentide_spec::lemma_ascii_char(t@, i as int - 1);
                }
                return Some(i);
            }
            run = 0;
        }
        i += 1;
    }
    if run == length && length > 0 {
        proof! {
            opentide_spec::lemma_ascii_char(t@, len as int - 1);
        }
        return Some(len);
    }
    None
}

/// The length of a code span's fence for `text`: one backtick longer than
/// its longest run, in one pass (#2922).
///
/// Proved: longer than every run of backticks in `text`, and exactly one
/// longer than one of them (so no longer than it needs to be). `requires`
/// holds for every Rust string: it has fewer characters than bytes, and at
/// most `isize::MAX` bytes.
#[verus_spec(r =>
    requires
        text@.len() < usize::MAX,
    ensures
        forall|i: int| 0 <= i <= text@.len() ==> run_before(text@, i) < r,
        exists|i: int| 0 <= i <= text@.len() && run_before(text@, i) + 1 == r,
)]
pub(crate) fn fence_len(text: &str) -> usize {
    let mut longest: usize = 0;
    let mut run: usize = 0;
    proof_decl! { let ghost mut read: Seq<char> = Seq::empty(); }
    proof_decl! { let ghost mut at: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            read == iter.history(),
            read.len() <= text@.len(),
            text@.len() < usize::MAX,
            run == run_before(read, read.len() as int),
            run <= read.len(),
            longest <= read.len(),
            forall|i: int| 0 <= i <= read.len() ==> #[trigger] run_before(read, i) <= longest,
            0 <= at <= read.len(),
            run_before(read, at) == longest,
    ))]
    for c in text.chars() {
        proof_decl! { let ghost before = read; }
        proof! {
            assert forall|i: int| 0 <= i <= before.len() implies #[trigger] run_before(
                before.push(c),
                i,
            ) == run_before(before, i) by {
                lemma_run_of_push(before, c, i, '`');
            }
            read = before.push(c);
            assert(read[before.len() as int] == c);
        }
        if c == '`' {
            run += 1;
        } else {
            run = 0;
        }
        proof! {
            // The run before the new end is the one before it, one longer
            // after a backtick and none after anything else.
            lemma_run_of_end(before, c, '`');
            assert(run == run_before(read, read.len() as int));
        }
        if run > longest {
            longest = run;
            proof! {
                at = read.len() as int;
            };
        }
        proof! {
            assert forall|i: int| 0 <= i <= read.len() implies #[trigger] run_before(read, i)
                <= longest by {
                if i < read.len() {
                    assert(run_before(read, i) == run_before(before, i));
                }
            }
        };
    }
    proof! {
        assert(read =~= text@);
    }
    longest + 1
}

/// Every `|` not already escaped, escaped: a `|` after an odd run of
/// backslashes is escaped already; after an even run (`\\|`) the
/// backslashes escape each other, and the `|` would end the cell.
///
/// Proved: the result is `text` with a `\` added before each `|` that
/// follows an even run of backslashes (`pipes_escaped`), and no `|` of it
/// follows an even run (`pipes_safe`). `requires` holds for every Rust
/// string, as for [`fence_len`].
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
#[verus_spec(r =>
    requires
        text@.len() < usize::MAX,
    ensures
        r@ == pipes_escaped(text@),
        pipes_safe(r@),
)]
pub(crate) fn escape_pipes(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut backslashes = 0usize;
    proof_decl! { let ghost mut read: Seq<char> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            read == iter.history(),
            read.len() <= text@.len(),
            text@.len() < usize::MAX,
            out@ == pipes_escaped(read),
            backslashes == run_of(read, read.len() as int, '\\'),
            backslashes == run_of(out@, out@.len() as int, '\\'),
            backslashes <= read.len(),
            pipes_safe(out@),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost before = read; }
        proof_decl! { let ghost old_out = out@; }
        proof! {
            read = before.push(c);
            assert(read.drop_last() =~= before);
            assert(read.last() == c);
        }
        if c == '|' && backslashes % 2 == 0 {
            out.push('\\');
            proof! {
                lemma_run_of_end(old_out, '\\', '\\');
            };
        }
        proof_decl! { let ghost mid = out@; }
        out.push(c);
        proof! {
            // The run before the new `|` (or any character) is the run `mid`
            // ends with; every earlier index keeps its run.
            lemma_run_of_end(mid, c, '\\');
            lemma_run_of_end(before, c, '\\');
            assert(out@ == mid.push(c));
            assert forall|i: int| 0 <= i < mid.len() && #[trigger] mid[i] == '|' implies run_of(
                mid,
                i,
                '\\',
            ) % 2 == 1 by {
                if mid.len() > old_out.len() {
                    assert(mid == old_out.push('\\'));
                    assert(mid[i] == old_out[i]);
                    lemma_run_of_push(old_out, '\\', i, '\\');
                }
            }
            assert forall|i: int| 0 <= i < out@.len() && #[trigger] out@[i] == '|' implies run_of(
                out@,
                i,
                '\\',
            ) % 2 == 1 by {
                if i < mid.len() {
                    assert(out@[i] == mid[i]);
                    lemma_run_of_push(mid, c, i, '\\');
                } else {
                    lemma_run_of_push(mid, c, i, '\\');
                }
            }
            reveal_with_fuel(pipes_escaped, 2);
        }
        backslashes = if c == '\\' { backslashes + 1 } else { 0 };
    }
    proof! {
        assert(read =~= text@);
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Where a code span closes, read byte by byte: `run` is the number of
/// backticks just before byte `i`. A run that ends (a byte that is no
/// backtick, or the end of the text) at exactly `n > 0` closes the span there;
/// any other run is passed over. The reference scan [`closing_cut`] is proved
/// to be (#2923).
pub(crate) open spec fn close_end(s: Seq<u8>, i: int, run: int, n: int) -> Option<int>
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        if run == n && n > 0 {
            Some(i)
        } else {
            None
        }
    } else if s[i] == 96u8 {
        close_end(s, i + 1, run + 1, n)
    } else if run == n && n > 0 {
        Some(i)
    } else {
        close_end(s, i + 1, 0, n)
    }
}

/// The length of the run of `c` just before index `i` of `s`: none before
/// the start, past the end or after another character.
pub open spec fn run_of(s: Seq<char>, i: int, c: char) -> nat
    decreases i,
{
    if i <= 0 || i > s.len() {
        0
    } else if s[i - 1] == c {
        run_of(s, i - 1, c) + 1
    } else {
        0
    }
}

/// The run of backticks just before index `i` of `s`.
pub open spec fn run_before(s: Seq<char>, i: int) -> nat {
    run_of(s, i, '`')
}

/// A run before `i` reads only the text before `i`: one character more after
/// it leaves it as it was.
proof fn lemma_run_of_push(s: Seq<char>, d: char, i: int, c: char)
    requires
        0 <= i <= s.len(),
    ensures
        run_of(s.push(d), i, c) == run_of(s, i, c),
    decreases i,
{
    if i > 0 {
        assert(s.push(d)[i - 1] == s[i - 1]);
        lemma_run_of_push(s, d, i - 1, c);
    }
}

/// The run at the end after one character more: one longer after a `c`,
/// none after anything else.
proof fn lemma_run_of_end(s: Seq<char>, d: char, c: char)
    ensures
        run_of(s.push(d), s.len() + 1 as int, c) == if d == c {
            run_of(s, s.len() as int, c) + 1
        } else {
            0
        },
{
    lemma_run_of_push(s, d, s.len() as int, c);
    assert(s.push(d)[s.len() as int] == d);
}

/// `text` with `|` escaped where it would end a table cell: a `\` added
/// before each `|` that follows an even run of backslashes (none counts), as
/// [`escape_pipes`] writes it.
pub open spec fn pipes_escaped(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        let before = text.drop_last();
        let c = text.last();
        let added = if c == '|' && run_of(before, before.len() as int, '\\') % 2 == 0 {
            seq!['\\', '|']
        } else {
            seq![c]
        };
        pipes_escaped(before) + added
    }
}

/// Whether every `|` of `s` follows an odd run of backslashes: escaped, so no
/// `|` ends a table cell.
pub open spec fn pipes_safe(s: Seq<char>) -> bool {
    forall|i: int| 0 <= i < s.len() && #[trigger] s[i] == '|' ==> run_of(s, i, '\\') % 2 == 1
}

} // verus!

/// `text` with each line ending (`\r\n` is one) replaced by a space.
fn line_endings_as_spaces(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    while at < text.len() {
        let (end, next) = opentide_core::text::next_line(text, at);
        out.push_str(text.get(at..end).unwrap_or_default());
        if next > end {
            out.push(' ');
        }
        at = next;
    }
    out
}

/// The lines of `text` as Markdown reads them: a line ends at `\n`, `\r\n`
/// or a lone `\r` (CommonMark), and a line ending at the end of the text
/// starts no line after it. A writer that must keep text on one line, a
/// table cell, joins these. They are `opentide_core::text::lines`, the one
/// line iterator (#2928).
pub fn markdown_lines(text: &str) -> impl Iterator<Item = &str> {
    opentide_core::text::lines(text)
}

/// `text` without ATT&CK's inline `(Citation: …)` markers, and the blanks
/// before each.
pub(crate) fn strip_citations(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, marker)) = rest.split_once("(Citation:") {
        // An unclosed marker is text.
        let Some((_, after)) = marker.split_once(')') else {
            break;
        };
        out.push_str(before.trim_end());
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Whether `candidate` ends with an abbreviation that does not end a
/// sentence (`e.g.`, `i.e.`, `etc.`, `vs.`, `ex.`).
fn ends_with_abbreviation(candidate: &str) -> bool {
    let lower = candidate.to_lowercase();
    ["e.g.", "i.e.", "etc.", "vs.", "ex."].iter().any(|word| {
        lower.strip_suffix(word).is_some_and(|before| {
            before
                .chars()
                .next_back()
                .is_none_or(|c| !(c.is_alphanumeric() || c == '_'))
        })
    })
}

/// The opening sentence of `text`, citations removed, at most `limit`
/// characters: it ends at `.`, `!` or `?` followed by a blank and a capital,
/// a `[` or a `(`.
pub(crate) fn first_sentence(text: &str, limit: usize) -> String {
    let collapsed = collapse(&strip_citations(text));
    if collapsed.is_empty() {
        return String::new();
    }
    let chars: Vec<(usize, char)> = collapsed.char_indices().collect();
    for (position, &(at, c)) in chars.iter().enumerate() {
        if c != ' ' || position == 0 {
            continue;
        }
        let before = chars[position - 1].1;
        let after = chars.get(position + 1).map(|&(_, c)| c);
        if matches!(before, '.' | '!' | '?')
            && after.is_some_and(|c| c.is_ascii_uppercase() || c == '[' || c == '(')
        {
            #[expect(
                clippy::string_slice,
                reason = "`at` is a `char_indices` offset, so a char boundary"
            )]
            let candidate = &collapsed[..at];
            if ends_with_abbreviation(candidate) {
                continue;
            }
            return truncate(candidate, limit);
        }
    }
    truncate(&collapsed, limit)
}

/// `text`, whitespace collapsed, cut at `limit` characters on a word
/// boundary, with an ellipsis.
pub(crate) fn truncate(text: &str, limit: usize) -> String {
    let collapsed = collapse(text);
    if collapsed.chars().count() <= limit {
        return collapsed;
    }
    let cut: String = collapsed.chars().take(limit.saturating_sub(1)).collect();
    let cut = cut.rsplit_once(' ').map_or(cut.as_str(), |(head, _)| head);
    format!("{}…", cut.trim_end_matches([' ', ',', ';', ':']))
}

/// `1 rule`, `3 rules`.
pub(crate) fn plural(count: usize, singular: &str) -> String {
    plural_as(count, singular, &format!("{singular}s"))
}

/// `1 entry`, `3 entries`.
pub(crate) fn plural_as(count: usize, singular: &str, plural: &str) -> String {
    format!("{count} {}", if count == 1 { singular } else { plural })
}

/// Values one per line inside a table cell.
pub(crate) fn join_lines<I, S>(values: I) -> String
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    values
        .into_iter()
        .filter(|value| !value.as_ref().is_empty())
        .map(|value| value.as_ref().to_owned())
        .collect::<Vec<_>>()
        .join("<br>")
}

/// Markdown blocks separated by exactly one blank line: each without its
/// leading and trailing newlines, blank ones left out.
pub(crate) fn join<I, S>(parts: I) -> String
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    parts
        .into_iter()
        .filter(|part| !part.as_ref().trim().is_empty())
        .map(|part| part.as_ref().trim_matches('\n').to_owned())
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// Author Markdown with its raw HTML made inert: a `<` that would open a tag,
/// a closing tag, a comment, a declaration or a processing instruction
/// (`<b`, `</b`, `<!--`, `<?`) is written `&lt;`, which every renderer shows as
/// `<` and none runs (#2820). Emphasis, lists, links and the rest of the
/// author's Markdown are kept.
///
/// What is left as written is only what is certainly not Markdown or HTML in
/// every renderer: a fenced code block that opens at the start of a line
/// (CommonMark's fence rules), a code span on one line, a
/// backslash-escaped `<`, and a `<` that opens nothing (`a < b`). When the
/// structure is open to doubt the `<` is escaped, which shows as the same
/// text in prose and as `&lt;` in code, never as markup: a span that runs
/// over a line break, a line with a `|` (a table row splits cells there), a
/// line with `\``, a line whose backtick runs could pair with an earlier
/// unpaired run of the same length, a fence indented or inside a list or
/// quote, and an indented code block. A bare autolink (`https://…`, `www.…`,
/// an email) stays: it is the author's content and every renderer reads it
/// the same. An angle autolink (`<https://…>`) is escaped, as it looks like
/// a tag.
///
/// The text is read as a block inside a page, and as Markdown without
/// metadata blocks. A `---` or `+++` block is front matter only at the start
/// of a document, in every reader the pages are for (GitHub, GitLab, the site's
/// front matter plugin); the writer's fence rules do not model it, so
/// `---\n```\n---\n<script>` read with metadata blocks leaves its `<script>`
/// raw. `pulldown-cmark`'s metadata option is not that reading: it takes such a
/// block after any block, not only at the start. The text cannot start a page
/// (its one caller, `prose`, sits in a section or a lead, after the page's own
/// front matter or title: `page::Page::render`), and `text::tests` holds the
/// limit, the claim and the reader's difference.
/// A new caller must not use it for a whole file or document: its text would start
/// the document, and a leading `---` or `+++` block is front matter.
pub(crate) fn escape_html(text: &str) -> String {
    // Renderers disagree on a lone CR (CommonMark ends a line with it, others
    // do not), so no fence or span in such text is certain: escape them all.
    let bytes = if has_lone_cr(text) {
        html::tags_bytes(text.as_bytes(), false).0
    } else {
        blocks::escape_blocks(text.as_bytes())
    };
    // The bytes are the text's, with `&lt;` for some `<`: UTF-8, as `blocks`
    // and `html` prove what they say, not their encoding, so the conversion
    // keeps a fallback that is never taken.
    String::from_utf8(bytes)
        .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
}

/// Whether `text` has a `\r` that no `\n` follows.
fn has_lone_cr(text: &str) -> bool {
    let mut at = 0;
    while at < text.len() {
        let (end, next) = opentide_core::text::next_line(text, at);
        if next - end == 1 && text.as_bytes().get(end) == Some(&b'\r') {
            return true;
        }
        at = next;
    }
    false
}

/// `str.title()` for the type and direction words tables show.
pub(crate) fn title_case(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut start = true;
    for c in text.chars() {
        if c.is_alphabetic() {
            if start {
                out.extend(c.to_uppercase());
            } else {
                out.extend(c.to_lowercase());
            }
            start = false;
        } else {
            out.push(c);
            start = true;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
    use std::collections::HashSet;

    /// The scan `closing_cut` replaced (#2923): split at each backtick and
    /// read the run after it.
    fn old_closing_code_span(text: &str, length: usize) -> Option<(&str, &str)> {
        let mut searched = text;
        while let Some((_, run_on)) = searched.split_once('`') {
            let tail = run_on.trim_start_matches('`');
            if run_on.len() - tail.len() + 1 == length {
                let cut = text.len() - tail.len();
                return text.split_at_checked(cut);
            }
            searched = tail;
        }
        None
    }

    /// Every text of up to seven characters of backticks, a letter, a line
    /// break and a two-byte and a four-byte character, and every run length
    /// from none to four, is cut where the old scan cut it.
    #[test]
    fn the_proved_cut_is_where_the_old_scan_cut() {
        let alphabet = ['`', '`', 'a', '\n', 'é', '😀'];
        let mut texts = vec![String::new()];
        let mut level = texts.clone();
        for _ in 0..7 {
            level = level
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(level.iter().cloned());
        }
        for text in &texts {
            for length in 0..=4 {
                assert_eq!(
                    closing_code_span(text, length),
                    old_closing_code_span(text, length),
                    "{text:?} {length}"
                );
            }
        }
    }

    /// A million backticks in runs of two scan in one pass: the cut is found
    /// at the first run of three, and none of two is.
    #[test]
    fn the_cut_reads_each_byte_once() {
        let text = "``a".repeat(500_000) + "```";
        assert_eq!(closing_cut(&text, 3), Some(text.len()));
        assert_eq!(closing_cut(&"``a".repeat(500_000), 3), None);
    }

    /// `escape_html` as it was before its block reading moved onto bytes
    /// (#3318): `str` scans and a `HashSet` of open runs. The tests hold the
    /// bytes version to it.
    fn old_escape_html(text: &str) -> String {
        // Renderers disagree on a lone CR (CommonMark ends a line with it, others
        // do not), so no fence or span in such text is certain: escape them all.
        if has_lone_cr(text) {
            return escape_tags(text, false, &mut HashSet::new());
        }
        let mut out = String::with_capacity(text.len());
        // Lengths of backtick runs that an earlier line left unpaired: one of
        // them can pair with a later run of its length, anywhere in the block.
        let mut open_runs: HashSet<usize> = HashSet::new();
        // The fence that is open: its character and length.
        let mut fence: Option<(char, usize)> = None;
        // Set by a fence the renderer may open or close where this does not (one
        // indented or inside a list or quote): which later line opens a fence is
        // then in doubt, so none is trusted.
        let mut fences_in_doubt = false;
        for line in text.split_inclusive('\n') {
            match fence {
                Some(open) => {
                    out.push_str(line);
                    if fence_closes(line, open) {
                        fence = None;
                    }
                }
                None => {
                    let marker = fence_marker(line).filter(|_| !fences_in_doubt);
                    if let Some(marker) = marker {
                        out.push_str(line);
                        fence = Some(marker);
                    } else {
                        fences_in_doubt |= looks_like_fence(line);
                        out.push_str(&escape_line(line, &mut open_runs));
                    }
                }
            }
        }
        out
    }

    /// The fence character and length when `line` opens a fenced code block:
    /// three or more backticks or tildes at the start of the line. A fence
    /// indented, or inside a list item or a quote, ends with its container, so
    /// only one at column 0 is trusted. A backtick fence's info string cannot
    /// hold a backtick (`` ```x` `` is a paragraph, not a fence); a tilde
    /// fence's can.
    fn fence_marker(line: &str) -> Option<(char, usize)> {
        let body = line.trim_end_matches(['\n', '\r']);
        let c = body.chars().next().filter(|c| matches!(c, '`' | '~'))?;
        let run = body.chars().take_while(|d| *d == c).count();
        let info = body.trim_start_matches(c);
        (run >= 3 && !(c == '`' && info.contains('`'))).then_some((c, run))
    }

    /// Whether `line` could open a fence in a renderer: three backticks or tildes
    /// after white space, quote marks and list markers of any depth.
    fn looks_like_fence(line: &str) -> bool {
        // A footnote label (#3347) may open on an earlier line, so any `]:` that
        // a fence-looking rest follows counts.
        plain_looks_like_fence(line)
            || line
                .match_indices("]:")
                .any(|(at, _)| line.get(at + 2..).is_some_and(plain_looks_like_fence))
    }

    /// [`looks_like_fence`] with no footnote label.
    fn plain_looks_like_fence(line: &str) -> bool {
        let mut rest = line.trim_start_matches([' ', '\t']);
        loop {
            let body = if let Some(tail) = rest.strip_prefix(['>', '-', '*', '+']) {
                tail
            } else {
                let digits = rest.trim_start_matches(|c: char| c.is_ascii_digit());
                match digits.strip_prefix(['.', ')']) {
                    Some(tail) if digits.len() < rest.len() => tail,
                    _ => break,
                }
            };
            rest = body.trim_start_matches([' ', '\t']);
        }
        ["```", "~~~"].iter().any(|fence| rest.starts_with(fence))
    }

    /// Whether `line` closes the fence `(c, n)`: at most three spaces, a run of
    /// `c` at least `n` long, then only spaces and tabs.
    fn fence_closes(line: &str, (c, n): (char, usize)) -> bool {
        let body = line.trim_end_matches(['\n', '\r']);
        let trimmed = body.trim_start_matches(' ');
        if body.len() - trimmed.len() > 3 {
            return false;
        }
        let rest = trimmed.trim_start_matches(c);
        trimmed.len() - rest.len() >= n && rest.trim_matches([' ', '\t']).is_empty()
    }

    /// The lengths of the maximal backtick runs of `line`.
    fn backtick_runs(line: &str) -> Vec<usize> {
        let mut runs = Vec::new();
        let mut rest = line;
        while let Some((_, from)) = rest.split_once('`') {
            let after = from.trim_start_matches('`');
            runs.push(from.len() - after.len() + 1);
            rest = after;
        }
        runs
    }

    /// [`escape_html`] over one line outside fenced code; `open_runs` carries the
    /// backtick runs earlier lines left unpaired.
    fn escape_line(line: &str, open_runs: &mut HashSet<usize>) -> String {
        let runs = backtick_runs(line);
        let doubtful = line.contains('|')
            || line.contains("\\`")
            || runs.iter().any(|run| open_runs.contains(run));
        if doubtful {
            // A backslash before a run escapes its first backtick: the run that
            // is left is one shorter.
            open_runs.extend(runs.iter().flat_map(|run| [*run, run.saturating_sub(1)]));
            return escape_tags(line, false, open_runs);
        }
        escape_tags(line, true, open_runs)
    }

    /// `line` with each `<` that opens a tag escaped; with `spans`, a code span on
    /// the line is kept and a run that pairs with nothing is added to `open_runs`.
    fn escape_tags(line: &str, spans: bool, open_runs: &mut HashSet<usize>) -> String {
        // The bytes are the line's, with `&lt;` for some `<`: UTF-8, as `html`
        // proves what they say, not their encoding, so the conversion keeps a
        // fallback that is never taken.
        let (bytes, unpaired) = html::tags_bytes(line.as_bytes(), spans);
        open_runs.extend(unpaired);
        String::from_utf8(bytes)
            .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
    }

    /// `escape_tags` before it was proved (#2923), character by character.
    fn old_escape_tags(line: &str, spans: bool, open_runs: &mut HashSet<usize>) -> String {
        let mut out = String::with_capacity(line.len());
        let mut rest = line;
        while let Some(c) = rest.chars().next() {
            let mut chars = rest.chars();
            chars.next();
            let after_c = chars.as_str();
            match c {
                '`' if spans => {
                    let after = rest.trim_start_matches('`');
                    let run = rest.len() - after.len();
                    out.extend(std::iter::repeat_n('`', run));
                    rest = after;
                    if let Some((code, tail)) = closing_code_span(after, run) {
                        out.push_str(code);
                        rest = tail;
                    } else {
                        open_runs.insert(run);
                    }
                }
                '\\' => {
                    out.push('\\');
                    rest = after_c;
                    if let Some(next) = rest.chars().next() {
                        out.push(next);
                        let mut chars = rest.chars();
                        chars.next();
                        rest = chars.as_str();
                    }
                }
                '<' if after_c
                    .chars()
                    .next()
                    .is_some_and(|n| n.is_ascii_alphabetic() || matches!(n, '/' | '!' | '?')) =>
                {
                    out.push_str("&lt;");
                    rest = after_c;
                }
                _ => {
                    out.push(c);
                    rest = after_c;
                }
            }
        }
        out
    }

    /// Every line of up to six characters from a set that holds each case of
    /// the writer (a tag opener of each kind, a `<` that opens none, a
    /// backslash, a backtick, a two-byte character), with and without code
    /// spans, is written as the old loop wrote it, and leaves the same runs
    /// unpaired.
    #[test]
    fn the_proved_tags_are_the_old_ones() {
        let alphabet = ['<', 'a', '/', '!', '?', '\\', '`', 'é', ' '];
        let mut level = vec![String::new()];
        let mut texts = level.clone();
        for _ in 0..6 {
            level = level
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(level.iter().cloned());
        }
        for text in &texts {
            for spans in [false, true] {
                let (mut new_runs, mut old_runs) = (HashSet::new(), HashSet::new());
                assert_eq!(
                    escape_tags(text, spans, &mut new_runs),
                    old_escape_tags(text, spans, &mut old_runs),
                    "{text:?} spans={spans}"
                );
                assert_eq!(new_runs, old_runs, "{text:?} spans={spans}");
            }
        }
    }

    /// Every document of up to five pieces from a set that holds each case of
    /// the block reading (fences of both characters and of two lengths, an
    /// indented or listed fence, line breaks and a lone `\r`, backtick runs of
    /// three lengths, a `|`, a backslash, a tag opener) is written as the old
    /// loop wrote it, and a random one of up to forty characters as well.
    #[test]
    fn the_bytes_loop_is_the_old_one() {
        let pieces = [
            "`", "``", "```", "~~~", "\n", "\r", "<b", "|", "\\", " ", "- ", "a",
        ];
        let mut level = vec![String::new()];
        for _ in 0..5 {
            level = level
                .iter()
                .flat_map(|t| pieces.iter().map(move |p| format!("{t}{p}")))
                .collect();
            for text in &level {
                assert_eq!(escape_html(text), old_escape_html(text), "{text:?}");
            }
        }
        let mut runner = proptest::test_runner::TestRunner::default();
        runner
            .run(&"[`~<b/!?|\\\n\r 1.>*a-]{0,40}", |text| {
                prop_assert_eq!(escape_html(&text), old_escape_html(&text));
                Ok(())
            })
            .unwrap();
    }

    /// A fence after a footnote label is a fence to a renderer (`[^a]: ```` opens
    /// one in remark-gfm and pulldown-cmark, #3347): the writer trusts no fence
    /// after it, so a fence at column 0 does not hide the `<b>` after it.
    #[test]
    fn a_fence_after_a_footnote_label_puts_later_fences_in_doubt() {
        let doc = "[^a]: ```\n<b>\n```\n<b>\n";
        assert_eq!(escape_html(doc), "[^a]: ```\n&lt;b>\n```\n&lt;b>\n");
        let out = escape_html(doc);
        assert!(!has_raw_html(&out, page_options()), "{out:?}");
        assert_eq!(escape_html("- [^a]: ~~~\n<b>\n"), "- [^a]: ~~~\n&lt;b>\n");
        // A backslash may or may not escape the `]` that ends the label, and a
        // `[` may end it: a fence after any `]:` is a fence in doubt.
        for label in ["[^a\\]]:", "[^a\\]b]:", "[^a\\]:", "[^a[b]]:", "[^a\\\\]:"] {
            let doc = format!("{label} ```\n<b>\n```\n<b>\n");
            let out = escape_html(&doc);
            assert_eq!(
                out,
                format!("{label} ```\n&lt;b>\n```\n&lt;b>\n"),
                "{doc:?}"
            );
            assert!(!has_raw_html(&out, page_options()), "{out:?}");
        }
        assert_eq!(escape_html("[^a ~~~\n~~~\n<b>\n"), "[^a ~~~\n~~~\n<b>\n");
    }

    /// The readers the pages are for: every extension, but not
    /// `pulldown-cmark`'s metadata blocks, which are not front matter (they
    /// are read after any block, not only at the start of a document).
    fn page_options() -> Options {
        Options::all()
            - Options::ENABLE_YAML_STYLE_METADATA_BLOCKS
            - Options::ENABLE_PLUSES_DELIMITED_METADATA_BLOCKS
    }

    /// The script of the test documents is read as HTML (a page's own
    /// generated-by comment is HTML too, and is not looked for).
    fn has_raw_html(markdown: &str, options: Options) -> bool {
        Parser::new_ext(markdown, options).any(|event| match event {
            Event::Html(html) | Event::InlineHtml(html) => html.contains("<script"),
            _ => false,
        })
    }

    const METADATA_FENCES: [&str; 2] = ["---", "+++"];

    fn metadata_doc(fence: &str) -> String {
        format!("{fence}\n```\n{fence}\n<script>x</script>\n```\n")
    }

    /// The limit of `escape_html`: text that starts a whole document is read
    /// with front matter at its start, which the fence rules do not model.
    #[test]
    fn escape_html_is_for_text_inside_a_page() {
        for fence in METADATA_FENCES {
            let doc = metadata_doc(fence);
            assert!(has_raw_html(&escape_html(&doc), Options::all()), "{doc:?}");
        }
    }

    /// The claim that makes the limit harmless: a page's prose follows its
    /// front matter or its title, so a `---` or `+++` block in prose is not the
    /// document's front matter.
    #[test]
    fn prose_never_starts_a_page() {
        use super::super::flavor::Flavor;
        use super::super::page::{Page, Section};
        for fence in METADATA_FENCES {
            let prose = escape_html(&metadata_doc(fence));
            for frontmatter in [false, true] {
                let mut page = Page::new(Flavor::Generic, "T", frontmatter, "crumb\n".to_owned());
                page.add_lead([prose.clone()]);
                page.add(Section::new("S", [prose.clone()]));
                let rendered = page.render();
                assert!(
                    rendered.starts_with(if frontmatter { "---\ntitle: " } else { "crumb" }),
                    "{rendered:?}"
                );
                assert!(!has_raw_html(&rendered, page_options()), "{rendered:?}");
            }
        }
    }

    /// `pulldown-cmark`'s metadata option reads the block after a title, which
    /// no page reader does: why `page_options` leaves it out.
    #[test]
    fn pulldown_reads_metadata_blocks_after_the_start() {
        let doc = format!("# T\n\n{}", escape_html(&metadata_doc("---")));
        assert!(has_raw_html(&doc, Options::all()), "{doc:?}");
        assert!(!has_raw_html(&doc, page_options()), "{doc:?}");
    }

    #[test]
    fn escape_html_makes_markup_inert_and_keeps_the_rest() {
        assert_eq!(
            escape_html("<img src=x onerror=alert(1)>"),
            "&lt;img src=x onerror=alert(1)>"
        );
        assert_eq!(
            escape_html("<script>x</script>"),
            "&lt;script>x&lt;/script>"
        );
        assert_eq!(escape_html("a <!-- c --> b"), "a &lt;!-- c --> b");
        assert_eq!(escape_html("a < b and 1<2"), "a < b and 1<2");
        assert_eq!(
            escape_html("`<b>` and ``a <i> ` b``"),
            "`<b>` and ``a <i> ` b``"
        );
        assert_eq!(escape_html("\\<b>"), "\\<b>");
        let fenced = "x <b>\n```html\n<script>\n```\n<i>\n~~~\n<u>\n";
        assert_eq!(
            escape_html(fenced),
            "x &lt;b>\n```html\n<script>\n```\n&lt;i>\n~~~\n<u>\n"
        );
        let autolink = "see https://example.com/a_b and www.example.com, me@example.com *bold*";
        assert_eq!(escape_html(autolink), autolink);
    }

    /// Whether the renderer reads any raw HTML in `text`.
    fn has_html(text: &str) -> bool {
        Parser::new_ext(text, Options::all()).any(|event| {
            matches!(
                event,
                Event::Html(_) | Event::InlineHtml(_) | Event::Start(Tag::HtmlBlock)
            )
        })
    }

    /// A tilde fence has no such rule, so its content is code.
    #[test]
    fn a_backtick_in_a_backtick_fence_info_string_is_not_a_fence() {
        // CommonMark: "```x`" opens no fence (its info string holds a backtick),
        // so the next line is a paragraph and its tag is raw HTML unless escaped.
        let text = "```x`\n<img src=x onerror=alert(1)>";
        assert!(!has_html(&escape_html(text)), "{:?}", escape_html(text));
        assert_eq!(escape_html(text), "```x`\n&lt;img src=x onerror=alert(1)>");
        let tildes = "~~~x`\n<img src=x>\n~~~\n";
        assert_eq!(escape_html(tildes), tildes);
    }

    /// Each text is a bypass an earlier version of `escape_html` let through:
    /// the renderer pairs backticks, cuts spans and ends fences differently
    /// from a scan of the text alone.
    #[test]
    fn what_the_renderer_structures_differently_is_still_escaped() {
        for text in [
            // A span cannot cross the start of a quote, so the pairs shift.
            "<img onerror=1>`<img onerror=1>\n> `",
            "`\n`<img onerror=1>`",
            "`\n> `q`<img onerror=1>`",
            // An earlier unpaired run pairs with one inside a later span.
            "`\n`` x ` <img onerror=1> ``",
            // A table row splits its cells at a pipe, spans or not.
            "| a | b |\n|-|-|\n| ` | `x` <img onerror=1> `",
            "| a |\n|-|\n| a ` | <img onerror=1> ` |",
            // A lone CR ends the line, and the fence with it.
            "```\n<b>\n```\r<img onerror=1>",
            // A fence in a list item ends with the item.
            "- a\n   ```\n<img onerror=1>",
            "> ```\n<img onerror=1>",
        ] {
            let escaped = escape_html(text);
            assert!(!has_html(&escaped), "{text:?} -> {escaped:?}");
        }
    }

    #[test]
    fn closing_fences_follow_commonmark() {
        // Too short, a different character, text after it, four spaces in:
        // none closes the block, so the tag stays code.
        for closer in ["``", "``  ", "~~~", "``` x", "    ```"] {
            let text = format!("```\n{closer}\n<b>\n");
            assert_eq!(escape_html(&text), text, "{closer:?}");
        }
        // A fence of four is not closed by a run of three (a run shorter than
        // the opening one, of either character).
        for (opener, closer) in [("````", "```"), ("~~~~~", "~~~~"), ("`````", "````")] {
            let text = format!("{opener}\n{closer}\n<b>\n");
            assert_eq!(escape_html(&text), text, "{opener:?} {closer:?}");
        }
        // Longer, three spaces in, trailing white space: it closes.
        for closer in ["````", "   ```", "```  "] {
            let text = format!("```\n{closer}\n<b>\n");
            assert_eq!(
                escape_html(&text),
                format!("```\n{closer}\n&lt;b>\n"),
                "{closer:?}"
            );
        }
    }

    #[test]
    fn backtick_runs_are_the_lengths_of_the_maximal_runs() {
        assert_eq!(backtick_runs("a `` b ``` c ` d"), [2, 3, 1]);
        assert_eq!(backtick_runs("````"), [4]);
        assert!(backtick_runs("no ticks").is_empty());
    }

    proptest! {
        /// The guard: whatever an author writes, the renderer reads no raw
        /// HTML in what `escape_html` returns.
        #[test]
        fn escape_html_leaves_no_html_event(
            text in prop::collection::vec(
                prop::sample::select(vec![
                    "```", "~~~", "````", "``", "`", "<img onerror=1>", "<!--", "<b>", "</b>",
                    "<?x", "\n", "\n\n", "\r", "\r\n", " ", "  ", "   ", "    ", "> ", "- ", "1. ", "* ",
                    "|", "|-|", "\n|-|\n", "\\`", "<a href=\"`\">",
                    "\\", "x", "info", "&", "<", "\t", "#", "|",
                ]),
                0..14,
            ).prop_map(|parts| parts.concat())
        ) {
            let escaped = escape_html(&text);
            prop_assert!(!has_html(&escaped), "{text:?} -> {escaped:?}");
        }

        #[test]
        fn escape_html_leaves_no_html_event_in_random_text(
            text in "[a-z<>/!?&;=\"`~ \n\\*>#.0-9-]{0,80}"
        ) {
            let escaped = escape_html(&text);
            prop_assert!(!has_html(&escaped), "{text:?} -> {escaped:?}");
        }
    }

    #[test]
    fn names_cannot_open_links_or_html() {
        assert_eq!(
            markdown_text("[x](javascript:alert(1)) <b>"),
            "\\[x\\](javascript:alert(1)) \\<b\\>"
        );
        assert_eq!(markdown_text("a\\b"), "a\\\\b");
        assert_eq!(markdown_text("Plain name"), "Plain name");
        assert_eq!(
            markdown_text("Detect `<script>` in `C:\\Windows` <b>"),
            "Detect `<script>` in `C:\\Windows` \\<b\\>"
        );
        assert_eq!(markdown_text("``a`b`` [x]"), "``a`b`` \\[x\\]");
        assert_eq!(markdown_text("open ` [x]"), "open ` \\[x\\]");
        assert_eq!(markdown_text("é`<é>`é <"), "é`<é>`é \\<");
    }

    /// #2800: a backtick pair across a blank line is not a code span in
    /// CommonMark: the paragraph ends first, and what follows is Markdown.
    #[test]
    fn a_backtick_pair_across_a_blank_line_is_not_a_code_span() {
        // The fuzz target's input (`known/docs/markdown-text-blank-line`).
        assert_eq!(
            markdown_text("`\n\n<img src=x>`"),
            "\\`\n\n\\<img src=x\\>`"
        );
        // A line that starts a block ends the paragraph as a blank line does.
        assert_eq!(markdown_text("`a\n> <b>`"), "\\`a\n\\> \\<b\\>`");
        assert_eq!(markdown_text("`a\r\r<b>`"), "\\`a\r\r\\<b\\>`");
        // On one line it is still a code span, kept as it is.
        assert_eq!(markdown_text("`<b>` <i>"), "`<b>` \\<i\\>");
    }

    /// #2801: a paragraph break ends a code span; `code_span` writes one line.
    #[test]
    fn a_code_span_with_a_paragraph_break_stays_one_span() {
        assert_eq!(code_span("`a`\n\n<b>"), "`` `a`  <b> ``");
        assert_eq!(code_span("\n>"), "` >`");
        assert_eq!(code_span("a\r\nb\rc"), "`a b c`");
        for text in [
            "`a`\n\n<b>",
            "\n>",
            "a\n# b",
            "a\n\n- b",
            "a\n```\nb",
            "\n\n",
        ] {
            let span = code_span(text);
            let events: Vec<Event<'_>> = Parser::new(&span).collect();
            assert!(
                matches!(
                    events.as_slice(),
                    [
                        Event::Start(Tag::Paragraph),
                        Event::Code(_),
                        Event::End(TagEnd::Paragraph)
                    ]
                ),
                "{text:?}: {events:?}"
            );
        }
    }

    /// #2800: a heading is one line, whatever its name holds.
    #[test]
    fn a_heading_with_a_line_break_stays_a_heading() {
        use super::super::page::heading;
        assert_eq!(heading(1, &markdown_text("a\n\nb\r\nc")), "# a  b c\n");
    }

    /// `markdown_text` as it was before its proof (#2923), with `fixed` for the
    /// one change the proof made: a single backtick that no later single run
    /// closes is escaped when a line break follows it. Left as it was, a run
    /// written escaped after it (a span across a line break) made a single
    /// backtick for CommonMark to close it with.
    fn old_markdown_text(text: &str, fixed: bool) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        loop {
            let mut chars = rest.chars();
            let Some(c) = chars.next() else {
                break;
            };
            if c == '`' {
                let after = rest.trim_start_matches('`');
                let run = rest.len() - after.len();
                rest = after;
                match old_closing_code_span(after, run) {
                    Some((code, tail)) if !code.contains(['\n', '\r']) => {
                        out.extend(std::iter::repeat_n('`', run));
                        out.push_str(code);
                        rest = tail;
                    }
                    Some(_) => {
                        for _ in 0..run {
                            out.push_str("\\`");
                        }
                    }
                    None if fixed && run == 1 && after.contains(['\n', '\r']) => {
                        out.push_str("\\`");
                    }
                    None => out.extend(std::iter::repeat_n('`', run)),
                }
                continue;
            }
            let intraword = c == '_'
                && out
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_ascii_alphanumeric())
                && chars
                    .as_str()
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric());
            if matches!(c, '\\' | '[' | ']' | '<' | '>' | '*' | '~') || (c == '_' && !intraword) {
                out.push('\\');
            }
            out.push(c);
            rest = chars.as_str();
        }
        out
    }

    /// Every text of up to six characters from backticks, `a`, `_`, `[`, a
    /// backslash, a line break, a carriage return and `é`: the proved writer
    /// is the old one with its one change, and the old one on every text
    /// without a line ending, which is what every caller gives it.
    #[test]
    fn the_proved_writer_is_the_old_one_with_one_change() {
        let alphabet = ['`', '`', 'a', '_', '[', '\\', '\n', '\r', 'é'];
        let mut texts = vec![String::new()];
        let mut level = texts.clone();
        for _ in 0..6 {
            level = level
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(level.iter().cloned());
        }
        let mut changed = 0;
        for text in &texts {
            let new = markdown_text(text);
            assert_eq!(new, old_markdown_text(text, true), "{text:?}");
            let old = old_markdown_text(text, false);
            if !text.contains(['\n', '\r']) {
                assert_eq!(new, old, "{text:?}");
            } else if new != old {
                changed += 1;
                assert!(text.contains('`'), "{text:?}");
            }
        }
        assert!(changed > 0, "the change is exercised");
    }

    /// The writer keeps a `_` between two ASCII letters or digits and no other
    /// character (#3319): the old writer, which asked `is_ascii_alphanumeric`
    /// of each, agrees on every `char`, either side of the `_`.
    #[test]
    fn the_word_rule_is_ascii_alphanumeric_for_each_character() {
        for c in (0..=char::MAX as u32).filter_map(char::from_u32) {
            for text in [format!("é_{c}"), format!("{c}_é"), format!("{c}_{c}")] {
                assert_eq!(
                    markdown_text(&text),
                    old_markdown_text(&text, true),
                    "{text:?}"
                );
            }
        }
    }

    /// A single backtick that nothing closes stays one, and a run written
    /// escaped after it does not close it (#2923): CommonMark does not let a
    /// backslash hide a backtick from the search for the closing run, so the
    /// old writer's `` ` \`\`a `` read as a code span holding a backslash.
    #[test]
    fn an_escaped_run_does_not_close_an_earlier_backtick() {
        let has_code = |text: &str| Parser::new(text).any(|event| matches!(event, Event::Code(_)));
        let text = "` ``a\nb``";
        let old = old_markdown_text(text, false);
        assert_eq!(old, "` \\`\\`a\nb``");
        assert!(has_code(&old), "the old text pairs: {old:?}");
        let new = markdown_text(text);
        assert_eq!(new, "\\` \\`\\`a\nb``");
        assert!(!has_code(&new), "{new:?}");
        // Nothing changes without a line break after the backtick.
        assert_eq!(markdown_text("a ` b"), "a ` b");
        assert_eq!(markdown_text("` `` b"), "` `` b");
        assert_eq!(markdown_text("a\n` b"), "a\n` b");
        assert_eq!(markdown_text("` a\n"), "\\` a\n");
    }

    /// The characters Markdown and HTML are made of, and a few others.
    const ALPHABET: &[&str] = &[
        "`",
        "``",
        "```",
        "\\",
        "<",
        ">",
        "[",
        "]",
        "(",
        ")",
        "!",
        "|",
        "\n",
        "\r",
        "\r\n",
        " ",
        "  ",
        "a",
        "b",
        "&",
        "#",
        "*",
        "_",
        "-",
        "=",
        ":",
        "/",
        "~",
        "\t",
        "é",
        "😀",
        "<b>",
        "<!--",
        "-->",
        "](x)",
        "<http://x>",
        "javascript:",
        "1.",
        "+",
    ];

    fn drawn_text() -> impl Strategy<Value = String> {
        proptest::collection::vec(proptest::sample::select(ALPHABET), 0..32)
            .prop_map(|parts| parts.concat())
    }

    /// A name is never emphasis, strong text or strikethrough (#2873), and a
    /// snake_case name keeps its underscores as they are.
    #[test]
    fn a_name_is_never_emphasis() {
        let options = Options::ENABLE_STRIKETHROUGH;
        for name in [
            "*em*",
            "**strong**",
            "***both***",
            "_em_",
            "__strong__",
            "~~gone~~",
            "~x~",
            "a *b* c",
            "_a_b_",
            "x_ y_",
        ] {
            let paragraph = format!("w {} z", markdown_text(name));
            let events: Vec<Event<'_>> = Parser::new_ext(&paragraph, options).collect();
            assert!(
                !events.iter().any(|event| matches!(
                    event,
                    Event::Start(Tag::Emphasis | Tag::Strong | Tag::Strikethrough)
                )),
                "{name:?}: {paragraph:?}: {events:?}"
            );
        }
        assert_eq!(markdown_text("snake_case_name"), "snake_case_name");
        assert_eq!(markdown_text("_x_"), "\\_x\\_");
    }

    /// `markdown_text` leaves a `_` bare only between ASCII letters or digits
    /// (#3319). A symbol that `char::is_alphanumeric` takes (`Ⓐ`, a circled
    /// letter) does not make a `_` intraword for CommonMark's flanking rule
    /// (6.2, about punctuation and white space), so the renderer read emphasis
    /// in `Ⓐ_a_Ⓐ` while the `_` was bare; it is escaped now.
    #[test]
    fn an_alphabetic_symbol_around_an_underscore_is_not_emphasis() {
        for name in ["Ⓐ_a_Ⓐ", "Ⓐ_Ⓐ", "a_Ⓐ_a", "é_é_é", "x_é"] {
            let written = markdown_text(name);
            assert_ne!(written, name, "{name:?}");
            let paragraph = format!("w {written} z");
            assert!(
                !Parser::new(&paragraph)
                    .any(|event| matches!(event, Event::Start(Tag::Emphasis | Tag::Strong))),
                "{name:?}: {paragraph:?}"
            );
        }
        assert_eq!(markdown_text("snake_case_2"), "snake_case_2");
    }

    /// Markup `events` must not hold: HTML (block or inline), links, images
    /// and footnotes, which only text from a rule would add.
    fn markup(events: &[Event<'_>]) -> Option<String> {
        events.iter().find_map(|event| match event {
            Event::Html(_)
            | Event::InlineHtml(_)
            | Event::Start(Tag::Link { .. } | Tag::Image { .. } | Tag::HtmlBlock) => {
                Some(format!("{event:?}"))
            }
            _ => None,
        })
    }

    /// Whether `events` hold a block other than the paragraphs given.
    fn blocks(events: &[Event<'_>]) -> usize {
        events
            .iter()
            .filter(|e| {
                matches!(
                    e,
                    Event::Start(
                        Tag::Heading { .. } | Tag::BlockQuote(_) | Tag::List(_) | Tag::CodeBlock(_)
                    ) | Event::Rule
                )
            })
            .count()
    }

    const CONTAINER_PARTS: &[&str] = &[
        "> ",
        ">",
        "- ",
        "* ",
        "+ ",
        "1. ",
        "2) ",
        " ",
        "  ",
        "    ",
        "\t",
        "```",
        "~~~",
        "``",
        "x",
        "|",
        "`",
        "\n",
        "\n",
        "\n",
        "[^a]: ",
        "[^a\\]]: ",
        "[^a\\]b]: ",
        "[^a\\",
        "[^a[b]]: ",
        "]: ",
        "<",
        "# ",
    ];

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(8192))]

        /// A renderer opens a fenced code block, inside a block quote or a list
        /// item or at the start of a line, only on a line `lf` flags
        /// (`containers.rs`, `lemma_ropen`): the container markers it strips
        /// before a fence are the ones `lf` skips.
        #[test]
        fn a_renderer_opens_a_fence_only_where_lf_flags(
            parts in proptest::collection::vec(proptest::sample::select(CONTAINER_PARTS), 0..24)
        ) {
            let doc = parts.concat();
            // Definition lists are pulldown-cmark's own extension; remark-gfm,
            // the site's reader, has footnotes and no definition lists.
            let options = page_options() - Options::ENABLE_DEFINITION_LIST;
            for (event, range) in Parser::new_ext(&doc, options).into_offset_iter() {
                if let Event::Start(Tag::CodeBlock(pulldown_cmark::CodeBlockKind::Fenced(_))) = event {
                    let bytes = doc.as_bytes();
                    let start = bytes[..range.start].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
                    let end = bytes[start..].iter().position(|&b| b == b'\n').map_or(bytes.len(), |i| start + i + 1);
                    prop_assert!(
                        blocks::looks_like_fence(bytes, start, end),
                        "{:?}: fence on {:?}",
                        doc,
                        String::from_utf8_lossy(&bytes[start..end])
                    );
                }
            }
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]

        /// `markdown_text` writes inline text: on one line (what every caller
        /// gives it: names, cells, collapsed free text) it is one paragraph,
        /// whatever it holds; on several lines it is still never markup
        /// (`markdown_text_is_never_markup`).
        #[test]
        fn one_line_of_markdown_text_is_one_paragraph(text in drawn_text()) {
            let line = collapse(&text);
            let paragraph = format!("x {}", markdown_text(&line));
            let events: Vec<Event<'_>> = Parser::new_ext(&paragraph, Options::all()).collect();
            prop_assert_eq!(markup(&events), None, "{:?}", paragraph);
            prop_assert_eq!(blocks(&events), 0, "{:?}: {:?}", paragraph, events);
            let paragraphs = events.iter().filter(|e| matches!(e, Event::Start(Tag::Paragraph))).count();
            prop_assert_eq!(paragraphs, 1, "{:?}: {:?}", paragraph, events);
        }

        /// A pipe in a code span in a table cell is written `\|`, so the
        /// cell does not end there (GFM splits cells before it reads code).
        #[test]
        fn a_code_span_in_a_cell_stays_in_its_cell(text in drawn_text()) {
            let row = super::super::page::table(&["h"], &[[inline_code(&text)]]);
            let events: Vec<Event<'_>> = Parser::new_ext(&row, Options::ENABLE_TABLES).collect();
            let cells = events.iter().filter(|e| matches!(e, Event::Start(Tag::TableCell))).count();
            // The header's cell and the one cell of the row.
            prop_assert_eq!(cells, 2, "{:?}", row);
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]
        /// Text through `markdown_text` is never HTML, a link or an image,
        /// in a paragraph, a table cell or a heading, and in a cell or a
        /// heading it adds no block: one table (a header, a rule and one row
        /// of cells) or one heading.
        #[test]
        fn markdown_text_is_never_markup(text in drawn_text()) {
            let escaped = markdown_text(&text);
            let paragraph = format!("x {escaped} y");
            let events: Vec<Event<'_>> = Parser::new_ext(&paragraph, Options::ENABLE_TABLES).collect();
            prop_assert_eq!(markup(&events), None, "paragraph {:?}", paragraph);

            let table = format!("| h |\n|---|\n| {} |\n", table_cell(&escaped));
            let events: Vec<Event<'_>> = Parser::new_ext(&table, Options::ENABLE_TABLES).collect();
            prop_assert_eq!(markup(&events), None, "table {:?}", table);
            let rows = events.iter().filter(|e| matches!(e, Event::Start(Tag::TableRow))).count();
            let tables = events.iter().filter(|e| matches!(e, Event::Start(Tag::Table(_)))).count();
            let blocks = events.iter().filter(|e| matches!(e, Event::Start(Tag::Paragraph | Tag::Heading { .. } | Tag::BlockQuote(_) | Tag::List(_) | Tag::CodeBlock(_)))).count();
            prop_assert_eq!((tables, rows, blocks), (1, 1, 0), "table {:?}", table);

            let heading = super::super::page::heading(2, &escaped);
            let events: Vec<Event<'_>> = Parser::new(&heading).collect();
            prop_assert_eq!(markup(&events), None, "heading {:?}", heading);
            let starts: Vec<&Event<'_>> = events.iter().filter(|e| matches!(e, Event::Start(_))).collect();
            prop_assert!(
                matches!(starts.first(), Some(Event::Start(Tag::Heading { .. }))) && !starts.iter().skip(1).any(|e| matches!(e, Event::Start(Tag::Paragraph | Tag::Heading { .. } | Tag::BlockQuote(_) | Tag::List(_) | Tag::CodeBlock(_)))),
                "heading {:?}: {:?}", heading, events
            );
        }

        /// Text through `code_span` is one code span with the text in it
        /// (its line endings as spaces) and nothing else, whatever it holds.
        #[test]
        fn code_span_is_always_one_span(text in drawn_text()) {
            let span = code_span(&text);
            if text.is_empty() {
                prop_assert_eq!(span, "");
                return Ok(());
            }
            let events: Vec<Event<'_>> = Parser::new(&span).collect();
            let [Event::Start(Tag::Paragraph), Event::Code(code), Event::End(TagEnd::Paragraph)] = events.as_slice() else {
                return Err(TestCaseError::fail(format!("{text:?} -> {span:?}: {events:?}")));
            };
            let want = line_endings_as_spaces(&text);
            prop_assert_eq!(code.as_ref(), want.as_str());
        }

        /// `inline_code` too: one span with the text's words in it.
        #[test]
        fn inline_code_is_always_one_span(text in drawn_text()) {
            let span = inline_code(&text);
            if collapse(&text).is_empty() {
                prop_assert_eq!(span, "");
                return Ok(());
            }
            let events: Vec<Event<'_>> = Parser::new(&span).collect();
            let [Event::Start(Tag::Paragraph), Event::Code(code), Event::End(TagEnd::Paragraph)] = events.as_slice() else {
                return Err(TestCaseError::fail(format!("{text:?} -> {span:?}: {events:?}")));
            };
            let want = collapse(&text);
            prop_assert_eq!(code.as_ref(), want.as_str());
        }
    }

    #[test]
    fn a_pipe_after_escaped_backslashes_is_escaped() {
        assert_eq!(table_cell("a|b"), "a\\|b");
        assert_eq!(table_cell("a\\|b"), "a\\|b");
        assert_eq!(table_cell("a\\\\|b"), "a\\\\\\|b");
        assert_eq!(table_cell(&markdown_text("a\\|b")), "a\\\\\\|b");
    }

    #[test]
    fn cells_are_one_line_with_pipes_escaped() {
        assert_eq!(table_cell(" a|b\\|c\n d "), "a\\|b\\|c d");
        assert_eq!(table_cell("  \n"), "-");
    }

    /// A `|` after an even run of backslashes (none, two) is escaped; after
    /// an odd run it is escaped already. A backslash elsewhere is kept.
    #[test]
    fn a_pipe_after_an_even_run_of_backslashes_is_escaped() {
        assert_eq!(escape_pipes(""), "");
        assert_eq!(escape_pipes("a|b"), "a\\|b");
        assert_eq!(escape_pipes("a\\|b"), "a\\|b");
        assert_eq!(escape_pipes("a\\\\|b"), "a\\\\\\|b");
        assert_eq!(escape_pipes("a\\\\\\|b"), "a\\\\\\|b");
        assert_eq!(escape_pipes("||"), "\\|\\|");
        assert_eq!(escape_pipes("\\x|"), "\\x\\|");
        assert_eq!(escape_pipes("é|😀\\"), "é\\|😀\\");
    }

    /// The proof's properties, cross-checked on every text of up to five
    /// characters from `\`, `|`, `a` and `é`: every `|` of the result follows
    /// an odd run of backslashes, and only backslashes are added, at most one
    /// per `|`.
    #[test]
    fn escape_pipes_leaves_no_pipe_after_an_even_run() {
        let alphabet = ['\\', '|', 'a', 'é'];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..5 {
            last = last
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        for text in texts {
            let out = escape_pipes(&text);
            let chars: Vec<char> = out.chars().collect();
            for (i, c) in chars.iter().enumerate() {
                let run = chars[..i].iter().rev().take_while(|d| **d == '\\').count();
                if *c == '|' {
                    assert_eq!(run % 2, 1, "{text:?} -> {out:?}");
                }
            }
            // Only backslashes are added, and no more than one per `|`.
            assert!(
                out.len() - text.len() <= text.matches('|').count(),
                "{text:?}"
            );
            assert_eq!(
                out.chars().filter(|c| *c != '\\').collect::<String>(),
                text.chars().filter(|c| *c != '\\').collect::<String>()
            );
        }
    }

    #[test]
    fn code_spans_widen_their_fence() {
        assert_eq!(inline_code("PT1H"), "`PT1H`");
        assert_eq!(inline_code("a`b"), "``a`b``");
        assert_eq!(inline_code("`a`"), "`` `a` ``");
        assert_eq!(inline_code(" \n "), "");
        assert_eq!(inline_code("a\n  b"), "`a b`");
        assert_eq!(inline_code("é ``😀"), "```é ``😀```");
        assert_eq!(inline_code("😀`"), "`` 😀` ``");
    }

    #[test]
    fn code_spans_keep_the_spaces_at_their_ends() {
        // #2059: CommonMark strips one space from each end of a span that
        // starts and ends with one, so those spans take one more.
        assert_eq!(code_span(" a "), "`  a  `");
        assert_eq!(code_span(" é😀 "), "`  é😀  `");
        assert_eq!(code_span("\né\n"), "`  é  `");
        // One end only, or spaces only: nothing is stripped.
        assert_eq!(code_span(" é"), "` é`");
        assert_eq!(code_span("😀 "), "`😀 `");
        assert_eq!(code_span("  "), "`  `");
        // A backtick at one end and a space at the other.
        assert_eq!(code_span("`é "), "`` `é  ``");
        assert_eq!(code_span(" 😀`"), "``  😀` ``");
    }

    #[test]
    fn an_empty_code_span_is_nothing() {
        // #2059: "``" is two backticks as text, not an empty span.
        assert_eq!(code_span(""), "");
        assert_eq!(code_span("é"), "`é`");
        assert_eq!(code_span("😀"), "`😀`");
    }

    /// The fence is one longer than the longest run, wherever it is: first,
    /// last, between shorter ones, after a multi-byte character.
    #[test]
    fn the_fence_is_one_longer_than_the_longest_run() {
        assert_eq!(fence_len(""), 1);
        assert_eq!(fence_len("abc"), 1);
        assert_eq!(fence_len("```a`"), 4);
        assert_eq!(fence_len("a`b``"), 3);
        assert_eq!(fence_len("é``😀```é`"), 4);
        assert_eq!(fence_len("``a``"), 3);
        assert_eq!(code_span("a```b`c"), "````a```b`c````");
        assert_eq!(code_span("a`b``c```"), "```` a`b``c``` ````");
        assert_eq!(code_span("é``😀`"), "``` é``😀` ```");
        assert_eq!(code_span("a``b``c"), "```a``b``c```");
    }

    /// Fails unless `code_span` of `4 * n` backticks takes less than 8 times
    /// what `n` takes: linear work takes 4 times as long, quadratic 16. Each is
    /// the best of three runs, the sizes alternated; a run under 50 ms passes
    /// whatever the ratio, and a growth over the bound is measured again up to
    /// three times (the shape of `opentide-spl`'s `assert_linear`). The fence
    /// grew one backtick at a time with a search of the whole text for each,
    /// so a text of `n` backticks cost `n` searches (#2922: 160,000 took 40 s
    /// in a release build).
    #[test]
    fn a_long_backtick_run_is_linear() {
        use std::time::{Duration, Instant};
        let n = 5_000;
        let time = |k: usize| {
            let text = "`".repeat(k);
            let started = Instant::now();
            let span = code_span(&text);
            let elapsed = started.elapsed();
            assert_eq!(span.len(), 3 * k + 4, "{k}");
            elapsed
        };
        let mut seen = Vec::new();
        for _ in 0..3 {
            let (mut small, mut large) = (Duration::MAX, Duration::MAX);
            for _ in 0..3 {
                small = small.min(time(n));
                large = large.min(time(4 * n));
            }
            if large < Duration::from_millis(50) || large < small * 8 {
                return;
            }
            seen.push((small, large));
        }
        panic!(
            "not linear from {n} to {} backticks in any of 3 measurements: {seen:?}",
            4 * n
        );
    }

    /// #2931: the helpers read the line iterator and give what the hand-written
    /// scans gave, for every text of up to four pieces (each line break, a
    /// multi-byte character, text).
    #[test]
    fn the_line_helpers_are_the_hand_written_scans_for_every_short_text() {
        fn old_endings_as_spaces(text: &str) -> String {
            let mut out = String::new();
            let mut chars = text.chars().peekable();
            while let Some(c) = chars.next() {
                match c {
                    '\r' => {
                        chars.next_if_eq(&'\n');
                        out.push(' ');
                    }
                    '\n' => out.push(' '),
                    _ => out.push(c),
                }
            }
            out
        }
        fn old_lone_cr(text: &str) -> bool {
            text.match_indices('\r')
                .any(|(i, _)| text.as_bytes().get(i + 1) != Some(&b'\n'))
        }
        fn old_lines(text: &str) -> Vec<&str> {
            let mut rest = text;
            let mut out = Vec::new();
            while !rest.is_empty() {
                let Some(at) = rest.find(['\r', '\n']) else {
                    out.push(std::mem::take(&mut rest));
                    break;
                };
                let (line, ending) = rest.split_at(at);
                rest = ending
                    .strip_prefix("\r\n")
                    .or_else(|| ending.get(1..))
                    .unwrap_or_default();
                out.push(line);
            }
            out
        }
        let pieces = ["a", "\u{e9}", "\u{1F600}", "\n", "\r\n", "\r"];
        let mut texts = vec![String::new()];
        for _ in 0..5 {
            let more: Vec<String> = texts
                .iter()
                .flat_map(|prefix| pieces.iter().map(move |piece| format!("{prefix}{piece}")))
                .collect();
            for text in &texts {
                assert_eq!(line_endings_as_spaces(text), old_endings_as_spaces(text));
                assert_eq!(has_lone_cr(text), old_lone_cr(text), "{text:?}");
                assert_eq!(markdown_lines(text).collect::<Vec<_>>(), old_lines(text));
            }
            texts = more;
        }
    }

    #[test]
    fn a_line_ending_at_the_end_starts_no_line() {
        // #2059: a lone `\r` at the end ends the last line, as `\n` does.
        let lines = |text| markdown_lines(text).collect::<Vec<_>>();
        assert_eq!(lines("a\r"), ["a"]);
        assert_eq!(lines("é\r😀\r"), ["é", "😀"]);
        assert_eq!(lines("é\n"), ["é"]);
        assert_eq!(lines("é\r\n"), ["é"]);
        assert_eq!(lines("é\r\r\n😀"), ["é", "", "😀"]);
        assert_eq!(lines("\r"), [""]);
        assert_eq!(lines("\n\n"), ["", ""]);
        assert!(lines("").is_empty());
        assert_eq!(lines("é"), ["é"]);
    }

    #[test]
    fn first_sentences_skip_abbreviations_and_citations() {
        assert_eq!(
            first_sentence(
                "Adversaries may abuse things. (Citation: OPM) Next one.",
                240
            ),
            "Adversaries may abuse things."
        );
        assert_eq!(
            first_sentence("Tools, e.g. Mimikatz, dump. Then more.", 240),
            "Tools, e.g. Mimikatz, dump."
        );
        assert_eq!(
            first_sentence("Ends here.(Citation: A) And then.", 240),
            "Ends here."
        );
        assert_eq!(first_sentence("one. two", 240), "one. two");
        assert_eq!(
            first_sentence("A [link] here. [B] next", 240),
            "A [link] here."
        );
        assert_eq!(first_sentence("", 240), "");
    }

    #[test]
    fn truncation_cuts_on_a_word() {
        assert_eq!(truncate("short", 10), "short");
        assert_eq!(truncate("alpha beta, gamma delta", 14), "alpha beta…");
        assert_eq!(truncate("abcdefghijkl", 5), "abcd…");
    }

    #[test]
    fn plurals_lines_and_blocks() {
        assert_eq!(plural(1, "rule"), "1 rule");
        assert_eq!(plural(0, "rule"), "0 rules");
        assert_eq!(plural_as(2, "entry", "entries"), "2 entries");
        assert_eq!(join_lines(["a", "", "b"]), "a<br>b");
        assert_eq!(join(["\na\n\n", " ", "", "b\n"]), "a\n\nb");
        assert_eq!(title_case("a-b c"), "A-B C");
    }

    #[test]
    fn multi_byte_text_is_never_cut_inside_a_character() {
        // #1946: code spans, citations, sentences and truncation.
        assert_eq!(
            markdown_text("`é[` [😀] ``a`é`` é"),
            "`é[` \\[😀\\] ``a`é`` é"
        );
        assert_eq!(markdown_text("``é`"), "``é`");
        assert_eq!(markdown_text("😀`"), "😀`");
        assert_eq!(
            strip_citations("Één (Citation: 😀) deux (Citation: é"),
            "Één deux (Citation: é"
        );
        assert_eq!(truncate("ééé 😀😀 ààà", 6), "ééé…");
        assert_eq!(truncate("😀😀😀😀😀😀😀", 4), "😀😀😀…");
        assert_eq!(
            first_sentence("Été chaud. Le 😀 dort. Fin", 100),
            "Été chaud."
        );
    }

    #[test]
    fn a_fence_after_a_list_marker_needs_digits_before_the_dot() {
        assert!(looks_like_fence("1. ```"));
        assert!(looks_like_fence("12) ~~~"));
        assert!(looks_like_fence("> - ```"));
        assert!(!looks_like_fence(". ```"));
        assert!(!looks_like_fence(") ~~~"));
        assert!(!looks_like_fence("x. ```"));
    }
}
