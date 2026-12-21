//! Where a finding points, from the parser's node positions: the CLI's
//! contract is one-line spans, lines and columns from 1, columns in Unicode
//! code points, `end_column` exclusive.
//!
//! - A scalar written on one line (`null` and `~` included): the scalar,
//!   without its quotes.
//! - A block value (a mapping, a sequence, a scalar over several lines) or a
//!   value left empty: its key. A sequence item that is a collection: the
//!   collection when it is written on one line, else its first character; an
//!   empty item: its `-`.
//! - A path that stops at a missing key: the deepest key that exists
//!   (`found` is `false`); a missing top-level key: the document's first key.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::OnceLock;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

use super::{Document, Mark};
use crate::tree::{Entries, Node, Value};

/// A span as the CLI prints it: 1-based `line` and `column` in code points,
/// `end_column` exclusive on `end_line`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Span {
    /// The line, from 1.
    pub line: usize,
    /// The first column, from 1.
    pub column: usize,
    /// The line `end_column` is on (spans are one line).
    pub end_line: usize,
    /// The column just after the span.
    pub end_column: usize,
    /// The text inside the span.
    pub text: String,
    /// `false` when the path stopped short of a missing key: the span is the
    /// deepest key that exists.
    pub found: bool,
}

/// One step down a field path: the child, and the node its key is (the item
/// itself, in a sequence).
struct Step<'a> {
    child: Node<'a>,
    key: Node<'a>,
    in_mapping: bool,
}

/// The index of each string key in the mappings a locator has walked, so
/// many errors in one large mapping are placed in linear time.
#[derive(Debug, Default)]
struct KeyIndex {
    maps: HashMap<u32, HashMap<String, usize>>,
}

impl KeyIndex {
    fn position(&mut self, node: Node<'_>, entries: Entries<'_>, part: &str) -> Option<usize> {
        if entries.len() < 16 {
            return entries.iter().position(|entry| key_text(entry.key) == part);
        }
        let map = self.maps.entry(node.id()).or_insert_with(|| {
            entries
                .iter()
                .enumerate()
                .fold(HashMap::new(), |mut map, (index, entry)| {
                    // The first entry wins, as in the scan of a small
                    // mapping: `1` and `"1"` both display as `1`.
                    map.entry(key_text(entry.key)).or_insert(index);
                    map
                })
        });
        map.get(part).copied()
    }
}

/// A key as a field path writes it ([`Value`]'s `Display`).
fn key_text(key: Node<'_>) -> String {
    key.to_string()
}

fn step<'a>(index: &mut KeyIndex, node: Node<'a>, part: &str) -> Option<Step<'a>> {
    match node.value() {
        Value::Map(entries) => {
            let entry = entries.get(index.position(node, entries, part)?)?;
            Some(Step {
                child: entry.value,
                key: entry.key,
                in_mapping: true,
            })
        }
        Value::Seq(items) => {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            let item = items.get(part.parse::<usize>().ok()?)?;
            Some(Step {
                child: item,
                key: item,
                in_mapping: false,
            })
        }
        _ => None,
    }
}

fn is_scalar(node: Node<'_>) -> bool {
    !matches!(node.value(), Value::Seq(_) | Value::Map(_))
}

/// Places field paths in a document, many at a time: [`Document::locator`].
#[derive(Debug)]
pub struct Locator<'d> {
    document: &'d Document,
    index: RefCell<KeyIndex>,
}

impl Locator<'_> {
    /// [`Document::span`].
    pub fn span(&self, field_path: &[String], at_key: bool) -> Option<Span> {
        self.document
            .span_with(&mut self.index.borrow_mut(), field_path, at_key)
    }

    /// [`Document::yaml_line`].
    pub fn yaml_line(&self, field_path: &[String]) -> Option<usize> {
        self.document
            .yaml_line_with(&mut self.index.borrow_mut(), field_path)
    }
}

impl Document {
    /// A locator for many field paths of this document.
    pub fn locator(&self) -> Locator<'_> {
        Locator {
            document: self,
            index: RefCell::new(KeyIndex::default()),
        }
    }

    /// Line `number` (from 1), as characters, made once per line: the
    /// chars of its byte range (`split_lines`, proved), through
    /// `LineCell::chars`.
    fn line_chars(&self, number: usize) -> Option<&[char]> {
        let index = number.checked_sub(1)?;
        let &(start, end) = self.tree.lines.get(index)?;
        self.tree
            .line_chars
            .get(index)?
            .chars(&self.tree.source, start, end)
    }

    /// The span from `start` to `end` when both are on one line and it is not
    /// empty; quotes around a scalar are left out (`span_on_line`, proved: its
    /// text is exactly the line's chars between its columns).
    fn one_line(&self, start: Mark, end: Mark, unquote: bool, found: bool) -> Option<Span> {
        if start.line() != end.line() || end.column() <= start.column() {
            return None;
        }
        let line = self.line_chars(start.line())?;
        let (first, last, text) = span_on_line(line, start.column(), end.column(), unquote)?;
        Some(Span {
            line: start.line(),
            column: first + 1,
            end_line: start.line(),
            end_column: last + 1,
            text,
            found,
        })
    }

    /// The key of a step: the key scalar in a mapping; in a sequence, the
    /// item on its line, else its first character, or its `-` when it is
    /// empty.
    fn key_span(&self, step: &Step<'_>, found: bool) -> Option<Span> {
        let item = step.key;
        if step.in_mapping {
            return self.one_line(item.start(), item.end(), true, found);
        }
        if let Some(span) = self.one_line(item.start(), item.end(), true, found) {
            return Some(span);
        }
        let mut start = item.start();
        if item.end().index() <= item.start().index() {
            // An empty item: the parser marks where its value would be.
            let text = self.line_chars(start.line())?;
            let dash = last_dash(text, start.column().checked_sub(1)?)?;
            start = Mark::new(start.index(), start.line(), dash + 1);
        }
        let end = Mark::new(start.index() + 1, start.line(), start.column() + 1);
        self.one_line(start, end, false, found)
    }

    /// Where a finding about `field_path` points: the value when it is a
    /// scalar on one line, else its key; for a path that stops at a missing
    /// key, the deepest key that exists (`found` is `false`), and for a
    /// missing top-level key the document's first key. `at_key` points at the
    /// key even for a scalar (an unknown key). `None` where there is no place
    /// (an empty document, an empty path).
    pub fn span(&self, field_path: &[String], at_key: bool) -> Option<Span> {
        self.span_with(&mut KeyIndex::default(), field_path, at_key)
    }

    fn span_with(&self, index: &mut KeyIndex, field_path: &[String], at_key: bool) -> Option<Span> {
        let root = self.root_node()?;
        if field_path.is_empty() {
            return None;
        }
        let mut node = root;
        let mut last: Option<Step<'_>> = None;
        let mut found = true;
        for part in field_path {
            match step(index, node, part) {
                Some(next) => {
                    node = next.child;
                    last = Some(next);
                }
                None => {
                    found = false;
                    break;
                }
            }
        }
        let Some(last) = last else {
            // A top-level field is missing: the mapping's first key.
            let Value::Map(entries) = root.value() else {
                return None;
            };
            let first = entries.first()?;
            return self.one_line(first.key.start(), first.key.end(), true, false);
        };
        if found
            && !at_key
            && is_scalar(node)
            && let Some(span) = self.one_line(node.start(), node.end(), true, true)
        {
            return Some(span);
        }
        self.key_span(&last, found)
    }

    /// The finding's `yaml_line`, from 0 as the CLI's JSON writes it: for a
    /// scalar in a mapping, its key's line (a block scalar's text starts on
    /// the next one); otherwise the line the value starts on. `None` when a
    /// step of the path is missing.
    pub fn yaml_line(&self, field_path: &[String]) -> Option<usize> {
        self.yaml_line_with(&mut KeyIndex::default(), field_path)
    }

    fn yaml_line_with(&self, index: &mut KeyIndex, field_path: &[String]) -> Option<usize> {
        let mut node = self.root_node()?;
        let mut key: Option<Node<'_>> = None;
        for part in field_path {
            let next = step(index, node, part)?;
            key = next.in_mapping.then_some(next.key);
            node = next.child;
        }
        let line = match key {
            Some(key) if is_scalar(node) => key.start().line(),
            _ => node.start().line(),
        };
        line.checked_sub(1)
    }
}

/// `close_in` of `text[from..to]`: the index, from `from`, of the quote
/// that closes a scalar opened with `quote` just before `from`.
#[verus_spec(r =>
    requires
        from <= to <= text@.len(),
    ensures
        r matches Some(c) ==> from + c < to && text@[from + c] == quote,
        close_in(text@.subrange(from as int, to as int), quote) == match r {
            Some(c) => Some(c as int),
            None => None::<int>,
        },
)]
fn closing_quote(text: &[char], from: usize, to: usize, quote: char) -> Option<usize> {
    proof_decl! { let ghost s = text@.subrange(from as int, to as int); }
    proof! {
        lemma_close_in(s, quote);
        assert(text@.subrange(from as int, to as int) =~= s);
    }
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to,
            to <= text@.len(),
            s == text@.subrange(from as int, to as int),
            close_in(s, quote) == shift(
                close_in(text@.subrange(at as int, to as int), quote),
                at - from,
            ),
        decreases to - at,
    ))]
    while at < to {
        proof_decl! { let ghost rest = text@.subrange(at as int, to as int); }
        proof! {
            assert(rest[0] == text@[at as int]);
            assert(rest.skip(1) =~= text@.subrange(at + 1, to as int));
            if at + 2 <= to {
                assert(rest.skip(2) =~= text@.subrange(at + 2, to as int));
            }
            if at + 1 < to {
                assert(rest[1] == text@[at + 1]);
            }
        }
        if text[at] == '\\' && quote == '"' {
            if at + 1 >= to {
                return None;
            }
            at += 2;
        } else if text[at] == quote {
            if quote == '\'' && at + 1 < to && text[at + 1] == '\'' {
                at += 2;
            } else {
                proof! {
                    assert(s[at - from] == text@[at as int]);
                }
                return Some(at - from);
            }
        } else {
            at += 1;
        }
    }
    proof! {
        assert(text@.subrange(at as int, to as int) =~= Seq::<char>::empty());
    }
    None
}

/// `one_line_spec`: a span inside the line, never empty.
#[verus_spec(r =>
    ensures
        r matches Some((first, last)) ==> first < last <= text@.len(),
        one_line_spec(text@, start_col as int, end_col as int, unquote) == match r {
            Some((first, last)) => Some((first as int, last as int)),
            None => None::<(int, int)>,
        },
)]
fn one_line_cols(
    text: &[char],
    start_col: usize,
    end_col: usize,
    unquote: bool,
) -> Option<(usize, usize)> {
    if start_col < 1 || end_col <= start_col {
        return None;
    }
    let mut first = start_col - 1;
    let end = end_col - 1;
    let top = if end < text.len() { end } else { text.len() };
    let mut last = top;
    // saphyr ends a flow collection that is a block sequence's item, and a
    // quoted scalar, after the blanks that follow it (`- {k: v}   `). Only
    // YAML's blanks: a plain scalar may end in a space YAML does not treat
    // as white space (U+00A0, U+3000), which is the scalar's own.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last <= top <= text@.len(),
            trim_blanks(text@, first as int, top as int) == trim_blanks(
                text@,
                first as int,
                last as int,
            ),
        decreases last,
    ))]
    while last > first && (text[last - 1] == ' ' || text[last - 1] == '\t') {
        last -= 1;
    }
    proof_decl! { let ghost first0 = first as int; }
    proof_decl! { let ghost last0 = last as int; }
    if unquote && first < text.len() && (text[first] == '"' || text[first] == '\'') {
        proof! {
            lemma_trim_blanks(text@, first0, top as int);
        }
        let quote = text[first];
        if let Some(close) = closing_quote(text, first + 1, last, quote) {
            last = first + 1 + close;
            first += 1;
        }
    }
    if last <= first {
        None
    } else {
        Some((first, last))
    }
}

/// The last `-` of `text` before column `upto` (from 0): where an empty
/// sequence item's dash is.
#[verus_spec(r =>
    ensures
        match r {
            Some(d) => d < upto && d < text@.len() && text@[d as int] == '-' && forall|j: int|
                d < j < upto && j < text@.len() ==> #[trigger] text@[j] != '-',
            None => forall|j: int| 0 <= j < upto && j < text@.len() ==> #[trigger] text@[j] != '-',
        },
)]
fn last_dash(text: &[char], upto: usize) -> Option<usize> {
    let mut i = if upto < text.len() { upto } else { text.len() };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= upto,
            i <= text@.len(),
            forall|j: int| i <= j < upto && j < text@.len() ==> #[trigger] text@[j] != '-',
        decreases i,
    ))]
    while i > 0 {
        if text[i - 1] == '-' {
            return Some(i - 1);
        }
        i -= 1;
    }
    None
}

/// The chars `first..last` of `line`, as a string.
#[verus_spec(r =>
    requires
        first <= last <= line@.len(),
    ensures
        r@ == line@.subrange(first as int, last as int),
)]
fn chars_between(line: &[char], first: usize, last: usize) -> String {
    let mut text = String::new();
    let mut at = first;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first <= at <= last <= line@.len(),
            text@ == line@.subrange(first as int, at as int),
        decreases last - at,
    ))]
    while at < last {
        text.push(line[at]);
        at += 1;
        proof! { assert(text@ =~= line@.subrange(first as int, at as int)); }
    }
    text
}

/// The span a finding takes on `line` from the 1-based columns `start_col`
/// to `end_col` (`one_line_spec`): its columns from 0 (`last` exclusive) and
/// its text, exactly the line's chars between them.
#[verus_spec(r =>
    ensures
        r matches Some((first, last, text)) ==> first < last <= line@.len() && text@
            == line@.subrange(first as int, last as int) && one_line_spec(
            line@,
            start_col as int,
            end_col as int,
            unquote,
        ) == Some((first as int, last as int)),
        r is None ==> one_line_spec(line@, start_col as int, end_col as int, unquote) is None,
)]
pub(crate) fn span_on_line(
    line: &[char],
    start_col: usize,
    end_col: usize,
    unquote: bool,
) -> Option<(usize, usize, String)> {
    let (first, last) = one_line_cols(line, start_col, end_col, unquote)?;
    Some((first, last, chars_between(line, first, last)))
}

/// A line's chars, made the first time a span reads the line, so many
/// errors on one long line (a flow mapping) read it once.
#[verus_verify(external_body)]
pub(crate) struct LineCell(OnceLock<Box<[char]>>);

#[verus_verify]
impl LineCell {
    /// The chars of `source`'s bytes `start..end`: `None` unless both are
    /// char boundaries in order. Trusted adapter: `str::get` and
    /// `OnceLock::get_or_init`, which returns what its first call made; a
    /// line's cell is filled only here, from that line's byte range
    /// (`Tree::set_source` makes one cell a line of `split_lines`).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(chars) ==> start <= end && opentide_spec::char_boundary(
                source@,
                start as nat,
            ) && opentide_spec::char_boundary(source@, end as nat) && chars@ == source@.subrange(
                opentide_spec::chars_within(source@, start as nat) as int,
                opentide_spec::chars_within(source@, end as nat) as int,
            ),
    )]
    pub(crate) fn chars<'a>(
        &'a self,
        source: &'a str,
        start: usize,
        end: usize,
    ) -> Option<&'a [char]> {
        let line = source.get(start..end)?;
        Some(self.0.get_or_init(|| line.chars().collect()))
    }
}

/// Byte ranges of the lines of `source`: split on `\r\n`, `\r` and `\n`, as
/// YAML breaks lines, without a last empty line (`yaml_lines`). Every
/// range starts and ends on a char boundary.
#[verus_spec(lines =>
    ensures
        yaml_lines(encode_utf8(source@), lines@),
        forall|i: int|
            0 <= i < lines@.len() ==> opentide_spec::char_boundary(
                source@,
                #[trigger] lines@[i].0 as nat,
            ) && opentide_spec::char_boundary(source@, lines@[i].1 as nat),
)]
pub(crate) fn split_lines(source: &str) -> Vec<(usize, usize)> {
    proof_decl! { let ghost t = source@; }
    let mut lines: Vec<(usize, usize)> = Vec::new();
    let mut start = 0;
    let bytes = source.as_bytes();
    let mut at = 0;
    proof! {
        opentide_spec::lemma_encode_utf8_len(t);
        opentide_spec::lemma_boundary_ends(t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            bytes@ == encode_utf8(t),
            bytes@.len() == opentide_spec::utf8_len(t),
            start <= at <= bytes@.len(),
            lines_upto(bytes@, lines@, start as int),
            forall|j: int| start <= j < at ==> !is_break(#[trigger] bytes@[j]),
            opentide_spec::char_boundary(t, start as nat),
            forall|i: int|
                0 <= i < lines@.len() ==> opentide_spec::char_boundary(
                    t,
                    #[trigger] lines@[i].0 as nat,
                ) && opentide_spec::char_boundary(t, lines@[i].1 as nat),
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        let byte = bytes[at];
        if byte == b'\r' || byte == b'\n' {
            proof_decl! { let ghost before = lines@; }
            proof! {
                opentide_spec::lemma_ascii_byte(t, at as int);
            }
            lines.push((start, at));
            at += if byte == b'\r' && at + 1 < bytes.len() && bytes[at + 1] == b'\n' {
                proof! {
                    opentide_spec::lemma_ascii_byte(t, at + 1);
                }
                2
            } else {
                1
            };
            start = at;
            proof! {
                assert(lines@ == before.push(lines@.last()));
                assert forall|i: int| 0 < i < lines@.len() implies #[trigger] lines@[i].0 == lines@[i
                    - 1].1 + break_len(bytes@, lines@[i - 1].1 as int) by {
                    if i < lines@.len() - 1 {
                        assert(lines@[i] == before[i] && lines@[i - 1] == before[i - 1]);
                    }
                }
                assert forall|i: int| 0 <= i < lines@.len() implies broken_line(
                    bytes@,
                    #[trigger] lines@[i],
                ) by {
                    if i < lines@.len() - 1 {
                        assert(lines@[i] == before[i]);
                    }
                }
            };
        } else {
            at += 1;
        }
    }
    if start < bytes.len() {
        proof_decl! { let ghost before = lines@; }
        lines.push((start, bytes.len()));
        proof! {
            assert(lines@.drop_last() =~= before);
        };
    }
    lines
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether YAML reads `c` as a blank: a space or a tab.
pub open spec fn is_blank(c: char) -> bool {
    c == ' ' || c == '\t'
}

/// `o` moved on by `d`, when there is one.
pub open spec fn shift(o: Option<int>, d: int) -> Option<int> {
    match o {
        Some(j) => Some(j + d),
        None => None,
    }
}

/// The index of the quote that closes a scalar opened with `quote`, in `s`,
/// the text after the opening quote: `''` is a quote inside single quotes,
/// `\` escapes the next character inside double quotes.
pub open spec fn close_in(s: Seq<char>, quote: char) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == '\\' && quote == '"' {
        if s.len() < 2 {
            None
        } else {
            shift(close_in(s.skip(2), quote), 2)
        }
    } else if s[0] == quote {
        if quote == '\'' && s.len() >= 2 && s[1] == '\'' {
            shift(close_in(s.skip(2), quote), 2)
        } else {
            Some(0)
        }
    } else {
        shift(close_in(s.skip(1), quote), 1)
    }
}

/// The quote [`close_in`] finds is in the text, and is the quote.
pub proof fn lemma_close_in(s: Seq<char>, quote: char)
    ensures
        match close_in(s, quote) {
            Some(j) => 0 <= j < s.len() && s[j] == quote,
            None => true,
        },
    decreases s.len(),
{
    if s.len() >= 1 {
        lemma_close_in(s.skip(1), quote);
    }
    if s.len() >= 2 {
        lemma_close_in(s.skip(2), quote);
    }
}

/// `last` brought back over the blanks before it, never below `first`.
pub open spec fn trim_blanks(t: Seq<char>, first: int, last: int) -> int
    decreases last - first,
{
    if last > first && 0 < last <= t.len() && is_blank(t[last - 1]) {
        trim_blanks(t, first, last - 1)
    } else {
        last
    }
}

/// What [`trim_blanks`] leaves: no blank before it, only blanks after it.
pub proof fn lemma_trim_blanks(t: Seq<char>, first: int, last: int)
    requires
        0 <= first <= last <= t.len(),
    ensures
        first <= trim_blanks(t, first, last) <= last,
        trim_blanks(t, first, last) > first ==> !is_blank(t[trim_blanks(t, first, last) - 1]),
        forall|j: int| trim_blanks(t, first, last) <= j < last ==> is_blank(#[trigger] t[j]),
    decreases last - first,
{
    if last > first && is_blank(t[last - 1]) {
        lemma_trim_blanks(t, first, last - 1);
    }
}

/// The span, as columns from 0 (`last` exclusive), that a finding takes on
/// a line of chars `t` from the 1-based columns `start_col` to `end_col`:
/// without the YAML blanks the parser runs on over after a flow collection
/// or a quoted scalar (`- {k: v}   `), and, when `unquote`, without the
/// quotes of a quoted scalar. `None` when that leaves nothing.
pub open spec fn one_line_spec(t: Seq<char>, start_col: int, end_col: int, unquote: bool) -> Option<
    (int, int),
> {
    if start_col < 1 || end_col <= start_col {
        None
    } else {
        let first0 = start_col - 1;
        let last0 = trim_blanks(
            t,
            first0,
            if end_col - 1 < t.len() {
                end_col - 1
            } else {
                t.len() as int
            },
        );
        let quoted = unquote && first0 < t.len() && (t[first0] == '"' || t[first0] == '\'');
        let close = if quoted {
            close_in(t.subrange(first0 + 1, last0), t[first0])
        } else {
            None
        };
        let first = if close is Some {
            first0 + 1
        } else {
            first0
        };
        let last = match close {
            Some(c) => first0 + 1 + c,
            None => last0,
        };
        if last <= first {
            None
        } else {
            Some((first, last))
        }
    }
}

/// Whether byte `b` breaks a line in YAML: `\r` or `\n`.
pub open spec fn is_break(b: u8) -> bool {
    b == 13 || b == 10
}

/// The bytes the line break at `e` of `b` takes: two for `\r\n`, else one.
pub open spec fn break_len(b: Seq<u8>, e: int) -> int {
    if b[e] == 13 && e + 1 < b.len() && b[e + 1] == 10 {
        2
    } else {
        1
    }
}

/// `line` is a line of `b` that a break ends: no break inside it.
pub open spec fn broken_line(b: Seq<u8>, line: (usize, usize)) -> bool {
    &&& line.0 <= line.1 < b.len()
    &&& is_break(b[line.1 as int])
    &&& forall|j: int| line.0 <= j < line.1 ==> !is_break(#[trigger] b[j])
}

/// `lines` are the lines of `b` before byte `start`, each ended by a break:
/// the first starts at 0, each next one just after the break before it, and
/// `start` just after the last one's.
pub open spec fn lines_upto(b: Seq<u8>, lines: Seq<(usize, usize)>, start: int) -> bool {
    &&& lines.len() == 0 ==> start == 0
    &&& lines.len() > 0 ==> lines[0].0 == 0
    &&& forall|i: int| 0 <= i < lines.len() ==> broken_line(b, #[trigger] lines[i])
    &&& forall|i: int|
        0 < i < lines.len() ==> #[trigger] lines[i].0 == lines[i - 1].1 + break_len(
            b,
            lines[i - 1].1 as int,
        )
    &&& lines.len() > 0 ==> start == lines.last().1 + break_len(b, lines.last().1 as int)
}

/// `lines` are the lines of `b` as YAML breaks them (`\r\n`, `\r`, `\n`):
/// every line a break ends, then the rest of the text when it is not empty.
pub open spec fn yaml_lines(b: Seq<u8>, lines: Seq<(usize, usize)>) -> bool {
    ||| lines_upto(b, lines, b.len() as int)
    ||| {
        &&& lines.len() > 0
        &&& lines_upto(b, lines.drop_last(), lines.last().0 as int)
        &&& lines.last().0 < lines.last().1 == b.len()
        &&& forall|j: int| lines.last().0 <= j < lines.last().1 ==> !is_break(#[trigger] b[j])
    }
}

} // verus!

impl Default for LineCell {
    fn default() -> Self {
        Self(OnceLock::new())
    }
}

impl std::fmt::Debug for LineCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;

    fn path(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|p| (*p).to_owned()).collect()
    }

    #[test]
    fn lines_split_as_yaml_breaks_them() {
        let text = "a\r\nb\rc\n\nd";
        let lines: Vec<&str> = split_lines(text)
            .iter()
            .map(|&(s, e)| text.get(s..e).unwrap())
            .collect();
        assert_eq!(lines, ["a", "b", "c", "", "d"]);
        assert_eq!(split_lines("a\n").len(), 1);
        assert!(split_lines("").is_empty());
    }

    #[test]
    fn the_column_kernels_stay_inside_the_line() {
        let line: Vec<char> = "- 'it''s'  # c".chars().collect();
        assert_eq!(one_line_cols(&line, 3, 12, true), Some((3, 8)));
        assert_eq!(one_line_cols(&line, 3, 12, false), Some((2, 9)));
        // Column 0 is no column; an end at or before the start is empty.
        assert_eq!(one_line_cols(&line, 0, 5, true), None);
        assert_eq!(one_line_cols(&line, 5, 5, true), None);
        // Past the line's end: clamped, or nothing left.
        assert_eq!(one_line_cols(&line, 13, 99, false), Some((12, 14)));
        assert_eq!(one_line_cols(&line, 40, 99, false), None);
        // An unclosed quote keeps the whole span.
        let open: Vec<char> = "'ab".chars().collect();
        assert_eq!(one_line_cols(&open, 1, 4, true), Some((0, 3)));
        assert_eq!(closing_quote(&line, 3, line.len(), '\''), Some(5));
        assert_eq!(last_dash(&line, 2), Some(0));
        assert_eq!(last_dash(&line, 0), None);
    }

    #[test]
    fn a_scalar_points_at_itself_without_quotes() {
        let document = load("name: 'x y'  # c\nn: 12\nq: [\"a\\\"b\" , 'it''s']\n").unwrap();
        let span = document.span(&path(&["name"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (1, 8, 11));
        assert_eq!(span.text, "x y");
        let span = document.span(&path(&["n"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (2, 4, 6));
        let span = document.span(&path(&["n"]), true).unwrap();
        assert_eq!(
            (span.column, span.end_column, span.text.as_str()),
            (1, 2, "n")
        );
        let span = document.span(&path(&["q", "0"]), false).unwrap();
        assert_eq!(
            (span.column, span.end_column, span.text.as_str()),
            (6, 10, "a\\\"b")
        );
        let span = document.span(&path(&["q", "1"]), false).unwrap();
        assert_eq!(
            (span.column, span.end_column, span.text.as_str()),
            (15, 20, "it''s")
        );
    }

    #[test]
    fn a_span_ends_at_the_values_last_character() {
        // Blanks after a flow collection item or a quoted scalar.
        let document = load("a:\n  - {k: v}   \n  - [x]\t \nb: 'x'   \nc: z   \n").unwrap();
        for (parts, text) in [
            (&["a", "0"][..], "{k: v}"),
            (&["a", "1"][..], "[x]"),
            (&["b"][..], "x"),
            (&["c"][..], "z"),
        ] {
            let span = document.span(&path(parts), false).unwrap();
            assert_eq!(span.text, text, "{parts:?}");
            assert_eq!(span.end_column, span.column + text.chars().count());
        }
        // A space YAML does not treat as white space is the scalar's own.
        for text in ["a: x\u{a0}\n", "a: x  \u{3000}\n"] {
            let document = load(text).unwrap();
            let value = document.root_node().unwrap().get("a").unwrap();
            let span = document.span(&path(&["a"]), false).unwrap();
            assert_eq!(Some(span.text.as_str()), value.as_str(), "{text:?}");
        }
    }

    #[test]
    fn colliding_display_keys_take_the_first_entry_at_any_size() {
        // `1` and `"1"` are two keys; a field path writes both as `1`.
        let small = load("1: a\n\"1\": b\n").unwrap();
        let mut large_text = String::from("1: a\n\"1\": b\n");
        for key in 0..20 {
            large_text.push_str(&format!("f{key}: x\n"));
        }
        let large = load(&large_text).unwrap();
        for document in [&small, &large] {
            let locator = document.locator();
            let span = locator.span(&path(&["1"]), false).unwrap();
            assert_eq!((span.line, span.text.as_str()), (1, "a"));
            assert_eq!(locator.yaml_line(&path(&["1"])), Some(0));
        }
    }

    #[test]
    fn many_errors_on_one_long_line_are_placed_in_linear_time() {
        let count = 40_000;
        let mut text = String::from("a: {");
        for key in 0..count {
            text.push_str(&format!("k{key}: v{key}, "));
        }
        text.push_str("}\n");
        let document = load(&text).unwrap();
        let locator = document.locator();
        let started = std::time::Instant::now();
        for key in 0..count {
            let span = locator
                .span(&path(&["a", &format!("k{key}")]), false)
                .unwrap();
            assert_eq!(span.text, format!("v{key}"));
        }
        let elapsed = started.elapsed();
        assert!(elapsed.as_secs() < 30, "{elapsed:?}");
    }

    #[test]
    fn a_block_value_points_at_its_key() {
        let document = load("top:\n  inner: [a]\ntext: |\n  x\n  y\n").unwrap();
        let span = document.span(&path(&["top"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (1, 1, 4));
        let span = document.span(&path(&["text"]), false).unwrap();
        assert_eq!((span.line, span.text.as_str()), (3, "text"));
        let span = document.span(&path(&["top", "inner", "0"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (2, 11, 12));
    }

    #[test]
    fn a_missing_key_points_at_its_parent_or_the_first_key() {
        let document = load("a: 1\nb:\n  c: 2\n").unwrap();
        let span = document.span(&path(&["b", "d"]), false).unwrap();
        assert_eq!((span.line, span.text.as_str(), span.found), (2, "b", false));
        let span = document.span(&path(&["z"]), false).unwrap();
        assert_eq!((span.line, span.text.as_str(), span.found), (1, "a", false));
    }

    #[test]
    fn yaml_line_is_the_values_line_from_zero() {
        let document = load("a: 1\nb:\n  - x\nc:\nd: |\n  t\n").unwrap();
        assert_eq!(document.yaml_line(&path(&["a"])), Some(0));
        assert_eq!(document.yaml_line(&path(&["b"])), Some(2));
        assert_eq!(document.yaml_line(&path(&["b", "0"])), Some(2));
        assert_eq!(document.yaml_line(&path(&["c"])), Some(3));
        assert_eq!(document.yaml_line(&path(&["d"])), Some(4));
        assert_eq!(document.yaml_line(&path(&["e"])), None);
    }

    #[test]
    fn sequence_items_point_at_themselves_or_their_dash() {
        let document = load("a:\n  -\n  - [x, y]\n  - k: v\n    j: w\n  - ~\n").unwrap();
        let span = document.span(&path(&["a", "0"]), false).unwrap();
        assert_eq!((span.line, span.column, span.text.as_str()), (2, 3, "-"));
        let span = document.span(&path(&["a", "1"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (3, 5, 11));
        let span = document.span(&path(&["a", "2"]), false).unwrap();
        assert_eq!((span.line, span.column, span.text.as_str()), (4, 5, "k"));
        let span = document.span(&path(&["a", "3"]), false).unwrap();
        assert_eq!((span.line, span.column, span.text.as_str()), (6, 5, "~"));
    }

    /// Columns count characters, not bytes, on a line with multi-byte text.
    #[test]
    fn a_span_on_a_multi_byte_line_counts_characters() {
        let document = load("é😀: 'ü😀'  # é\nb: é\n").unwrap();
        let span = document.span(&path(&["é😀"]), false).unwrap();
        assert_eq!((span.line, span.column, span.end_column), (1, 6, 8));
        assert_eq!(span.text, "ü😀");
        let span = document.span(&path(&["b"]), false).unwrap();
        assert_eq!(
            (span.line, span.column, span.end_column, span.text.as_str()),
            (2, 4, 5, "é")
        );
    }

    #[test]
    fn a_line_cell_debug_shows_what_it_holds() {
        let cell = LineCell::default();
        let _ = cell.0.set(vec!['x'].into());
        let after = format!("{cell:?}");
        assert!(after.contains('x'), "{after}");
    }
}
