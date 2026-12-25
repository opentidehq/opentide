//! Where a rewriting quick fix writes, proved with Verus (#4735,
//! `.agents/skills/verus/SKILL.md`).
//!
//! Each reader works on the query's bytes and answers what its reference below
//! says (`sources_stop`, `equals_place`, `string_place`), for every text: it
//! ends, stays inside the text and answers only char boundaries
//! (`lemma_ascii_edge`).
//!
//! The references read less than the languages' own grammars do, on purpose. A
//! string with escapes, a comment inside another or inside a subquery, a quoted
//! name inside one, a backslash in a `//` comment, `cluster : index` and what may
//! be YAML's (`unended`) have no answer, and the editor then offers no edit. That they read the rest as the languages do is not proved:
//! the cases of `tests/suggestion_edits` hold it.

#[cfg(verus_keep_ghost)]
use opentide_spec::{backslashes_before, lemma_ascii_char, white_space_at};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq, is_continuation_byte, valid_utf8,
};

/// The bytes of the white-space character at `at`, 0 when there is none.
#[verus_spec(r =>
    ensures
        r == if white_space_at(b@, at as int) { white_width(b@[at as int]) } else { 0 },
        at + r <= b@.len() || r == 0,
)]
fn space_at(b: &[u8], at: usize) -> usize {
    if at >= b.len() {
        return 0;
    }
    let left = b.len() - at;
    let c = b[at];
    if matches!(c, 0x09..=0x0D | 0x20) {
        return 1;
    }
    if left < 2 {
        return 0;
    }
    let second = b[at + 1];
    if c == 0xC2 {
        return if second == 0x85 || second == 0xA0 {
            2
        } else {
            0
        };
    }
    if left < 3 {
        return 0;
    }
    let third = b[at + 2];
    let white = match c {
        0xE1 => second == 0x9A && third == 0x80,
        0xE2 => {
            (second == 0x80 && matches!(third, 0x80..=0x8A | 0xA8 | 0xA9 | 0xAF))
                || (second == 0x81 && third == 0x9F)
        }
        0xE3 => second == 0x80 && third == 0x80,
        _ => false,
    };
    if white { 3 } else { 0 }
}

/// Whether the bytes `x` and `y` are at `at`.
#[verus_spec(r => ensures r == pair(b@, at as int, x, y))]
fn pair_at(b: &[u8], at: usize, x: u8, y: u8) -> bool {
    at < b.len() && b.len() - at >= 2 && b[at] == x && b[at + 1] == y
}

/// Where the first `x` from `at` is, the end of the text when there is none.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r == next_byte(b@, at as int, x),
        at <= r <= b@.len(),
        r < b@.len() ==> b@[r as int] == x,
)]
fn find_byte(b: &[u8], at: usize, x: u8) -> usize {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= b@.len(),
            next_byte(b@, at as int, x) == next_byte(b@, i as int, x),
        decreases b@.len() - i,
    ))]
    while i < b.len() && b[i] != x {
        i += 1;
    }
    i
}

/// Where the first `x` followed by `y` from `at` is, the end of the text when
/// there is none.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r == next_pair(b@, at as int, x, y),
        at <= r <= b@.len(),
        r < b@.len() ==> pair(b@, r as int, x, y),
)]
fn find_pair(b: &[u8], at: usize, x: u8, y: u8) -> usize {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= b@.len(),
            next_pair(b@, at as int, x, y) == next_pair(b@, i as int, x, y),
        decreases b@.len() - i,
    ))]
    while i < b.len() && !pair_at(b, i, x, y) {
        i += 1;
    }
    i
}

/// Where the last `x` followed by `y` that ends at or before `to` starts.
#[verus_spec(r =>
    requires
        to <= b@.len(),
    ensures
        r matches Some(at) ==> last_pair(b@, to as int, x, y) == at && at + 2 <= to && pair(
            b@,
            at as int,
            x,
            y,
        ),
        r is None ==> last_pair(b@, to as int, x, y) == -1,
)]
fn find_last_pair(b: &[u8], to: usize, x: u8, y: u8) -> Option<usize> {
    let mut end = to;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= to <= b@.len(),
            last_pair(b@, to as int, x, y) == last_pair(b@, end as int, x, y),
        decreases end,
    ))]
    while end >= 2 {
        if pair_at(b, end - 2, x, y) {
            return Some(end - 2);
        }
        end -= 1;
    }
    None
}

/// The byte after the white space and comments at `at`. `None` for a comment
/// that is not closed, or holds another: comments nest, so the first `*/` is
/// then not its end. `None` too for a `//` comment with a backslash.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r is Some == trivia_stop(b@, at as int) is Some,
        r matches Some(end) ==> {
            &&& trivia_stop(b@, at as int) == Some(end as int)
            &&& at <= end <= b@.len()
        },
)]
fn after_trivia(b: &[u8], at: usize) -> Option<usize> {
    let mut i = at;
    let n = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == b@.len(),
            at <= i <= n,
            trivia_stop(b@, at as int) == trivia_stop(b@, i as int),
        decreases b@.len() - i,
    ))]
    loop {
        let space = space_at(b, i);
        if space > 0 {
            i += space;
        } else if pair_at(b, i, b'/', b'/') {
            let end = find_byte(b, i + 2, b'\n').min(find_byte(b, i + 2, b'\r'));
            // It may be a double-quoted YAML scalar's escaped line break, which
            // ends the comment.
            if find_byte(b, i + 2, b'\\') < end {
                return None;
            }
            i = end;
        } else if pair_at(b, i, b'/', b'*') {
            let close = find_pair(b, i + 2, b'*', b'/');
            let inner = find_pair(b, i + 2, b'/', b'*');
            if close >= n || inner < close {
                return None;
            }
            i = close + 2;
        } else {
            return Some(i);
        }
    }
}

/// Where the parenthesis at `at` is closed, quoted ones aside: the byte after
/// its `)`.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r is Some == paren_stop(b@, at as int, 0, false) is Some,
        r matches Some(end) ==> {
            &&& paren_stop(b@, at as int, 0, false) == Some(end as int)
            &&& at < end <= b@.len()
            &&& b@[end - 1] == 0x29
        },
)]
fn after_parens(b: &[u8], at: usize) -> Option<usize> {
    let (mut i, mut depth, mut quoted) = (at, 0_usize, false);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= b@.len(),
            depth <= i - at,
            paren_stop(b@, at as int, 0, false) == paren_stop(b@, i as int, depth as nat, quoted),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == b'"' {
            quoted = !quoted;
        } else if c == b'(' && !quoted {
            depth += 1;
        } else if c == b')' && !quoted {
            if depth <= 1 {
                return if depth == 1 { Some(i + 1) } else { None };
            }
            depth -= 1;
        }
        i += 1;
    }
    None
}

/// Whether `c` ends an index pattern: `<logs-{now/d}>` is one, braces
/// included.
#[verus_spec(r => ensures r == ends_pattern(c))]
fn is_pattern_end(c: u8) -> bool {
    matches!(
        c,
        b',' | b'|' | b'"' | b'\'' | b'(' | b')' | b'[' | b']' | b'=' | b'\\'
    )
}

/// The end of the source at `at`: a quoted string, a subquery in parentheses
/// or an index pattern.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r is Some == source_stop(b@, at as int) is Some,
        r matches Some(end) ==> {
            &&& source_stop(b@, at as int) == Some(end as int)
            &&& at < end <= b@.len()
            &&& edge(b@, end as int)
        },
)]
fn after_source(b: &[u8], at: usize) -> Option<usize> {
    if at >= b.len() {
        return None;
    }
    if b[at] == b'"' {
        if pair_at(b, at + 1, b'"', b'"') {
            let close = after_triple(b, at + 3)?;
            // One more quote before the closing three: the end is not known.
            return if close < b.len() && b[close] == b'"' {
                None
            } else {
                Some(close)
            };
        }
        let close = find_byte(b, at + 1, b'"');
        // The first closing quote may be the string's own text, escaped.
        return if close >= b.len() || find_byte(b, at + 1, b'\\') < close {
            None
        } else {
            Some(close + 1)
        };
    }
    if b[at] == b'(' {
        let end = after_parens(b, at)?;
        // The count reads no escape, quoted name, triple quote or comment:
        // with one of them, the end is not known.
        let unread = find_byte(b, at, b'\\') < end
            || find_byte(b, at, b'`') < end
            || find_pair(b, at, b'/', b'/') < end - 1
            || find_pair(b, at, b'/', b'*') < end - 1
            || match after_triple(b, at) {
                Some(triple) => triple <= end,
                None => false,
            };
        return if unread { None } else { Some(end) };
    }
    let mut stop = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= stop <= b@.len(),
            pattern_stop(b@, at as int) == pattern_stop(b@, stop as int),
        decreases b@.len() - stop,
    ))]
    while stop < b.len() && !is_pattern_end(b[stop]) && space_at(b, stop) == 0 {
        stop += 1;
    }
    if !ends_there(b, stop) {
        return None;
    }
    let line = find_pair(b, at, b'/', b'/');
    let block = find_pair(b, at, b'/', b'*');
    let end = stop.min(line.min(block));
    if end > at { Some(end) } else { None }
}

/// The byte after the first `"""` from `at`.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r is Some == triple_stop(b@, at as int) is Some,
        r matches Some(end) ==> {
            &&& triple_stop(b@, at as int) == Some(end as int)
            &&& at + 3 <= end <= b@.len()
            &&& b@[end - 1] == 0x22
        },
)]
fn after_triple(b: &[u8], at: usize) -> Option<usize> {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= b@.len(),
            triple_stop(b@, at as int) == triple_stop(b@, i as int),
        decreases b@.len() - i,
    ))]
    while i < b.len() && b.len() - i >= 3 {
        if b[i] == b'"' && pair_at(b, i + 1, b'"', b'"') {
            return Some(i + 3);
        }
        i += 1;
    }
    None
}

/// Whether what stops a pattern at `stop` is not part of its name. A quote or
/// a backslash stops it only as the YAML scalar's own: its closing quote, or
/// an escaped line break or tab.
#[verus_spec(r => ensures r == stops_there(b@, stop as int))]
fn ends_there(b: &[u8], stop: usize) -> bool {
    if stop >= b.len() {
        return true;
    }
    if b[stop] == b'\'' {
        return stop + 1 >= b.len() || space_at(b, stop + 1) > 0;
    }
    if b[stop] == b'\\' {
        return stop + 1 < b.len() && matches!(b[stop + 1], b'n' | b'r' | b't');
    }
    true
}

/// Whether the list may go on, or a YAML flow collection closes, at `at`, where
/// no comma is.
#[verus_spec(r =>
    requires
        at <= b@.len(),
    ensures
        r == unended(b@, at as int),
)]
fn goes_on(b: &[u8], at: usize) -> bool {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= b@.len(),
            after_escapes(b@, at as int) == after_escapes(b@, i as int),
        ensures
            i == after_escapes(b@, at as int),
        decreases b@.len() - i,
    ))]
    loop {
        let space = space_at(b, i);
        if space > 0 {
            i += space;
        } else if i < b.len() && b[i] == b'\\' && ends_there(b, i) {
            i += 2;
        } else {
            break;
        }
    }
    i < b.len() && matches!(b[i], b',' | b':' | b'/' | b'}' | b']' | b'\\')
}

/// Where the last source of the list after `FROM` (at byte `from`) ends.
/// Sources are separated by commas, with comments and line breaks between
/// them. It stops at the first thing that is not part of the list, and answers
/// nothing where that may be YAML's: an escaped line break with more of the
/// list behind it, or the end of a flow mapping.
#[verus_spec(r =>
    ensures
        r is Some == sources_stop(b@, from as int) is Some,
        r matches Some(end) ==> {
            &&& sources_stop(b@, from as int) == Some(end as int)
            &&& from < end <= b@.len()
            &&& valid_utf8(b@) ==> is_char_boundary(b@, end as int)
        },
)]
pub(super) fn sources_end(b: &[u8], from: usize) -> Option<usize> {
    if from > b.len() {
        return None;
    }
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= b@.len(),
            sources_stop(b@, from as int) == sources_stop(b@, at as int),
        decreases b@.len() - at,
    ))]
    loop {
        let start = after_trivia(b, at)?;
        let end = after_source(b, start)?;
        let next = after_trivia(b, end)?;
        // `cluster : index` is one source, in as many words.
        if (next < b.len() && b[next] == b':') || b[end - 1] == b':' {
            return None;
        }
        if next >= b.len() || b[next] != b',' {
            if goes_on(b, next) || b[end - 1] == b'}' {
                return None;
            }
            proof! {
                if valid_utf8(b@) {
                    lemma_ascii_edge(b@, end as int);
                }
            }
            return Some(end);
        }
        at = next + 1;
    }
}

/// The bytes of the white-space character that ends at `end`, 0 when there is
/// none.
#[verus_spec(r =>
    requires
        end <= b@.len(),
    ensures
        r == space_before(b@, end as int),
        r <= end,
)]
fn space_ending(b: &[u8], end: usize) -> usize {
    if end >= 1 && space_at(b, end - 1) == 1 {
        1
    } else if end >= 2 && space_at(b, end - 2) == 2 {
        2
    } else if end >= 3 && space_at(b, end - 3) == 3 {
        3
    } else {
        0
    }
}

/// Where the `==` is that ends the text before `end`, block comments and white
/// space after it aside. `None` for another operator, or behind a line
/// comment.
#[verus_spec(r =>
    ensures
        r is Some == equals_place(b@, end as int) is Some,
        r matches Some(at) ==> {
            &&& equals_place(b@, end as int) == Some(at as int)
            &&& at + 2 <= end <= b@.len()
            &&& pair(b@, at as int, 0x3d, 0x3d)
            &&& valid_utf8(b@) ==> is_char_boundary(b@, at as int) && is_char_boundary(b@, at + 2)
        },
)]
pub(super) fn equals_before(b: &[u8], end: usize) -> Option<usize> {
    if end > b.len() {
        return None;
    }
    let mut code = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            code <= end <= b@.len(),
            code_stop(b@, end as int) == code_stop(b@, code as int),
        ensures
            code_stop(b@, end as int) == Some(code as int),
        decreases code,
    ))]
    loop {
        let space = space_ending(b, code);
        if space > 0 {
            code -= space;
        } else if code >= 2 && pair_at(b, code - 2, b'*', b'/') {
            code = find_last_pair(b, code - 2, b'/', b'*')?;
        } else {
            break;
        }
    }
    if code < 2 || !pair_at(b, code - 2, b'=', b'=') {
        return None;
    }
    let at = code - 2;
    let mut line = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            line <= at <= b@.len(),
            line_start(b@, at as int) == line_start(b@, line as int),
        decreases line,
    ))]
    while line > 0 && b[line - 1] != b'\n' {
        line -= 1;
    }
    let commented = match find_last_pair(b, at, b'/', b'/') {
        Some(comment) => comment >= line,
        None => false,
    };
    if commented || after_trivia(b, at + 2)? != end {
        return None;
    }
    // A comment that closes between the two may have opened before the `==`.
    let closes = match find_last_pair(b, end, b'*', b'/') {
        Some(close) => close >= at + 2,
        None => false,
    };
    if closes && find_last_pair(b, at, b'/', b'*').is_some() {
        return None;
    }
    proof! {
        if valid_utf8(b@) {
            lemma_ascii_char(b@, at as int);
            lemma_ascii_char(b@, at + 1);
        }
    }
    Some(at)
}

/// Whether the byte at `at` is a `"` that no backslash escapes.
#[verus_spec(r => ensures r == bare_quote(b@, at as int))]
fn is_bare_quote(b: &[u8], at: usize) -> bool {
    if at >= b.len() || b[at] != b'"' {
        return false;
    }
    let (mut i, mut even) = (at, true);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= at < b@.len(),
            (backslashes_before(b@, at as int) % 2 == 0) == (even == (backslashes_before(
                b@,
                i as int,
            ) % 2 == 0)),
        ensures
            even == (backslashes_before(b@, at as int) % 2 == 0),
        decreases i,
    ))]
    while i > 0 && b[i - 1] == b'\\' {
        i -= 1;
        even = !even;
    }
    even
}

/// The `"…"` string of one line around byte `inside`, quotes included.
#[verus_spec(r => ensures string_place(b@, inside as int, r))]
pub(super) fn string_around(b: &[u8], inside: usize) -> Option<(usize, usize)> {
    if inside > b.len() {
        return None;
    }
    let mut open = inside;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            open <= inside <= b@.len(),
            line_start(b@, inside as int) == line_start(b@, open as int),
            forall|k: int|
                open <= k < inside ==> !#[trigger] bare_quote(b@, k) && b@[k] != 0x0a,
        ensures
            open > 0 && bare_quote(b@, open - 1),
        decreases open,
    ))]
    loop {
        if open == 0 || b[open - 1] == b'\n' {
            return None;
        }
        if is_bare_quote(b, open - 1) {
            break;
        }
        open -= 1;
    }
    let mut close = inside;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            inside <= close <= b@.len(),
            next_byte(b@, inside as int, 0x0a) == next_byte(b@, close as int, 0x0a),
            forall|k: int|
                inside <= k < close ==> !#[trigger] bare_quote(b@, k) && b@[k] != 0x0a,
        ensures
            close < b@.len() && bare_quote(b@, close as int),
        decreases b@.len() - close,
    ))]
    loop {
        if close >= b.len() || b[close] == b'\n' {
            return None;
        }
        if is_bare_quote(b, close) {
            break;
        }
        proof! {
            assert forall|k: int| inside <= k < close + 1 implies !#[trigger] bare_quote(b@, k)
                && b@[k] != 0x0a by {
                if k < close {
                    assert(!bare_quote(b@, k));
                }
            }
        }
        close += 1;
    }
    proof! {
        if valid_utf8(b@) {
            lemma_ascii_char(b@, open - 1);
            lemma_ascii_char(b@, close as int);
        }
    }
    Some((open - 1, close + 1))
}

/// Whether `fixed` is `literal` with backslashes added and nothing else
/// changed: the check that the string found is the one the engine fixed. A
/// scalar that writes the query with escapes of its own fails it.
#[verus_spec(r => ensures r == (adds(literal@, fixed@) && fixed@.len() > literal@.len()))]
pub(super) fn only_adds_backslashes(literal: &[u8], fixed: &[u8]) -> bool {
    let (mut old, mut new) = (0, 0);
    proof! {
        assert(literal@.skip(0) =~= literal@);
        assert(fixed@.skip(0) =~= fixed@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            old <= literal@.len(),
            new <= fixed@.len(),
            adds(literal@, fixed@) == adds(literal@.skip(old as int), fixed@.skip(new as int)),
        decreases fixed@.len() - new,
    ))]
    while new < fixed.len() {
        proof_decl! {
            let ghost l = literal@.skip(old as int);
            let ghost f = fixed@.skip(new as int);
        }
        proof! {
            assert(f.drop_first() =~= fixed@.skip(new + 1));
            if l.len() > 0 {
                assert(l.drop_first() =~= literal@.skip(old + 1));
                if l[0] == f[0] {
                    lemma_greedy(l, f);
                }
            }
        }
        if old < literal.len() && literal[old] == fixed[new] {
            old += 1;
        } else if fixed[new] != b'\\' {
            return false;
        }
        new += 1;
    }
    old == literal.len() && fixed.len() > literal.len()
}

verus! {

/// The bytes of a white-space character whose first is `c`.
pub open spec fn white_width(c: u8) -> int {
    if c < 0x80 {
        1
    } else if c == 0xC2 {
        2
    } else {
        3
    }
}

pub open spec fn pair(b: Seq<u8>, i: int, x: u8, y: u8) -> bool {
    0 <= i && i + 1 < b.len() && b[i] == x && b[i + 1] == y
}

/// The first `x` from `i`, or the end.
pub open spec fn next_byte(b: Seq<u8>, i: int, x: u8) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() || b[i] == x {
        i
    } else {
        next_byte(b, i + 1, x)
    }
}

/// The first `x` with `y` after it from `i`, or the end.
pub open spec fn next_pair(b: Seq<u8>, i: int, x: u8, y: u8) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() || pair(b, i, x, y) {
        i
    } else {
        next_pair(b, i + 1, x, y)
    }
}

/// The last `x` with `y` after it that ends at or before `to`, or -1.
pub open spec fn last_pair(b: Seq<u8>, to: int, x: u8, y: u8) -> int
    decreases to,
{
    if to < 2 {
        -1
    } else if pair(b, to - 2, x, y) {
        to - 2
    } else {
        last_pair(b, to - 1, x, y)
    }
}

/// Where the white space, `//` comments and `/* */` comments from `i` end.
/// None for a block comment that is not closed or has another opened inside,
/// and for a `//` comment that holds a backslash.
pub open spec fn trivia_stop(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        Some(i)
    } else if white_space_at(b, i) {
        trivia_stop(b, i + white_width(b[i]))
    } else if pair(b, i, 0x2f, 0x2f) {
        let end = least(next_byte(b, i + 2, 0x0a), next_byte(b, i + 2, 0x0d));
        if i < end <= b.len() && next_byte(b, i + 2, 0x5c) >= end {
            trivia_stop(b, end)
        } else {
            None
        }
    } else if pair(b, i, 0x2f, 0x2a) {
        let close = next_pair(b, i + 2, 0x2a, 0x2f);
        if i < close && close + 2 <= b.len() && next_pair(b, i + 2, 0x2f, 0x2a) >= close {
            trivia_stop(b, close + 2)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// After the `)` that closes what is open, a `"` turning quoting on and off.
/// Only for a text without the marks `source_stop` refuses.
pub open spec fn paren_stop(b: Seq<u8>, i: int, depth: nat, quoted: bool) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == 0x22 {
        paren_stop(b, i + 1, depth, !quoted)
    } else if b[i] == 0x28 && !quoted {
        paren_stop(b, i + 1, depth + 1, quoted)
    } else if b[i] == 0x29 && !quoted {
        if depth == 0 {
            None
        } else if depth == 1 {
            Some(i + 1)
        } else {
            paren_stop(b, i + 1, (depth - 1) as nat, quoted)
        }
    } else {
        paren_stop(b, i + 1, depth, quoted)
    }
}

/// After the first `"""` from `i`.
pub open spec fn triple_stop(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i + 3 > b.len() {
        None
    } else if b[i] == 0x22 && pair(b, i + 1, 0x22, 0x22) {
        Some(i + 3)
    } else {
        triple_stop(b, i + 1)
    }
}

/// One of ``,|"'()[]=\``.
pub open spec fn ends_pattern(c: u8) -> bool {
    c == 0x2c || c == 0x7c || c == 0x22 || c == 0x27 || c == 0x28 || c == 0x29 || c == 0x5b || c
        == 0x5d || c == 0x3d || c == 0x5c
}

pub open spec fn pattern_stop(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() || ends_pattern(b[i]) || white_space_at(b, i) {
        i
    } else {
        pattern_stop(b, i + 1)
    }
}

pub open spec fn stops_there(b: Seq<u8>, i: int) -> bool {
    if i >= b.len() {
        true
    } else if b[i] == 0x27 {
        i + 1 >= b.len() || white_space_at(b, i + 1)
    } else if b[i] == 0x5c {
        i + 1 < b.len() && (b[i + 1] == 0x6e || b[i + 1] == 0x72 || b[i + 1] == 0x74)
    } else {
        true
    }
}

pub open spec fn least(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

/// Where the source at `i` ends: after the closing quotes of a string with no
/// escape, after the closing parenthesis of a subquery with no escape, quoted
/// name, triple quote or comment, or before what ends an index pattern.
pub open spec fn source_stop(b: Seq<u8>, i: int) -> Option<int> {
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == 0x22 && pair(b, i + 1, 0x22, 0x22) {
        match triple_stop(b, i + 3) {
            Some(end) if !(end < b.len() && b[end] == 0x22) => Some(end),
            _ => None,
        }
    } else if b[i] == 0x22 {
        let close = next_byte(b, i + 1, 0x22);
        if close < b.len() && next_byte(b, i + 1, 0x5c) >= close {
            Some(close + 1)
        } else {
            None
        }
    } else if b[i] == 0x28 {
        match paren_stop(b, i, 0, false) {
            Some(end) if {
                &&& next_byte(b, i, 0x5c) >= end
                &&& next_byte(b, i, 0x60) >= end
                &&& next_pair(b, i, 0x2f, 0x2f) + 2 > end
                &&& next_pair(b, i, 0x2f, 0x2a) + 2 > end
                &&& (triple_stop(b, i) matches Some(triple) ==> triple > end)
            } => Some(end),
            _ => None,
        }
    } else {
        let stop = pattern_stop(b, i);
        let end = least(
            stop,
            least(next_pair(b, i, 0x2f, 0x2f), next_pair(b, i, 0x2f, 0x2a)),
        );
        if stops_there(b, stop) && end > i {
            Some(end)
        } else {
            None
        }
    }
}

/// The first byte from `i` that is not white space nor a line break or tab that
/// a double-quoted YAML scalar escapes.
pub open spec fn after_escapes(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        i
    } else if white_space_at(b, i) {
        after_escapes(b, i + white_width(b[i]))
    } else if b[i] == 0x5c && stops_there(b, i) {
        after_escapes(b, i + 2)
    } else {
        i
    }
}

/// Whether what follows a source at `i` says the list may not have ended: the
/// query goes on behind an escaped line break with a comma, a `:`, a comment or
/// a backslash of another kind, or a flow mapping or sequence of YAML closes, where the clause's
/// own commas would not be the query's.
pub open spec fn unended(b: Seq<u8>, i: int) -> bool {
    let next = after_escapes(b, i);
    0 <= next < b.len() && (b[next] == 0x2c || b[next] == 0x3a || b[next] == 0x2f || b[next] == 0x7d
        || b[next] == 0x5d || b[next] == 0x5c)
}

/// Where the last of the sources from `i` ends: source after source, a comma
/// between two, trivia around each; none next to a `:`, before a `}` or where
/// the list may go on (`unended`).
pub open spec fn sources_stop(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i > b.len() {
        None
    } else if let Some(start) = trivia_stop(b, i) {
        if let Some(end) = source_stop(b, start) {
            if let Some(next) = trivia_stop(b, end) {
                if (next < b.len() && b[next] == 0x3a) || b[end - 1] == 0x3a {
                    None
                } else if next >= b.len() || b[next] != 0x2c {
                    if unended(b, next) || b[end - 1] == 0x7d {
                        None
                    } else {
                        Some(end)
                    }
                } else if next >= i {
                    sources_stop(b, next + 1)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    }
}

/// The bytes of the white-space character that ends at `end`.
pub open spec fn space_before(b: Seq<u8>, end: int) -> int {
    if white_space_at(b, end - 1) && white_width(b[end - 1]) == 1 {
        1
    } else if white_space_at(b, end - 2) && white_width(b[end - 2]) == 2 {
        2
    } else if white_space_at(b, end - 3) && white_width(b[end - 3]) == 3 {
        3
    } else {
        0
    }
}

/// Where the code before `end` seems to end: white space taken off, and from
/// each `*/` back to the last `/*`. A candidate only: read backwards, a `*/`
/// may be a line comment's or close an outer comment.
pub open spec fn code_stop(b: Seq<u8>, end: int) -> Option<int>
    decreases end,
{
    if end <= 0 {
        Some(end)
    } else if space_before(b, end) > 0 {
        code_stop(b, end - space_before(b, end))
    } else if pair(b, end - 2, 0x2a, 0x2f) {
        let open = last_pair(b, end - 2, 0x2f, 0x2a);
        if 0 <= open < end {
            code_stop(b, open)
        } else {
            None
        }
    } else {
        Some(end)
    }
}

pub open spec fn line_start(b: Seq<u8>, i: int) -> int
    decreases i,
{
    if i <= 0 || b[i - 1] == 0x0a {
        i
    } else {
        line_start(b, i - 1)
    }
}

/// The `==` before `end`, where a value starts: `code_stop` finds it, and it
/// counts only when it is code. White space and whole comments, read forward,
/// are all there is between the two; no `//` is before it on its line; and,
/// when a comment is between, no `/*` at all is before it: it could be the one
/// that closes there, or a string's.
pub open spec fn equals_place(b: Seq<u8>, end: int) -> Option<int> {
    if end > b.len() {
        None
    } else {
        match code_stop(b, end) {
            Some(code) if {
                let at = code - 2;
                &&& pair(b, at, 0x3d, 0x3d)
                &&& last_pair(b, at, 0x2f, 0x2f) < line_start(b, at)
                &&& trivia_stop(b, at + 2) == Some(end)
                &&& last_pair(b, end, 0x2a, 0x2f) < at + 2 || last_pair(b, at, 0x2f, 0x2a) < 0
            } => Some(code - 2),
            _ => None,
        }
    }
}

/// A `"` after an even run of backslashes.
pub open spec fn bare_quote(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && b[i] == 0x22 && backslashes_before(b, i) % 2 == 0
}

/// `r` is the string around `inside`: from the nearest bare quote before it to
/// the nearest at or after it, with no line break between. None when a line
/// break or an end of the text comes before one of them.
pub open spec fn string_place(b: Seq<u8>, inside: int, r: Option<(usize, usize)>) -> bool {
    match r {
        Some((from, to)) => {
            &&& from < inside < to <= b.len()
            &&& bare_quote(b, from as int) && bare_quote(b, to - 1)
            &&& forall|k: int|
                from < k < to - 1 ==> !#[trigger] bare_quote(b, k) && b[k] != 0x0a
            &&& valid_utf8(b) ==> is_char_boundary(b, from as int) && is_char_boundary(b, to as int)
        },
        None => inside > b.len() || no_quote_before(b, inside) || no_quote_after(b, inside),
    }
}

/// No bare quote between the start of the line and `inside`.
pub open spec fn no_quote_before(b: Seq<u8>, inside: int) -> bool {
    forall|k: int| line_start(b, inside) <= k < inside ==> !#[trigger] bare_quote(b, k)
}

/// No bare quote from `inside` to the end of the line.
pub open spec fn no_quote_after(b: Seq<u8>, inside: int) -> bool {
    forall|k: int| inside <= k < next_byte(b, inside, 0x0a) ==> !#[trigger] bare_quote(b, k)
}

/// `new` is `old` with backslashes put in.
pub open spec fn adds(old: Seq<u8>, new: Seq<u8>) -> bool
    decreases new.len(),
{
    if new.len() == 0 {
        old.len() == 0
    } else {
        ||| old.len() > 0 && old[0] == new[0] && adds(old.drop_first(), new.drop_first())
        ||| new[0] == 0x5c && adds(old, new.drop_first())
    }
}

/// Taking a byte both texts have next loses nothing: a backslash of the old
/// text may be read as the first of the new one's.
proof fn lemma_greedy(old: Seq<u8>, new: Seq<u8>)
    requires
        old.len() > 0,
        new.len() > 0,
        old[0] == new[0],
    ensures
        adds(old, new) == adds(old.drop_first(), new.drop_first()),
    decreases new.len(),
{
    let (o, n) = (old.drop_first(), new.drop_first());
    if new[0] == 0x5c && adds(old, n) {
        // `n` holds `old`, so it holds the backslash and then `o`.
        lemma_drops(old, n);
    }
}

/// A text that holds `old` with backslashes put in holds what follows `old`'s
/// first backslash that way too.
proof fn lemma_drops(old: Seq<u8>, new: Seq<u8>)
    requires
        old.len() > 0,
        old[0] == 0x5c,
        adds(old, new),
    ensures
        adds(old.drop_first(), new),
    decreases new.len(),
{
    if new.len() > 0 && new[0] == 0x5c {
        if adds(old, new.drop_first()) {
            lemma_drops(old, new.drop_first());
        }
    }
}

/// `i` is the end of the text, or a byte no longer character holds is on one
/// side of it.
pub open spec fn edge(b: Seq<u8>, i: int) -> bool {
    ||| i == b.len()
    ||| 0 < i <= b.len() && b[i - 1] < 0x80
    ||| 0 <= i < b.len() && !is_continuation_byte(b[i])
}

proof fn lemma_ascii_edge(b: Seq<u8>, i: int)
    requires
        valid_utf8(b),
        edge(b, i),
    ensures
        is_char_boundary(b, i),
{
    if i == b.len() {
        is_char_boundary_start_end_of_seq(b);
    } else if 0 < i && b[i - 1] < 0x80 {
        lemma_ascii_char(b, i - 1);
    } else {
        is_char_boundary_iff_not_is_continuation_byte(b, i);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// `white_space_at` is the reference every reader here stands on: it is
    /// held to `char::is_whitespace` for every character.
    #[test]
    fn white_space_is_what_char_says() {
        let mut held = [0; 4];
        for c in '\0'..=char::MAX {
            let text = c.encode_utf8(&mut held).as_bytes();
            let width = if c.is_whitespace() { text.len() } else { 0 };
            assert_eq!(space_at(text, 0), width, "{c:?}");
        }
    }
}
