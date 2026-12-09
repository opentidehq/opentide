//! Incremental document sync, proved with Verus (#2634,
//! `.agents/skills/verus/SKILL.md`): the buffer after a `didChange`.
//!
//! `apply_changes` is the kernel under `handlers::apply_content_changes`.
//! The editor's text is a sequence of chars; an editor position (a line and a
//! column of UTF-16 units) reads as a char index (`position_index`:
//! `opentide_core`'s `first_hit`, where its proved `position_to_offset`
//! stops, clamping a column past its line to the line's end and a line past
//! the text to the text's end); a range edit is the splice of its range
//! (`apply_spec`). Proved for every text and every sequence of changes:
//!
//! - **The buffer is the editor's text.** `apply_changes` returns
//!   `apply_all` of the changes, a left fold of `apply_spec` over them:
//!   after `didChange` the server holds what the editor holds, so a
//!   diagnostic never lands on a line the editor does not have.
//! - **No offset can be off a char boundary.** `position_at` gives a
//!   position's char index and its byte offset, the UTF-8 length of the chars
//!   before it, in one scan; the splice slices the text at those offsets,
//!   which are char boundaries (`lemma_split_bytes`), and writes the text
//!   before, the insert and the text after once into a string of the right
//!   size (`splice_string`). Nothing can panic on a boundary.
//!
//! The specs are `opentide-spec`'s (`splice`, `pos_of`, `utf8_len` and their
//! lemmas) and `opentide-core`'s (`first_hit`): no new one. A normal build
//! erases them.

#[cfg(verus_keep_ghost)]
use opentide_core::{first_hit, hits};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    char_utf8_len, char_utf16_len, in_crlf, lemma_char_lengths, lemma_encode_utf8_len,
    lemma_encode_utf8_take, lemma_prefix_monotonic, pos_of, splice, utf8_len,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8, encode_utf8_concat, encode_utf8_decode_utf8, encode_utf8_valid_utf8,
    is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq,
};

verus! {

/// An editor position: a line and a column of UTF-16 units.
#[derive(Clone, Copy)]
pub struct Pos {
    /// The line, from 0.
    pub line: u32,
    /// The column, in UTF-16 units.
    pub character: u32,
}

/// A range edit: the positions it replaces, and what it has in its place.
pub struct Change {
    /// The range replaced; none replaces the whole text.
    pub range: Option<(Pos, Pos)>,
    /// What takes its place.
    pub text: String,
}

// ---------------------------------------------------------------------------
// The specification: what the editor's text is.

/// The char index of an editor position in `s`: `opentide_core`'s
/// `first_hit`, where its proved `position_to_offset` stops (the first char of
/// the line at or past the column, or the line's end; the end of the text
/// for a line past it).
pub open spec fn position_index(s: Seq<char>, p: Pos) -> nat {
    first_hit(s, p.line as nat, p.character as nat, 0) as nat
}

/// `s` after one change: the range edit's splice, or the new text.
///
/// A range's end before its start is read as an empty range at its start.
pub open spec fn apply_spec(s: Seq<char>, range: Option<(Pos, Pos)>, text: Seq<char>) -> Seq<char> {
    match range {
        None => text,
        Some((start, end)) => {
            let i = position_index(s, start);
            let j = if position_index(s, end) >= i {
                position_index(s, end)
            } else {
                i
            };
            splice(s, i as int, j as int, text)
        },
    }
}

/// `s` after every change in `changes`, in order.
pub open spec fn apply_all(s: Seq<char>, changes: Seq<Change>) -> Seq<char>
    decreases changes.len(),
{
    if changes.len() == 0 {
        s
    } else {
        let before = apply_all(s, changes.drop_last());
        apply_spec(before, changes.last().range, changes.last().text@)
    }
}

// ---------------------------------------------------------------------------
// The kernel.

/// The UTF-16 units of `c`.
fn utf16_units(c: char) -> (n: u128)
    ensures
        n == char_utf16_len(c),
{
    if (c as u32) < 0x1_0000 {
        1
    } else {
        2
    }
}

/// The UTF-8 bytes of `c`.
fn utf8_units(c: char) -> (n: usize)
    ensures
        n == char_utf8_len(c),
{
    let v = c as u32;
    if v < 0x80 {
        1
    } else if v < 0x800 {
        2
    } else if v < 0x1_0000 {
        3
    } else {
        4
    }
}

/// The char index of `position` in `text` (`position_index`) and its byte
/// offset, in one scan.
#[expect(
    clippy::cast_lossless,
    clippy::needless_as_bytes,
    reason = "Verus reasons about `as`, not `From`, and about the bytes' length"
)]
pub fn position_at(text: &str, position: Pos) -> (r: (usize, usize))
    ensures
        r.0 == position_index(text@, position),
        r.0 <= text@.len(),
        r.1 == utf8_len(text@.take(r.0 as int)),
{
    let ghost t = text@;
    let line = position.line as u128;
    let character = position.character as u128;
    let _bytes = text.as_bytes().len();
    proof {
        lemma_encode_utf8_len(t);
        lemma_encode_utf8_take(t, 0);
        assert(t.take(t.len() as int) =~= t);
    }
    let mut row: u128 = 0;
    let mut col: u128 = 0;
    let mut cr = false;
    let mut idx: usize = 0;
    let mut k: usize = 0;
    for c in iter: text.chars()
        invariant
            t == text@,
            line == position.line as u128,
            character == position.character as u128,
            k == iter.index(),
            iter.history() == t.take(iter.index()),
            k <= t.len(),
            _bytes == utf8_len(t),
            idx == utf8_len(t.take(k as int)),
            (row as nat, col as nat) == pos_of(t.take(k as int)),
            cr == (k > 0 && t[k as int - 1] == '\r'),
            cr ==> !hits(t, line as nat, character as nat, k as int - 1),
            row <= k,
            col <= 2 * k,
            first_hit(t, line as nat, character as nat, 0) == first_hit(
                t,
                line as nat,
                character as nat,
                k as int,
            ),
    {
        proof {
            assert(c == t[k as int]);
            lemma_encode_utf8_take(t, k as int);
            lemma_prefix_monotonic(t, k + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
            assert(t.take(k + 1).drop_last() =~= t.take(k as int));
            assert(t.take(k + 1).last() == c);
            lemma_char_lengths(c);
            let s = t.take(k + 1);
            if k > 0 {
                assert(s[s.len() - 2] == t[k as int - 1]);
            }
        }
        if c == '\n' && cr {
            // The `\n` of a `\r\n` is no position: the scan stopped at the `\r`
            // if the line was this one, and the line goes on after the `\n`.
            proof {
                assert(in_crlf(t, k as int));
                assert(!in_crlf(t, k as int - 1));
                assert(!hits(t, line as nat, character as nat, k as int));
            };
        } else {
            if row == line && (col >= character || c == '\n' || c == '\r') {
                proof {
                    assert(k < t.len());
                    assert(!in_crlf(t, k as int));
                    assert(hits(t, line as nat, character as nat, k as int));
                    assert(first_hit(t, line as nat, character as nat, k as int) == k as int);
                    assert(line as nat == position.line as nat && character as nat
                        == position.character as nat);
                }
                return (k, idx);
            }
            if c == '\n' || c == '\r' {
                row += 1;
                col = 0;
            } else {
                col += utf16_units(c);
            }
            proof {
                assert(!in_crlf(t, k as int));
                assert(!hits(t, line as nat, character as nat, k as int));
            };
        }
        cr = c == '\r';
        idx += utf8_units(c);
        k += 1;
    }
    proof {
        assert(k == t.len());
        assert(t.take(k as int) =~= t);
    }
    (k, idx)
}

/// A string with room for `capacity` bytes and nothing in it. Trusted
/// adapter: `String::with_capacity` holds no text (docs/internal/proofs.md).
#[verifier::external_body]
fn with_capacity(capacity: usize) -> (r: String)
    ensures
        r@ == Seq::<char>::empty(),
{
    String::with_capacity(capacity)
}

/// The byte offset of the end of `t`'s first `k` chars is a char boundary of
/// its bytes, and the bytes before and after it are those of the chars before
/// and after.
proof fn lemma_split_bytes(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        is_char_boundary(encode_utf8(t), utf8_len(t.take(k)) as int),
        encode_utf8(t).take(utf8_len(t.take(k)) as int) == encode_utf8(t.take(k)),
        encode_utf8(t).skip(utf8_len(t.take(k)) as int) == encode_utf8(t.skip(k)),
{
    let (a, b) = (t.take(k), t.skip(k));
    assert(t =~= a + b);
    encode_utf8_concat(a, b);
    lemma_encode_utf8_take(t, k);
    encode_utf8_valid_utf8(t);
    encode_utf8_valid_utf8(a);
    let (ea, eb) = (encode_utf8(a), encode_utf8(b));
    let whole = encode_utf8(t);
    lemma_encode_utf8_take(a, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    assert(whole.take(ea.len() as int) =~= ea);
    assert(whole.skip(ea.len() as int) =~= eb);
    if eb.len() == 0 {
        is_char_boundary_start_end_of_seq(whole);
    } else {
        encode_utf8_valid_utf8(b);
        is_char_boundary_start_end_of_seq(eb);
        is_char_boundary_iff_not_is_continuation_byte(eb, 0);
        is_char_boundary_iff_not_is_continuation_byte(whole, ea.len() as int);
        assert(whole[ea.len() as int] == eb[0]);
    }
}

/// Two texts with the same bytes are the same text.
proof fn lemma_bytes_are_the_text(a: Seq<char>, b: Seq<char>)
    requires
        encode_utf8(a) == encode_utf8(b),
    ensures
        a == b,
{
    encode_utf8_decode_utf8(a);
    encode_utf8_decode_utf8(b);
}

/// `text` with chars `i..j`, the bytes `from..to`, replaced by `insert`:
/// the text before them, then `insert`, then the text after, written once
/// into a string of the right size.
pub fn splice_string(
    text: &str,
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    from: usize,
    to: usize,
    insert: &str,
) -> (r: String)
    requires
        0 <= i <= j <= text@.len(),
        from == utf8_len(text@.take(i)),
        to == utf8_len(text@.take(j)),
    ensures
        r@ == splice(text@, i, j, insert@),
{
    let ghost t = text@;
    proof {
        lemma_split_bytes(t, i);
        lemma_split_bytes(t, j);
    }
    let (head, _) = text.split_at(from);
    let (_, tail) = text.split_at(to);
    proof {
        assert(head.spec_bytes() == encode_utf8(t.take(i)));
        lemma_bytes_are_the_text(head@, t.take(i));
        assert(tail.spec_bytes() == encode_utf8(t.skip(j)));
        lemma_bytes_are_the_text(tail@, t.skip(j));
    }
    let capacity = if insert.len() <= usize::MAX - text.len() {
        text.len() + insert.len()
    } else {
        usize::MAX
    };
    let mut out = with_capacity(capacity);
    out.push_str(head);
    out.push_str(insert);
    out.push_str(tail);
    proof {
        assert(out@ =~= splice(t, i, j, insert@));
    }
    out
}

/// `text` after one change.
pub fn apply_change(text: &str, range: Option<(Pos, Pos)>, insert: &str) -> (r: String)
    ensures
        r@ == apply_spec(text@, range, insert@),
{
    match range {
        None => insert.to_owned(),
        Some((start, end)) => {
            let (i, from) = position_at(text, start);
            let (j, to) = position_at(text, end);
            // An end before the start is an empty range at the start.
            let ghost k: int = if j >= i { j as int } else { i as int };
            let to = if j >= i {
                to
            } else {
                from
            };
            splice_string(text, Ghost(i as int), Ghost(k), from, to, insert)
        },
    }
}

/// `text` after every change, in order: `apply_all`.
pub fn apply_changes(text: String, changes: &[Change]) -> (r: String)
    ensures
        r@ == apply_all(text@, changes@),
{
    let ghost original = text@;
    let mut current = text;
    let mut n: usize = 0;
    while n < changes.len()
        invariant
            n <= changes.len(),
            current@ == apply_all(original, changes@.take(n as int)),
        decreases changes.len() - n,
    {
        let next = apply_change(current.as_str(), changes[n].range, changes[n].text.as_str());
        proof {
            assert(changes@.take(n as int + 1).drop_last() =~= changes@.take(n as int));
            assert(changes@.take(n as int + 1).last() == changes@[n as int]);
        }
        current = next;
        n += 1;
    }
    proof {
        assert(changes@.take(changes@.len() as int) =~= changes@);
    }
    current
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Change, Pos, apply_changes, position_at};
    use opentide_core::{Position, position_to_offset};

    /// What `apply_content_changes` was before the proof: byte offsets from
    /// `position_to_offset`, and `String::replace_range`.
    fn reference(text: &str, changes: &[(Option<(Pos, Pos)>, String)]) -> String {
        let mut current = text.to_owned();
        for (range, new_text) in changes {
            match range {
                Some((start, end)) => {
                    let offset = |p: &Pos, text: &str| {
                        position_to_offset(text, Position::new(p.line, p.character))
                    };
                    let from = offset(start, &current);
                    let to = offset(end, &current).max(from);
                    current.replace_range(from..to, new_text);
                }
                None => current.clone_from(new_text),
            }
        }
        current
    }

    /// A small deterministic generator (xorshift), so the cases repeat.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self, below: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % below
        }

        fn text(&mut self, len: u64) -> String {
            const CHARS: [char; 9] = ['a', 'b', ' ', '\n', '\r', 'é', '日', '😀', '\n'];
            (0..self.next(len + 1))
                .map(|_| CHARS[usize::try_from(self.next(CHARS.len() as u64)).unwrap_or(0)])
                .collect()
        }

        fn pos(&mut self) -> Pos {
            Pos {
                line: u32::try_from(self.next(5)).unwrap_or(0),
                character: u32::try_from(self.next(9)).unwrap_or(0),
            }
        }
    }

    fn edit(text: &str, from: (u32, u32), to: (u32, u32), insert: &str) -> String {
        let pos = |(line, character)| Pos { line, character };
        apply_changes(
            text.to_owned(),
            &[Change {
                range: Some((pos(from), pos(to))),
                text: insert.to_owned(),
            }],
        )
    }

    /// A client that follows LSP 3.17 sees lines "a", "b" and "c" in
    /// `a\rb\r\nc`: a lone `\r` ends a line, `\r\n` is one break, and a column
    /// past a line is its end, before its break (#2849).
    #[test]
    fn edits_land_on_the_lines_a_client_reads() {
        let text = "a\rb\r\nc";
        assert_eq!(edit(text, (1, 0), (1, 1), "X"), "a\rX\r\nc");
        assert_eq!(edit(text, (2, 0), (2, 1), "Y"), "a\rb\r\nY");
        assert_eq!(edit(text, (0, 0), (0, 1), "Z"), "Z\rb\r\nc");
        // A column past the line is the line's end: an insert goes before the break.
        assert_eq!(edit(text, (1, 99), (1, 99), "!"), "a\rb!\r\nc");
        assert_eq!(edit(text, (0, 99), (0, 99), "!"), "a!\rb\r\nc");
        // The whole second break, from the end of line 1 to the start of line 2.
        assert_eq!(edit(text, (1, 1), (2, 0), " "), "a\rb c");
        // A line past the end is the end of the text.
        assert_eq!(edit(text, (9, 0), (9, 0), "!"), "a\rb\r\nc!");
        // An empty line between two breaks.
        assert_eq!(edit("a\r\rb", (1, 0), (1, 0), "-"), "a\r-\rb");
        assert_eq!(edit("a\r\n\r\nb", (1, 0), (1, 0), "-"), "a\r\n-\r\nb");
    }

    /// `position_at` finds the char index and byte offset of each position as
    /// the editor's lines read it, for every break.
    #[test]
    fn positions_index_the_chars_of_lsp_lines() {
        let text = "é\r😀\r\n\nz";
        let at = |line, character| position_at(text, Pos { line, character });
        assert_eq!(at(0, 0), (0, 0));
        assert_eq!(at(0, 5), (1, "é".len()));
        assert_eq!(at(1, 0), (2, "é\r".len()));
        assert_eq!(at(1, 2), (3, "é\r😀".len()));
        assert_eq!(at(1, 9), (3, "é\r😀".len()));
        assert_eq!(at(2, 0), (5, "é\r😀\r\n".len()));
        assert_eq!(at(3, 1), (7, text.len()));
        assert_eq!(at(9, 0), (7, text.len()));
    }

    #[test]
    fn the_buffer_is_what_the_byte_offset_edit_gave() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..4000 {
            let text = rng.text(24);
            let changes: Vec<(Option<(Pos, Pos)>, String)> = (0..=rng.next(4))
                .map(|_| {
                    let range = (rng.next(6) != 0).then(|| (rng.pos(), rng.pos()));
                    (range, rng.text(6))
                })
                .collect();
            let kernel: Vec<Change> = changes
                .iter()
                .map(|(range, text)| Change {
                    range: *range,
                    text: text.clone(),
                })
                .collect();
            assert_eq!(
                apply_changes(text.clone(), &kernel),
                reference(&text, &changes),
                "{text:?} {:?}",
                changes
                    .iter()
                    .map(|(r, t)| (
                        r.map(|(a, b)| ((a.line, a.character), (b.line, b.character))),
                        t
                    ))
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn a_position_is_the_char_index_and_the_byte_offset_core_reads() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for _ in 0..4000 {
            let text = rng.text(24);
            let position = rng.pos();
            let byte = position_to_offset(&text, Position::new(position.line, position.character));
            assert!(text.is_char_boundary(byte));
            assert_eq!(
                position_at(&text, position),
                (
                    text.get(..byte).map_or(0, |head| head.chars().count()),
                    byte
                )
            );
        }
    }
}
