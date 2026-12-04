//! Incremental document sync, proved with Verus (#2634,
//! `.agents/skills/verus/SKILL.md`): the buffer after a `didChange`.
//!
//! `apply_changes` is the kernel under `handlers::apply_content_changes`.
//! The editor's text is a sequence of chars; an editor position (a line and a
//! column of UTF-16 units) reads as a char index (`position_index`, the scan
//! `opentide_core::position_to_offset` does, clamping a column past its line
//! to the line's end and a line past the text to the text's end); a range
//! edit is the splice of its range (`apply_spec`). Proved for every text and
//! every sequence of changes:
//!
//! - **The buffer is the editor's text.** `apply_changes` returns
//!   `apply_all` of the changes, a left fold of `apply_spec` over them:
//!   after `didChange` the server holds what the editor holds, so a
//!   diagnostic never lands on a line the editor does not have.
//! - **No offset can be off a char boundary.** The kernel never turns a
//!   position into a byte offset for `String::replace_range`: it counts
//!   chars, and builds the new text char by char (`splice_string`), so
//!   nothing can panic on a boundary, whatever the positions say.
//!
//! The specs are `opentide-spec`'s: `splice`, `char_utf16_len` and its
//! lemmas. A normal build erases them.

#[cfg(verus_keep_ghost)]
use opentide_spec::{char_utf16_len, splice};
use vstd::prelude::*;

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

/// The char index of the position `(line, character)` in `s`, read by
/// scanning from char `i`, which is at row `row` and column `col`: the first
/// char of the line that has the column, or the line's end (its newline),
/// whichever comes first; the end of the text when the line is past it.
pub open spec fn scan_position(
    s: Seq<char>,
    i: nat,
    row: nat,
    col: nat,
    line: nat,
    character: nat,
) -> nat
    decreases s.len() - i,
{
    if i >= s.len() {
        s.len()
    } else if row == line && (col >= character || s[i as int] == '\n') {
        i
    } else if s[i as int] == '\n' {
        scan_position(s, i + 1, row + 1, 0, line, character)
    } else {
        scan_position(s, i + 1, row, col + char_utf16_len(s[i as int]), line, character)
    }
}

/// The char index of an editor position in `s`.
pub open spec fn position_index(s: Seq<char>, p: Pos) -> nat {
    scan_position(s, 0, 0, 0, p.line as nat, p.character as nat)
}

/// A position reads as an index inside the text.
proof fn lemma_scan_position_bounded(
    s: Seq<char>,
    i: nat,
    row: nat,
    col: nat,
    line: nat,
    character: nat,
)
    requires
        i <= s.len(),
    ensures
        i <= scan_position(s, i, row, col, line, character) <= s.len(),
    decreases s.len() - i,
{
    if i < s.len() && !(row == line && (col >= character || s[i as int] == '\n')) {
        if s[i as int] == '\n' {
            lemma_scan_position_bounded(s, i + 1, row + 1, 0, line, character);
        } else {
            lemma_scan_position_bounded(
                s,
                i + 1,
                row,
                col + char_utf16_len(s[i as int]),
                line,
                character,
            );
        }
    }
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

/// The char index of `position` in `text`: `position_index`, what
/// `opentide_core::position_to_offset` reads as a byte offset.
#[expect(clippy::cast_lossless, reason = "Verus reasons about `as`, not `From`")]
pub fn char_index(text: &str, position: Pos) -> (r: usize)
    ensures
        r == position_index(text@, position),
        r <= text@.len(),
{
    let line = position.line as u128;
    let character = position.character as u128;
    let mut row: u128 = 0;
    let mut col: u128 = 0;
    let mut k: usize = 0;
    for c in iter: text.chars()
        invariant
            k == iter.index(),
            iter.history() == text@.take(iter.index()),
            k <= text@.len(),
            row <= k,
            col <= 2 * k,
            position_index(text@, position) == scan_position(
                text@,
                k as nat,
                row as nat,
                col as nat,
                line as nat,
                character as nat,
            ),
    {
        proof {
            assert(c == text@[k as int]);
        }
        if row == line && (col >= character || c == '\n') {
            return k;
        }
        if c == '\n' {
            row += 1;
            col = 0;
        } else {
            col += utf16_units(c);
        }
        k += 1;
    }
    proof {
        assert(k == text@.len());
    }
    k
}

/// `text` with chars `i..j` replaced by `insert`.
pub fn splice_string(text: &str, i: usize, j: usize, insert: &str) -> (r: String)
    requires
        i <= j <= text@.len(),
    ensures
        r@ == splice(text@, i as int, j as int, insert@),
{
    let mut out = String::new();
    let mut k: usize = 0;
    for c in iter: text.chars()
        invariant
            k == iter.index(),
            iter.history() == text@.take(iter.index()),
            k <= text@.len(),
            i <= j <= text@.len(),
            out@ == text@.take(if k < i { k as int } else { i as int }) + (if k > i {
                insert@
            } else {
                Seq::<char>::empty()
            }) + (if k > j {
                text@.subrange(j as int, k as int)
            } else {
                Seq::<char>::empty()
            }),
    {
        proof {
            assert(c == text@[k as int]);
        }
        if k == i {
            out.push_str(insert);
        }
        if k < i || k >= j {
            out.push(c);
        }
        k += 1;
        proof {
            let kk = k as int - 1;
            // `out` after chars `0..k`.
            if kk < i {
                assert(text@.take(kk + 1) =~= text@.take(kk).push(text@[kk]));
            } else if kk == i {
                assert(out@ =~= text@.take(i as int) + insert@ + if i >= j {
                    text@.subrange(j as int, (kk + 1) as int)
                } else {
                    Seq::<char>::empty()
                });
            } else if kk >= j {
                assert(text@.subrange(j as int, kk + 1) =~= text@.subrange(j as int, kk).push(
                    text@[kk],
                ));
            }
        };
    }
    proof {
        assert(k == text@.len());
    }
    if k == i {
        out.push_str(insert);
    }
    proof {
        assert(text@.skip(j as int) =~= if k > j {
            text@.subrange(j as int, k as int)
        } else {
            Seq::<char>::empty()
        });
        assert(text@.take(i as int) =~= text@.take(if k < i { k as int } else { i as int }));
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
            let from = char_index(text, start);
            let to = char_index(text, end);
            let to = if to >= from {
                to
            } else {
                from
            };
            proof {
                assert(from <= to <= text@.len());
            }
            splice_string(text, from, to, insert)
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
    use super::{Change, Pos, apply_changes, char_index};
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
    fn a_position_is_the_char_index_of_its_byte_offset() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for _ in 0..4000 {
            let text = rng.text(24);
            let position = rng.pos();
            let byte = position_to_offset(&text, Position::new(position.line, position.character));
            assert!(text.is_char_boundary(byte));
            assert_eq!(
                char_index(&text, position),
                text.get(..byte).map_or(0, |head| head.chars().count())
            );
        }
    }
}
