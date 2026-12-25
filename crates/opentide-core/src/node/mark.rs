#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_encode_utf8_len, lemma_utf8_len_concat, utf8_len};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// A position in the document: lines and columns from 1, columns in Unicode
/// code points, as the CLI prints them.
///
/// Kept as three `u32`s, 12 bytes where `usize`s took 24: every node holds
/// two, and a workspace holds a hundred thousand nodes (#1071). A document
/// past 4 Gi code points or lines is far beyond what opentide reads; its
/// positions there would read as the last one.
#[verus_verify]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Mark {
    index: u32,
    line: u32,
    column: u32,
}

/// One more, or `u32::MAX` at it.
#[verus_spec(r =>
    ensures
        r == if n == u32::MAX {
            u32::MAX
        } else {
            (n + 1) as u32
        },
)]
fn next_small(n: u32) -> u32 {
    if n == u32::MAX { u32::MAX } else { n + 1 }
}

/// `n`, or `u32::MAX` past it.
#[expect(
    clippy::manual_unwrap_or,
    reason = "Verus has no specification of `Result::unwrap_or`"
)]
#[verus_spec(r => ensures r == small(n as int))]
fn small_of(n: usize) -> u32 {
    match u32::try_from(n) {
        Ok(n) => n,
        Err(_) => u32::MAX,
    }
}

/// The marks of a source, from char indexes alone: its line and column
/// are counted from the text, never taken from the parser. Reads the text
/// once while the indexes asked for grow, as the parser's events do, and
/// from its start again when one goes back.
#[verus_verify]
pub(crate) struct Marks<'s> {
    source: &'s str,
    /// The chars after the one at `index`.
    chars: std::str::Chars<'s>,
    /// The char at `index`, `None` at the end.
    next: Option<char>,
    index: usize,
    line: u32,
    column: u32,
    #[cfg(verus_keep_ghost_body)]
    text: Ghost<Seq<char>>,
}

#[verus_verify]
impl<'s> Marks<'s> {
    /// The marks of `source`, from its first char.
    #[expect(
        clippy::needless_as_bytes,
        reason = "Verus specifies `as_bytes`, not `str::len`"
    )]
    #[verus_spec(r => ensures r.wf(), r.text() == source@, r.at() == 0)]
    pub(crate) fn new(source: &'s str) -> Self {
        proof_decl! { let ghost t = source@; }
        proof! {
            opentide_spec::lemma_encode_utf8_len(t);
            opentide_spec::lemma_lengths_bounded(t);
        }
        let _bytes = source.as_bytes().len();
        proof! { assert(t.len() <= _bytes); }
        let mut chars = source.chars();
        let next = chars.next();
        proof! {
            if t.len() > 0 {
                assert(t.skip(0).skip(1) =~= t.skip(1));
            }
        }
        proof_with! { text: Ghost(t) }
        Marks {
            source,
            chars,
            next,
            index: 0,
            line: 1,
            column: 1,
        }
    }

    /// Whether char `index` is before the last mark, so that the text has to be read from its
    /// start again. Never for the last mark itself: a node often starts where the one before it
    /// ends, and a document would be read once for each.
    #[verus_spec(r => ensures r == (index < self.at()))]
    fn is_past(&self, index: usize) -> bool {
        index < self.index
    }

    /// The mark of char `index`: of the text's end past it. Total.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).text() == old(self).text(),
            r.is_at(
                old(self).text(),
                if index < old(self).text().len() {
                    index as int
                } else {
                    old(self).text().len() as int
                },
            ),
    )]
    pub(crate) fn mark(&mut self, index: usize) -> Mark {
        if self.is_past(index) {
            *self = Marks::new(self.source);
        }
        proof_decl! { let ghost t = self.text@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text@ == t,
                self.index <= index,
            ensures
                self.wf(),
                self.text@ == t,
                self.index == if index < t.len() {
                    index
                } else {
                    t.len() as usize
                },
            decreases t.len() - self.index,
        ))]
        while self.index < index {
            let Some(c) = self.next else {
                break;
            };
            let after = self.chars.next();
            proof_decl! { let ghost k = self.index as int; }
            proof! {
                if k + 1 < t.len() {
                    assert(t.skip(k + 1).skip(1) =~= t.skip(k + 2));
                    assert(t.skip(k + 1)[0] == t[k + 1]);
                }
            }
            // A line starts after `c` when it breaks one: `\n`, or a `\r`
            // whose `\n` does not follow.
            let breaks = match after {
                Some('\n') => c == '\n',
                _ => c == '\n' || c == '\r',
            };
            if breaks {
                self.line = next_small(self.line);
                self.column = 1;
            } else {
                self.column = next_small(self.column);
            }
            self.index += 1;
            self.next = after;
            proof! {
                lemma_line_bounds(t, k);
                assert(is_line_start(t, k + 1) == breaks);
                assert(self.next == if k + 1 < t.len() {
                    Some(t[k + 1])
                } else {
                    None
                });
                assert(self.index < t.len() ==> self.chars.remaining() == t.skip(self.index + 1));
                assert(breaks_before(t, k + 1) == breaks_before(t, k) + if breaks {
                    1int
                } else {
                    0int
                });
                assert(self.line == small(1 + breaks_before(t, k + 1)));
                assert(self.column == small(1 + (k + 1) - last_start(t, k + 1)));
            };
        }
        Mark {
            index: small_of(self.index),
            line: self.line,
            column: self.column,
        }
    }

    /// Where the char of the last mark starts, in bytes: the text's length
    /// at its end.
    #[expect(
        clippy::needless_as_bytes,
        reason = "Verus specifies `as_bytes`, not `str::len`"
    )]
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == utf8_len(self.text().take(self.at() as int)),
    )]
    pub(crate) fn byte(&self) -> usize {
        let length = self.source.as_bytes().len();
        proof! {
            let t = self.text@;
            lemma_encode_utf8_len(t);
            assert(t.take(t.len() as int) =~= t);
        }
        let Some(next) = self.next else {
            return length;
        };
        let rest = self.chars.as_str().as_bytes().len();
        proof! {
            let t = self.text@;
            let k = self.index as int;
            lemma_encode_utf8_len(t.skip(k + 1));
            lemma_utf8_len_concat(t.take(k + 1), t.skip(k + 1));
            assert(t.take(k + 1) + t.skip(k + 1) =~= t);
            assert(t.take(k + 1).drop_last() =~= t.take(k));
        }
        length - rest - next.len_utf8()
    }

    /// The mark of the end of the stream (`Mark::is_stream_end`): where
    /// the parser reports what the end of the input closes or breaks.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).text() == old(self).text(),
            r.is_stream_end(old(self).text()),
    )]
    pub(crate) fn stream_end(&mut self) -> Mark {
        proof_decl! { let ghost t = self.text@; }
        let end = self.mark(usize::MAX);
        proof! {
            lemma_line_bounds(t, t.len() as int);
        }
        if end.column == 1 {
            end
        } else {
            Mark {
                index: end.index,
                line: next_small(end.line),
                column: 1,
            }
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `n`, or `u32::MAX` past it: how a mark holds a position.
pub open spec fn small(n: int) -> u32 {
    if n > u32::MAX {
        u32::MAX
    } else {
        n as u32
    }
}

/// Whether a line of `t` starts at char `k`: just after a line break
/// (`\n`, a `\r` not followed by `\n`, or the `\n` of a `\r\n`), as YAML
/// breaks lines.
pub open spec fn is_line_start(t: Seq<char>, k: int) -> bool {
    0 < k <= t.len() && (t[k - 1] == '\n' || (t[k - 1] == '\r' && !(k < t.len() && t[k] == '\n')))
}

/// How many lines of `t` start at chars `1..=k`.
pub open spec fn breaks_before(t: Seq<char>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        breaks_before(t, k - 1) + if is_line_start(t, k) {
            1int
        } else {
            0int
        }
    }
}

/// Where the line of char `k` of `t` starts.
pub open spec fn last_start(t: Seq<char>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else if is_line_start(t, k) {
        k
    } else {
        last_start(t, k - 1)
    }
}

/// Line counts are not negative, and a line starts at or before its
/// chars.
pub proof fn lemma_line_bounds(t: Seq<char>, k: int)
    ensures
        breaks_before(t, k) >= 0,
        k >= 0 ==> 0 <= last_start(t, k) <= k,
    decreases k,
{
    if k > 0 {
        lemma_line_bounds(t, k - 1);
    }
}

impl Mark {
    /// The char index it holds.
    pub closed spec fn index_of(&self) -> u32 {
        self.index
    }

    /// The line it holds.
    pub closed spec fn line_of(&self) -> u32 {
        self.line
    }

    /// The column it holds.
    pub closed spec fn column_of(&self) -> u32 {
        self.column
    }

    /// Whether it is char `k` of `t`: its index, its line (1 and the
    /// lines that start up to it) and its column (1 and the chars since
    /// its line started), each held as `small`.
    pub open spec fn is_at(&self, t: Seq<char>, k: int) -> bool {
        &&& self.index_of() == small(k)
        &&& self.line_of() == small(1 + breaks_before(t, k))
        &&& self.column_of() == small(1 + k - last_start(t, k))
    }

    /// Whether it is the end of the stream `t`. YAML may leave out the
    /// last line break: the end of the stream ends the last line, so
    /// when that line is open (`open_last_line`) the end is where the
    /// line break would put it, at column 1 of the next line; otherwise
    /// it is the text's end (`is_at`).
    pub open spec fn is_stream_end(&self, t: Seq<char>) -> bool {
        if open_last_line(t) {
            &&& self.index_of() == small(t.len() as int)
            &&& self.line_of() == small(2 + breaks_before(t, t.len() as int))
            &&& self.column_of() == 1
        } else {
            self.is_at(t, t.len() as int)
        }
    }
}

/// Whether `t` ends inside a line: not empty, and its last char not a
/// line break.
pub open spec fn open_last_line(t: Seq<char>) -> bool {
    last_start(t, t.len() as int) < t.len()
}

#[expect(clippy::elidable_lifetime_names, reason = "the impl holds only spec functions, erased from the normal build")]
impl<'s> Marks<'s> {
    /// The text.
    pub(crate) closed spec fn text(&self) -> Seq<char> {
        self.text@
    }

    /// The char the cursor is at.
    pub(crate) closed spec fn at(&self) -> usize {
        self.index
    }

    /// The cursor is at char `index`, with that char's line and column.
    pub(crate) closed spec fn wf(&self) -> bool {
        let t = self.text@;
        &&& t == self.source@
        &&& t.len() <= usize::MAX
        &&& self.index <= t.len()
        &&& self.next == if self.index < t.len() {
            Some(t[self.index as int])
        } else {
            None
        }
        &&& self.index < t.len() ==> self.chars.remaining() == t.skip(self.index + 1)
        &&& self.line == small(1 + breaks_before(t, self.index as int))
        &&& self.column == small(1 + self.index - last_start(t, self.index as int))
    }
}

} // verus!

impl Mark {
    /// The position at `index` (in code points), on `line` (from 1), in
    /// `column` (from 1, in code points).
    pub fn new(index: usize, line: usize, column: usize) -> Self {
        Self {
            index: small_of(index),
            line: small_of(line),
            column: small_of(column),
        }
    }

    /// Offset in the text, in code points.
    pub fn index(self) -> usize {
        self.index as usize
    }

    /// Line, from 1.
    pub fn line(self) -> usize {
        self.line as usize
    }

    /// Column, from 1, in code points.
    pub fn column(self) -> usize {
        self.column as usize
    }
}
