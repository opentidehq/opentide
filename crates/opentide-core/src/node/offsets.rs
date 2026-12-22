use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// Where the value of the scalar written at `start..end` in `source` begins: past its tag and its
/// anchor (`!!str 'x'`, `&a "x"`, either order), the blanks, the line breaks and the comments that
/// follow each. Never past `end`, the parser's end mark, so what follows a node that is only its
/// properties (`a: !!str` over `'b': 1`) is not its value. Without a property, `start`.
///
/// Proved (#4302): the result is `start`, or after it and no further than `end` and the text.
#[must_use]
#[verus_spec(r =>
    ensures
        r == start || (start < r <= end && r <= opentide_spec::utf8_len(source@)),
)]
pub fn value_start(source: &str, start: usize, end: usize) -> usize {
    proof_decl! { let ghost t = source@; }
    let bytes = source.as_bytes();
    proof! {
        opentide_spec::lemma_encode_utf8_len(t);
    }
    let stop = std::cmp::min(end, bytes.len());
    let mut at = start;
    // The node's properties, each followed by blanks, line breaks and comments.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stop <= bytes@.len(),
            at == start || start < at <= stop,
        decreases stop - at,
    ))]
    while at < stop && (bytes[at] == b'!' || bytes[at] == b'&') {
        proof_decl! { let ghost from = at; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                stop <= bytes@.len(),
                start <= from <= at <= stop,
                from < stop,
                bytes@[from as int] == b'!' || bytes@[from as int] == b'&',
            decreases stop - at,
        ))]
        while at < stop && !matches!(bytes[at], b' ' | b'\t' | b'\r' | b'\n') {
            at += 1;
        }
        // A `#` here follows a blank: a comment, to the end of its line.
        let mut comment = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                stop <= bytes@.len(),
                start <= from < at <= stop,
            decreases stop - at,
        ))]
        while at < stop && (comment || matches!(bytes[at], b' ' | b'\t' | b'\r' | b'\n' | b'#')) {
            comment = (comment || bytes[at] == b'#') && bytes[at] != b'\r' && bytes[at] != b'\n';
            at += 1;
        }
    }
    at
}

/// The end, in bytes, of the scalar written at `start..end` in `source`
/// (`end` the parser's end mark): for a quoted scalar, just after its
/// closing quote. The parser's end mark for a quoted scalar runs on over the
/// blanks and a comment after it on the line, so a span taken from it would
/// rewrite the comment too. `start` may sit on the scalar's tag or anchor,
/// which are skipped ([`value_start`]). A plain or block scalar keeps `end`.
///
/// Proved (#2612): the result is `end`, or a char boundary after `start`
/// just after a quote. Every byte it compares is ASCII, so it reads the
/// UTF-8 bytes and never lands inside a char.
#[must_use]
#[verus_spec(r =>
    ensures
        r == end || (start < r <= opentide_spec::utf8_len(source@) && is_quote_byte(
            encode_utf8(source@)[r - 1],
        ) && opentide_spec::char_boundary(source@, r as nat)),
)]
pub fn scalar_end(source: &str, start: usize, end: usize) -> usize {
    proof_decl! { let ghost t = source@; }
    let bytes = source.as_bytes();
    let n = bytes.len();
    proof! {
        opentide_spec::lemma_encode_utf8_len(t);
    }
    let at = value_start(source, start, end);
    if at >= end || at >= n {
        return end;
    }
    let quote = bytes[at];
    if quote != b'"' && quote != b'\'' {
        return end;
    }
    let mut i = at + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            n == bytes@.len(),
            bytes@ == encode_utf8(t),
            n == opentide_spec::utf8_len(t),
            start <= at < i <= n + 1,
            quote == 34 || quote == 39,
        decreases n + 1 - i,
    ))]
    while i < n {
        if quote == b'"' && bytes[i] == b'\\' {
            // An escape: the next byte is not the closing quote.
            i = i.saturating_add(2);
        } else if bytes[i] == quote {
            if quote == b'\'' && i + 1 < n && bytes[i + 1] == b'\'' {
                // `''`: a quote inside single quotes.
                i += 2;
            } else {
                proof! {
                    opentide_spec::lemma_ascii_byte(t, i as int);
                }
                return i + 1;
            }
        } else {
            i += 1;
        }
    }
    end
}

/// The bytes of the text of the block scalar written at `start..end` in `source` (`end` the
/// parser's end mark, `start` its value's, [`value_start`]): from its first character that is not
/// a blank to its last, past the header (`|-`, `>2 # why`), the header's comment and the
/// indentation, without the line breaks and blanks after it. `None` for a scalar that is not a
/// block, or a block without text.
///
/// Proved (#4324): what lies before the text, from `start`, is a `|` or a `>`, the rest of its
/// line, a line break and blanks; what lies after it, up to `end`, is blanks; the text starts and
/// ends with a byte that is neither a blank nor a line break. With `None`, there is no `|` or `>`
/// at `start`, or nothing but blanks after its line.
#[must_use]
#[verus_spec(r =>
    ensures
        r is None ==> {
            let s = encode_utf8(source@);
            ||| start >= end || start >= s.len()
            ||| s[start as int] != 0x7c && s[start as int] != 0x3e
            ||| forall|i: int, j: int| start <= i < j < end && j < s.len() && is_line_break(#[trigger] s[i])
                ==> is_space(#[trigger] s[j])
        },
        r matches Some((from, to)) ==> {
            let s = encode_utf8(source@);
            &&& start < from < to <= end
            &&& to <= s.len()
            &&& s[start as int] == 0x7c || s[start as int] == 0x3e
            &&& exists|line: int| start < line < from && is_line_break(#[trigger] s[line])
                && (forall|k: int| start <= k < line ==> !is_line_break(#[trigger] s[k]))
                && (forall|k: int| line <= k < from ==> is_space(#[trigger] s[k]))
            &&& !is_space(s[from as int])
            &&& !is_space(s[to - 1])
            &&& forall|k: int| to <= k < end && k < s.len() ==> is_space(#[trigger] s[k])
        },
)]
pub fn block_text(source: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    let stop = std::cmp::min(end, bytes.len());
    if start >= stop || (bytes[start] != b'|' && bytes[start] != b'>') {
        return None;
    }
    let mut from = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stop <= bytes@.len(),
            start <= from <= stop,
            forall|k: int| start <= k < from ==> !is_line_break(#[trigger] bytes@[k]),
        decreases stop - from,
    ))]
    while from < stop && !matches!(bytes[from], b'\r' | b'\n') {
        from += 1;
    }
    proof_decl! { let ghost line = from as int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stop <= bytes@.len(),
            line <= from <= stop,
            forall|k: int| line <= k < from ==> is_space(#[trigger] bytes@[k]),
        decreases stop - from,
    ))]
    while from < stop && matches!(bytes[from], b' ' | b'\t' | b'\r' | b'\n') {
        from += 1;
    }
    if from >= stop {
        return None;
    }
    let mut to = stop;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from < to <= stop,
            stop <= bytes@.len(),
            !is_space(bytes@[from as int]),
            forall|k: int| to <= k < stop ==> is_space(#[trigger] bytes@[k]),
        decreases to,
    ))]
    while matches!(bytes[to - 1], b' ' | b'\t' | b'\r' | b'\n') {
        to -= 1;
    }
    proof! {
        assert(is_line_break(bytes@[line]));
        assert(start < line < from);
    }
    Some((from, to))
}

/// The byte offset of each char of a text, and of its end: a mark's char
/// index as a byte offset, always on a char boundary.
#[verus_verify]
pub struct CharOffsets {
    offsets: Vec<usize>,
    #[cfg(verus_keep_ghost_body)]
    text: Ghost<Seq<char>>,
}

#[verus_verify]
impl CharOffsets {
    /// The offsets of `source`'s chars.
    #[must_use]
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    #[verus_spec(r => ensures r.text() == source@)]
    pub fn new(source: &str) -> Self {
        proof_decl! { let ghost t = source@; }
        let bytes = source.as_bytes();
        let _len = bytes.len();
        let mut offsets: Vec<usize> = Vec::new();
        let mut chars = source.chars();
        let mut at = 0usize;
        proof_decl! { let ghost mut i: int = 0; }
        proof! {
            opentide_spec::lemma_encode_utf8_len(t);
            assert(t.take(0) =~= Seq::<char>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                t == source@,
                bytes@ == encode_utf8(t),
                bytes@.len() == opentide_spec::utf8_len(t),
                _len == bytes@.len(),
                0 <= i <= t.len(),
                chars.remaining() == t.skip(i),
                at == opentide_spec::utf8_len(t.take(i)),
                offsets@.len() == i,
                forall|k: int|
                    0 <= k < i ==> #[trigger] offsets@[k] == opentide_spec::utf8_len(t.take(k)),
            ensures
                t == source@,
                i == t.len(),
                at == opentide_spec::utf8_len(t.take(i)),
                offsets@.len() == i,
                forall|k: int|
                    0 <= k < i ==> #[trigger] offsets@[k] == opentide_spec::utf8_len(t.take(k)),
            decreases t.len() - i,
        ))]
        loop {
            let Some(c) = chars.next() else {
                break;
            };
            proof! {
                assert(c == t[i]);
                opentide_spec::lemma_encode_scalar(c);
                opentide_spec::lemma_prefix_monotonic(t, i + 1, t.len() as int);
                assert(t.take(t.len() as int) =~= t);
                assert(t.take(i + 1).drop_last() =~= t.take(i));
                assert(t.take(i + 1).last() == c);
                assert(opentide_spec::utf8_len(t.take(i + 1)) == at + opentide_spec::char_utf8_len(c));
            }
            offsets.push(at);
            at += c.len_utf8();
            proof! {
                i = i + 1;
            };
        }
        offsets.push(at);
        proof_with! { text: Ghost(t) }
        CharOffsets { offsets }
    }

    /// The byte offset of char `index`, or of the text's end past it: the
    /// UTF-8 length of the chars before it, a char boundary.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r == opentide_spec::utf8_len(
                self.text().take(
                    if index < self.text().len() {
                        index as int
                    } else {
                        self.text().len() as int
                    },
                ),
            ),
            opentide_spec::char_boundary(self.text(), r as nat),
    )]
    pub fn byte(&self, index: usize) -> usize {
        proof! {
            use_type_invariant(self);
            let t = self.text@;
            opentide_spec::lemma_prefix_boundary(
                t,
                if index < t.len() {
                    index as int
                } else {
                    t.len() as int
                },
            );
        }
        if index < self.offsets.len() {
            self.offsets[index]
        } else {
            self.offsets[self.offsets.len() - 1]
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether byte `b` is a quote that opens a YAML flow scalar.
pub open spec fn is_quote_byte(b: u8) -> bool {
    b == 34 || b == 39
}

/// Whether byte `b` ends a line.
pub open spec fn is_line_break(b: u8) -> bool {
    b == 0x0d || b == 0x0a
}

/// Whether byte `b` is a blank or ends a line.
pub open spec fn is_space(b: u8) -> bool {
    b == 0x20 || b == 0x09 || is_line_break(b)
}

impl CharOffsets {
    /// The text the offsets are of.
    pub closed spec fn text(&self) -> Seq<char> {
        self.text@
    }

    /// Offset `k` is the UTF-8 length of the first `k` chars, for each `k`
    /// up to the text's length.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.offsets@.len() == self.text@.len() + 1
        &&& forall|k: int|
            0 <= k <= self.text@.len() ==> #[trigger] self.offsets@[k] == opentide_spec::utf8_len(
                self.text@.take(k),
            )
    }
}

} // verus!
