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
