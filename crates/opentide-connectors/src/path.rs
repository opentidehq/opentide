//! The one encoder of a name or an id written into a request's path (#2662):
//! [`seg`], used by every connector.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`), against a model of
//! how a URL's path is read (`segments`: the path ends at a `?` or a `#` and
//! is split at `/` and `\`, as an `http(s)` URL is; `normalized`: a `.` or
//! `..` segment, written `%2e` too, is dropped or pops the one before). For
//! every `s`: the segment is ASCII with no `/`, `?`, `#` or `\` in it, it
//! percent-decodes to `s`, it is never `.` or `..`, and, unless `s` is `.`
//! or `..`, appending it to a path adds exactly one segment, the segment
//! itself (`lemma_segment`). A `.` or `..` cannot be written as a segment
//! (`%2E` reads as a dot too): [`seg`] writes it as `%2E` or `%2E%2E`, which
//! the transport refuses (`transport::has_dot_segment`) as it refuses a
//! dot written any other way. A normal build erases the specs and proofs.

use std::fmt;

use vstd::prelude::*;

verus! {

// ---- The bytes ----

/// A byte the encoder escapes: a control character, DEL, a byte of a
/// non-ASCII character, space, `"`, `#`, `<`, `>`, `?`, `` ` ``, `{`, `}`, `/`,
/// `\` and `%` (the set `PATH_SEGMENT` of `opentide-compile`).
pub open spec fn escaped(b: u8) -> bool {
    b < 0x20 || b >= 0x7f || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3c || b == 0x3e || b
        == 0x3f || b == 0x60 || b == 0x7b || b == 0x7d || b == 0x2f || b == 0x5c || b == 0x25
}

/// The uppercase hexadecimal digit of `n` (below 16).
pub open spec fn hex(n: u8) -> u8 {
    if n < 10 {
        (48 + n) as u8
    } else {
        (55 + n) as u8
    }
}

/// The value of the hexadecimal digit `c`, either case.
pub open spec fn unhex(c: u8) -> u8 {
    if 48 <= c <= 57 {
        (c - 48) as u8
    } else if 65 <= c <= 70 {
        (c - 55) as u8
    } else {
        (c - 87) as u8
    }
}

/// `c` is a hexadecimal digit, either case.
pub open spec fn is_hex(c: u8) -> bool {
    (48 <= c <= 57) || (65 <= c <= 70) || (97 <= c <= 102)
}

/// What `b` is written as: itself, or `%` and its two hexadecimal digits.
pub open spec fn chunk(b: u8) -> Seq<u8> {
    if escaped(b) {
        seq![37u8, hex((b / 16) as u8), hex((b % 16) as u8)]
    } else {
        seq![b]
    }
}

/// `s` with each byte written as `chunk` writes it.
pub open spec fn encoded(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        encoded(s.drop_last()) + chunk(s.last())
    }
}

/// The segment for `s`: `encoded`, but `.` and `..` as `%2E` and `%2E%2E`.
pub open spec fn seg_spec(s: Seq<u8>) -> Seq<u8> {
    if s == seq![46u8] {
        seq![37u8, 50u8, 69u8]
    } else if s == seq![46u8, 46u8] {
        seq![37u8, 50u8, 69u8, 37u8, 50u8, 69u8]
    } else {
        encoded(s)
    }
}

/// `e` read back: each `%` and two hexadecimal digits is the byte they write.
pub open spec fn decoded(e: Seq<u8>) -> Seq<u8>
    decreases e.len(),
{
    if e.len() >= 3 && e[0] == 37u8 && is_hex(e[1]) && is_hex(e[2]) {
        seq![(unhex(e[1]) * 16 + unhex(e[2])) as u8] + decoded(e.skip(3))
    } else if e.len() == 0 {
        Seq::empty()
    } else {
        seq![e[0]] + decoded(e.skip(1))
    }
}

/// Every `%` of `e` starts a `%` and two uppercase hexadecimal digits that
/// write a byte the encoder escapes.
pub open spec fn well_escaped(e: Seq<u8>) -> bool {
    forall|i: int|
        0 <= i < e.len() && #[trigger] e[i] == 37u8 ==> i + 2 < e.len() && is_hex(e[i + 1])
            && is_hex(e[i + 2]) && hex(unhex(e[i + 1])) == e[i + 1] && hex(unhex(e[i + 2]))
            == e[i + 2] && escaped((unhex(e[i + 1]) * 16 + unhex(e[i + 2])) as u8)
}


// ---- The model of how a URL's path is read ----

/// A byte that ends a URL's path: the query and the fragment follow.
pub open spec fn is_stop(b: u8) -> bool {
    b == 63u8 || b == 35u8
}

/// A byte that separates two segments of an `http(s)` URL's path.
pub open spec fn is_sep(b: u8) -> bool {
    b == 47u8 || b == 92u8
}

/// The segments of the path `p` after the segment begun, `cur`: the path ends
/// at a `?` or a `#`, and is split at `/` and `\`.
pub open spec fn pieces(p: Seq<u8>, cur: Seq<u8>) -> Seq<Seq<u8>>
    decreases p.len(),
{
    if p.len() == 0 || is_stop(p[0]) {
        seq![cur]
    } else if is_sep(p[0]) {
        seq![cur] + pieces(p.skip(1), Seq::empty())
    } else {
        pieces(p.skip(1), cur.push(p[0]))
    }
}

/// The segments of the URL text `p` after its authority, as written.
pub open spec fn segments(p: Seq<u8>) -> Seq<Seq<u8>> {
    pieces(p, Seq::empty())
}

/// The segments once the dot segments are applied: a `.` is dropped, a `..`
/// pops the segment before it.
pub open spec fn normalized(segs: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases segs.len(),
{
    if segs.len() == 0 {
        Seq::empty()
    } else {
        let before = normalized(segs.drop_last());
        if dot_units(segs.last()) == Some(1nat) {
            before
        } else if dot_units(segs.last()) == Some(2nat) {
            if before.len() > 0 {
                before.drop_last()
            } else {
                before
            }
        } else {
            before.push(segs.last())
        }
    }
}

/// No byte of `x` ends or splits a path.
pub open spec fn plain(x: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < x.len() ==> !is_stop(#[trigger] x[k]) && !is_sep(x[k])
}

/// No byte of `x` ends a path.
pub open spec fn path_only(x: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < x.len() ==> !is_stop(#[trigger] x[k])
}

/// The encoder: each byte of `s` as `chunk` writes it, `.` and `..` aside
/// (`seg_spec`).
#[expect(
    clippy::vec_init_then_push,
    clippy::manual_range_contains,
    reason = "Verus has no vec! of bytes to put here, and reads comparisons, not Range::contains"
)]
pub fn encode_bytes(s: &[u8]) -> (out: Vec<u8>)
    ensures
        out@ == seg_spec(s@),
        forall|k: int| 0 <= k < out.len() ==> out@[k] < 0x80,
{
    if s.len() == 1 && s[0] == 46 {
        let mut out = Vec::new();
        out.push(37);
        out.push(50);
        out.push(69);
        proof {
            assert(s@ =~= seq![46u8]);
            assert(out@ =~= seq![37u8, 50u8, 69u8]);
        }
        return out;
    }
    if s.len() == 2 && s[0] == 46 && s[1] == 46 {
        let mut out = Vec::new();
        out.push(37);
        out.push(50);
        out.push(69);
        out.push(37);
        out.push(50);
        out.push(69);
        proof {
            assert(s@ =~= seq![46u8, 46u8]);
            assert(out@ =~= seq![37u8, 50u8, 69u8, 37u8, 50u8, 69u8]);
        }
        return out;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            out@ == encoded(s@.take(i as int)),
            forall|k: int| 0 <= k < out.len() ==> out@[k] < 0x80,
        decreases s.len() - i,
    {
        let b = s[i];
        let ghost before = out@;
        proof {
            assert(s@.take(i as int + 1).drop_last() =~= s@.take(i as int));
            assert(s@.take(i as int + 1).last() == b);
        }
        if b < 0x20 || b >= 0x7f || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3c || b == 0x3e
            || b == 0x3f || b == 0x60 || b == 0x7b || b == 0x7d || b == 0x2f || b == 0x5c || b
            == 0x25 {
            out.push(37);
            out.push(hex_digit(b / 16));
            out.push(hex_digit(b % 16));
        } else {
            out.push(b);
        }
        proof {
            assert(out@ =~= before + chunk(b));
            assert(encoded(s@.take(i as int + 1)) == encoded(s@.take(i as int)) + chunk(b));
        }
        i += 1;
    }
    proof {
        assert(s@.take(s.len() as int) =~= s@);
        // `.` and `..` were taken above; the others are `encoded`.
        assert(s@ != seq![46u8]) by {
            if s@ == seq![46u8] {
                assert(s.len() == 1 && s@[0] == 46u8);
            }
        }
        assert(s@ != seq![46u8, 46u8]) by {
            if s@ == seq![46u8, 46u8] {
                assert(s.len() == 2 && s@[0] == 46u8 && s@[1] == 46u8);
            }
        }
    }
    out
}

/// The uppercase hexadecimal digit of `n`, below 16 (`hex`).
fn hex_digit(n: u8) -> (r: u8)
    requires
        n < 16,
    ensures
        r == hex(n),
{
    if n < 10 {
        48 + n
    } else {
        55 + n
    }
}

// ---- What the encoder writes ----

/// A hexadecimal digit of `hex` reads back as its value.
proof fn lemma_hex(n: u8)
    requires
        n < 16,
    ensures
        is_hex(hex(n)),
        unhex(hex(n)) == n,
        hex(unhex(hex(n))) == hex(n),
        hex(n) != 37u8,
{
}

/// A byte written as `chunk` writes it reads back as the byte, whatever
/// follows it.
proof fn lemma_chunk(b: u8)
    ensures
        decoded(chunk(b)) == seq![b],
        well_escaped(chunk(b)),
{
    reveal_with_fuel(decoded, 2);
    if escaped(b) {
        let c = chunk(b);
        lemma_hex((b / 16) as u8);
        lemma_hex((b % 16) as u8);
        assert(c.skip(3) =~= Seq::<u8>::empty());
        assert((unhex(c[1]) * 16 + unhex(c[2])) as u8 == b);
        assert(decoded(c) =~= seq![b]);
        assert forall|i: int|
            0 <= i < c.len() && #[trigger] c[i] == 37u8 implies i + 2 < c.len() && is_hex(c[i + 1])
            && is_hex(c[i + 2]) && hex(unhex(c[i + 1])) == c[i + 1] && hex(unhex(c[i + 2]))
            == c[i + 2] && escaped((unhex(c[i + 1]) * 16 + unhex(c[i + 2])) as u8) by {
            assert(i == 0);
        }
    } else {
        assert(b != 37u8);
        let c = chunk(b);
        assert(c =~= seq![b]);
        assert(c.skip(1) =~= Seq::<u8>::empty());
        assert(decoded(c) =~= seq![b]);
    }
}

/// What the encoder writes holds a `%` only where it writes a byte.
proof fn lemma_well_escaped(s: Seq<u8>)
    ensures
        well_escaped(encoded(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let init = encoded(s.drop_last());
        let c = chunk(s.last());
        lemma_well_escaped(s.drop_last());
        lemma_chunk(s.last());
        let e = init + c;
        assert forall|i: int|
            0 <= i < e.len() && #[trigger] e[i] == 37u8 implies i + 2 < e.len() && is_hex(e[i + 1])
            && is_hex(e[i + 2]) && hex(unhex(e[i + 1])) == e[i + 1] && hex(unhex(e[i + 2]))
            == e[i + 2] && escaped((unhex(e[i + 1]) * 16 + unhex(e[i + 2])) as u8) by {
            if i < init.len() {
                assert(e[i] == init[i]);
                assert(i + 2 < init.len());
                assert(e[i + 1] == init[i + 1] && e[i + 2] == init[i + 2]);
            } else {
                assert(c[i - init.len()] == 37u8);
                let j = i - init.len();
                assert(j + 2 < c.len());
                assert(e[i + 1] == c[j + 1] && e[i + 2] == c[j + 2]);
            }
        }
    }
}

/// A well-escaped text reads back piece by piece.
proof fn lemma_decoded_append(a: Seq<u8>, x: Seq<u8>)
    requires
        well_escaped(a),
    ensures
        decoded(a + x) == decoded(a) + decoded(x),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + x =~= x);
    } else if a[0] == 37u8 {
        assert(3 <= a.len() && is_hex(a[1]) && is_hex(a[2]));
        let t = a.skip(3);
        assert forall|i: int|
            0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2 < t.len() && is_hex(t[i + 1])
            && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i + 1] && hex(unhex(t[i + 2]))
            == t[i + 2] && escaped((unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8) by {
            assert(a[i + 3] == 37u8);
        }
        lemma_decoded_append(t, x);
        assert((a + x).skip(3) =~= t + x);
        assert((a + x)[0] == 37u8 && (a + x)[1] == a[1] && (a + x)[2] == a[2]);
        assert(decoded(a) =~= seq![(unhex(a[1]) * 16 + unhex(a[2])) as u8] + decoded(t));
    } else {
        let t = a.skip(1);
        assert forall|i: int|
            0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2 < t.len() && is_hex(t[i + 1])
            && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i + 1] && hex(unhex(t[i + 2]))
            == t[i + 2] && escaped((unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8) by {
            assert(a[i + 1] == 37u8);
        }
        lemma_decoded_append(t, x);
        assert((a + x).skip(1) =~= t + x);
        assert((a + x)[0] == a[0]);
    }
}

/// What the encoder writes reads back as what it was given.
proof fn lemma_decoded_encoded(s: Seq<u8>)
    ensures
        decoded(encoded(s)) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        lemma_decoded_encoded(init);
        lemma_well_escaped(init);
        lemma_decoded_append(encoded(init), chunk(s.last()));
        lemma_chunk(s.last());
        assert(init + seq![s.last()] =~= s);
    }
}

/// The encoder writes none of the bytes that end or split a path, and only
/// ASCII.
proof fn lemma_no_separators(s: Seq<u8>)
    ensures
        forall|k: int|
            0 <= k < encoded(s).len() ==> !is_stop(#[trigger] encoded(s)[k]) && !is_sep(
                encoded(s)[k],
            ) && encoded(s)[k] < 0x80,
    decreases s.len(),
{
    if s.len() > 0 {
        let init = encoded(s.drop_last());
        let c = chunk(s.last());
        lemma_no_separators(s.drop_last());
        let e = init + c;
        assert forall|k: int| 0 <= k < e.len() implies !is_stop(#[trigger] e[k]) && !is_sep(e[k])
            && e[k] < 0x80 by {
            if k < init.len() {
                assert(e[k] == init[k]);
            } else {
                let j = k - init.len();
                assert(e[k] == c[j]);
                if escaped(s.last()) {
                    lemma_hex((s.last() / 16) as u8);
                    lemma_hex((s.last() % 16) as u8);
                }
            }
        }
    }
}

/// The units of a segment: a `.` or `%2e` (either case).
pub open spec fn dot_units(e: Seq<u8>) -> Option<nat>
    decreases e.len(),
{
    if e.len() == 0 {
        Some(0nat)
    } else if e[0] == 46u8 {
        match dot_units(e.skip(1)) {
            Some(n) => Some((n + 1) as nat),
            None => None,
        }
    } else if e.len() >= 3 && e[0] == 37u8 && e[1] == 50u8 && (e[2] == 69u8 || e[2] == 101u8) {
        match dot_units(e.skip(3)) {
            Some(n) => Some((n + 1) as nat),
            None => None,
        }
    } else {
        None
    }
}

/// A segment the URL standard reads as `.` or as `..`.
pub open spec fn is_dot_segment(e: Seq<u8>) -> bool {
    dot_units(e) == Some(1nat) || dot_units(e) == Some(2nat)
}

/// A well-escaped text made of dot units is dots: its `%` would write a `.`,
/// which the encoder never escapes.
proof fn lemma_dot_units(e: Seq<u8>)
    requires
        well_escaped(e),
        dot_units(e) is Some,
    ensures
        forall|k: int| 0 <= k < e.len() ==> #[trigger] e[k] == 46u8,
        dot_units(e) == Some(e.len()),
    decreases e.len(),
{
    if e.len() > 0 {
        if e[0] == 46u8 {
            let t = e.skip(1);
            assert forall|i: int|
                0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2 < t.len() && is_hex(t[i + 1])
                && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i + 1] && hex(unhex(t[i + 2]))
                == t[i + 2] && escaped((unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8) by {
                assert(e[i + 1] == 37u8);
            }
            lemma_dot_units(t);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k] == 46u8 by {
                if k > 0 {
                    assert(t[k - 1] == e[k]);
                }
            }
        } else {
            // `%2E` writes the byte 46, which is not escaped.
            assert(e[0] == 37u8);
            assert(escaped((unhex(e[1]) * 16 + unhex(e[2])) as u8));
            assert(unhex(e[1]) * 16 + unhex(e[2]) == 46);
            assert(false);
        }
    }
}

/// The segment for `s` is a dot segment exactly when `s` is `.` or `..`.
proof fn lemma_dot_segment(s: Seq<u8>)
    ensures
        is_dot_segment(seg_spec(s)) == (s == seq![46u8] || s == seq![46u8, 46u8]),
        seg_spec(s) != seq![46u8],
        seg_spec(s) != seq![46u8, 46u8],
{
    reveal_with_fuel(dot_units, 4);
    if s == seq![46u8] {
        let e = seg_spec(s);
        assert(e.skip(3) =~= Seq::<u8>::empty());
        assert(dot_units(e) == Some(1nat));
    } else if s == seq![46u8, 46u8] {
        let e = seg_spec(s);
        assert(e.skip(3) =~= seq![37u8, 50u8, 69u8]);
        assert(e.skip(3).skip(3) =~= Seq::<u8>::empty());
        assert(dot_units(e.skip(3)) == Some(1nat));
        assert(dot_units(e) == Some(2nat));
    } else {
        let e = encoded(s);
        lemma_well_escaped(s);
        assert(seq![46u8].skip(1) =~= Seq::<u8>::empty());
        assert(seq![46u8, 46u8].skip(1) =~= seq![46u8]);
        if dot_units(e) is Some {
            lemma_dot_units(e);
            // `e` is dots: each byte of `s` wrote one dot, so is a dot.
            lemma_encoded_dots(s);
            if e.len() == 1 {
                assert(s =~= seq![46u8]);
            }
            if e.len() == 2 {
                assert(s =~= seq![46u8, 46u8]);
            }
        }
        assert(dot_units(seq![46u8]) == Some(1nat));
        assert(dot_units(seq![46u8, 46u8]) == Some(2nat));
    }
}

/// An encoding of dots comes from dots.
proof fn lemma_encoded_dots(s: Seq<u8>)
    requires
        forall|k: int| 0 <= k < encoded(s).len() ==> #[trigger] encoded(s)[k] == 46u8,
    ensures
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 46u8,
        encoded(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        let e = encoded(s);
        let c = chunk(s.last());
        assert forall|k: int| 0 <= k < encoded(init).len() implies #[trigger] encoded(init)[k] == 46u8 by {
            assert(e[k] == encoded(init)[k]);
        }
        lemma_encoded_dots(init);
        assert(c[0] == e[encoded(init).len() as int]);
        assert(c[0] == 46u8);
        assert(!escaped(s.last()));
        assert(s.last() == 46u8);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == 46u8 by {
            if k < init.len() {
                assert(init[k] == s[k]);
            }
        }
    }
}

/// Plain text read in front of a path extends the segment begun.
proof fn lemma_pieces_extend(x: Seq<u8>, rest: Seq<u8>, cur: Seq<u8>)
    requires
        plain(x),
    ensures
        pieces(x + rest, cur) == pieces(rest, cur + x),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + rest =~= rest);
        assert(cur + x =~= cur);
    } else {
        let b = x + rest;
        assert(b[0] == x[0]);
        assert(b.skip(1) =~= x.skip(1) + rest);
        assert forall|k: int| 0 <= k < x.skip(1).len() implies !is_stop(#[trigger] x.skip(1)[k])
            && !is_sep(x.skip(1)[k]) by {
            assert(x.skip(1)[k] == x[k + 1]);
        }
        lemma_pieces_extend(x.skip(1), rest, cur.push(x[0]));
        assert(cur + x =~= cur.push(x[0]) + x.skip(1));
    }
}

/// A segment written after a path, with a `/`, is a segment more.
proof fn lemma_pieces_append(p: Seq<u8>, cur: Seq<u8>, e: Seq<u8>)
    requires
        path_only(p),
        plain(e),
    ensures
        pieces(p + seq![47u8] + e, cur) == pieces(p, cur).push(e),
    decreases p.len(),
{
    let whole = p + seq![47u8] + e;
    if p.len() == 0 {
        assert(whole =~= seq![47u8] + e);
        assert(whole.skip(1) =~= e);
        lemma_pieces_extend(e, Seq::empty(), Seq::empty());
        assert(Seq::<u8>::empty() + e =~= e);
        assert(e + Seq::<u8>::empty() =~= e);
        assert(pieces(Seq::<u8>::empty(), cur) =~= seq![cur]);
        assert(seq![cur].push(e) =~= seq![cur, e]);
    } else {
        assert(whole[0] == p[0]);
        assert(whole.skip(1) =~= p.skip(1) + seq![47u8] + e);
        assert forall|k: int| 0 <= k < p.skip(1).len() implies !is_stop(#[trigger] p.skip(1)[k]) by {
            assert(p.skip(1)[k] == p[k + 1]);
        }
        assert(!is_stop(p[0]));
        if is_sep(p[0]) {
            lemma_pieces_append(p.skip(1), Seq::empty(), e);
            assert(seq![cur] + pieces(p.skip(1), Seq::empty()).push(e) =~= (seq![cur] + pieces(
                p.skip(1),
                Seq::empty(),
            )).push(e));
        } else {
            lemma_pieces_append(p.skip(1), cur.push(p[0]), e);
        }
    }
}

/// The contract of [`seg`]: for every `s`, the segment written (`seg_spec`)
///
/// - is ASCII with no `/`, `?`, `#` or `\` in it, and reads back as `s`;
/// - is never `.` or `..`, and is a dot segment (`.` or `%2e` units making one
///   or two) exactly when `s` is `.` or `..`;
/// - appended to a path (one with no `?` or `#`) after a `/`, and unless `s` is
///   `.` or `..`, makes exactly one more segment, itself, whether the dot
///   segments of the path are applied or not.
pub proof fn lemma_segment(base: Seq<u8>, s: Seq<u8>)
    requires
        path_only(base),
    ensures
        ({
            let e = seg_spec(s);
            &&& forall|k: int|
                0 <= k < e.len() ==> !is_stop(#[trigger] e[k]) && !is_sep(e[k]) && e[k] < 0x80
            &&& decoded(e) == s
            &&& e != seq![46u8] && e != seq![46u8, 46u8]
            &&& is_dot_segment(e) == (s == seq![46u8] || s == seq![46u8, 46u8])
            &&& (!is_dot_segment(e) ==> segments(base + seq![47u8] + e) == segments(base).push(e))
            &&& (!is_dot_segment(e) ==> normalized(segments(base + seq![47u8] + e)) == normalized(
                segments(base),
            ).push(e))
        }),
{
    let e = seg_spec(s);
    lemma_dot_segment(s);
    reveal_with_fuel(decoded, 4);
    if s == seq![46u8] {
        assert(e =~= seq![37u8, 50u8, 69u8]);
        assert(decoded(e) =~= seq![46u8]) by {
            assert(e.skip(3) =~= Seq::<u8>::empty());
        }
        assert(plain(e));
    } else if s == seq![46u8, 46u8] {
        assert(e =~= seq![37u8, 50u8, 69u8, 37u8, 50u8, 69u8]);
        assert(decoded(e) =~= seq![46u8, 46u8]) by {
            assert(e.skip(3) =~= seq![37u8, 50u8, 69u8]);
            assert(e.skip(3).skip(3) =~= Seq::<u8>::empty());
        }
        assert(plain(e));
    } else {
        lemma_no_separators(s);
        lemma_decoded_encoded(s);
        assert(plain(e));
        let whole = base + seq![47u8] + e;
        lemma_pieces_append(base, Seq::empty(), e);
        // The dot segments do not touch it: it is not one.
        let segs = segments(base);
        assert(segments(whole).drop_last() =~= segs);
        assert(segments(whole).last() == e);
    }
}

} // verus!

/// A name or an id as one segment of a request's path: [`seg`] writes it
/// when displayed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment(Vec<u8>);

impl fmt::Display for Segment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Every byte is ASCII (`encode_bytes`), so each is its own character.
        self.0
            .iter()
            .try_for_each(|&byte| fmt::Write::write_char(f, char::from(byte)))
    }
}

/// `text` as one segment of a request's path, to be written after a `/`:
/// percent-encoded so it holds no `/`, `?`, `#` or `\`, and decodes to
/// `text`. `.` and `..` cannot be one: they are written `%2E` and
/// `%2E%2E`, which the transport refuses as dot segments.
pub fn seg(text: &str) -> Segment {
    Segment(encode_bytes(text.as_bytes()))
}

#[cfg(test)]
mod tests {
    use opentide_compile::deploy::PATH_SEGMENT;
    use percent_encoding::{percent_decode_str, utf8_percent_encode};

    use super::*;
    use crate::transport::{Method, RequestBuilder};

    /// Texts built from every byte the encoder treats differently, in order.
    fn texts() -> Vec<String> {
        const PIECES: [&str; 22] = [
            "a", "Z", "0", ".", "..", "/", "\\", "?", "#", "%", "%2e", "%2E", " ", "\"", "<", "{",
            "`", "é", "日", "😀", "\u{7f}", "\n",
        ];
        let mut seed: u64 = 0x2662;
        let mut next = move |bound: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(seed >> 33).unwrap() % bound
        };
        let mut texts: Vec<String> = PIECES.iter().map(|piece| (*piece).to_owned()).collect();
        texts.push(String::new());
        for _ in 0..20_000 {
            texts.push((0..next(8)).map(|_| PIECES[next(PIECES.len())]).collect());
        }
        texts
    }

    /// The segment is the one `PATH_SEGMENT` percent-encodes (the set `opentide-compile`
    /// keeps for the paths it builds), but for `.` and `..`.
    #[test]
    fn the_proved_encoder_writes_what_path_segment_writes() {
        for text in texts() {
            let expected = match text.as_str() {
                "." => "%2E".to_owned(),
                ".." => "%2E%2E".to_owned(),
                _ => utf8_percent_encode(&text, PATH_SEGMENT).to_string(),
            };
            assert_eq!(seg(&text).to_string(), expected, "{text:?}");
        }
    }

    /// The model of the proof against the `url` crate: a segment appended
    /// to a path is one more segment of it, and decodes to the text; a dot
    /// is the segment a URL cannot hold, which the transport refuses.
    #[test]
    fn a_segment_is_one_more_segment_of_the_url_the_request_goes_to() {
        for text in texts() {
            let written = seg(&text).to_string();
            assert!(!written.contains(['/', '\\', '?', '#']), "{text:?}");
            assert_eq!(
                percent_decode_str(&written).decode_utf8().unwrap(),
                text,
                "{text:?}"
            );
            let url = format!("https://tenant.invalid/api/v1/{written}");
            let built = RequestBuilder::new(Method::GET, &url).build();
            if text == "." || text == ".." {
                assert!(built.is_err(), "{text:?}");
                continue;
            }
            let parsed = url::Url::parse(&url).unwrap();
            let segments: Vec<&str> = parsed.path_segments().unwrap().collect();
            assert_eq!(segments, ["api", "v1", written.as_str()], "{text:?}");
            assert!(
                parsed.query().is_none() && parsed.fragment().is_none(),
                "{text:?}"
            );
            assert!(built.is_ok(), "{text:?}");
        }
    }
}
