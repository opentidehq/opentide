//! The one encoder of a name or an id written into a request's path (#2662):
//! [`seg`], used by every connector and by the paths a dry run writes.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`), against a model of
//! how a URL's path is read (`segments`: the path ends at a `?` or a `#` and
//! is split at `/` and `\`, as an `http(s)` URL is; `normalized`: a `.` or
//! `..` segment, written `%2e` too, is dropped or pops the one before). For
//! every `s`: the segment is ASCII with no `/`, `?`, `#` or `\` in it, it
//! percent-decodes to `s`, it is never `.` or `..`, and, unless `s` is `.`
//! or `..`, appending it to a path adds exactly one segment, the segment
//! itself (`lemma_segment`). [`seg`] refuses an empty text, `.` and `..`
//! (`segment_bytes`): no segment can carry them. [`has_dot_segment`], the
//! transport's check, is `refused`: some segment of the URL's path, as
//! written, is a `.` or `..` (`%2e` too). So a URL with a path, then `/` and
//! a segment, has exactly that one segment more, and is refused exactly
//! when the URL alone is (`lemma_one_more_segment_or_refused`). A normal
//! build erases the specs and proofs.

use std::fmt;

use vstd::prelude::*;

/// The encoder: each byte of `s` as `chunk` writes it, `.` and `..` aside
/// (`seg_spec`).
#[expect(
    clippy::vec_init_then_push,
    clippy::manual_range_contains,
    reason = "Verus has no vec! of bytes to put here, and reads comparisons, not Range::contains"
)]
#[verus_spec(out =>
    ensures
        out@ == seg_spec(s@),
        forall|k: int| 0 <= k < out.len() ==> out@[k] < 0x80,
)]
fn encode_bytes(s: &[u8]) -> Vec<u8> {
    if s.len() == 1 && s[0] == 46 {
        let mut out = Vec::new();
        out.push(37);
        out.push(50);
        out.push(69);
        proof! {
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
        proof! {
            assert(s@ =~= seq![46u8, 46u8]);
            assert(out@ =~= seq![37u8, 50u8, 69u8, 37u8, 50u8, 69u8]);
        }
        return out;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= s.len(),
            out@ == encoded(s@.take(i as int)),
            forall|k: int| 0 <= k < out.len() ==> out@[k] < 0x80,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        let b = s[i];
        proof_decl! { let ghost before = out@; }
        proof! {
            assert(s@.take(i as int + 1).drop_last() =~= s@.take(i as int));
            assert(s@.take(i as int + 1).last() == b);
        }
        if b < 0x20
            || b >= 0x7f
            || b == 0x20
            || b == 0x22
            || b == 0x23
            || b == 0x3c
            || b == 0x3e
            || b == 0x3f
            || b == 0x60
            || b == 0x7b
            || b == 0x7d
            || b == 0x2f
            || b == 0x5c
            || b == 0x25
        {
            out.push(37);
            out.push(hex_digit(b / 16));
            out.push(hex_digit(b % 16));
        } else {
            out.push(b);
        }
        proof! {
            assert(out@ =~= before + chunk(b));
            assert(encoded(s@.take(i as int + 1)) == encoded(s@.take(i as int)) + chunk(b));
        }
        i += 1;
    }
    proof! {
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
#[verus_spec(r => requires n < 16, ensures r == hex(n))]
fn hex_digit(n: u8) -> u8 {
    if n < 10 { 48 + n } else { 55 + n }
}

/// The segment for `s`, none when `s` is `unsendable`: what [`seg`] writes.
#[verus_spec(r =>
    ensures
        r is Some <==> !unsendable(s@),
        r is Some ==> r->Some_0@ == seg_spec(s@) && !is_dot_segment(r->Some_0@) && r->Some_0@.len()
            > 0,
        r is Some ==> forall|k: int| 0 <= k < r->Some_0@.len() ==> #[trigger] r->Some_0@[k] < 0x80,
)]
fn segment_bytes(s: &[u8]) -> Option<Vec<u8>> {
    proof! {
        lemma_dot_segment(s@);
    }
    if s.is_empty() || (s.len() == 1 && s[0] == 46) || (s.len() == 2 && s[0] == 46 && s[1] == 46) {
        proof! {
            if s.len() == 1 {
                assert(s@ =~= seq![46u8]);
            }
            if s.len() == 2 {
                assert(s@ =~= seq![46u8, 46u8]);
            }
        }
        return None;
    }
    proof! {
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
        lemma_encoded_len(s@);
    }
    Some(encode_bytes(s))
}

/// `dot_units` of `u[lo..hi]`.
#[verus_spec(r =>
    requires
        lo <= hi <= u.len(),
    ensures
        r is Some ==> dot_units(u@.subrange(lo as int, hi as int)) == Some(r->Some_0 as nat),
        r is None ==> dot_units(u@.subrange(lo as int, hi as int)) is None,
)]
fn dot_units_of(u: &[u8], lo: usize, hi: usize) -> Option<usize> {
    let mut i = lo;
    let mut n: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi <= u.len(),
            n <= i - lo,
            dot_units(u@.subrange(lo as int, hi as int)) == plus(
                n as nat,
                dot_units(u@.subrange(i as int, hi as int)),
            ),
        decreases hi - i,
    ))]
    while i < hi {
        proof_decl! { let ghost rest = u@.subrange(i as int, hi as int); }
        if u[i] == 46 {
            proof! {
                assert(rest[0] == 46u8);
                assert(rest.skip(1) =~= u@.subrange(i as int + 1, hi as int));
            }
            i += 1;
            n += 1;
        } else if hi - i >= 3 && u[i] == 37 && u[i + 1] == 50 && (u[i + 2] == 69 || u[i + 2] == 101)
        {
            proof! {
                assert(rest[0] == 37u8 && rest[1] == 50u8 && (rest[2] == 69u8 || rest[2] == 101u8));
                assert(rest.skip(3) =~= u@.subrange(i as int + 3, hi as int));
            }
            i += 3;
            n += 1;
        } else {
            proof! {
                assert(rest[0] == u@[i as int]);
                if rest.len() >= 3 {
                    assert(rest[1] == u@[i + 1] && rest[2] == u@[i + 2]);
                }
            }
            return None;
        }
    }
    proof! {
        assert(u@.subrange(i as int, hi as int) =~= Seq::<u8>::empty());
    }
    Some(n)
}

/// Whether `u[lo..hi]` is a dot segment.
#[verus_spec(r =>
    requires
        lo <= hi <= u.len(),
    ensures
        r == is_dot_segment(u@.subrange(lo as int, hi as int)),
)]
fn is_dot_at(u: &[u8], lo: usize, hi: usize) -> bool {
    match dot_units_of(u, lo, hi) {
        Some(n) => n == 1 || n == 2,
        None => false,
    }
}

/// Whether the URL text `url` has a `.` or `..` segment in its path, written
/// `%2e` too, either case (`refused`): the transport refuses such a request.
/// The query and the fragment are not the path.
#[expect(
    clippy::too_many_lines,
    reason = "most of its lines are the proof's ghost steps"
)]
#[verus_spec(r => ensures r == refused(url@))]
pub fn has_dot_segment(url: &[u8]) -> bool {
    let n = url.len();
    // The scheme ends at the first `://`.
    let mut i: usize = 0;
    let mut found = false;
    proof! {
        assert(url@.skip(0) =~= url@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n == url.len(),
            after_scheme(url@) == after_scheme(url@.skip(i as int)),
            found ==> i + 3 <= n && url@[i as int] == 58u8 && url@[i + 1] == 47u8 && url@[i + 2]
                == 47u8,
        decreases n - i + if found { 0int } else { 1int },
    ))]
    while !found && i < n && n - i >= 3 {
        if url[i] == 58 && url[i + 1] == 47 && url[i + 2] == 47 {
            found = true;
        } else {
            proof! {
                let rest = url@.skip(i as int);
                assert(rest[0] == url@[i as int] && rest[1] == url@[i + 1] && rest[2] == url@[i + 2]);
                assert(rest.skip(1) =~= url@.skip(i as int + 1));
            }
            i += 1;
        }
    }
    if !found {
        return false;
    }
    proof! {
        let rest = url@.skip(i as int);
        assert(rest[0] == url@[i as int] && rest[1] == url@[i + 1] && rest[2] == url@[i + 2]);
        assert(rest.skip(3) =~= url@.skip(i as int + 3));
    }
    // The authority ends at the first separator.
    let mut j = i + 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 3 <= j <= n == url.len(),
            after_scheme(url@) == Some(url@.skip(i as int + 3)),
            after_authority(url@.skip(i as int + 3)) == after_authority(url@.skip(j as int)),
        decreases n - j,
    ))]
    while j < n && !(url[j] == 63 || url[j] == 35) && !(url[j] == 47 || url[j] == 92) {
        proof! {
            assert(url@.skip(j as int).skip(1) =~= url@.skip(j as int + 1));
        }
        j += 1;
    }
    if j == n || url[j] == 63 || url[j] == 35 {
        return false;
    }
    proof! {
        assert(url@.skip(j as int)[0] == url@[j as int]);
    }
    proof_decl! { let ghost path = url@.skip(j as int + 1); }
    proof! { assert(path_of(url@) == Some(path)); }
    // Each segment of the path, up to its end.
    let mut start = j + 1;
    let mut k = j + 1;
    proof_decl! { let ghost mut done: Seq<Seq<u8>> = Seq::empty(); }
    proof! {
        assert(url@.subrange(start as int, k as int) =~= Seq::<u8>::empty());
        assert(url@.skip(k as int) =~= path);
        assert(segments(path) =~= done + pieces(url@.skip(k as int), url@.subrange(start as int, k as int)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j + 1 <= start <= k <= n == url.len(),
            path == url@.skip(j as int + 1),
            path_of(url@) == Some(path),
            segments(path) == done + pieces(url@.skip(k as int), url@.subrange(start as int, k as int)),
            forall|d: int| 0 <= d < done.len() ==> !is_dot_segment(#[trigger] done[d]),
        decreases n - k,
    ))]
    while k < n && !(url[k] == 63 || url[k] == 35) {
        proof_decl! { let ghost rest = url@.skip(k as int); }
        proof_decl! { let ghost cur = url@.subrange(start as int, k as int); }
        proof! {
            assert(rest[0] == url@[k as int]);
            assert(rest.skip(1) =~= url@.skip(k as int + 1));
            assert(cur.push(url@[k as int]) =~= url@.subrange(start as int, k as int + 1));
        }
        if url[k] == 47 || url[k] == 92 {
            proof! {
                assert(pieces(rest, cur) == seq![cur] + pieces(url@.skip(k as int + 1), Seq::empty()));
                assert(url@.subrange(k as int + 1, k as int + 1) =~= Seq::<u8>::empty());
            }
            if is_dot_at(url, start, k) {
                proof! {
                    let segs = segments(path);
                    assert(pieces(rest, cur)[0] == cur);
                    assert(segs[done.len() as int] == cur);
                    assert(is_dot_segment(segs[done.len() as int]));
                    let w = done.len() as int;
                    assert(0 <= w < segs.len() && is_dot_segment(segs[w]));
                    lemma_witness(segs, w);
                    assert(refused(url@));
                }
                return true;
            }
            proof! {
                assert(segments(path) =~= done.push(cur) + pieces(
                    url@.skip(k as int + 1),
                    url@.subrange(k as int + 1, k as int + 1),
                ));
                done = done.push(cur);
            }
            start = k + 1;
        }
        k += 1;
    }
    proof_decl! { let ghost cur = url@.subrange(start as int, k as int); }
    proof! {
        let rest = url@.skip(k as int);
        if k < n {
            assert(rest[0] == url@[k as int]);
        }
        assert(pieces(rest, cur) == seq![cur]);
        assert(segments(path) =~= done.push(cur));
    }
    let last = is_dot_at(url, start, k);
    proof! {
        let segs = segments(path);
        if last {
            assert(segs[done.len() as int] == cur);
        } else {
            assert forall|x: int| 0 <= x < segs.len() implies !is_dot_segment(#[trigger] segs[x]) by {
                if x < done.len() {
                    assert(segs[x] == done[x]);
                } else {
                    assert(segs[x] == cur);
                }
            }
        }
    }
    last
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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
            && is_hex(e[i + 2]) && hex(unhex(e[i + 1])) == e[i + 1] && hex(unhex(e[i + 2])) == e[i
            + 2] && escaped((unhex(e[i + 1]) * 16 + unhex(e[i + 2])) as u8)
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
        assert forall|i: int| 0 <= i < c.len() && #[trigger] c[i] == 37u8 implies i + 2 < c.len()
            && is_hex(c[i + 1]) && is_hex(c[i + 2]) && hex(unhex(c[i + 1])) == c[i + 1] && hex(
            unhex(c[i + 2]),
        ) == c[i + 2] && escaped((unhex(c[i + 1]) * 16 + unhex(c[i + 2])) as u8) by {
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
        assert forall|i: int| 0 <= i < e.len() && #[trigger] e[i] == 37u8 implies i + 2 < e.len()
            && is_hex(e[i + 1]) && is_hex(e[i + 2]) && hex(unhex(e[i + 1])) == e[i + 1] && hex(
            unhex(e[i + 2]),
        ) == e[i + 2] && escaped((unhex(e[i + 1]) * 16 + unhex(e[i + 2])) as u8) by {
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
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2 < t.len()
            && is_hex(t[i + 1]) && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i + 1] && hex(
            unhex(t[i + 2]),
        ) == t[i + 2] && escaped((unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8) by {
            assert(a[i + 3] == 37u8);
        }
        lemma_decoded_append(t, x);
        assert((a + x).skip(3) =~= t + x);
        assert((a + x)[0] == 37u8 && (a + x)[1] == a[1] && (a + x)[2] == a[2]);
        assert(decoded(a) =~= seq![(unhex(a[1]) * 16 + unhex(a[2])) as u8] + decoded(t));
    } else {
        let t = a.skip(1);
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2 < t.len()
            && is_hex(t[i + 1]) && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i + 1] && hex(
            unhex(t[i + 2]),
        ) == t[i + 2] && escaped((unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8) by {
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
            assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == 37u8 implies i + 2
                < t.len() && is_hex(t[i + 1]) && is_hex(t[i + 2]) && hex(unhex(t[i + 1])) == t[i
                + 1] && hex(unhex(t[i + 2])) == t[i + 2] && escaped(
                (unhex(t[i + 1]) * 16 + unhex(t[i + 2])) as u8,
            ) by {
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
        assert forall|k: int| 0 <= k < encoded(init).len() implies #[trigger] encoded(init)[k]
            == 46u8 by {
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
        assert forall|k: int| 0 <= k < p.skip(1).len() implies !is_stop(
            #[trigger] p.skip(1)[k],
        ) by {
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

// ---- What no segment can carry, and the transport's refusal ----
/// A text no segment can carry: empty (the path would name the collection
/// above it), `.` or `..` (the path would name itself or its parent).
pub open spec fn unsendable(s: Seq<u8>) -> bool {
    s.len() == 0 || s == seq![46u8] || s == seq![46u8, 46u8]
}

/// An encoding is at least as long as the text.
proof fn lemma_encoded_len(s: Seq<u8>)
    ensures
        encoded(s).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_encoded_len(s.drop_last());
    }
}

/// The bytes of the URL text `u` after its first `://`.
pub open spec fn after_scheme(u: Seq<u8>) -> Option<Seq<u8>>
    decreases u.len(),
{
    if u.len() < 3 {
        None
    } else if u[0] == 58u8 && u[1] == 47u8 && u[2] == 47u8 {
        Some(u.skip(3))
    } else {
        after_scheme(u.skip(1))
    }
}

/// The path of `r`, the URL text after its scheme: what follows the first `/`
/// or `\` (the authority ends there), none when a `?`, a `#` or the end
/// comes first.
pub open spec fn after_authority(r: Seq<u8>) -> Option<Seq<u8>>
    decreases r.len(),
{
    if r.len() == 0 || is_stop(r[0]) {
        None
    } else if is_sep(r[0]) {
        Some(r.skip(1))
    } else {
        after_authority(r.skip(1))
    }
}

/// The path of the URL text `url`, as written (its segments are `segments`).
pub open spec fn path_of(url: Seq<u8>) -> Option<Seq<u8>> {
    match after_scheme(url) {
        Some(r) => after_authority(r),
        None => None,
    }
}

/// What the transport refuses: a URL whose path has a dot segment, which
/// parsing would drop (with the segment before, for `..`), sending the
/// request, with the tenant's credentials, to another path (#2602).
pub open spec fn refused(url: Seq<u8>) -> bool {
    path_of(url) is Some && dotted(segments(path_of(url)->Some_0))
}

/// Some segment of `segs` is a dot segment.
pub open spec fn dotted(segs: Seq<Seq<u8>>) -> bool {
    exists|i: int| 0 <= i < segs.len() && is_dot_segment(#[trigger] segs[i])
}

/// `n` units more than `o`.
pub open spec fn plus(n: nat, o: Option<nat>) -> Option<nat> {
    match o {
        Some(m) => Some(n + m),
        None => None,
    }
}

/// A dot segment of `segs` at `w` is one of its dot segments.
proof fn lemma_witness(segs: Seq<Seq<u8>>, w: int)
    requires
        0 <= w < segs.len(),
        is_dot_segment(segs[w]),
    ensures
        dotted(segs),
{
}

/// The bytes after the scheme of `u + x` are those of `u`, then `x`.
proof fn lemma_after_scheme_append(u: Seq<u8>, x: Seq<u8>)
    requires
        after_scheme(u) is Some,
    ensures
        after_scheme(u + x) == Some(after_scheme(u)->Some_0 + x),
        after_scheme(u)->Some_0.len() <= u.len(),
        forall|k: int|
            0 <= k < after_scheme(u)->Some_0.len() ==> #[trigger] after_scheme(u)->Some_0[k] == u[k
                + u.len() - after_scheme(u)->Some_0.len()],
    decreases u.len(),
{
    let w = u + x;
    assert(w[0] == u[0] && w[1] == u[1] && w[2] == u[2]);
    if u[0] == 58u8 && u[1] == 47u8 && u[2] == 47u8 {
        assert(w.skip(3) =~= u.skip(3) + x);
    } else {
        assert(w.skip(1) =~= u.skip(1) + x);
        lemma_after_scheme_append(u.skip(1), x);
    }
}

/// The path after the authority of `r + x` is that of `r`, then `x`.
proof fn lemma_after_authority_append(r: Seq<u8>, x: Seq<u8>)
    requires
        after_authority(r) is Some,
    ensures
        after_authority(r + x) == Some(after_authority(r)->Some_0 + x),
        after_authority(r)->Some_0.len() <= r.len(),
        forall|k: int|
            0 <= k < after_authority(r)->Some_0.len() ==> #[trigger] after_authority(r)->Some_0[k]
                == r[k + r.len() - after_authority(r)->Some_0.len()],
    decreases r.len(),
{
    let w = r + x;
    assert(w[0] == r[0]);
    if is_sep(r[0]) {
        assert(w.skip(1) =~= r.skip(1) + x);
    } else {
        assert(w.skip(1) =~= r.skip(1) + x);
        lemma_after_authority_append(r.skip(1), x);
    }
}

/// A URL with a path and no query or fragment, `url`, then `/` and the
/// segment for `s`: its path is `url`'s, then `/` and the segment, which is
/// exactly one more segment, itself. So the transport refuses the request
/// (a `.` or `..`, which `segment_bytes` does not write) or it goes to that
/// segment of `url`'s path, refused exactly when `url` alone would be.
pub proof fn lemma_one_more_segment_or_refused(url: Seq<u8>, s: Seq<u8>)
    requires
        path_of(url) is Some,
        path_only(url),
    ensures
        ({
            let e = seg_spec(s);
            let p = path_of(url)->Some_0;
            let full = url + seq![47u8] + e;
            &&& path_of(full) == Some(p + seq![47u8] + e)
            &&& segments(p + seq![47u8] + e) == segments(p).push(e)
            &&& (is_dot_segment(e) ==> refused(full))
            &&& (!is_dot_segment(e) ==> refused(full) == refused(url))
        }),
{
    let e = seg_spec(s);
    let tail = seq![47u8] + e;
    let r = after_scheme(url)->Some_0;
    lemma_after_scheme_append(url, tail);
    lemma_after_authority_append(r, tail);
    let p = after_authority(r)->Some_0;
    let full = url + seq![47u8] + e;
    assert(full =~= url + tail);
    assert(p + tail =~= p + seq![47u8] + e);
    assert(path_only(p)) by {
        assert forall|k: int| 0 <= k < p.len() implies !is_stop(#[trigger] p[k]) by {
            assert(p[k] == r[k + r.len() - p.len()]);
            assert(r[k + r.len() - p.len()] == url[k + r.len() - p.len() + url.len() - r.len()]);
        }
    }
    lemma_segment(p, s);
    assert(plain(e));
    lemma_pieces_append(p, Seq::empty(), e);
    let segs = segments(p);
    let more = segments(p + seq![47u8] + e);
    assert(more == segs.push(e));
    assert(path_of(url) == Some(p));
    assert(path_of(full) == Some(p + seq![47u8] + e));
    assert(more.len() == segs.len() + 1);
    assert(refused(full) == dotted(more));
    assert(refused(url) == dotted(segs));
    if is_dot_segment(e) {
        assert(more[segs.len() as int] == e);
        lemma_witness(more, segs.len() as int);
    } else {
        if refused(url) {
            let i = choose|i: int| 0 <= i < segs.len() && is_dot_segment(#[trigger] segs[i]);
            assert(more[i] == segs[i]);
        }
        if refused(full) {
            let i = choose|i: int| 0 <= i < more.len() && is_dot_segment(#[trigger] more[i]);
            assert(i < segs.len());
            assert(more[i] == segs[i]);
        }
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

/// A name or an id no segment of a request's path can carry: empty (the
/// path would name the collection above it), `.` or `..` (the path itself,
/// or its parent).
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error(
    "{0:?} cannot be one segment of a request's path: an empty name, `.` or `..` would ask for \
     another path"
)]
pub struct NotASegment(pub String);

/// `text` as one segment of a request's path, to be written after a `/`:
/// percent-encoded so it holds no `/`, `?`, `#` or `\`, and decodes to
/// `text`. An empty text, `.` and `..` are [`NotASegment`].
///
/// # Errors
///
/// `text` is empty, `.` or `..`.
pub fn seg(text: &str) -> Result<Segment, NotASegment> {
    segment_bytes(text.as_bytes())
        .map(Segment)
        .ok_or_else(|| NotASegment(text.to_owned()))
}

#[cfg(test)]
mod tests {
    use percent_encoding::{percent_decode_str, utf8_percent_encode};

    use super::*;

    /// The WHATWG URL path-segment percent-encode set, the one
    /// `url::Url::path_segments_mut().push` applies: controls, space,
    /// `"#<>?`{}`, `/`, `\` and `%` escaped, every other ASCII character kept.
    /// The reference reading [`seg`] is held to; `\` separates segments of an `http(s)`
    /// path as `/` does (#2602).
    const PATH_SEGMENT: &percent_encoding::AsciiSet = &percent_encoding::CONTROLS
        .add(b' ')
        .add(b'"')
        .add(b'#')
        .add(b'<')
        .add(b'>')
        .add(b'?')
        .add(b'`')
        .add(b'{')
        .add(b'}')
        .add(b'/')
        .add(b'\\')
        .add(b'%');

    /// Texts built from every byte the encoder treats differently, in order.
    pub(crate) fn texts() -> Vec<String> {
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

    /// The segment is the one `PATH_SEGMENT` percent-encodes; an empty
    /// text, `.` and `..` are refused.
    #[test]
    fn the_proved_encoder_writes_what_path_segment_writes() {
        for text in texts() {
            let expected = match text.as_str() {
                "" | "." | ".." => Err(NotASegment(text.clone())),
                _ => Ok(utf8_percent_encode(&text, PATH_SEGMENT).to_string()),
            };
            assert_eq!(seg(&text).map(|s| s.to_string()), expected, "{text:?}");
        }
    }

    /// A segment holds no separator and decodes to the text.
    /// The transport's check against a plain reading of a URL: some segment
    /// of the path, up to `?` or `#`, is `.` or `..`, `%2e` either case.
    #[test]
    fn the_dot_segment_check_reads_the_path_as_written() {
        let reference = |url: &str| -> bool {
            let Some((_, rest)) = url.split_once("://") else {
                return false;
            };
            let rest = rest.split(['?', '#']).next().unwrap_or_default();
            let Some((_, path)) = rest.split_once(['/', '\\']) else {
                return false;
            };
            path.split(['/', '\\']).any(|segment| {
                let segment = segment.to_ascii_lowercase().replace("%2e", ".");
                segment == "." || segment == ".."
            })
        };
        let mut urls = vec![
            "https://h/a/./b".to_owned(),
            "https://h/a/%2E%2e/b".to_owned(),
            "https://h/a\\..\\x".to_owned(),
            "https://h/a/b?x=/../".to_owned(),
            "https://h/a/b#/..".to_owned(),
            "https://h?/..".to_owned(),
            "https://h".to_owned(),
            "h/..".to_owned(),
            "https://h/...".to_owned(),
            "https://h/%2e%2".to_owned(),
            "https://h/.%2E".to_owned(),
            "x://y://h/..".to_owned(),
        ];
        for text in texts().into_iter().take(5_000) {
            urls.push(format!("https://tenant.invalid/api/{text}"));
            urls.push(format!("https:/{text}"));
        }
        for url in urls {
            assert_eq!(has_dot_segment(url.as_bytes()), reference(&url), "{url:?}");
        }
    }

    #[test]
    fn a_segment_holds_no_separator_and_decodes_to_the_text() {
        for text in texts() {
            let Ok(written) = seg(&text).map(|s| s.to_string()) else {
                assert!(matches!(text.as_str(), "" | "." | ".."), "{text:?}");
                continue;
            };
            assert!(!written.contains(['/', '\\', '?', '#']), "{text:?}");
            assert_eq!(
                percent_decode_str(&written).decode_utf8().unwrap(),
                text,
                "{text:?}"
            );
        }
    }
}
