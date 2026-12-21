//! What `escape_tags` writes, proved (#2923): no `<` that could open a tag is
//! left where Markdown reads text.
//!
//! [`escape_tags`](super::escape_tags) is the line-level escaper under
//! [`escape_html`](super::escape_html): it writes each `<` that opens a tag
//! (a letter, `/`, `!` or `?` follows) as `&lt;`, and leaves the rest. This
//! module holds it to one fact for every line, `lt_free`: reading what it wrote
//! as CommonMark reads inline text, no tag-opening `<` stands where text is
//! read. What is read, token by token (`tk`):
//!
//! - a backslash and the byte after it (2.4: a backslash escape; the writer
//!   takes any byte, ASCII punctuation or not, which only keeps more),
//! - with `spans`, a code span: a backtick run, the text, the first later run of
//!   exactly that length (6.1; `close_end`, which reads past a backslash as
//!   CommonMark does), or, when no run closes it, the backtick run alone,
//! - one byte of anything else.
//!
//! A `<` at the start of a token that opens a tag is what `lt_free` rejects.
//!
//! What is modelled and what is not. This is the escaping of one line, the
//! writer's own reading of it. The fences, quotes, list items, table rows and
//! the line-pairing of backtick runs that decide how a whole block is
//! read are `escape_html`'s (`fence_marker`, `escape_line`, `looks_like_fence`):
//! they are not proved, and the property-based tests against `pulldown-cmark`
//! hold them. A raw HTML tag is modelled as `<` and a letter, `/`, `!` or `?`
//! (6.6 opens a tag with a letter or `/`; `!` and `?` open a comment, a
//! declaration or an instruction): a `<` before anything else opens no tag and
//! is left as it is. An entity, an autolink and a bare `>` are not read: none of
//! them is raw HTML.
//!
//! The writer's text is `et`: the input, with each such `<` written `&lt;`
//! and nothing else changed; `unpaired` is the backtick runs of the line no
//! run closes (the caller adds them to the runs its later lines may pair
//! with).

#[cfg(verus_keep_ghost)]
use super::blocks::open_has;
#[cfg(verus_keep_ghost)]
use super::close_end;
#[cfg(verus_keep_ghost)]
use super::markdown::{
    bt_run, lemma_bt_run, lemma_bt_run_is, lemma_close_agree, lemma_close_ge, lemma_close_shift,
    lemma_close_some, shift_opt,
};
use vstd::prelude::*;

// ---- the writer ----

/// An ASCII letter, `/`, `!` or `?`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of RangeInclusive::contains"
)]
#[verus_spec(r => ensures r == (is_alpha(b) || b == 47u8 || b == 33u8 || b == 63u8))]
fn tag_byte(b: u8) -> bool {
    (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == b'/' || b == b'!' || b == b'?'
}

/// Appends `bytes[a..b]`.
#[verus_spec(
    requires
        a <= b <= bytes.len(),
    ensures
        final(out)@ == old(out)@ + bytes@.subrange(a as int, b as int),
)]
pub(super) fn copy_range(bytes: &[u8], a: usize, b: usize, out: &mut Vec<u8>) {
    proof_decl! { let ghost start = out@; }
    let mut m = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= m <= b <= bytes.len(),
            out@ == start + bytes@.subrange(a as int, m as int),
        decreases b - m,
    ))]
    while m < b {
        out.push(bytes[m]);
        proof! {
            assert(bytes@.subrange(a as int, (m + 1) as int) =~= bytes@.subrange(
                a as int,
                m as int,
            ).push(bytes[m as int]));
        }
        m += 1;
    }
    proof! { assert(bytes@.subrange(a as int, b as int) == bytes@.subrange(a as int, m as int)); }
}

/// Where the first run of exactly `n` backticks at or after `from` ends: the
/// scan of `close_end`.
#[verus_spec(r =>
    requires
        from <= bytes.len(),
        n > 0,
    ensures
        r matches Some(e) ==> close_end(bytes@, from as int, 0, n as int) == Some(e as int),
        r is None ==> close_end(bytes@, from as int, 0, n as int) is None,
)]
fn scan_close(bytes: &[u8], from: usize, n: usize) -> Option<usize> {
    let len = bytes.len();
    let mut i = from;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= len == bytes@.len(),
            n > 0,
            run <= i,
            close_end(bytes@, from as int, 0, n as int) == close_end(
                bytes@,
                i as int,
                run as int,
                n as int,
            ),
        decreases len - i,
    ))]
    while i < len {
        let c = bytes[i];
        proof! { assert(c == bytes@[i as int]); }
        if c == b'`' {
            run += 1;
        } else {
            if run == n {
                proof! { assert(bytes@[i as int] != 96u8); }
                proof! { assert(n > 0); }
                proof! { assert(close_end(bytes@, i as int, run as int, n as int) == Some(i as int)); }
                return Some(i);
            }
            run = 0;
        }
        i += 1;
    }
    proof! {
        assert(close_end(bytes@, len as int, run as int, n as int) == if run == n {
            Some(len as int)
        } else {
            None::<int>
        });
    }
    if run == n { Some(len) } else { None }
}

/// `escape_tags`' work on the bytes of a line: what it writes, and the lengths
/// of the backtick runs it leaves unpaired.
///
/// Proved (#2923): the bytes are `et`, the runs are `unpaired`, and the bytes
/// read with no tag-opening `<` (`lt_free`).
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one proof-carrying function: the loop invariants and the ghost `proof` blocks are its length"
)]
#[verus_spec(r =>
    ensures
        r.0@ == et(spans, bytes@),
        r.1@.map_values(|v: usize| v as int) == unpaired(spans, bytes@),
        lt_free(spans, r.0@),
)]
pub(crate) fn tags_bytes(bytes: &[u8], spans: bool) -> (Vec<u8>, Vec<usize>) {
    let len = bytes.len();
    proof! {
        lemma_et_free(spans, bytes@);
        assert(bytes@.skip(0) =~= bytes@);
    }
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut runs: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            i <= len,
            out@ + et(spans, bytes@.skip(i as int)) == et(spans, bytes@),
            runs@.map_values(|v: usize| v as int) + unpaired(spans, bytes@.skip(i as int))
                == unpaired(spans, bytes@),
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost xs = bytes@.skip(i as int); }
        proof_decl! { let ghost old_out = out@; }
        proof_decl! { let ghost old_runs = runs@.map_values(|v: usize| v as int); }
        proof! {
            lemma_tk(spans, xs);
            assert(xs[0] == bytes@[i as int]);
            assert(et(spans, xs) == piece(spans, xs) + et(spans, xs.skip(tk(spans, xs))));
        }
        let b = bytes[i];
        let next;
        if b == b'\\' {
            out.push(b);
            if i + 1 < len {
                out.push(bytes[i + 1]);
                next = i + 2;
            } else {
                next = i + 1;
            }
            proof! {
                assert(!opens_tag(xs));
                assert(tk(spans, xs) == if i + 1 < len { 2int } else { 1int });
                assert(out@ =~= old_out + xs.take(tk(spans, xs)));
            }
        } else if b == b'`' && spans {
            let mut j = i;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= j <= len == bytes@.len(),
                    forall|k: int| i <= k < j ==> bytes@[k] == 96u8,
                decreases len - j,
            ))]
            while j < len && bytes[j] == b'`' {
                j += 1;
            }
            let n = j - i;
            proof! {
                assert forall|k: int| 0 <= k < n implies xs[k] == 96u8 by {
                    assert(xs[k] == bytes@[i + k]);
                }
                if j < len {
                    assert(xs[n as int] == bytes@[j as int]);
                }
                lemma_bt_run_is(xs, n as int);
                lemma_close_shift(bytes@, i as int, n as int, 0, n as int);
            }
            let found = scan_close(bytes, j, n);
            match found {
                Some(e) => {
                    copy_range(bytes, i, e, &mut out);
                    next = e;
                    proof! {
                        assert(tk(spans, xs) == e - i);
                        assert(!opens_tag(xs));
                        assert(xs.take(e - i) =~= bytes@.subrange(i as int, e as int));
                    }
                }
                None => {
                    copy_range(bytes, i, j, &mut out);
                    runs.push(n);
                    next = j;
                    proof! {
                        assert(tk(spans, xs) == n);
                        assert(!opens_tag(xs));
                        assert(xs.take(n as int) =~= bytes@.subrange(i as int, j as int));
                        assert(runs@.map_values(|v: usize| v as int) =~= old_runs.push(n as int));
                        assert(seq![n as int] + unpaired(spans, xs.skip(n as int)) =~= unpaired(
                            spans,
                            xs,
                        ));
                        assert(old_runs.push(n as int) + unpaired(spans, bytes@.skip(j as int))
                            =~= old_runs + (seq![n as int] + unpaired(spans, bytes@.skip(j as int))));
                    }
                }
            }
        } else if b == b'<' && i + 1 < len && tag_byte(bytes[i + 1]) {
            out.push(b'&');
            out.push(b'l');
            out.push(b't');
            out.push(b';');
            next = i + 1;
            proof! {
                assert(opens_tag(xs));
                assert(tk(spans, xs) == 1);
                assert(out@ =~= old_out + amp_lt());
            }
        } else {
            out.push(b);
            next = i + 1;
            proof! {
                assert(!opens_tag(xs)) by {
                    if opens_tag(xs) {
                        assert(i + 1 < len);
                        assert(xs[1] == bytes@[i as int + 1]);
                    }
                }
                assert(tk(spans, xs) == 1);
                assert(xs.take(1) =~= seq![b]);
                assert(out@ =~= old_out + xs.take(1));
            }
        }
        proof! {
            let k = tk(spans, xs);
            assert(next as int == i + k);
            assert(xs.skip(k) =~= bytes@.skip(next as int));
            assert(out@ == old_out + piece(spans, xs));
        }
        i = next;
    }
    proof! { assert(bytes@.skip(len as int) =~= Seq::<u8>::empty()); }
    proof! { assert(out@ + Seq::<u8>::empty() =~= out@); }
    (out, runs)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// An ASCII letter.
pub(crate) open spec fn is_alpha(b: u8) -> bool {
    (65u8 <= b <= 90u8) || (97u8 <= b <= 122u8)
}

/// `<` and a letter, `/`, `!` or `?`: what `escape_tags` takes for the start of
/// a tag.
pub(crate) open spec fn opens_tag(s: Seq<u8>) -> bool {
    &&& s.len() >= 2
    &&& s[0] == 60u8
    &&& (is_alpha(s[1]) || s[1] == 47u8 || s[1] == 33u8 || s[1] == 63u8)
}

/// The length of the first token of `s`.
pub(crate) open spec fn tk(spans: bool, s: Seq<u8>) -> int {
    if s.len() == 0 {
        0
    } else if s[0] == 92u8 {
        if s.len() >= 2 {
            2
        } else {
            1
        }
    } else if s[0] == 96u8 && spans {
        match close_end(s, bt_run(s), 0, bt_run(s)) {
            Some(e) => e,
            None => bt_run(s),
        }
    } else {
        1
    }
}

pub(super) proof fn lemma_tk(spans: bool, s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        1 <= tk(spans, s) <= s.len(),
{
    lemma_bt_run(s);
    if s[0] != 92u8 && s[0] == 96u8 && spans {
        lemma_close_some(s, bt_run(s), 0, bt_run(s));
    }
}

#[verifier::decreases_by]
proof fn free_dec(spans: bool, s: Seq<u8>) {
    if s.len() > 0 {
        lemma_tk(spans, s);
    }
}

#[verifier::decreases_by]
proof fn et_dec(spans: bool, s: Seq<u8>) {
    if s.len() > 0 {
        lemma_tk(spans, s);
    }
}

#[verifier::decreases_by]
proof fn unpaired_dec(spans: bool, s: Seq<u8>) {
    if s.len() > 0 {
        lemma_tk(spans, s);
    }
}

/// No tag-opening `<` stands at the start of a token of `s`.
pub(crate) open spec fn lt_free(spans: bool, s: Seq<u8>) -> bool
    decreases s.len(),
    via free_dec
{
    if s.len() == 0 {
        true
    } else {
        !opens_tag(s) && lt_free(spans, s.skip(tk(spans, s)))
    }
}

/// `&lt;`.
pub(crate) open spec fn amp_lt() -> Seq<u8> {
    seq![38u8, 108u8, 116u8, 59u8]
}

/// What the writer puts for the first token of `x`.
pub(crate) open spec fn piece(spans: bool, x: Seq<u8>) -> Seq<u8> {
    if opens_tag(x) {
        amp_lt()
    } else {
        x.take(tk(spans, x))
    }
}

/// What `escape_tags` writes.
pub(crate) open spec fn et(spans: bool, s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
    via et_dec
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        piece(spans, s) + et(spans, s.skip(tk(spans, s)))
    }
}

/// The lengths of the backtick runs no later run closes, in order.
pub(crate) open spec fn unpaired(spans: bool, s: Seq<u8>) -> Seq<int>
    decreases s.len(),
    via unpaired_dec
{
    if s.len() == 0 {
        Seq::empty()
    } else if spans && s[0] == 96u8 && close_end(s, bt_run(s), 0, bt_run(s)) is None {
        seq![bt_run(s)] + unpaired(spans, s.skip(tk(spans, s)))
    } else {
        unpaired(spans, s.skip(tk(spans, s)))
    }
}

// ---- lemmas ----
/// The first byte of what is written: the byte, or `&` for a `<` written
/// `&lt;`.
proof fn lemma_et_first(spans: bool, x: Seq<u8>)
    requires
        x.len() > 0,
    ensures
        et(spans, x).len() > 0,
        et(spans, x)[0] == x[0] || (x[0] == 60u8 && et(spans, x)[0] == 38u8),
{
    lemma_tk(spans, x);
    let r = et(spans, x.skip(tk(spans, x)));
    if opens_tag(x) {
        assert((amp_lt() + r)[0] == 38u8);
    } else {
        let p = x.take(tk(spans, x));
        assert((p + r)[0] == p[0]);
    }
}

/// Bytes with no backslash, backtick or `<` are read one at a time.
proof fn lemma_plain(spans: bool, q: Seq<u8>, r: Seq<u8>)
    requires
        forall|k: int| 0 <= k < q.len() ==> q[k] != 92u8 && q[k] != 96u8 && q[k] != 60u8,
    ensures
        lt_free(spans, q + r) == lt_free(spans, r),
    decreases q.len(),
{
    if q.len() > 0 {
        let s = q + r;
        assert(s[0] == q[0]);
        assert(tk(spans, s) == 1);
        assert(!opens_tag(s));
        assert(s.skip(1) =~= q.skip(1) + r);
        lemma_plain(spans, q.skip(1), r);
        assert forall|k: int| 0 <= k < q.skip(1).len() implies q.skip(1)[k] != 92u8 && q.skip(1)[k]
            != 96u8 && q.skip(1)[k] != 60u8 by {
            assert(q.skip(1)[k] == q[k + 1]);
        }
    } else {
        assert(q + r =~= r);
    }
}

/// Bytes with no backslash or backtick leave the unpaired runs of what follows.
proof fn lemma_plain_unp(spans: bool, q: Seq<u8>, r: Seq<u8>)
    requires
        forall|k: int| 0 <= k < q.len() ==> q[k] != 92u8 && q[k] != 96u8,
    ensures
        unpaired(spans, q + r) == unpaired(spans, r),
    decreases q.len(),
{
    if q.len() > 0 {
        let s = q + r;
        assert(s[0] == q[0]);
        assert(tk(spans, s) == 1);
        assert(s.skip(1) =~= q.skip(1) + r);
        assert forall|k: int| 0 <= k < q.skip(1).len() implies q.skip(1)[k] != 92u8 && q.skip(1)[k]
            != 96u8 by {
            assert(q.skip(1)[k] == q[k + 1]);
        }
        lemma_plain_unp(spans, q.skip(1), r);
    } else {
        assert(q + r =~= r);
    }
}

/// The closing scan finds nothing from the state `r`.
pub(crate) open spec fn none_at(s: Seq<u8>, r: int, n: int) -> bool {
    close_end(s, 0, r, n) is None
}

/// A text kept as it is before two texts that scan alike, scans alike.
proof fn lemma_verbatim(t: Seq<u8>, z1: Seq<u8>, z2: Seq<u8>, r: int, n: int)
    requires
        n > 0,
        forall|r2: int| none_at(z1, r2, n) == none_at(z2, r2, n),
    ensures
        none_at(t + z1, r, n) == none_at(t + z2, r, n),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(t + z1 =~= z1);
        assert(t + z2 =~= z2);
    } else {
        let s1 = t + z1;
        let s2 = t + z2;
        assert(s1[0] == t[0]);
        assert(s2[0] == t[0]);
        assert(s1.skip(1) =~= t.skip(1) + z1);
        assert(s2.skip(1) =~= t.skip(1) + z2);
        if t[0] == 96u8 {
            lemma_close_shift(s1, 1, 0, r + 1, n);
            lemma_close_shift(s2, 1, 0, r + 1, n);
            lemma_verbatim(t.skip(1), z1, z2, r + 1, n);
        } else if r == n {
        } else {
            lemma_close_shift(s1, 1, 0, 0, n);
            lemma_close_shift(s2, 1, 0, 0, n);
            lemma_verbatim(t.skip(1), z1, z2, 0, n);
        }
    }
}

/// Bytes that are no backtick, then `z`: nothing closes unless it did from
/// `z`, or the scan was at `n` when they came.
proof fn lemma_nonticks(q: Seq<u8>, z: Seq<u8>, r: int, n: int)
    requires
        n > 0,
        q.len() >= 1,
        forall|k: int| 0 <= k < q.len() ==> q[k] != 96u8,
    ensures
        none_at(q + z, r, n) == (r != n && none_at(z, 0, n)),
    decreases q.len(),
{
    let s = q + z;
    assert(s[0] == q[0]);
    if r == n {
    } else {
        assert(s.skip(1) =~= q.skip(1) + z);
        lemma_close_shift(s, 1, 0, 0, n);
        if q.len() > 1 {
            assert forall|k: int| 0 <= k < q.skip(1).len() implies q.skip(1)[k] != 96u8 by {
                assert(q.skip(1)[k] == q[k + 1]);
            }
            lemma_nonticks(q.skip(1), z, 0, n);
        } else {
            assert(q.skip(1) + z =~= z);
        }
    }
}

/// Writing `&lt;` for some `<` leaves the backtick runs, so what a closing
/// scan finds is found, from any state.
pub(super) proof fn lemma_et_none(spans: bool, y: Seq<u8>, r: int, n: int)
    requires
        n > 0,
    ensures
        none_at(et(spans, y), r, n) == none_at(y, r, n),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(et(spans, y) == y);
    } else {
        lemma_tk(spans, y);
        let k = tk(spans, y);
        let rest = y.skip(k);
        let e = et(spans, rest);
        assert forall|r2: int| none_at(e, r2, n) == none_at(rest, r2, n) by {
            lemma_et_none(spans, rest, r2, n);
        }
        if opens_tag(y) {
            assert(k == 1);
            assert(y.take(1) + rest =~= y);
            assert(y.take(1)[0] == 60u8);
            lemma_nonticks(y.take(1), rest, r, n);
            lemma_nonticks(amp_lt(), e, r, n);
        } else {
            assert(y.take(k) + rest =~= y);
            lemma_verbatim(y.take(k), rest, e, r, n);
        }
    }
}

/// What is written reads with no tag-opening `<`.
pub(super) proof fn lemma_et_free(spans: bool, x: Seq<u8>)
    ensures
        lt_free(spans, et(spans, x)),
        unpaired(spans, et(spans, x)) == unpaired(spans, x),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_tk(spans, x);
        let k = tk(spans, x);
        let rest = x.skip(k);
        let e = et(spans, rest);
        lemma_et_free(spans, rest);
        let out = et(spans, x);
        if rest.len() > 0 {
            lemma_et_first(spans, rest);
        } else {
            assert(rest =~= Seq::<u8>::empty());
        }
        if opens_tag(x) {
            assert(out == amp_lt() + e);
            lemma_plain(spans, amp_lt(), e);
            lemma_plain_unp(spans, amp_lt(), e);
            assert(x[0] == 60u8);
            assert(unpaired(spans, x) == unpaired(spans, rest));
        } else if x[0] == 92u8 {
            assert(out == x.take(k) + e);
            if x.len() == 1 {
                assert(e == Seq::<u8>::empty());
                assert(out =~= x);
                assert(out.skip(1) =~= Seq::<u8>::empty());
            } else {
                assert(out[0] == 92u8);
                assert(out.len() >= 2);
                assert(tk(spans, out) == 2);
                assert(out.skip(2) =~= e);
            }
            assert(unpaired(spans, x) == unpaired(spans, rest));
            assert(unpaired(spans, out) == unpaired(spans, out.skip(tk(spans, out))));
        } else if spans && x[0] == 96u8 {
            assert(out == x.take(k) + e);
            let n = bt_run(x);
            lemma_bt_run(x);
            let ce = close_end(x, n, 0, n);
            lemma_close_some(x, n, 0, n);
            assert(out[0] == 96u8);
            assert(k >= n);
            assert(out.len() == k + e.len());
            // out starts with exactly n backticks
            assert forall|j: int| 0 <= j < n implies out[j] == 96u8 by {
                assert(out[j] == x.take(k)[j]);
            }
            if n < k {
                assert(out[n] == x[n]);
            } else if rest.len() > 0 {
                assert(out[n] == e[0]);
                assert(rest[0] == x[n]);
            }
            lemma_bt_run_is(out, n);
            match ce {
                Some(m) => {
                    assert(k == m);
                    assert forall|j: int| n <= j < m implies x[j] == out[j] by {
                        assert(out[j] == x.take(k)[j]);
                    }
                    if m < out.len() {
                        assert(out[m] == e[0]);
                        assert(m < x.len());
                        assert(rest[0] == x[m]);
                    }
                    lemma_close_agree(x, out, n, 0, n, m);
                    assert(tk(spans, out) == m);
                    assert(out.skip(m) =~= e);
                    assert(unpaired(spans, x) == unpaired(spans, rest));
                    assert(unpaired(spans, out) == unpaired(spans, e));
                },
                None => {
                    assert(k == n);
                    lemma_close_shift(x, n, 0, 0, n);
                    assert(none_at(rest, 0, n));
                    lemma_et_none(spans, rest, 0, n);
                    assert(out.skip(n) =~= e);
                    lemma_close_shift(out, n, 0, 0, n);
                    assert(tk(spans, out) == n);
                    assert(unpaired(spans, x) == seq![n] + unpaired(spans, rest));
                    assert(unpaired(spans, out) == seq![n] + unpaired(spans, e));
                },
            }
        } else {
            assert(k == 1);
            assert(out == x.take(1) + e);
            assert(out[0] == x[0]);
            assert(out.skip(1) =~= e);
            assert(tk(spans, out) == 1);
            assert(unpaired(spans, x) == unpaired(spans, rest));
            assert(unpaired(spans, out) == unpaired(spans, e));
            if opens_tag(out) {
                assert(out.len() >= 2);
                assert(e.len() > 0);
                assert(rest.len() > 0);
                assert(out[1] == e[0]);
                assert(e[0] == rest[0]);
                assert(x[1] == rest[0]);
                assert(opens_tag(x));
            }
        }
    }
}

// ---- the line read inside a document ----
/// What a span left open reads once its closing run is found in `z`: the text
/// after that run has no tag-opening `<` at the start of a token (and none is
/// read when no run closes it).
pub(crate) open spec fn after_ok(n: int, z: Seq<u8>) -> bool {
    match close_end(z, 0, 0, n) {
        Some(e) => lt_free(true, z.skip(e)),
        None => true,
    }
}

/// Every length of `u` stands among the lengths `op`.
pub(crate) open spec fn all_in(u: Seq<int>, op: Seq<int>) -> bool {
    forall|j: int| 0 <= j < u.len() ==> open_has(op, #[trigger] u[j])
}

/// Skipping the first text and `e` bytes of the second.
pub(super) proof fn lemma_skip_cat(x: Seq<u8>, z: Seq<u8>, e: int)
    requires
        0 <= e <= z.len(),
    ensures
        (x + z).skip(x.len() + e) =~= z.skip(e),
{
    assert forall|k: int| 0 <= k < z.len() - e implies (x + z).skip(x.len() + e)[k] == z.skip(
        e,
    )[k] by {
        assert((x + z)[x.len() + e + k] == z[e + k]);
    }
}

/// A closing scan that closes before the end of `x` closes the same way with
/// more text after it.
pub(super) proof fn lemma_cc1(x: Seq<u8>, z: Seq<u8>, i: int, run: int, n: int, e: int)
    requires
        0 <= i,
        close_end(x, i, run, n) == Some(e),
        e < x.len(),
    ensures
        close_end(x + z, i, run, n) == Some(e),
    decreases x.len() - i,
{
    lemma_close_ge(x, i, run, n);
    assert((x + z)[i] == x[i]);
    if x[i] == 96u8 {
        lemma_cc1(x, z, i + 1, run + 1, n, e);
    } else if run == n && n > 0 {
    } else {
        lemma_cc1(x, z, i + 1, 0, n, e);
    }
}

/// A closing scan that finds nothing in `x`, which ends with no backtick,
/// goes on in the text after it with no run open.
pub(super) proof fn lemma_cc2(x: Seq<u8>, z: Seq<u8>, i: int, run: int, n: int)
    requires
        0 <= i < x.len(),
        n > 0,
        x[x.len() - 1] != 96u8,
        close_end(x, i, run, n) is None,
    ensures
        close_end(x + z, i, run, n) == shift_opt(close_end(z, 0, 0, n), x.len() as int),
    decreases x.len() - i,
{
    let xs = x + z;
    assert(xs[i] == x[i]);
    if x[i] == 96u8 {
        lemma_cc2(x, z, i + 1, run + 1, n);
    } else {
        assert(!(run == n && n > 0));
        if i + 1 < x.len() {
            lemma_cc2(x, z, i + 1, 0, n);
        } else {
            lemma_close_shift(xs, x.len() as int, 0, 0, n);
            assert(xs.skip(x.len() as int) =~= z);
            assert(close_end(xs, i, run, n) == close_end(xs, x.len() as int, 0, n));
            match close_end(xs, x.len() as int, 0, n) {
                Some(e) => {
                    assert(close_end(z, 0, 0, n) == Some(e - x.len()));
                },
                None => {
                    assert(close_end(z, 0, 0, n) is None);
                },
            }
        }
    }
}

/// What the tag-free reading of a line leaves for a reading that may skip some
/// of it: from any position just after a backtick, the rest reads free.
pub(super) proof fn lemma_lt_sfx(y: Seq<u8>, t: int)
    requires
        lt_free(false, y),
        1 <= t <= y.len(),
        y[t - 1] == 96u8,
    ensures
        lt_free(false, y.skip(t)),
    decreases y.len(),
{
    lemma_tk(false, y);
    let k = tk(false, y);
    if t > k {
        assert(y.skip(k)[t - k - 1] == y[t - 1]);
        lemma_lt_sfx(y.skip(k), t - k);
        assert(y.skip(k).skip(t - k) =~= y.skip(t));
    }
}

/// A text that reads free with no code spans reads free with them: a span ends
/// just after a backtick, where the reading with no spans has a token boundary
/// too (a backslash pair that ends on a backtick ends there; the byte before a
/// backtick that is not a backslash is a token of its own).
pub(super) proof fn lemma_lt_spans(y: Seq<u8>)
    requires
        lt_free(false, y),
    ensures
        lt_free(true, y),
    decreases y.len(),
{
    if y.len() > 0 {
        lemma_tk(false, y);
        lemma_tk(true, y);
        let k = tk(true, y);
        if y[0] == 92u8 {
            assert(tk(false, y) == k);
            lemma_lt_spans(y.skip(k));
        } else if y[0] == 96u8 {
            let n = bt_run(y);
            lemma_bt_run(y);
            lemma_close_some(y, n, 0, n);
            assert(y[k - 1] == 96u8);
            lemma_lt_sfx(y, k);
            lemma_lt_spans(y.skip(k));
        } else {
            assert(tk(false, y) == 1 && k == 1);
            lemma_lt_spans(y.skip(1));
        }
    }
}

/// The unpaired runs of what follows a token are among the unpaired runs.
proof fn lemma_unp_tail(x: Seq<u8>, op: Seq<int>)
    requires
        x.len() > 0,
        all_in(unpaired(true, x), op),
    ensures
        all_in(unpaired(true, x.skip(tk(true, x))), op),
{
    let t = tk(true, x);
    let u = unpaired(true, x);
    let w = unpaired(true, x.skip(t));
    if x[0] != 92u8 && x[0] == 96u8 && close_end(x, bt_run(x), 0, bt_run(x)) is None {
        assert(u == seq![bt_run(x) as int] + w);
        assert forall|j: int| 0 <= j < w.len() implies open_has(op, #[trigger] w[j]) by {
            assert(u[j + 1] == w[j]);
        }
    } else {
        assert(u == w);
    }
}

/// A line that reads free by itself, followed by a text that reads free, reads
/// free as one text, when every run the line leaves unclosed is a length the
/// following text is known to read free after (`after_ok`): the line's own
/// spans close in it as before, and a span that does not close in it goes on
/// into the text after it, where the reading resumes after its closing run.
pub(super) proof fn lemma_cont(x: Seq<u8>, z: Seq<u8>, op: Seq<int>)
    requires
        lt_free(true, x),
        x.len() == 0 || x[x.len() - 1] == 10u8 || z.len() == 0,
        all_in(unpaired(true, x), op),
        lt_free(true, z),
        forall|n: int| n > 0 && open_has(op, n) ==> after_ok(n, z),
    ensures
        lt_free(true, x + z),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + z =~= z);
    } else if z.len() == 0 {
        assert(x + z =~= x);
    } else {
        let xs = x + z;
        let last = x.len() - 1;
        assert(x[last] == 10u8);
        lemma_tk(true, x);
        let k = tk(true, x);
        let xr = x.skip(k);
        assert(xs[0] == x[0]);
        if opens_tag(xs) {
            assert(x[0] == 60u8);
            assert(x.len() >= 2);
            assert(xs[1] == x[1]);
            assert(opens_tag(x));
        }
        assert(!opens_tag(xs));
        assert(lt_free(true, xr));
        lemma_unp_tail(x, op);
        assert(xr.len() == 0 || xr[xr.len() - 1] == 10u8) by {
            if xr.len() > 0 {
                assert(xr[xr.len() - 1] == x[last]);
            }
        }
        if x[0] == 92u8 {
            assert(x.len() >= 2);
            assert(k == 2);
            assert(xs.len() >= 2);
            assert(tk(true, xs) == 2);
            assert(xs.skip(2) =~= xr + z);
            lemma_cont(xr, z, op);
        } else if x[0] == 96u8 {
            let n = bt_run(x);
            lemma_bt_run(x);
            assert(n < x.len()) by {
                if n == x.len() {
                    assert(x[last] == 96u8);
                }
            }
            assert(x[n as int] != 96u8);
            assert forall|j: int| 0 <= j < n implies xs[j] == 96u8 by {
                assert(xs[j] == x[j]);
            }
            assert(xs[n as int] == x[n as int]);
            lemma_bt_run_is(xs, n);
            match close_end(x, n, 0, n) {
                Some(m) => {
                    lemma_close_some(x, n, 0, n);
                    assert(m < x.len()) by {
                        if m == x.len() {
                            assert(x[m - 1] == 96u8);
                        }
                    }
                    lemma_cc1(x, z, n, 0, n, m);
                    assert(tk(true, xs) == m);
                    assert(xs.skip(m) =~= x.skip(m) + z);
                    assert(k == m);
                    lemma_cont(xr, z, op);
                },
                None => {
                    assert(k == n);
                    assert(unpaired(true, x) == seq![n] + unpaired(true, xr));
                    assert(open_has(op, n)) by {
                        assert(unpaired(true, x)[0] == n);
                    }
                    lemma_cc2(x, z, n, 0, n);
                    match close_end(z, 0, 0, n) {
                        Some(e2) => {
                            lemma_close_some(z, 0, 0, n);
                            assert(close_end(xs, n, 0, n) == Some(x.len() + e2));
                            assert(tk(true, xs) == x.len() + e2);
                            lemma_skip_cat(x, z, e2);
                            assert(after_ok(n, z));
                        },
                        None => {
                            assert(close_end(xs, n, 0, n) is None);
                            assert(tk(true, xs) == n);
                            assert(xs.skip(n) =~= xr + z);
                            lemma_cont(xr, z, op);
                        },
                    }
                },
            }
        } else {
            assert(k == 1);
            assert(tk(true, xs) == 1);
            assert(xs.skip(1) =~= xr + z);
            lemma_cont(xr, z, op);
        }
    }
}

} // verus!
