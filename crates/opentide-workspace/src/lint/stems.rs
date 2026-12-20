//! The file stem an object's name gives ([`expected_stem`], [`slugify`]),
//! and an object file name split into that stem and its suffix
//! ([`split_object_name`]).

use std::path::{Path, PathBuf};

use opentide_schema::configuration::lint::FilenameConfig;

// The specs and lemmas are ghost code, which a normal build erases.
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    char_utf8_len, lemma_lengths_bounded, lemma_prefix_monotonic, lemma_utf8_len_concat, utf8_len,
};
use vstd::prelude::*;

use crate::discover::{DEBUG_SUFFIXES, OBJECT_SUFFIXES};

// A stem and the longest suffix an object file takes fit a file name.
const _: () = assert!(MAX_STEM_BYTES + ".debug.yaml".len() == 255);

// The proofs of the file names an object gets (#2651): the kernels the functions
// below call, over chars.
/// The most UTF-8 bytes a stem holds: with the longest suffix an object file
/// takes (`.debug.yaml`) it fits the 255 bytes a file name may hold (#2651).
#[verus_verify]
pub const MAX_STEM_BYTES: usize = 244;

// ---- The kernel: exec functions over chars. ----

/// `c` is a forbidden char.
#[verus_spec(r => ensures r == forbidden(c))]
fn is_forbidden(c: char) -> bool {
    c == '>'
        || c == '<'
        || c == ':'
        || c == '"'
        || c == '\\'
        || c == '/'
        || c == '|'
        || c == '?'
        || c == '*'
}

/// `c` is a control char a stem drops.
#[verus_spec(r => ensures r == control(c))]
fn is_control(c: char) -> bool {
    (c as u32) <= 0x1f || (c as u32) == 0x7f
}

/// `c` is Unicode white space.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reasons about the comparisons, not about `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == white_space(c))]
fn is_white_space(c: char) -> bool {
    let v = c as u32;
    (9 <= v && v <= 13)
        || v == 0x20
        || v == 0x85
        || v == 0xa0
        || v == 0x1680
        || (0x2000 <= v && v <= 0x200a)
        || v == 0x2028
        || v == 0x2029
        || v == 0x202f
        || v == 0x205f
        || v == 0x3000
}

/// `c` as a code in ASCII upper case.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reasons about the comparisons, not about `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == upper(c))]
fn to_upper(c: char) -> u32 {
    let v = c as u32;
    if 97 <= v && v <= 122 { v - 32 } else { v }
}

/// The trimmed bounds of `s`'s white space: `s[lo..hi]` is the trimmed text.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= s.len(),
        s@.subrange(r.0 as int, r.1 as int) == trim_end(trim_start(s@)),
)]
fn trim_bounds(s: &[char]) -> (usize, usize) {
    let mut lo: usize = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= s.len(),
            trim_start(s@) == trim_start(s@.skip(lo as int)),
        decreases s.len() - lo,
    ))]
    while lo < s.len() && is_white_space(s[lo]) {
        proof! {
            assert(s@.skip(lo as int).skip(1) =~= s@.skip(lo as int + 1));
        }
        lo += 1;
    }
    let mut hi: usize = s.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= s.len(),
            trim_start(s@) == trim_start(s@.skip(lo as int)),
            lo == s.len() || !white_space(s@[lo as int]),
            trim_end(s@.subrange(lo as int, s.len() as int)) == trim_end(
                s@.subrange(lo as int, hi as int),
            ),
        decreases hi - lo,
    ))]
    while hi > lo && is_white_space(s[hi - 1]) {
        proof! {
            let w = s@.subrange(lo as int, hi as int);
            assert(w.drop_last() =~= s@.subrange(lo as int, hi as int - 1));
        }
        hi -= 1;
    }
    proof! {
        assert(s@.skip(lo as int) =~= s@.subrange(lo as int, s.len() as int));
        // `s[lo..]` starts at a char that is not white space (or is empty):
        // `trim_start` leaves it.
        if lo < s.len() {
            assert(trim_start(s@.skip(lo as int)) == s@.skip(lo as int));
        } else {
            assert(trim_start(s@.skip(lo as int)) == s@.skip(lo as int));
        }
    }
    (lo, hi)
}

/// `b` in upper case is the ASCII text `lit`.
#[expect(
    clippy::cast_lossless,
    reason = "Verus has no `u32::from`; the cast is the widening it proves"
)]
#[verus_spec(r => ensures r == upper_is(b@, lit@))]
fn eq_upper(b: &[char], lit: &[u8]) -> bool {
    if b.len() != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b.len(),
            b.len() == lit.len(),
            forall|j: int| 0 <= j < i ==> upper(#[trigger] b@[j]) == lit@[j] as u32,
        decreases b.len() - i,
    ))]
    while i < b.len() {
        if to_upper(b[i]) != lit[i] as u32 {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether Windows takes `b`, the base of a stem, for a device.
#[verus_spec(r => ensures r == device_base(b@))]
fn is_device_base(b: &[char]) -> bool {
    let con: [u8; 3] = [67, 79, 78];
    let prn: [u8; 3] = [80, 82, 78];
    let aux: [u8; 3] = [65, 85, 88];
    let nul: [u8; 3] = [78, 85, 76];
    let conin: [u8; 6] = [67, 79, 78, 73, 78, 36];
    let conout: [u8; 7] = [67, 79, 78, 79, 85, 84, 36];
    let com: [u8; 3] = [67, 79, 77];
    let lpt: [u8; 3] = [76, 80, 84];
    proof! {
        assert(con@ =~= seq![67u8, 79u8, 78u8]);
        assert(prn@ =~= seq![80u8, 82u8, 78u8]);
        assert(aux@ =~= seq![65u8, 85u8, 88u8]);
        assert(nul@ =~= seq![78u8, 85u8, 76u8]);
        assert(conin@ =~= seq![67u8, 79u8, 78u8, 73u8, 78u8, 36u8]);
        assert(conout@ =~= seq![67u8, 79u8, 78u8, 79u8, 85u8, 84u8, 36u8]);
        assert(com@ =~= seq![67u8, 79u8, 77u8]);
        assert(lpt@ =~= seq![76u8, 80u8, 84u8]);
    }
    let named = eq_upper(b, &con)
        || eq_upper(b, &prn)
        || eq_upper(b, &aux)
        || eq_upper(b, &nul)
        || eq_upper(b, &conin)
        || eq_upper(b, &conout);
    if named {
        return true;
    }
    if b.len() == 4 {
        let prefix = &b[..3];
        let c = b[3];
        let digit = (48 <= (c as u32) && (c as u32) <= 57)
            || (c as u32) == 0xb9
            || (c as u32) == 0xb2
            || (c as u32) == 0xb3;
        let reserved = eq_upper(prefix, &com) || eq_upper(prefix, &lpt);
        proof! {
            assert(prefix@ =~= b@.take(3));
        }
        return digit && reserved;
    }
    false
}

/// Whether Windows takes `stem` for a device, not a file.
#[verus_spec(r => ensures r == device(stem@))]
pub(crate) fn is_device_chars(stem: &[char]) -> bool {
    let mut dot: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            dot <= stem.len(),
            forall|i: int| 0 <= i < dot ==> stem@[i] != '.',
        decreases stem.len() - dot,
    ))]
    while dot < stem.len() && stem[dot] != '.' {
        dot += 1;
    }
    proof! {
        lemma_first_dot_is(stem@, dot as int);
    }
    let head = &stem[..dot];
    let (lo, hi) = trim_bounds(head);
    let b = &head[lo..hi];
    proof! {
        assert(head@ == stem@.take(dot as int));
        assert(b@ == base(stem@));
    }
    is_device_base(b)
}

/// `stem`, or `_` and `stem` when it names a Windows device.
#[verus_spec(r =>
    ensures
        r@ == if device(stem@) {
            seq!['_'] + stem@
        } else {
            stem@
        },
)]
pub(crate) fn device_safe_chars(stem: &[char]) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    if is_device_chars(stem) {
        out.push('_');
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stem.len(),
            out@ == (if device(stem@) {
                seq!['_']
            } else {
                Seq::<char>::empty()
            }) + stem@.take(i as int),
        decreases stem.len() - i,
    ))]
    while i < stem.len() {
        proof! {
            assert(stem@.take(i as int + 1) =~= stem@.take(i as int).push(stem@[i as int]));
        }
        out.push(stem[i]);
        i += 1;
    }
    proof! {
        assert(stem@.take(stem.len() as int) =~= stem@);
    }
    out
}

/// The UTF-8 length of `c` ([`char::len_utf8`]).
#[verus_spec(r => ensures r == char_utf8_len(c))]
fn char_len(c: char) -> usize {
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

/// The end of the longest run of `s` from `lo` (to `hi` at most) whose UTF-8
/// length is at most `max`: a cut on a char boundary.
#[verus_spec(r =>
    requires
        lo <= hi <= s.len(),
    ensures
        lo <= r <= hi,
        utf8_len(s@.subrange(lo as int, r as int)) <= max,
        r < hi ==> utf8_len(s@.subrange(lo as int, r + 1)) > max,
)]
fn cap_end(s: &[char], lo: usize, hi: usize, max: usize) -> usize {
    let mut i = lo;
    let mut total: usize = 0;
    proof! {
        assert(s@.subrange(lo as int, lo as int) =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi <= s.len(),
            total == utf8_len(s@.subrange(lo as int, i as int)),
            total <= max,
        decreases hi - i,
    ))]
    while i < hi {
        let n = char_len(s[i]);
        proof! {
            let next = s@.subrange(lo as int, i + 1);
            assert(next.drop_last() =~= s@.subrange(lo as int, i as int));
            assert(next.last() == s@[i as int]);
        }
        if n > max - total {
            return i;
        }
        total += n;
        i += 1;
    }
    i
}

/// `slug`'s run of chars: each lower-case ASCII letter or digit of `name`, and one `-`
/// for each run of the others, trimmed of `-` at both ends.
#[expect(
    clippy::manual_range_contains,
    clippy::cast_possible_truncation,
    reason = "Verus reasons about the comparisons and the cast of a letter's code, not `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r.len() == 0 || is_slug(r@), r.len() <= name.len())]
pub(crate) fn slug_chars(name: &[char]) -> Vec<char> {
    let mut slug: Vec<char> = Vec::new();
    let mut dash = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= name.len(),
            slug.len() <= i,
            forall|j: int| 0 <= j < slug.len() ==> lower_alnum(#[trigger] slug@[j]) || slug@[j]
                == '-',
            forall|j: int|
                0 <= j < slug.len() - 1 ==> !(#[trigger] slug@[j] == '-' && slug@[j + 1] == '-'),
            dash ==> slug.len() > 0 && slug@[slug.len() - 1] == '-',
            !dash ==> slug.len() == 0 || slug@[slug.len() - 1] != '-',
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        let v = c as u32;
        if (48 <= v && v <= 57) || (97 <= v && v <= 122) {
            slug.push(c);
            dash = false;
        } else if 65 <= v && v <= 90 {
            slug.push((v + 32) as u8 as char);
            dash = false;
        } else if !dash {
            slug.push('-');
            dash = true;
        }
        i += 1;
    }
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= slug.len(), decreases slug.len() - lo))]
    while lo < slug.len() && slug[lo] == '-' {
        lo += 1;
    }
    let mut hi: usize = slug.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= slug.len(), decreases hi - lo))]
    while hi > lo && slug[hi - 1] == '-' {
        hi -= 1;
    }
    let mut out: Vec<char> = Vec::new();
    let mut k = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= slug.len(),
            out@ == slug@.subrange(lo as int, k as int),
        decreases hi - k,
    ))]
    while k < hi {
        proof! {
            assert(slug@.subrange(lo as int, k as int + 1) =~= slug@.subrange(
                lo as int,
                k as int,
            ).push(slug@[k as int]));
        }
        out.push(slug[k]);
        k += 1;
    }
    proof! {
        if lo < hi {
            assert(out@[0] == slug@[lo as int]);
            assert(out@[out.len() - 1] == slug@[hi as int - 1]);
            assert forall|j: int| 0 <= j < out.len() implies lower_alnum(#[trigger] out@[j])
                || out@[j] == '-' by {
                assert(out@[j] == slug@[lo as int + j]);
            }
            assert forall|j: int| 0 <= j < out.len() - 1 implies !(#[trigger] out@[j] == '-'
                && out@[j + 1] == '-') by {
                assert(out@[j] == slug@[lo as int + j] && out@[j + 1] == slug@[lo as int + j
                    + 1]);
            }
        }
    }
    out
}

/// What a stem keeps of a name under `slug`, `object` when nothing is left,
/// and `_` before a Windows device name.
#[verus_spec(r =>
    ensures
        exists|s: Seq<char>|
            (is_slug(s) || s == object_text()) && r@ == #[trigger] device_safe_spec(s),
        valid_stem(r@),
        !ends_with_spec(r@, debug_infix()),
        r.len() <= (if name.len() < 6 {
            7int
        } else {
            name.len() + 1
        }),
        utf8_len(r@) <= MAX_STEM_BYTES,
)]
pub(crate) fn slugify_chars(name: &[char]) -> Vec<char> {
    let mut body = slug_chars(name);
    if !body.is_empty() {
        // At most a byte fewer than the cap: `_` may go in front.
        let mut hi = cap_end(&body, 0, body.len(), MAX_STEM_BYTES - 1);
        proof_decl! { let ghost cap = hi; }
        proof! {
            // A slug is ASCII: its first char is one byte, under the cap.
            assert(hi > 0) by {
                let first = body@.subrange(0, 1);
                assert(first.drop_last() =~= Seq::<char>::empty());
                assert(first.last() == body@[0]);
                assert(lower_alnum(body@[0]));
                assert(utf8_len(first) == utf8_len(first.drop_last()) + char_utf8_len(
                    first.last(),
                ));
                assert(utf8_len(Seq::<char>::empty()) == 0);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= hi <= cap <= body.len(),
                body.len() > 0,
                is_slug(body@),
            decreases hi,
        ))]
        while hi > 0 && body[hi - 1] == '-' {
            hi -= 1;
        }
        proof_decl! { let ghost whole = body@; }
        proof! {
            lemma_subrange_bytes(whole, 0, hi as int, cap as int);
            assert(whole.subrange(0, hi as int) =~= whole.take(hi as int));
            let t = whole.take(hi as int);
            assert(t[t.len() - 1] == whole[hi - 1]);
            assert forall|i: int| 0 <= i < t.len() implies lower_alnum(#[trigger] t[i]) || t[i]
                == '-' by {
                assert(t[i] == whole[i]);
            }
            assert forall|i: int| 0 <= i < t.len() - 1 implies !(#[trigger] t[i] == '-' && t[i
                + 1] == '-') by {
                assert(t[i] == whole[i] && t[i + 1] == whole[i + 1]);
            }
            assert(is_slug(t));
        }
        body.truncate(hi);
    }
    let mut stem: Vec<char> = Vec::new();
    if body.is_empty() {
        stem.push('o');
        stem.push('b');
        stem.push('j');
        stem.push('e');
        stem.push('c');
        stem.push('t');
    } else {
        stem = body;
    }
    proof! {
        assert(stem@.len() > 0);
        // No `.` anywhere: a slug has none, and `object` has none.
        assert forall|i: int| 0 <= i < stem.len() implies !forbidden(#[trigger] stem@[i])
            && !control(stem@[i]) by {}
        assert(!ends_with_spec(stem@, debug_infix())) by {
            if stem@.len() >= 6 {
                assert(stem@.skip(stem@.len() - 6)[0] != '.');
            }
        }
        lemma_device_safe_valid(stem@);
        assert(is_slug(stem@) || stem@ == object_text()) by {
            if body.len() == 0 {
                assert(stem@ =~= object_text());
            }
        }
        assert(utf8_len(stem@) <= MAX_STEM_BYTES - 1) by {
            if body.len() == 0 {
                assert(stem@ =~= object_text());
                lemma_lengths_bounded(stem@);
                lemma_ascii_bytes(stem@);
            }
        }
    }
    let r = device_safe_chars(&stem);
    proof! {
        lemma_device_safe_bytes(stem@);
        let s = stem@;
        assert((is_slug(s) || s == object_text()) && r@ == device_safe_spec(s));
    }
    r
}

/// `.debug` ends `s[lo..hi]`.
#[verus_spec(r =>
    requires
        lo <= hi <= s.len(),
    ensures
        r == ends_with_spec(s@.subrange(lo as int, hi as int), debug_infix()),
        r ==> hi - lo >= 6,
)]
fn ends_debug(s: &[char], lo: usize, hi: usize) -> bool {
    if hi - lo < 6 {
        return false;
    }
    let r = s[hi - 6] == '.'
        && s[hi - 5] == 'd'
        && s[hi - 4] == 'e'
        && s[hi - 3] == 'b'
        && s[hi - 2] == 'u'
        && s[hi - 1] == 'g';
    proof! {
        let t = s@.subrange(lo as int, hi as int);
        assert(t.skip(t.len() - 6) =~= s@.subrange(hi as int - 6, hi as int));
        assert(r == (t.skip(t.len() - 6) == debug_infix())) by {
            if r {
                assert(s@.subrange(hi as int - 6, hi as int) =~= debug_infix());
            }
        }
    }
    r
}

/// The stem the `name` style asks for: the name less what a file name cannot hold,
/// the spaces and dots around it and a trailing `.debug`; `None` when nothing
/// is left.
#[verus_spec(r =>
    ensures
        r is Some ==> valid_stem(r->Some_0@),
        r is Some ==> !ends_with_spec(r->Some_0@, debug_infix()),
        r is Some ==> r->Some_0@.len() <= name.len() + 1,
        r is Some ==> utf8_len(r->Some_0@) <= MAX_STEM_BYTES,
)]
pub(crate) fn name_stem_chars(name: &[char]) -> Option<Vec<char>> {
    let mut cleaned: Vec<char> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= name.len(),
            cleaned.len() <= i,
            forall|j: int| 0 <= j < cleaned.len() ==> !forbidden(#[trigger] cleaned@[j])
                && !control(cleaned@[j]),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        if !is_forbidden(c) && !is_control(c) {
            cleaned.push(c);
        }
        i += 1;
    }
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= cleaned.len(),
        decreases cleaned.len() - lo,
    ))]
    while lo < cleaned.len() && (cleaned[lo] == ' ' || cleaned[lo] == '.') {
        lo += 1;
    }
    // At most a byte fewer than the cap: `_` may go in front. What the cut
    // leaves is trimmed below like the whole name.
    let mut hi: usize = cap_end(&cleaned, lo, cleaned.len(), MAX_STEM_BYTES - 1);
    proof_decl! { let ghost cap = hi; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= cap <= cleaned.len(),
        decreases hi - lo,
    ))]
    while hi > lo && (cleaned[hi - 1] == ' ' || cleaned[hi - 1] == '.') {
        hi -= 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= cap <= cleaned.len(),
            lo == cleaned.len() || (cleaned@[lo as int] != ' ' && cleaned@[lo as int] != '.'),
            hi == lo || (cleaned@[hi as int - 1] != ' ' && cleaned@[hi as int - 1] != '.'),
        decreases hi,
    ))]
    while ends_debug(&cleaned, lo, hi) {
        hi -= 6;
        proof_decl! { let ghost hi0 = hi; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= hi <= hi0,
                hi0 <= cap <= cleaned.len(),
            decreases hi - lo,
        ))]
        while hi > lo && (cleaned[hi - 1] == ' ' || cleaned[hi - 1] == '.') {
            hi -= 1;
        }
    }
    if hi == lo {
        return None;
    }
    let mut stem: Vec<char> = Vec::new();
    let mut k = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= cleaned.len(),
            stem@ == cleaned@.subrange(lo as int, k as int),
        decreases hi - k,
    ))]
    while k < hi {
        proof! {
            assert(cleaned@.subrange(lo as int, k as int + 1) =~= cleaned@.subrange(
                lo as int,
                k as int,
            ).push(cleaned@[k as int]));
        }
        stem.push(cleaned[k]);
        k += 1;
    }
    proof! {
        assert(stem.len() > 0);
        assert(stem@[0] == cleaned@[lo as int]);
        assert(stem@[stem.len() - 1] == cleaned@[hi as int - 1]);
        assert forall|j: int| 0 <= j < stem.len() implies !forbidden(#[trigger] stem@[j])
            && !control(stem@[j]) by {
            assert(stem@[j] == cleaned@[lo as int + j]);
        }
        lemma_device_safe_valid(stem@);
        lemma_subrange_bytes(cleaned@, lo as int, hi as int, cap as int);
        lemma_device_safe_bytes(stem@);
    }
    Some(device_safe_chars(&stem))
}

/// The length of suffix `k` (`.debug.yaml`, `.debug.yml`, `.yaml`, `.yml`).
#[verus_spec(r => requires k < 4, ensures r == suffix_spec(k as int).len())]
fn suffix_len(k: usize) -> usize {
    if k == 0 {
        11
    } else if k == 1 {
        10
    } else if k == 2 {
        5
    } else {
        4
    }
}

/// Char `j` of suffix `k`.
#[verus_spec(c =>
    requires
        k < 4,
        j < suffix_spec(k as int).len(),
    ensures
        c == suffix_spec(k as int)[j as int],
)]
fn suffix_char(k: usize, j: usize) -> char {
    if k == 0 {
        let s: [char; 11] = ['.', 'd', 'e', 'b', 'u', 'g', '.', 'y', 'a', 'm', 'l'];
        s[j]
    } else if k == 1 {
        let s: [char; 10] = ['.', 'd', 'e', 'b', 'u', 'g', '.', 'y', 'm', 'l'];
        s[j]
    } else if k == 2 {
        let s: [char; 5] = ['.', 'y', 'a', 'm', 'l'];
        s[j]
    } else {
        let s: [char; 4] = ['.', 'y', 'm', 'l'];
        s[j]
    }
}

/// `name` ends with suffix `k`.
#[verus_spec(r => requires k < 4, ensures r == ends_with_spec(name@, suffix_spec(k as int)))]
fn ends_with_suffix(name: &[char], k: usize) -> bool {
    let n = suffix_len(k);
    if name.len() < n {
        return false;
    }
    let off = name.len() - n;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k < 4,
            j <= n,
            n == suffix_spec(k as int).len(),
            off + n == name.len(),
            forall|i: int| 0 <= i < j ==> name@[off as int + i] == suffix_spec(k as int)[i],
        decreases n - j,
    ))]
    while j < n {
        if name[off + j] != suffix_char(k, j) {
            proof! {
                assert(name@.skip(off as int)[j as int] != suffix_spec(k as int)[j as int]);
            }
            return false;
        }
        j += 1;
    }
    proof! {
        assert(name@.skip(off as int) =~= suffix_spec(k as int));
    }
    true
}

/// The first object suffix `name` ends with, in the order `split_object_name`
/// tries them: the stem's length and the suffix's index.
#[verus_spec(r =>
    ensures
        r is None <==> first_suffix(name@, 0) is None,
        r is Some ==> first_suffix(name@, 0) == Some(r->Some_0.1 as int),
        r is Some ==> r->Some_0.1 < 4,
        r is Some ==> r->Some_0.0 + suffix_spec(r->Some_0.1 as int).len() == name.len(),
)]
pub(crate) fn split_suffix(name: &[char]) -> Option<(usize, usize)> {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= 4,
            first_suffix(name@, 0) == first_suffix(name@, k as int),
        decreases 4 - k,
    ))]
    while k < 4 {
        if ends_with_suffix(name, k) {
            return Some((name.len() - suffix_len(k), k));
        }
        k += 1;
    }
    None
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// ---- The specs: what a stem may hold, in terms of chars. ----

/// What a file name cannot hold on Windows or Unix.
pub open spec fn forbidden(c: char) -> bool {
    c == '>' || c == '<' || c == ':' || c == '"' || c == '\\' || c == '/' || c == '|' || c == '?'
        || c == '*'
}

/// The control characters a stem drops: `U+0000` to `U+001F`, and `U+007F`.
pub open spec fn control(c: char) -> bool {
    (c as u32) <= 0x1f || (c as u32) == 0x7f
}

/// An ASCII letter or digit, lower case: what `slug` keeps.
pub open spec fn lower_alnum(c: char) -> bool {
    (48 <= (c as u32) <= 57) || (97 <= (c as u32) <= 122)
}

/// Rust's `char::is_whitespace`: Unicode's `White_Space` property.
pub open spec fn white_space(c: char) -> bool {
    let v = c as u32;
    (9 <= v <= 13) || v == 0x20 || v == 0x85 || v == 0xa0 || v == 0x1680 || (0x2000 <= v
        <= 0x200a) || v == 0x2028 || v == 0x2029 || v == 0x202f || v == 0x205f || v == 0x3000
}

/// `c` in ASCII upper case, as a code: `to_ascii_uppercase`.
pub open spec fn upper(c: char) -> u32 {
    if 97 <= (c as u32) <= 122 {
        ((c as u32) - 32) as u32
    } else {
        c as u32
    }
}

/// `s` is `[a-z0-9]+(-[a-z0-9]+)*`: what `slugify` keeps of a name.
pub open spec fn is_slug(s: Seq<char>) -> bool {
    &&& s.len() > 0
    &&& forall|i: int| 0 <= i < s.len() ==> lower_alnum(#[trigger] s[i]) || s[i] == '-'
    &&& s[0] != '-'
    &&& s[s.len() - 1] != '-'
    &&& forall|i: int| 0 <= i < s.len() - 1 ==> !(#[trigger] s[i] == '-' && s[i + 1] == '-')
}

/// `s` without its leading white space.
pub open spec fn trim_start(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && white_space(s[0]) {
        trim_start(s.skip(1))
    } else {
        s
    }
}

/// `s` without its trailing white space.
pub open spec fn trim_end(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && white_space(s[s.len() - 1]) {
        trim_end(s.drop_last())
    } else {
        s
    }
}

/// The index of the first `.` of `s`, or its length.
pub open spec fn first_dot(s: Seq<char>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s[0] == '.' {
        0
    } else {
        1 + first_dot(s.skip(1))
    }
}

/// A stem's base: up to the first `.`, trimmed of white space.
pub open spec fn base(stem: Seq<char>) -> Seq<char> {
    trim_end(trim_start(stem.take(first_dot(stem))))
}

/// `b` in ASCII upper case is the ASCII text `lit`.
pub open spec fn upper_is(b: Seq<char>, lit: Seq<u8>) -> bool {
    b.len() == lit.len() && forall|i: int| 0 <= i < b.len() ==> upper(#[trigger] b[i]) == lit[i] as u32
}

/// A digit Windows reserves after `COM` and `LPT`: `0`-`9` and `¹` `²` `³`.
pub open spec fn device_digit(c: char) -> bool {
    (48 <= (c as u32) <= 57) || (c as u32) == 0xb9 || (c as u32) == 0xb2 || (c as u32) == 0xb3
}

/// Windows takes the base `b` of a stem for a device.
pub open spec fn device_base(b: Seq<char>) -> bool {
    upper_is(b, seq![67u8, 79u8, 78u8])
        || upper_is(b, seq![80u8, 82u8, 78u8])
        || upper_is(b, seq![65u8, 85u8, 88u8])
        || upper_is(b, seq![78u8, 85u8, 76u8])
        || upper_is(b, seq![67u8, 79u8, 78u8, 73u8, 78u8, 36u8])
        || upper_is(b, seq![67u8, 79u8, 78u8, 79u8, 85u8, 84u8, 36u8])
        || (b.len() == 4 && (upper_is(b.take(3), seq![67u8, 79u8, 77u8]) || upper_is(
        b.take(3),
        seq![76u8, 80u8, 84u8],
    )) && device_digit(b[3]))
}

/// Windows takes `stem` for a device, not a file ([`is_windows_device`]).
pub open spec fn device(stem: Seq<char>) -> bool {
    device_base(base(stem))
}

/// `stem`, or `_` and `stem` when it names a Windows device
/// (`device_safe`).
pub open spec fn device_safe_spec(stem: Seq<char>) -> Seq<char> {
    if device(stem) {
        seq!['_'] + stem
    } else {
        stem
    }
}

/// A stem a file can be named: not empty, no forbidden or control character,
/// neither starting nor ending with a space or a dot, and not a Windows
/// device.
pub open spec fn valid_stem(s: Seq<char>) -> bool {
    &&& s.len() > 0
    &&& forall|i: int| 0 <= i < s.len() ==> !forbidden(#[trigger] s[i]) && !control(s[i])
    &&& s[0] != ' ' && s[0] != '.'
    &&& s[s.len() - 1] != ' ' && s[s.len() - 1] != '.'
    &&& !device(s)
}

/// The text `object`.
pub open spec fn object_text() -> Seq<char> {
    seq!['o', 'b', 'j', 'e', 'c', 't']
}

/// `.debug`.
pub open spec fn debug_infix() -> Seq<char> {
    seq!['.', 'd', 'e', 'b', 'u', 'g']
}

/// An object file's suffixes, in the order `split_object_name` tries them:
/// the debug ones first.
pub open spec fn suffix_spec(i: int) -> Seq<char> {
    if i == 0 {
        seq!['.', 'd', 'e', 'b', 'u', 'g', '.', 'y', 'a', 'm', 'l']
    } else if i == 1 {
        seq!['.', 'd', 'e', 'b', 'u', 'g', '.', 'y', 'm', 'l']
    } else if i == 2 {
        seq!['.', 'y', 'a', 'm', 'l']
    } else {
        seq!['.', 'y', 'm', 'l']
    }
}

/// `s` ends with `suffix`.
pub open spec fn ends_with_spec(s: Seq<char>, suffix: Seq<char>) -> bool {
    s.len() >= suffix.len() && s.skip(s.len() - suffix.len()) == suffix
}

/// The first of the four suffixes `name` ends with, from index `from`.
pub open spec fn first_suffix(name: Seq<char>, from: int) -> Option<int>
    decreases 4 - from,
{
    if from >= 4 {
        None
    } else if ends_with_spec(name, suffix_spec(from)) {
        Some(from)
    } else {
        first_suffix(name, from + 1)
    }
}

// ---- Lemmas. ----

/// Trimming never leaves a leading white space, and what it leaves is a
/// suffix of the text.
proof fn lemma_trim_start_shape(s: Seq<char>)
    ensures
        trim_start(s).len() <= s.len(),
        trim_start(s).len() == 0 || !white_space(trim_start(s)[0]),
        trim_start(s) == s.skip(s.len() - trim_start(s).len()),
    decreases s.len(),
{
    if s.len() > 0 && white_space(s[0]) {
        lemma_trim_start_shape(s.skip(1));
        assert(s.skip(1).skip(s.skip(1).len() - trim_start(s.skip(1)).len()) =~= s.skip(
            s.len() - trim_start(s).len(),
        ));
    } else {
        assert(s.skip(0) =~= s);
    }
}

/// Trimming the end leaves a prefix without a trailing white space.
proof fn lemma_trim_end_shape(s: Seq<char>)
    ensures
        trim_end(s).len() <= s.len(),
        trim_end(s).len() == 0 || !white_space(trim_end(s).last()),
        trim_end(s) == s.take(trim_end(s).len() as int),
    decreases s.len(),
{
    if s.len() > 0 && white_space(s[s.len() - 1]) {
        lemma_trim_end_shape(s.drop_last());
        assert(s.drop_last().take(trim_end(s.drop_last()).len() as int) =~= s.take(
            trim_end(s).len() as int,
        ));
    } else {
        assert(s.take(s.len() as int) =~= s);
    }
}

/// `first_dot` is within the text.
proof fn lemma_first_dot_bounds(p: Seq<char>)
    ensures
        0 <= first_dot(p) <= p.len(),
    decreases p.len(),
{
    if p.len() > 0 && p[0] != '.' {
        lemma_first_dot_bounds(p.skip(1));
    }
}

/// `b` is not `lit` in upper case when their first chars differ.
proof fn lemma_first_char_differs(b: Seq<char>, lit: Seq<u8>)
    requires
        b.len() > 0,
        lit.len() > 0,
        upper(b[0]) != lit[0] as u32,
    ensures
        !upper_is(b, lit),
{
    if b.len() == lit.len() {
        assert(upper(b[0]) == lit[0] as u32 || !upper_is(b, lit));
    }
}

/// `_` and a stem is not a device: its base starts with the `_`, which is not
/// white space, not a `.`, and not the first letter of any device name.
proof fn lemma_underscore_not_device(s: Seq<char>)
    ensures
        !device(seq!['_'] + s),
{
    let t = seq!['_'] + s;
    assert(t[0] == '_');
    lemma_first_dot_bounds(t);
    let d = first_dot(t);
    assert(d >= 1) by {
        assert(t[0] != '.');
        assert(first_dot(t) == 1 + first_dot(t.skip(1)));
        lemma_first_dot_bounds(t.skip(1));
    }
    let head = t.take(d);
    assert(head.len() == d);
    assert(head[0] == '_');
    assert(!white_space('_'));
    assert(trim_start(head) == head);
    lemma_trim_end_all(head);
    lemma_trim_end_shape(head);
    let b = base(t);
    assert(b.len() >= 1);
    assert(b[0] == head[0]) by {
        assert(b == head.take(b.len() as int));
    }
    assert(b[0] == '_');
    assert(upper('_') == 95);
    lemma_first_char_differs(b, seq![67u8, 79u8, 78u8]);
    lemma_first_char_differs(b, seq![80u8, 82u8, 78u8]);
    lemma_first_char_differs(b, seq![65u8, 85u8, 88u8]);
    lemma_first_char_differs(b, seq![78u8, 85u8, 76u8]);
    lemma_first_char_differs(b, seq![67u8, 79u8, 78u8, 73u8, 78u8, 36u8]);
    lemma_first_char_differs(b, seq![67u8, 79u8, 78u8, 79u8, 85u8, 84u8, 36u8]);
    if b.len() == 4 {
        assert(b.take(3)[0] == '_');
        lemma_first_char_differs(b.take(3), seq![67u8, 79u8, 77u8]);
        lemma_first_char_differs(b.take(3), seq![76u8, 80u8, 84u8]);
    }
}

/// A text with a non-white-space first char does not trim to nothing.
proof fn lemma_trim_end_all(s: Seq<char>)
    requires
        s.len() > 0,
        !white_space(s[0]),
    ensures
        trim_end(s).len() >= 1,
    decreases s.len(),
{
    if s.len() > 1 && white_space(s[s.len() - 1]) {
        lemma_trim_end_all(s.drop_last());
    }
}

/// The index of the first `.` of `s`, or its length, found by scanning.
proof fn lemma_first_dot_is(s: Seq<char>, d: int)
    requires
        0 <= d <= s.len(),
        forall|i: int| 0 <= i < d ==> s[i] != '.',
        d == s.len() || s[d] == '.',
    ensures
        first_dot(s) == d,
    decreases s.len(),
{
    if s.len() > 0 && d > 0 {
        assert(s[0] != '.');
        let t = s.skip(1);
        assert forall|i: int| 0 <= i < d - 1 implies t[i] != '.' by {
            assert(t[i] == s[i + 1]);
        }
        lemma_first_dot_is(t, d - 1);
    }
}

/// A stem every char of which a file name may hold, neither starting nor
/// ending with a space or a dot, is a valid stem once `device_safe` has run;
/// so is one that does not end with `.debug`.
proof fn lemma_device_safe_valid(s: Seq<char>)
    requires
        s.len() > 0,
        forall|i: int| 0 <= i < s.len() ==> !forbidden(#[trigger] s[i]) && !control(s[i]),
        s[0] != ' ' && s[0] != '.',
        s[s.len() - 1] != ' ' && s[s.len() - 1] != '.',
        !ends_with_spec(s, debug_infix()),
    ensures
        valid_stem(if device(s) {
            seq!['_'] + s
        } else {
            s
        }),
        !ends_with_spec(
            if device(s) {
                seq!['_'] + s
            } else {
                s
            },
            debug_infix(),
        ),
{
    if device(s) {
        let t = seq!['_'] + s;
        lemma_underscore_not_device(s);
        assert forall|i: int| 0 <= i < t.len() implies !forbidden(#[trigger] t[i]) && !control(
            t[i],
        ) by {
            if i > 0 {
                assert(t[i] == s[i - 1]);
            }
        }
        assert(t[t.len() - 1] == s[s.len() - 1]);
        assert(!ends_with_spec(t, debug_infix())) by {
            if t.len() >= 6 {
                if s.len() >= 6 {
                    assert(t.skip(t.len() - 6) =~= s.skip(s.len() - 6));
                } else {
                    // `_` and five chars: the whole of `t`, which starts with `_`.
                    assert(t.skip(t.len() - 6)[0] == '_');
                }
            }
        }
    }
}

/// A run of `s` no longer than `t`'s, `t` starting where it does, is no
/// longer in bytes either.
proof fn lemma_subrange_bytes(s: Seq<char>, lo: int, a: int, b: int)
    requires
        0 <= lo <= a <= b <= s.len(),
    ensures
        utf8_len(s.subrange(lo, a)) <= utf8_len(s.subrange(lo, b)),
{
    let t = s.subrange(lo, b);
    lemma_prefix_monotonic(t, a - lo, b - lo);
    assert(t.take(a - lo) =~= s.subrange(lo, a));
    assert(t.take(b - lo) =~= t);
}

/// `_` and `s` is one byte longer than `s`.
proof fn lemma_device_safe_bytes(s: Seq<char>)
    ensures
        utf8_len(device_safe_spec(s)) <= utf8_len(s) + 1,
{
    if device(s) {
        lemma_utf8_len_concat(seq!['_'], s);
        assert(seq!['_'].drop_last() =~= Seq::<char>::empty());
        assert(utf8_len(seq!['_']) == utf8_len(seq!['_'].drop_last()) + char_utf8_len('_'));
        assert(utf8_len(Seq::<char>::empty()) == 0);
    }
}

/// ASCII text is a byte a char.
proof fn lemma_ascii_bytes(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 0x80,
    ensures
        utf8_len(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ascii_bytes(s.drop_last());
        assert(s.last() as u32 == s[s.len() - 1] as u32);
    }
}

/// The third char from the end of suffix `k`: `a` for the `yaml` ones, `y`
/// for the `yml` ones.
proof fn lemma_third_from_last(k: int)
    requires
        0 <= k < 4,
    ensures
        suffix_spec(k).len() >= 4,
        suffix_spec(k)[suffix_spec(k).len() - 3] == (if k == 0 || k == 2 {
            'a'
        } else {
            'y'
        }),
{
}

/// `stem` and suffix `k`, when suffix `j` ends it and the two suffixes have
/// the same third char from the end (`.debug.yaml` and `.yaml`, `.debug.yml`
/// and `.yml`), `stem` ends with `.debug`.
proof fn lemma_debug_suffix_ends_stem(stem: Seq<char>, j: int, k: int)
    requires
        (j == 0 && k == 2) || (j == 1 && k == 3),
        ends_with_spec(stem + suffix_spec(k), suffix_spec(j)),
    ensures
        ends_with_spec(stem, debug_infix()),
{
    let name = stem + suffix_spec(k);
    let sj = suffix_spec(j);
    let sk = suffix_spec(k);
    assert(sj.len() == 6 + sk.len());
    assert(name.len() == stem.len() + sk.len());
    assert(stem.len() >= 6);
    assert forall|i: int| 0 <= i < 6 implies stem.skip(stem.len() - 6)[i] == debug_infix()[i] by {
        assert(stem.skip(stem.len() - 6)[i] == stem[stem.len() - 6 + i]);
        assert(name[stem.len() - 6 + i] == stem[stem.len() - 6 + i]);
        assert(name.skip(name.len() - sj.len())[i] == name[name.len() - sj.len() + i]);
        assert(name.skip(name.len() - sj.len())[i] == sj[i]);
        assert(sj[i] == debug_infix()[i]);
    }
    assert(stem.skip(stem.len() - 6) =~= debug_infix());
}

/// An object name that is a stem and a suffix splits into that stem and
/// that suffix, when the stem does not end with `.debug`, which is what
/// `slugify` and `expected_stem` never leave: the suffix round-trips.
pub proof fn lemma_split_roundtrip(stem: Seq<char>, k: int)
    requires
        0 <= k < 4,
        !ends_with_spec(stem, debug_infix()),
    ensures
        first_suffix(stem + suffix_spec(k), 0) == Some(k),
{
    let name = stem + suffix_spec(k);
    let sk = suffix_spec(k);
    assert(name.skip(name.len() - sk.len()) =~= sk);
    assert(ends_with_spec(name, sk));
    lemma_third_from_last(k);
    // Each earlier suffix `j` is not the end of the name.
    assert forall|j: int| 0 <= j < k implies !ends_with_spec(name, #[trigger] suffix_spec(j)) by {
        lemma_third_from_last(j);
        let sj = suffix_spec(j);
        if ends_with_spec(name, sj) {
            assert(name.len() == stem.len() + sk.len());
            assert(name.skip(name.len() - sj.len())[sj.len() - 3] == name[name.len() - 3]);
            assert(name[name.len() - 3] == sk[sk.len() - 3]);
            assert(name.skip(name.len() - sj.len())[sj.len() - 3] == sj[sj.len() - 3]);
            // The same third char: the only pairs are `.debug` ones.
            lemma_debug_suffix_ends_stem(stem, j, k);
        }
    }
    // The first suffix the name ends with is `k`: the search passes
    // `0..k` and stops at `k`.
    assert(first_suffix(name, k) == Some(k));
    assert forall|j: int| 0 <= j <= k implies first_suffix(name, j) == Some(k) by {
        lemma_first_suffix_from(name, j, k);
    }
}

/// The search from `j` finds `k`, when no suffix from `j` below `k` ends the
/// name and `k` does.
proof fn lemma_first_suffix_from(name: Seq<char>, j: int, k: int)
    requires
        0 <= j <= k < 4,
        forall|i: int| j <= i < k ==> !ends_with_spec(name, #[trigger] suffix_spec(i)),
        ends_with_spec(name, suffix_spec(k)),
    ensures
        first_suffix(name, j) == Some(k),
    decreases k - j,
{
    if j < k {
        lemma_first_suffix_from(name, j + 1, k);
    }
}

} // verus!

/// The text of object suffix `index`, as `split_suffix` numbers them.
fn suffix_text(index: usize) -> &'static str {
    match index {
        0 => DEBUG_SUFFIXES[0],
        1 => DEBUG_SUFFIXES[1],
        2 => OBJECT_SUFFIXES[0],
        _ => OBJECT_SUFFIXES[1],
    }
}

/// What a stem keeps of a name under `slug`: ASCII letters and digits, every
/// other run as one `-`, lower case; `object` when nothing is left.
pub fn slugify(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    slugify_chars(&chars).into_iter().collect()
}

/// Whether Windows takes `stem` for a device, not a file: its base (up to
/// the first `.`, trimmed of spaces) is `CON`, `PRN`, `AUX`, `NUL`,
/// `CONIN$`, `CONOUT$`, or `COM` or `LPT` and one digit (`0`-`9`, or the
/// superscripts `¹` `²` `³` Windows also reserves), in any case. `con.yaml`
/// or `con.md` cannot be made there, nor checked out. `COM0` and `LPT0` are
/// on Microsoft's list though older Windows accepts them: a `_` costs
/// nothing.
pub fn is_windows_device(stem: &str) -> bool {
    let chars: Vec<char> = stem.chars().collect();
    is_device_chars(&chars)
}

/// `stem`, or `_` and `stem` when it names a Windows device
/// ([`is_windows_device`]): every file name opentide derives from an
/// object's name goes through it (`new`, `generate docs`, the importers).
pub fn device_safe(stem: &str) -> String {
    let chars: Vec<char> = stem.chars().collect();
    device_safe_chars(&chars).into_iter().collect()
}

/// The stem `style` asks for an object called `name`: `slug` is
/// [`slugify`]; `name` is the name less what a file name cannot hold,
/// control characters, the spaces and dots around it (Windows drops a
/// trailing one, a leading dot hides the file) and a trailing `.debug`
/// (which would make the file debug output). `None` for `none`, or when
/// nothing of the name is left.
pub fn expected_stem(name: &str, style: &str) -> Option<String> {
    match style {
        "none" => None,
        "slug" => Some(slugify(name)),
        _ => {
            let chars: Vec<char> = name.chars().collect();
            name_stem_chars(&chars).map(|stem| stem.into_iter().collect())
        }
    }
}

/// An object file name split into the stem its name names and the suffix
/// it keeps: `x.debug.yaml` is `("x", ".debug.yaml")`, so a rename keeps a
/// debug file a debug file.
pub fn split_object_name(name: &str) -> (String, String) {
    let chars: Vec<char> = name.chars().collect();
    if let Some((stem_len, suffix)) = split_suffix(&chars) {
        let stem: String = chars.iter().take(stem_len).collect();
        return (stem, suffix_text(suffix).to_owned());
    }
    let path = Path::new(name);
    (
        path.file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default(),
        path.extension()
            .map(|ext| format!(".{}", ext.to_string_lossy()))
            .unwrap_or_default(),
    )
}

fn name_of(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// The stem of the object file `path`, without its `.debug` infix.
pub fn object_stem(path: &Path) -> String {
    split_object_name(&name_of(path)).0
}

/// `path` renamed to `stem`, keeping its suffix (`.debug.yaml` included).
pub fn with_object_stem(path: &Path, stem: &str) -> PathBuf {
    let (_, suffix) = split_object_name(&name_of(path));
    path.with_file_name(format!("{stem}{suffix}"))
}

/// Whether `path` is debug output.
pub(super) fn is_debug_path(path: &Path) -> bool {
    let name = name_of(path);
    DEBUG_SUFFIXES.iter().any(|suffix| name.ends_with(suffix))
}

/// The convention of objects of `kind` (`threats`, `objectives`, `rules`).
pub(super) fn for_kind<'c>(config: &'c FilenameConfig, kind: Option<&str>) -> &'c FilenameConfig {
    kind.and_then(|kind| {
        config
            .kinds
            .iter()
            .find(|(name, _)| name == kind)
            .map(|(_, own)| own)
    })
    .unwrap_or(config)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    /// The functions as they were written on `str` before their cores became
    /// the proved kernels over chars: the cross-check that the move kept the
    /// behaviour.
    mod reference {
        use super::{DEBUG_SUFFIXES, OBJECT_SUFFIXES};

        const FORBIDDEN: [char; 9] = ['>', '<', ':', '"', '\\', '/', '|', '?', '*'];

        pub(super) fn slugify(name: &str) -> String {
            let mut slug = String::with_capacity(name.len());
            let mut dash = false;
            for c in name.trim().chars() {
                if c.is_ascii_alphanumeric() {
                    slug.push(c.to_ascii_lowercase());
                    dash = false;
                } else if !dash {
                    slug.push('-');
                    dash = true;
                }
            }
            let slug = slug.trim_matches('-');
            if slug.is_empty() {
                "object".to_owned()
            } else {
                device_safe(slug)
            }
        }

        pub(super) fn is_windows_device(stem: &str) -> bool {
            let base = stem.split('.').next().unwrap_or_default().trim();
            let upper = base.to_ascii_uppercase();
            matches!(
                upper.as_str(),
                "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
            ) || upper
                .strip_prefix("COM")
                .or_else(|| upper.strip_prefix("LPT"))
                .is_some_and(|digit| {
                    let mut chars = digit.chars();
                    matches!(
                        (chars.next(), chars.next()),
                        (Some('0'..='9' | '\u{b9}' | '\u{b2}' | '\u{b3}'), None)
                    )
                })
        }

        pub(super) fn device_safe(stem: &str) -> String {
            if is_windows_device(stem) {
                format!("_{stem}")
            } else {
                stem.to_owned()
            }
        }

        pub(super) fn expected_stem(name: &str, style: &str) -> Option<String> {
            match style {
                "none" => None,
                "slug" => Some(slugify(name)),
                _ => {
                    let cleaned: String = name
                        .chars()
                        .filter(|c| {
                            !FORBIDDEN.contains(c) && !matches!(*c, '\u{0}'..='\u{1f}' | '\u{7f}')
                        })
                        .collect();
                    let mut stem = cleaned.trim_matches([' ', '.']);
                    while let Some(rest) = stem.strip_suffix(".debug") {
                        stem = rest.trim_matches([' ', '.']);
                    }
                    (!stem.is_empty()).then(|| device_safe(stem))
                }
            }
        }

        pub(super) fn split_suffix(name: &str) -> Option<(String, String)> {
            for suffix in DEBUG_SUFFIXES.iter().chain(&OBJECT_SUFFIXES) {
                if let Some(stem) = name.strip_suffix(suffix) {
                    return Some((stem.to_owned(), (*suffix).to_owned()));
                }
            }
            None
        }
    }

    /// Names that reach the corners: white space of every kind, the device
    /// names in every case, dots, the forbidden and control characters.
    fn corner_names() -> impl Strategy<Value = String> {
        let parts = prop::sample::select(vec![
            "con",
            "CON",
            "Nul",
            "aux",
            "prn",
            "com1",
            "LPT\u{b2}",
            "com",
            "conin$",
            "conout$",
            ".",
            "..",
            ".debug",
            ".debug.yaml",
            ".yaml",
            ".yml",
            " ",
            "\t",
            "\u{a0}",
            "\u{3000}",
            "\u{85}",
            "\u{2028}",
            "\u{200b}",
            "a",
            "Z",
            "9",
            "-",
            "_",
            "\u{7f}",
            "\u{1}",
            "?",
            "*",
            ":",
            "/",
            "\\",
            "é",
            "😀",
            "\u{b9}",
        ]);
        prop::collection::vec(parts, 0..8).prop_map(|parts| parts.concat())
    }

    proptest! {
        #[test]
        fn the_kernels_keep_what_the_str_functions_did(
            random in ".{0,24}",
            corner in corner_names(),
        ) {
            for name in [random, corner] {
                prop_assert_eq!(slugify(&name), reference::slugify(&name));
                prop_assert_eq!(is_windows_device(&name), reference::is_windows_device(&name));
                prop_assert_eq!(device_safe(&name), reference::device_safe(&name));
                for style in ["none", "slug", "name"] {
                    prop_assert_eq!(
                        expected_stem(&name, style),
                        reference::expected_stem(&name, style)
                    );
                }
                if let Some((stem, suffix)) = reference::split_suffix(&name) {
                    prop_assert_eq!(split_object_name(&name), (stem, suffix));
                }
            }
        }

        /// What the proof says of every name, checked on these: a stem never
        /// holds a forbidden or control character, never starts or ends
        /// with a space or dot, and is never a Windows device; `slugify` is
        /// `[a-z0-9]+(-[a-z0-9]+)*` (a `_` before a device name); the
        /// suffix round-trips; the length is bounded.
        #[test]
        fn a_stem_is_a_file_name(name in corner_names()) {
            let forbidden = |c: char| {
                "><:\"\\/|?*".contains(c) || c.is_ascii_control()
            };
            let slug = slugify(&name);
            let body = slug.strip_prefix('_').unwrap_or(&slug);
            prop_assert!(
                body == "object"
                    || regex::Regex::new("^[a-z0-9]+(-[a-z0-9]+)*$").unwrap().is_match(body),
                "{slug:?}"
            );
            prop_assert!(slug.chars().count() <= name.chars().count().max(6) + 1);
            let mut stems = vec![slug];
            stems.extend(expected_stem(&name, "name"));
            for stem in stems {
                prop_assert!(!stem.chars().any(forbidden), "{stem:?}");
                prop_assert!(!stem.starts_with([' ', '.']) && !stem.ends_with([' ', '.']));
                prop_assert!(!is_windows_device(&stem), "{stem:?}");
                for suffix in DEBUG_SUFFIXES.iter().chain(&OBJECT_SUFFIXES) {
                    prop_assert_eq!(
                        split_object_name(&format!("{stem}{suffix}")),
                        (stem.clone(), (*suffix).to_owned())
                    );
                }
            }
        }
    }

    /// The kernel's suffix table is the one discovery uses, in the order
    /// `split_object_name` has always tried them.
    #[test]
    fn the_suffix_table_is_the_discovery_one() {
        let table: Vec<&str> = (0..4).map(suffix_text).collect();
        let expected: Vec<&str> = DEBUG_SUFFIXES
            .iter()
            .chain(&OBJECT_SUFFIXES)
            .copied()
            .collect();
        assert_eq!(table, expected);
    }

    /// The kernel's white space is `char::is_whitespace`, and its upper case
    /// is `to_ascii_uppercase`, for every char.
    #[test]
    fn white_space_and_case_are_rusts() {
        for c in '\0'..=char::MAX {
            assert_eq!(is_white_space(c), c.is_whitespace(), "{c:?}");
            assert_eq!(to_upper(c), u32::from(c.to_ascii_uppercase()), "{c:?}");
            assert_eq!(
                is_forbidden(c) || is_control(c),
                "><:\"\\/|?*".contains(c) || matches!(c, '\u{0}'..='\u{1f}' | '\u{7f}'),
                "{c:?}"
            );
        }
    }

    #[test]
    fn a_slug_keeps_ascii_letters_and_digits() {
        assert_eq!(slugify("Sentinel KQL Rule"), "sentinel-kql-rule");
        assert_eq!(slugify("  --Été 2026!--  "), "t-2026");
        assert_eq!(slugify("!!!"), "object");
        assert_eq!(slugify("a__b"), "a-b");
    }

    #[test]
    fn a_stem_and_its_longest_suffix_fit_a_file_name() {
        // #2651: a name of any length gives a stem a filesystem accepts with
        // `.debug.yaml` after it: at most 255 bytes, cut on a char boundary.
        let fits = |stem: &str| stem.len() + ".debug.yaml".len() <= 255;
        let long = "a".repeat(300);
        let wide = "é".repeat(200);
        for name in [
            &long,
            &wide,
            &format!("CON.{long}"),
            &format!("{wide} {long}"),
        ] {
            let slug = slugify(name);
            assert!(fits(&slug), "{} bytes", slug.len());
            let stem = expected_stem(name, "name").unwrap();
            assert!(fits(&stem), "{} bytes", stem.len());
        }
        assert_eq!(slugify(&long), "a".repeat(MAX_STEM_BYTES - 1));
        assert_eq!(slugify(&format!("CON.{long}")).len(), MAX_STEM_BYTES - 1);
        assert!(slugify(&format!("CON.{long}")).starts_with("con-a"));
        assert_eq!(
            expected_stem(&wide, "name").unwrap(),
            "é".repeat((MAX_STEM_BYTES - 1) / 2)
        );
        // The cut is trimmed again: no trailing space, dot, dash or `.debug`.
        let spaced = format!("{} {}", "a".repeat(MAX_STEM_BYTES - 2), "b".repeat(9));
        assert_eq!(
            expected_stem(&spaced, "name").unwrap(),
            "a".repeat(MAX_STEM_BYTES - 2)
        );
        assert_eq!(slugify(&spaced), "a".repeat(MAX_STEM_BYTES - 2));
        let debug = format!("{}.debug{}", "a".repeat(MAX_STEM_BYTES - 7), "b".repeat(9));
        assert_eq!(
            expected_stem(&debug, "name").unwrap(),
            "a".repeat(MAX_STEM_BYTES - 7)
        );
        // `CON` and a long tail: still a device, so `_` goes in front.
        assert!(
            expected_stem(&format!("CON.{long}"), "name")
                .unwrap()
                .starts_with("_CON.")
        );
    }

    #[test]
    fn a_name_stem_drops_what_a_file_name_cannot_hold() {
        assert_eq!(expected_stem("A: rule?", "name").as_deref(), Some("A rule"));
        assert_eq!(expected_stem(" .x. ", "name").as_deref(), Some("x"));
        assert_eq!(expected_stem("B.debug", "name").as_deref(), Some("B"));
        assert_eq!(
            expected_stem("B.debug .debug", "name").as_deref(),
            Some("B")
        );
        assert_eq!(expected_stem("a\u{7}b", "name").as_deref(), Some("ab"));
        assert_eq!(expected_stem("...", "name"), None);
        assert_eq!(expected_stem("x", "none"), None);
        assert_eq!(expected_stem("X y", "slug").as_deref(), Some("x-y"));
    }

    #[test]
    fn a_windows_device_name_gets_an_underscore() {
        for name in [
            "CON", "PRN", "AUX", "NUL", "COM1", "LPT1", "con", "Con", "nUl", "com9", "lpt5",
        ] {
            let lower = name.to_ascii_lowercase();
            assert_eq!(slugify(name), format!("_{lower}"), "{name}");
            assert_eq!(
                expected_stem(name, "name").as_deref(),
                Some(format!("_{name}").as_str()),
                "{name}"
            );
        }
        // An extension does not make it a file to Windows.
        assert_eq!(
            expected_stem("con.txt", "name").as_deref(),
            Some("_con.txt")
        );
        assert_eq!(expected_stem("NUL .x", "name").as_deref(), Some("_NUL .x"));
        // Not devices: a slug joins the parts, and these are other names.
        assert_eq!(slugify("con.txt"), "con-txt");
        for name in ["COM¹", "lpt³", "CONIN$", "conout$", "COM0", "LPT0"] {
            assert_eq!(
                expected_stem(name, "name").as_deref(),
                Some(format!("_{name}").as_str()),
                "{name}"
            );
        }
        assert_eq!(expected_stem("lpt².x", "name").as_deref(), Some("_lpt².x"));
        for name in ["COM10", "COM⁴", "CONSOLE", "CONIN", "LPT", "conn", "a con"] {
            assert!(!is_windows_device(&slugify(name)), "{name}");
            assert_eq!(expected_stem(name, "name").as_deref(), Some(name), "{name}");
        }
    }

    #[test]
    fn a_debug_suffix_stays_with_the_file() {
        assert_eq!(
            split_object_name("x.debug.yaml"),
            ("x".to_owned(), ".debug.yaml".to_owned())
        );
        assert_eq!(
            split_object_name("x.yml"),
            ("x".to_owned(), ".yml".to_owned())
        );
        assert_eq!(
            split_object_name("x.json"),
            ("x".to_owned(), ".json".to_owned())
        );
        assert_eq!(
            with_object_stem(Path::new("/w/x.debug.yaml"), "B"),
            PathBuf::from("/w/B.debug.yaml")
        );
        assert_eq!(object_stem(Path::new("/w/x.debug.yml")), "x");
        assert!(is_debug_path(Path::new("/w/x.debug.yml")));
        assert!(!is_debug_path(Path::new("/w/x.yml")));
    }
}
