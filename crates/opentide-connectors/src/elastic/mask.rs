use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

/// Turns the bytes of `out[s..e]` but the line breaks into spaces.
#[verus_spec(
    requires
        s <= e <= old(out).len(),
    ensures
        final(out).len() == old(out).len(),
        forall|k: int| 0 <= k < s || e <= k < old(out).len() ==> final(out)@[k] == old(out)@[k],
        forall|k: int|
            s <= k < e ==> final(out)@[k] == if old(out)@[k] == 13u8 || old(out)@[k] == 10u8 {
                old(out)@[k]
            } else {
                32u8
            },
)]
fn blank(out: &mut Vec<u8>, s: usize, e: usize) {
    let mut k = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= k <= e,
            e <= old(out).len(),
            out.len() == old(out).len(),
            forall|j: int| 0 <= j < s || e <= j < old(out).len() ==> out@[j] == old(out)@[j],
            forall|j: int|
                s <= j < k ==> out@[j] == if old(out)@[j] == 13u8 || old(out)@[j] == 10u8 {
                    old(out)@[j]
                } else {
                    32u8
                },
            forall|j: int| k <= j < e ==> out@[j] == old(out)@[j],
        decreases e - k,
    ))]
    while k < e {
        let byte = out[k];
        if byte != 13 && byte != 10 {
            out.set(k, 32);
        }
        k += 1;
    }
}

/// Whether `b[i]` and `b[i + 1]` are `x` and `y`.
#[verus_spec(r => ensures r == (i + 1 < b.len() && b@[i as int] == x && b@[i as int + 1] == y))]
fn two(b: &[u8], i: usize, x: u8, y: u8) -> bool {
    i < b.len() && b.len() - i >= 2 && b[i] == x && b[i + 1] == y
}

/// Whether `b[i..i + 3]` is three quotes.
#[verus_spec(r =>
    ensures
        r == (i + 2 < b.len() && b@[i as int] == 34u8 && b@[i as int + 1] == 34u8 && b@[i
            as int + 2] == 34u8),
)]
fn quotes3(b: &[u8], i: usize) -> bool {
    i < b.len() && b.len() - i >= 3 && b[i] == 34 && b[i + 1] == 34 && b[i + 2] == 34
}

/// The first position at or after `from` where three quotes are, else the end.
#[verus_spec(r =>
    requires
        from <= b.len(),
    ensures
        from <= r <= b.len(),
        r == b.len() || (r + 2 < b.len() && b@[r as int] == 34u8 && b@[r as int + 1] == 34u8
            && b@[r as int + 2] == 34u8),
)]
fn find_quotes3(b: &[u8], from: usize) -> usize {
    let mut p = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= p <= b.len(),
        decreases b.len() - p,
    ))]
    while p < b.len() {
        if quotes3(b, p) {
            return p;
        }
        p += 1;
    }
    b.len()
}

/// `b` with the comments, and unless `keep_strings` the contents of the
/// string literals and backquoted identifiers, blanked: a byte stays or
/// becomes a space, line breaks stay, and the length is the same. When
/// `b` is UTF-8, so is the result (every run blanked is bounded by ASCII
/// delimiters, so it is whole characters).
/// A copy of `b`, in one allocation.
#[verus_spec(r => ensures r@ == b@)]
fn copy_bytes(b: &[u8]) -> Vec<u8> {
    let mut r: Vec<u8> = Vec::with_capacity(b.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b.len(),
            r@ == b@.take(i as int),
        decreases b.len() - i,
    ))]
    while i < b.len() {
        r.push(b[i]);
        proof! {
            assert(b@.take(i as int + 1) =~= b@.take(i as int).push(b@[i as int]));
        }
        i += 1;
    }
    proof! {
        assert(b@.take(b.len() as int) =~= b@);
    }
    r
}

#[expect(
    clippy::too_many_lines,
    reason = "one loop whose four branches share the invariant the proof carries"
)]
#[verus_spec(out =>
    ensures
        out.len() == b.len(),
        forall|k: int| 0 <= k < b.len() ==> out@[k] == b@[k] || out@[k] == 32u8,
        forall|k: int|
            0 <= k < b.len() && (b@[k] == 10u8 || b@[k] == 13u8) ==> out@[k] == b@[k],
        valid_utf8(b@) ==> valid_utf8(out@),
)]
pub fn mask_bytes(b: &[u8], keep_strings: bool) -> Vec<u8> {
    let length = b.len();
    let mut out: Vec<u8> = copy_bytes(b);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            length == b.len(),
            i <= length,
            out.len() == length,
            forall|k: int| 0 <= k < length ==> out@[k] == b@[k] || out@[k] == 32u8,
            forall|k: int|
                0 <= k < length && (b@[k] == 10u8 || b@[k] == 13u8) ==> out@[k] == b@[k],
            forall|k: int| i <= k < length ==> #[trigger] out@[k] == b@[k],
            valid_utf8(b@) ==> valid_utf8(out@),
        decreases length - i,
    ))]
    while i < length {
        proof_decl! { let ghost old_out = out@; }
        if two(b, i, 47, 47) {
            // A line comment, to the line break.
            let mut end = i + 2;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    length == b.len(),
                    i + 2 <= end <= length,
                decreases length - end,
            ))]
            while end < length && b[end] != 10 {
                end += 1;
            }
            blank(&mut out, i, end);
            proof! {
                if valid_utf8(b@) {
                    lemma_utf8_step(b@, old_out, out@, i as int, i as int, end as int);
                }
            }
            i = end;
        } else if two(b, i, 47, 42) {
            // A block comment, which nests.
            let mut depth: usize = 1;
            let mut j = i + 2;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    length == b.len(),
                    i + 2 <= j <= length,
                    depth <= j,
                    depth > 0 || b@[j as int - 1] == 47u8,
                decreases length - j,
            ))]
            while j < length && depth > 0 {
                if two(b, j, 47, 42) {
                    depth += 1;
                    j += 2;
                } else if two(b, j, 42, 47) {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j);
            proof! {
                if valid_utf8(b@) {
                    lemma_utf8_step(b@, old_out, out@, i as int, i as int, j as int);
                }
            }
            i = j;
        } else if quotes3(b, i) {
            // A raw string, `"""..."""`: up to the first `"""`, then at most two more quotes.
            let content_end = find_quotes3(b, i + 3);
            let mut end = if content_end < length {
                content_end + 3
            } else {
                length
            };
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    length == b.len(),
                    content_end <= end <= length,
                decreases length - end,
            ))]
            while end < length && end - content_end < 5 && b[end] == 34 {
                end += 1;
            }
            if !keep_strings {
                blank(&mut out, i + 3, content_end);
                proof! {
                    if valid_utf8(b@) {
                        lemma_utf8_step(
                            b@,
                            old_out,
                            out@,
                            i as int,
                            i as int + 3,
                            content_end as int,
                        );
                    }
                };
            }
            i = end;
        } else if b[i] == 34 || b[i] == 96 {
            // A string or a backquoted identifier, to its closing quote
            // (a doubled backquote is one in the name; a backslash escapes in a string).
            let quote = b[i];
            let mut j = i + 1;
            let mut close_at = length;
            let mut after = length;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    length == b.len(),
                    i + 1 <= j <= length,
                    i + 1 <= close_at <= after <= length,
                    i < after,
                    close_at == length || b@[close_at as int] == quote,
                decreases length - j,
            ))]
            while j < length {
                let byte = b[j];
                if quote == 34 && byte == 92 {
                    // The next byte is skipped; one past the end ends the loop as the end does.
                    j = if length - j >= 2 { j + 2 } else { length };
                } else if byte == quote {
                    if quote == 96 && two(b, j, 96, 96) {
                        j += 2;
                        continue;
                    }
                    close_at = j;
                    after = j + 1;
                    break;
                } else {
                    j += 1;
                }
            }
            if !keep_strings {
                blank(&mut out, i + 1, close_at);
                proof! {
                    if valid_utf8(b@) {
                        lemma_utf8_step(
                            b@,
                            old_out,
                            out@,
                            i as int,
                            i as int + 1,
                            close_at as int,
                        );
                    }
                };
            }
            i = after;
        } else {
            i += 1;
        }
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Every byte of `s[from..to]` is ASCII.
pub open spec fn ascii_run(s: Seq<u8>, from: int, to: int) -> bool {
    forall|k: int| from <= k < to ==> #[trigger] is_leading_byte_width_1(s[k])
}

/// `x[..k]` and `x[k..]` of valid UTF-8 are valid when byte `k` is ASCII.
proof fn lemma_split_at_ascii(x: Seq<u8>, k: int)
    requires
        valid_utf8(x),
        0 <= k < x.len(),
        is_leading_byte_width_1(x[k]),
    ensures
        valid_utf8(x.take(k)),
        valid_utf8(x.skip(k)),
{
    assert(!is_continuation_byte(x[k]));
    is_char_boundary_iff_not_is_continuation_byte(x, k);
    valid_utf8_split(x, k);
    assert(x[..k] =~= x.take(k));
    assert(x[k..] =~= x.skip(k));
}

/// An ASCII run after valid UTF-8 keeps a prefix valid: `x[..from + n]`.
proof fn lemma_prefix_through_ascii(x: Seq<u8>, from: int, to: int)
    requires
        valid_utf8(x),
        0 <= from < to <= x.len(),
        ascii_run(x, from, to),
    ensures
        valid_utf8(x.take(to)),
{
    lemma_split_at_ascii(x, from);
    assert(partial_valid_utf8(x, from)) by {
        assert(x[..from] =~= x.take(from));
    }
    assert forall|i: int| 0 <= from <= i < to <= x.len() implies #[trigger] is_leading_byte_width_1(
        x[i],
    ) by {}
    partial_valid_utf8_extend_ascii_block(x, from, to);
    assert(x[..to] =~= x.take(to));
}

/// The bytes after an ASCII byte of valid UTF-8 are valid.
proof fn lemma_suffix_after_ascii(x: Seq<u8>, k: int)
    requires
        valid_utf8(x),
        0 <= k < x.len(),
        is_leading_byte_width_1(x[k]),
    ensures
        valid_utf8(x.skip(k + 1)),
{
    lemma_split_at_ascii(x, k);
    let t = x.skip(k);
    assert(t[0] == x[k]);
    assert(valid_first_scalar(t));
    assert(length_of_first_scalar(t) == 1);
    assert(pop_first_scalar(t) =~= x.skip(k + 1));
    reveal_with_fuel(valid_utf8, 2);
}

/// Replacing `old[s..e]` with ASCII bytes keeps UTF-8 valid, when `old[..s]` and `old[e..]` are.
proof fn lemma_blank_valid(old: Seq<u8>, new: Seq<u8>, s: int, e: int)
    requires
        0 <= s <= e <= old.len(),
        new.len() == old.len(),
        valid_utf8(old.take(s)),
        valid_utf8(old.skip(e)),
        forall|k: int| 0 <= k < s ==> #[trigger] new[k] == old[k],
        forall|k: int| e <= k < old.len() ==> #[trigger] new[k] == old[k],
        ascii_run(new, s, e),
    ensures
        valid_utf8(new),
{
    let middle = new.subrange(s, e);
    assert forall|i: int|
        0 <= 0 <= i < middle.len() <= middle.len() implies #[trigger] is_leading_byte_width_1(
        middle[i],
    ) by {
        assert(middle[i] == new[s + i]);
    }
    assert(valid_utf8(Seq::<u8>::empty()));
    assert(partial_valid_utf8(middle, 0)) by {
        assert(middle[..0] =~= Seq::<u8>::empty());
    }
    partial_valid_utf8_extend_ascii_block(middle, 0, middle.len() as int);
    assert(middle[..middle.len() as int] =~= middle);
    valid_utf8_concat(old.take(s), middle);
    valid_utf8_concat(old.take(s) + middle, old.skip(e));
    assert(new =~= old.take(s) + middle + old.skip(e));
}

/// The UTF-8 step of one blank: `new` is `old` with `s..e` made ASCII; `i` is
/// an ASCII delimiter of `b`, `s` follows a run of them from `i`, and `e`
/// is the end, an ASCII delimiter or just after one.
proof fn lemma_utf8_step(b: Seq<u8>, old: Seq<u8>, new: Seq<u8>, i: int, s: int, e: int)
    requires
        valid_utf8(b),
        valid_utf8(old),
        old.len() == b.len(),
        new.len() == b.len(),
        0 <= i < b.len(),
        i <= s <= e <= b.len(),
        forall|k: int| i <= k < b.len() ==> #[trigger] old[k] == b[k],
        is_leading_byte_width_1(b[i]),
        s == i || ascii_run(b, i, s),
        e == b.len() || is_leading_byte_width_1(b[e]) || (e > i && is_leading_byte_width_1(
            b[e - 1],
        )),
        forall|k: int| 0 <= k < s ==> #[trigger] new[k] == old[k],
        forall|k: int| e <= k < b.len() ==> #[trigger] new[k] == old[k],
        ascii_run(new, s, e),
    ensures
        valid_utf8(new),
{
    assert(is_leading_byte_width_1(old[i]));
    if s == i {
        lemma_split_at_ascii(old, i);
    } else {
        assert(ascii_run(old, i, s)) by {
            assert forall|k: int| i <= k < s implies #[trigger] is_leading_byte_width_1(old[k]) by {
                assert(old[k] == b[k]);
            }
        }
        lemma_prefix_through_ascii(old, i, s);
    }
    if e == b.len() {
        assert(old.skip(e) =~= Seq::<u8>::empty());
    } else if is_leading_byte_width_1(b[e]) {
        assert(is_leading_byte_width_1(old[e]));
        lemma_split_at_ascii(old, e);
    } else {
        assert(is_leading_byte_width_1(old[e - 1]));
        lemma_suffix_after_ascii(old, e - 1);
    }
    lemma_blank_valid(old, new, s, e);
}

} // verus!
