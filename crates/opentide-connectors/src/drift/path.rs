//! The paths of `opentide drift` (specifications `specs/drift.md`, *Paths*):
//! how a difference's `path`, a profile's patterns (`server`, `default`,
//! `durations`, `sets`, `secrets`) and a policy's `fields` are written and
//! matched.
//!
//! - A path is the sequence of member keys and list indexes from the body's
//!   root: keys joined by `.`, an index written `[n]` after its list
//!   (`queries[0].query`).
//! - A key containing `.`, `[`, `]`, `*` or `\` is written with each such
//!   character preceded by `\`, so two different sequences never print the same
//!   path ([`join`] is injective) and a path reads back as exactly one
//!   sequence ([`split`] inverts it). An empty key is written `\e`, which no
//!   other key can be, so it is not mistaken for the root (the empty path).
//! - In a pattern, `[]` matches any one index and an unescaped `*` any one
//!   key; `\*` is the literal character. A pattern [`fn@matches`] a path of the
//!   same length segment by segment, and [`covers`] a path when it matches
//!   the path or one of its prefixes.
//!
//! The module is plain Rust over text and holds no JSON: redaction depends on
//! it.
//!
//! Proved with Verus (#2587, `.agents/skills/verus/SKILL.md`), for every
//! sequence of segments and every text: [`join`] writes `join_spec` and
//! [`split`] reads `split_spec`, and `split_spec(join_spec(segs)) ==
//! Some(segs)` (`theorem_round_trip`), so two different sequences never join to
//! one text; `split_spec(s) == Some(segs)` implies `join_spec(segs) == s`
//! (`theorem_split_join`), so a lone `\`, an unclosed `[` or a `\e` beside other
//! characters has no segments; [`fn@matches`] is `matches_spec` (as many
//! segments, each matching) and [`covers`] is `covers_spec`, which holds exactly
//! when the pattern matches the path or a prefix of it
//! (`theorem_covers_prefix`) and is monotone (`theorem_covers_monotone`): a
//! pattern that covers a path covers everything below it. A key's escapes go
//! through the shared kernel, `opentide_core::escape`. A normal build erases the
//! specs and proofs.

use opentide_core::escape::{self, Escapes};
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{code_of, named_by, well_formed};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

/// The entries of the key table: each special character is its own code.
#[verus_verify]
const KEY_NAMED: [(char, char); 5] = [('.', '.'), ('[', '['), (']', ']'), ('*', '*'), ('\\', '\\')];

// ---- The code ----

/// Whether `c` is written with a `\` before it in a key.
#[verus_spec(r => ensures r == special(c))]
fn is_special(c: char) -> bool {
    c == '.' || c == '[' || c == ']' || c == '*' || c == '\\'
}

/// The text's characters.
#[verus_spec(out => ensures out@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter => invariant out@ == iter.history()))]
    for c in text.chars() {
        out.push(c);
    }
    proof! {
        assert(out@ =~= text@);
    }
    out
}

/// The kernel's escape table for keys.
#[verus_spec(t => ensures t.escape == '\\', t.named@ == key_named(), well_formed(t))]
fn key_escapes() -> Escapes {
    let t = Escapes {
        escape: '\\',
        named: &KEY_NAMED,
    };
    proof! {
        assert(t.named@ =~= key_named());
        lemma_key_table_well_formed(t);
    }
    t
}

/// `key` as one segment: each special character preceded by `\`, and an empty
/// key written `\e`.
///
/// Proved: the text is `key_text`, which `read_body` reads back as the key
/// (`lemma_read_esc`) and which no other key writes.
#[verus_spec(r => ensures r@ == key_text(key@))]
pub fn escape(key: &str) -> String {
    if key.is_empty() {
        let mut out = String::new();
        out.push('\\');
        out.push('e');
        proof! {
            assert(key@.len() == 0);
            assert(out@ =~= key_text(key@));
        }
        out
    } else {
        let t = key_escapes();
        let r = escape::write(&t, key);
        proof! {
            lemma_written_esc(t, key@);
        }
        r
    }
}

/// The digit that writes `d` (below ten).
#[verus_spec(c => requires d < 10, ensures c == dchar(d as nat))]
fn digit_char(d: u8) -> char {
    (48u8 + d) as char
}

/// `n` in decimal, appended to `out`.
#[expect(
    clippy::cast_possible_truncation,
    reason = "Verus: `n % 10` is below ten"
)]
#[verus_spec(ensures final(out)@ == old(out)@ + num_str(n as nat), decreases n)]
fn push_decimal(n: usize, out: &mut String) {
    proof_decl! { let ghost start = out@; }
    if n >= 10 {
        push_decimal(n / 10, out);
        proof! {
            assert(out@ == start + num_str((n / 10) as nat));
        }
    }
    out.push(digit_char((n % 10) as u8));
    proof! {
        reveal_with_fuel(num_str, 2);
        if n >= 10 {
            assert(num_str(n as nat) == num_str((n / 10) as nat).push(dchar((n % 10) as nat)));
            assert(start + num_str((n / 10) as nat).push(dchar((n % 10) as nat)) =~= (start
                + num_str((n / 10) as nat)).push(dchar((n % 10) as nat)));
        } else {
            assert(num_str(n as nat) =~= seq![dchar(n as nat)]);
            assert(start + seq![dchar(n as nat)] =~= start.push(dchar(n as nat)));
        }
    }
}

/// The path of `segments`: keys joined by `.`, an index written `[n]` after
/// its list, each special character of a key escaped. The root, no segments,
/// is the empty path.
///
/// Proved: the text is `join_spec`, which `split` reads back as exactly
/// `segments` (`theorem_round_trip`), so two different sequences never print
/// the same path (`theorem_join_injective`).
#[verus_spec(r => ensures r@ == join_spec(segs_view(segments@)))]
pub fn join(segments: &[Segment]) -> String {
    let mut out = String::new();
    let mut at = 0;
    proof! {
        assert(segs_view(segments@).take(0) =~= Seq::<SegSpec>::empty());
        assert(join_spec(Seq::<SegSpec>::empty()) =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= segments.len(),
            out@ == join_spec(segs_view(segments@).take(at as int)),
        decreases segments.len() - at,
    ))]
    while at < segments.len() {
        proof_decl! { let ghost before = segs_view(segments@).take(at as int); }
        proof_decl! { let ghost g = segs_view(segments@)[at as int]; }
        proof_decl! { let ghost start = out@; }
        match &segments[at] {
            Segment::Key(key) => {
                if at > 0 {
                    out.push('.');
                }
                let text = escape(key.as_str());
                out.push_str(text.as_str());
            }
            Segment::Index(index) => {
                out.push('[');
                push_decimal(*index, &mut out);
                out.push(']');
            }
        }
        proof! {
            assert(segs_view(segments@).take(at as int + 1) =~= before.push(g));
            lemma_join_push(before, g);
            assert(g == segments@[at as int]@);
            assert(before.len() == at);
            assert(out@ =~= start + piece(at as nat, g));
        }
        at += 1;
    }
    proof! {
        assert(segs_view(segments@).take(at as int) =~= segs_view(segments@));
    }
    out
}

/// The index in `digits` (a decimal without a leading zero), or `None`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reasons about the comparisons, not `contains`"
)]
#[verus_spec(r => ensures r == index_spec(digits@))]
fn index_of(digits: &[char]) -> Option<usize> {
    if digits.is_empty() || (digits[0] == '0' && digits.len() > 1) {
        return None;
    }
    let mut value: usize = 0;
    let mut at: usize = 0;
    proof! {
        assert(digits@.take(0) =~= Seq::<char>::empty());
        assert(all_dig(digits@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= digits.len(),
            all_dig(digits@.take(at as int)),
            value as nat == dec(digits@.take(at as int)),
        decreases digits.len() - at,
    ))]
    while at < digits.len() {
        let c = digits[at];
        let u = c as u32;
        if u < 48 || u > 57 {
            return None;
        }
        let d = (u - 48) as usize;
        proof! {
            let p = digits@.take(at as int + 1);
            assert(p.drop_last() =~= digits@.take(at as int));
            assert(p.last() == digits@[at as int]);
            reveal_with_fuel(dec, 2);
            lemma_dec_take_mono(digits@, at as int + 1, digits@.len() as int);
        }
        if value > (usize::MAX - d) / 10 {
            proof! {
                assert(dec(digits@.take(at as int + 1)) > usize::MAX);
                assert(digits@.take(digits@.len() as int) =~= digits@);
            }
            return None;
        }
        value = value * 10 + d;
        proof! {
            let p = digits@.take(at as int + 1);
            assert(all_dig(p)) by {
                assert forall|i: int| 0 <= i < p.len() implies is_dig(#[trigger] p[i]) by {
                    if i < at as int {
                        assert(digits@.take(at as int)[i] == p[i]);
                    }
                }
            }
        }
        at += 1;
    }
    proof! {
        assert(digits@.take(digits@.len() as int) =~= digits@);
    }
    Some(value)
}

/// The key `tok` reads as, if it reads as one: `read_body` over the text.
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => read_body(tok@) == Some(k@),
            None => read_body(tok@) is None,
        },
)]
fn unescape(tok: &[char]) -> Option<String> {
    let mut out = String::new();
    let mut i: usize = 0;
    proof! {
        assert(tok@.skip(0) =~= tok@);
        assert(out@ =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tok.len(),
            read_body(tok@) == pre_str(out@, read_body(tok@.skip(i as int))),
        decreases tok.len() - i,
    ))]
    while i < tok.len() {
        let c = tok[i];
        proof! {
            assert(tok@.skip(i as int)[0] == c);
        }
        if c == '\\' {
            if i + 1 >= tok.len() {
                proof! {
                    assert(tok@.skip(i as int).len() == 1);
                }
                return None;
            }
            let next = tok[i + 1];
            proof! {
                assert(tok@.skip(i as int)[1] == next);
            }
            if is_special(next) {
                proof! {
                    assert(tok@.skip(i as int).skip(2) =~= tok@.skip(i as int + 2));
                    let rest_read = read_body(tok@.skip(i as int + 2));
                    assert(read_body(tok@.skip(i as int)) == match rest_read {
                        Some(t) => Some(seq![next] + t),
                        None => None,
                    });
                    match rest_read {
                        Some(t) => {
                            assert(out@ + (seq![next] + t) =~= out@.push(next) + t);
                        },
                        None => {},
                    }
                }
                out.push(next);
                i += 2;
            } else {
                return None;
            }
        } else if is_special(c) {
            return None;
        } else {
            proof! {
                assert(tok@.skip(i as int).skip(1) =~= tok@.skip(i as int + 1));
                match read_body(tok@.skip(i as int + 1)) {
                    Some(t) => {
                        assert(out@ + (seq![c] + t) =~= out@.push(c) + t);
                    },
                    None => {},
                }
            }
            out.push(c);
            i += 1;
        }
    }
    proof! {
        assert(tok@.skip(i as int).len() == 0);
        assert(read_body(tok@.skip(i as int)) == Some(Seq::<char>::empty()));
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    Some(out)
}

/// The first `]` after `from` in `cs`, if there is one.
#[verus_spec(r =>
    requires
        from <= cs.len(),
    ensures
        match r {
            Some(end) => from <= end < cs.len() && close_at(cs@.skip(from as int)) == Some(
                (end - from) as nat,
            ),
            None => close_at(cs@.skip(from as int)) is None,
        },
)]
fn find_close(cs: &[char], from: usize) -> Option<usize> {
    let mut end = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= end <= cs.len(),
            forall|k: int| from <= k < end ==> cs@[k] != ']',
        decreases cs.len() - end,
    ))]
    while end < cs.len() && cs[end] != ']' {
        end += 1;
    }
    proof! {
        let s = cs@.skip(from as int);
        assert forall|i: int| 0 <= i < end - from implies s[i] != ']' by {
            assert(s[i] == cs@[from as int + i]);
        }
        if end < cs.len() {
            assert(s[(end - from) as int] == cs@[end as int]);
            lemma_close_at_exact(s, (end - from) as nat);
        } else {
            assert forall|i: int| 0 <= i < s.len() implies s[i] != ']' by {
                assert(s[i] == cs@[from as int + i]);
            }
            lemma_close_at_none(s);
        }
    }
    if end < cs.len() { Some(end) } else { None }
}

/// The key segment of `cs` from `start`: its end (at a `.`, a `[` or the end of
/// the text) and the segment, or `None` when it is not one.
#[expect(clippy::manual_map, reason = "Verus has no closures in exec code")]
#[verus_spec(r =>
    requires
        start <= cs.len(),
    ensures
        match r {
            Some((end, seg)) => start < end <= cs.len() && key_step(cs@.skip(start as int))
                == Some(((end - start) as nat, seg@)),
            None => key_step(cs@.skip(start as int)) is None,
        },
)]
fn key_at(cs: &[char], start: usize) -> Option<(usize, PatSeg)> {
    let mut at = start;
    proof! {
        lemma_tok_len_bound(cs@.skip(start as int));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= at <= cs.len(),
            tok_len(cs@.skip(start as int)) == (at - start) + tok_len(cs@.skip(at as int)),
        decreases cs.len() - at,
    ))]
    while at < cs.len() && cs[at] != '.' && cs[at] != '[' {
        proof! {
            let s = cs@.skip(at as int);
            assert(s[0] == cs@[at as int]);
            if cs@[at as int] == '\\' && at + 1 < cs.len() {
                assert(s.skip(2) =~= cs@.skip(at as int + 2));
            } else {
                assert(s.skip(1) =~= cs@.skip(at as int + 1));
            }
        }
        if cs[at] == '\\' && at + 1 < cs.len() {
            at += 2;
        } else {
            at += 1;
        }
    }
    let end = at;
    proof! {
        let s = cs@.skip(end as int);
        if end < cs.len() {
            assert(s[0] == cs@[end as int]);
        }
        assert(tok_len(s) == 0);
    }
    if end == start {
        return None;
    }
    let tok = slice_subrange(cs, start, end);
    proof! {
        let s = cs@.skip(start as int);
        assert(tok@ =~= s.take((end - start) as int));
        lemma_tok_len_bound(s);
    }
    if end - start == 2 && tok[0] == '\\' && tok[1] == 'e' {
        proof! {
            assert(tok@ =~= seq!['\\', 'e']);
        }
        Some((end, PatSeg::Key(String::new())))
    } else if end - start == 1 && tok[0] == '*' {
        proof! {
            assert(tok@ =~= seq!['*']);
        }
        Some((end, PatSeg::AnyKey))
    } else {
        match unescape(tok) {
            None => None,
            Some(key) => Some((end, PatSeg::Key(key))),
        }
    }
}

/// The item of `cs` at `at`: an index `[n]` or `[]`, or a key. Its end and the
/// segment, or `None` when it is not one.
// Measured: alone (`--verify-function item_at`) this proves without a spun-off prover; in the
// module's shared prover it exceeds its rlimit, with vstd's `lemma_seq_subrange_index` taking 56%
// of the quantifier instantiations (`--profile`). Not a cost of this function's own proof.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        at < cs.len(),
    ensures
        match r {
            Some((after, seg)) => at < after <= cs.len() && item(cs@.skip(at as int)) == pre_cons(
                seg@,
                rest(cs@.skip(after as int)),
            ),
            None => item(cs@.skip(at as int)) is None,
        },
)]
fn item_at(cs: &[char], at: usize) -> Option<(usize, PatSeg)> {
    proof_decl! { let ghost s0 = cs@.skip(at as int); }
    let seg: PatSeg;
    let after: usize;
    if cs[at] == '[' {
        let start = at + 1;
        proof! {
            assert(s0[0] == '[');
            assert(s0.skip(1) =~= cs@.skip(start as int));
        }
        match find_close(cs, start) {
            None => {
                proof! {
                    lemma_item_close_none(s0);
                }
                return None;
            }
            Some(end) => {
                proof! {
                    assert(close_at(s0.skip(1)) == Some((end - start) as nat));
                }
                if end == start {
                    seg = PatSeg::AnyIndex;
                    proof! {
                        lemma_item_index_step(s0, 0, seg@);
                    }
                } else {
                    let digits = slice_subrange(cs, start, end);
                    proof! {
                        assert(digits@ =~= s0.skip(1).take((end - start) as int));
                    }
                    match index_of(digits) {
                        None => {
                            proof! {
                                lemma_item_index_none(s0, (end - start) as nat);
                            }
                            return None;
                        }
                        Some(index) => {
                            seg = PatSeg::Index(index);
                            proof! {
                                lemma_item_index_step(s0, (end - start) as nat, seg@);
                            }
                        }
                    }
                }
                after = end + 1;
                proof! {
                    assert(s0.skip((end - start) as int + 2) =~= cs@.skip(after as int));
                }
            }
        }
    } else {
        proof! {
            assert(s0[0] != '[');
        }
        match key_at(cs, at) {
            None => {
                proof! {
                    lemma_item_key_none(s0);
                }
                return None;
            }
            Some((end, key)) => {
                seg = key;
                after = end;
                proof! {
                    lemma_item_key_step(s0, (end - at) as nat, seg@);
                    assert(s0.skip((end - at) as int) =~= cs@.skip(end as int));
                }
            }
        }
    }
    Some((after, seg))
}

/// `pattern` as its segments: `[]` is any index and an unescaped `*` alone is
/// any key; `\*` is the literal key. `None` when it is not a pattern.
///
/// Proved: the segments are `parse_spec` of the text, and `None` exactly when
/// it is `None`.
#[expect(
    clippy::len_zero,
    clippy::question_mark,
    clippy::manual_let_else,
    reason = "Verus: `len` is what its specs name, and it has no `?` or `let ... else` in exec code"
)]
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => parse_spec(pattern@) == Some(pats_view(v@)),
            None => parse_spec(pattern@) is None,
        },
)]
pub fn parse_pattern(pattern: &str) -> Option<Vec<PatSeg>> {
    let cs = chars_of(pattern);
    let mut out: Vec<PatSeg> = Vec::new();
    if cs.len() == 0 {
        proof! {
            assert(pats_view(out@) =~= Seq::<PatSpec>::empty());
        }
        return Some(out);
    }
    let mut at: usize = 0;
    proof! {
        assert(cs@.skip(0) =~= cs@);
        assert(pats_view(out@) =~= Seq::<PatSpec>::empty());
        assert(pre_pats(Seq::<PatSpec>::empty(), item(cs@)) == item(cs@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cs@ == pattern@,
            at < cs.len(),
            pre_pats(pats_view(out@), item(cs@.skip(at as int))) == item(cs@),
        decreases cs.len() - at,
    ))]
    loop {
        proof_decl! { let ghost s0 = cs@.skip(at as int); }
        proof_decl! { let ghost whole = item(cs@); }
        let (after, seg) = match item_at(&cs, at) {
            Some(found) => found,
            None => return None,
        };
        proof! {
            assert(pats_view(out@.push(seg)) =~= pats_view(out@).push(seg@));
            lemma_advance(pats_view(out@), seg@, s0, cs@.skip(after as int), whole);
            lemma_rest_cases(cs@.skip(after as int));
        }
        out.push(seg);
        at = after;
        if at >= cs.len() {
            proof! {
                assert(cs@.skip(at as int) =~= Seq::<char>::empty());
                assert(pats_view(out@) + Seq::<PatSpec>::empty() =~= pats_view(out@));
            }
            return Some(out);
        }
        if cs[at] == '.' {
            at += 1;
            if at >= cs.len() || cs[at] == '[' {
                return None;
            }
            proof! {
                assert(cs@.skip(at as int) =~= cs@.skip(at as int - 1).skip(1));
            }
        } else if cs[at] != '[' {
            return None;
        }
    }
}

/// `path` as its segments, or `None` when it is not a path: an empty
/// segment, a bad escape, an unclosed or malformed index, a key after an index
/// with no `.`, a wildcard. The root, the empty path, is no segments.
///
/// Proved: the segments are `split_spec` of the text, which `join` writes back
/// as that text (`theorem_split_join`): nothing malformed has segments.
#[expect(
    clippy::question_mark,
    clippy::manual_let_else,
    reason = "Verus has no `?` or `let ... else` in exec code"
)]
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => split_spec(path@) == Some(segs_view(v@)),
            None => split_spec(path@) is None,
        },
)]
pub fn split(path: &str) -> Option<Vec<Segment>> {
    let parsed = match parse_pattern(path) {
        Some(parsed) => parsed,
        None => return None,
    };
    let mut out: Vec<Segment> = Vec::new();
    let mut at = 0;
    proof_decl! { let ghost ps = pats_view(parsed@); }
    proof! {
        assert(ps.take(0) =~= Seq::<PatSpec>::empty());
        assert(segs_view(out@) =~= segs_of(ps.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= parsed.len(),
            ps == pats_view(parsed@),
            parse_spec(path@) == Some(ps),
            segs_view(out@) == segs_of(ps.take(at as int)),
            no_wild(ps.take(at as int)),
        decreases parsed.len() - at,
    ))]
    while at < parsed.len() {
        proof_decl! { let ghost before = ps.take(at as int); }
        match &parsed[at] {
            PatSeg::Key(key) => {
                out.push(Segment::Key(key.clone()));
            }
            PatSeg::Index(index) => {
                out.push(Segment::Index(*index));
            }
            PatSeg::AnyKey | PatSeg::AnyIndex => {
                proof! {
                    assert(is_wild(ps[at as int]));
                    assert(!no_wild(ps));
                }
                return None;
            }
        }
        proof! {
            assert(ps.take(at as int + 1) =~= before.push(ps[at as int]));
            assert(segs_of(ps.take(at as int + 1)) =~= segs_of(before).push(seg_of(ps[at as int])));
            assert(segs_view(out@) =~= segs_of(ps.take(at as int + 1)));
            assert(no_wild(ps.take(at as int + 1))) by {
                assert forall|i: int| 0 <= i < at as int + 1 implies !is_wild(
                    #[trigger] ps.take(at as int + 1)[i],
                ) by {
                    if i < at as int {
                        assert(ps.take(at as int)[i] == ps.take(at as int + 1)[i]);
                    }
                }
            }
        }
        at += 1;
    }
    proof! {
        assert(ps.take(at as int) =~= ps);
    }
    Some(out)
}

/// Whether the pattern segment `pattern` matches the path segment `path`.
#[verus_spec(r => ensures r == seg_match(pattern@, path@))]
fn seg_matches(pattern: &PatSeg, path: &Segment) -> bool {
    match (pattern, path) {
        (PatSeg::Key(a), Segment::Key(b)) => *a == *b,
        (PatSeg::Index(a), Segment::Index(b)) => *a == *b,
        (PatSeg::AnyKey, Segment::Key(_)) => true,
        (PatSeg::AnyIndex, Segment::Index(_)) => true,
        _ => false,
    }
}

/// Whether `pattern`'s segments match, one by one, the first of `path`'s.
#[verus_spec(r => ensures r == covers_spec(pats_view(pattern@), segs_view(path@)))]
fn prefix_matches(pattern: &[PatSeg], path: &[Segment]) -> bool {
    if pattern.len() > path.len() {
        return false;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= pattern.len(),
            pattern.len() <= path.len(),
            forall|j: int|
                0 <= j < at ==> #[trigger] seg_match(pats_view(pattern@)[j], segs_view(path@)[j]),
        decreases pattern.len() - at,
    ))]
    while at < pattern.len() {
        proof! {
            assert(pats_view(pattern@)[at as int] == pattern@[at as int]@);
            assert(segs_view(path@)[at as int] == path@[at as int]@);
        }
        if !seg_matches(&pattern[at], &path[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether `pattern` matches `path`: the same number of segments, each
/// matching.
///
/// Proved: `matches_spec`, as many segments and each matching (`[]` any
/// index, `*` any key, a literal only itself).
#[verus_spec(r => ensures r == matches_spec(pats_view(pattern@), segs_view(path@)))]
pub fn matches(pattern: &[PatSeg], path: &[Segment]) -> bool {
    pattern.len() == path.len() && prefix_matches(pattern, path)
}

/// Whether `pattern` covers `path`: it matches `path` or one of its prefixes,
/// so a pattern for a member covers everything below it.
///
/// Proved: `covers_spec`, equal to matching some prefix
/// (`theorem_covers_prefix`) and monotone (`theorem_covers_monotone`).
#[verus_spec(r => ensures r == covers_spec(pats_view(pattern@), segs_view(path@)))]
pub fn covers(pattern: &[PatSeg], path: &[Segment]) -> bool {
    prefix_matches(pattern, path)
}

/// Whether the pattern text `pattern` matches `path`; text that is not a
/// pattern matches nothing.
#[verus_spec(r =>
    ensures
        r == match parse_spec(pattern@) {
            Some(p) => matches_spec(p, segs_view(path@)),
            None => false,
        },
)]
pub fn matches_text(pattern: &str, path: &[Segment]) -> bool {
    match parse_pattern(pattern) {
        Some(parsed) => matches(&parsed, path),
        None => false,
    }
}

/// Whether the pattern text `pattern` covers `path`; text that is not a
/// pattern covers nothing.
#[verus_spec(r =>
    ensures
        r == match parse_spec(pattern@) {
            Some(p) => covers_spec(p, segs_view(path@)),
            None => false,
        },
)]
pub fn covers_text(pattern: &str, path: &[Segment]) -> bool {
    match parse_pattern(pattern) {
        Some(parsed) => covers(&parsed, path),
        None => false,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// One segment of a path: a member key or a list index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Segment {
    /// A member key.
    Key(String),
    /// A list index.
    Index(usize),
}

/// One segment of a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatSeg {
    /// A literal member key.
    Key(String),
    /// `*`: any one key.
    AnyKey,
    /// `[]`: any one index.
    AnyIndex,
    /// A literal list index.
    Index(usize),
}

// ---- The specs ----
/// A path segment as the specs read it: a key's characters or an index.
pub enum SegSpec {
    /// A member key.
    Key(Seq<char>),
    /// A list index.
    Index(usize),
}

/// A pattern segment as the specs read it.
pub enum PatSpec {
    /// A literal member key.
    Key(Seq<char>),
    /// `*`: any one key.
    AnyKey,
    /// `[]`: any one index.
    AnyIndex,
    /// A literal list index.
    Index(usize),
}

impl Segment {
    /// The segment as the specs read it.
    pub open spec fn view(self) -> SegSpec {
        match self {
            Segment::Key(key) => SegSpec::Key(key@),
            Segment::Index(index) => SegSpec::Index(index),
        }
    }
}

impl PatSeg {
    /// The pattern segment as the specs read it.
    pub open spec fn view(self) -> PatSpec {
        match self {
            PatSeg::Key(key) => PatSpec::Key(key@),
            PatSeg::AnyKey => PatSpec::AnyKey,
            PatSeg::AnyIndex => PatSpec::AnyIndex,
            PatSeg::Index(index) => PatSpec::Index(index),
        }
    }
}

/// The segments of `v` as the specs read them.
pub open spec fn segs_view(v: Seq<Segment>) -> Seq<SegSpec> {
    v.map_values(|s: Segment| s@)
}

/// The pattern segments of `v` as the specs read them.
pub open spec fn pats_view(v: Seq<PatSeg>) -> Seq<PatSpec> {
    v.map_values(|p: PatSeg| p@)
}

// ---- Keys: the escape table, through the shared kernel ----
/// A character a key writes with a `\` before it.
pub open spec fn special(c: char) -> bool {
    c == '.' || c == '[' || c == ']' || c == '*' || c == '\\'
}

/// The escape table of a key: each special character is its own code.
pub open spec fn key_named() -> Seq<(char, char)> {
    seq![('.', '.'), ('[', '['), (']', ']'), ('*', '*'), ('\\', '\\')]
}

/// `k` with each special character preceded by `\`.
pub open spec fn esc_body(k: Seq<char>) -> Seq<char>
    decreases k.len(),
{
    if k.len() == 0 {
        Seq::empty()
    } else if special(k[0]) {
        seq!['\\', k[0]] + esc_body(k.skip(1))
    } else {
        seq![k[0]] + esc_body(k.skip(1))
    }
}

/// A key as one segment of a path: its escaped body, and `\e` for the empty
/// key, which no other key writes.
pub open spec fn key_text(k: Seq<char>) -> Seq<char> {
    if k.len() == 0 {
        seq!['\\', 'e']
    } else {
        esc_body(k)
    }
}

/// An escaped body read back: each `\` and the special character after it is
/// that character; `None` for a bare special character, a lone `\` and a `\`
/// before anything else (`\e` included).
pub open spec fn read_body(r: Seq<char>) -> Option<Seq<char>>
    decreases r.len(),
{
    if r.len() == 0 {
        Some(Seq::empty())
    } else if r[0] == '\\' {
        if r.len() >= 2 && special(r[1]) {
            match read_body(r.skip(2)) {
                Some(t) => Some(seq![r[1]] + t),
                None => None,
            }
        } else {
            None
        }
    } else if special(r[0]) {
        None
    } else {
        match read_body(r.skip(1)) {
            Some(t) => Some(seq![r[0]] + t),
            None => None,
        }
    }
}

/// The table is `key_named`: its code is the character itself.
proof fn lemma_code_key(c: char)
    ensures
        code_of(key_named(), c) == if special(c) {
            Some(c)
        } else {
            None
        },
{
    reveal_with_fuel(code_of, 7);
}

/// `named_by` over `key_named`: the code is the character itself.
proof fn lemma_named_key(k: char)
    ensures
        named_by(key_named(), k) == if special(k) {
            Some(k)
        } else {
            None
        },
{
    reveal_with_fuel(named_by, 7);
}

/// What the kernel writes with the table is `esc_body`.
proof fn lemma_written_esc(t: Escapes, s: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == key_named(),
    ensures
        escape::written(t, s) == esc_body(s),
    decreases s.len(),
{
    reveal_with_fuel(escape::written, 2);
    if s.len() > 0 {
        lemma_written_esc(t, s.skip(1));
        lemma_code_key(s[0]);
    }
}

/// What the kernel reads with the table is `read_body`.
proof fn lemma_read_body_is_read(t: Escapes, r: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == key_named(),
    ensures
        escape::read(t, r) == read_body(r),
    decreases r.len(),
{
    reveal_with_fuel(escape::read, 2);
    if r.len() > 0 {
        if r[0] == '\\' {
            if r.len() >= 2 {
                lemma_named_key(r[1]);
                lemma_read_body_is_read(t, r.skip(2));
            }
        } else {
            lemma_code_key(r[0]);
            lemma_read_body_is_read(t, r.skip(1));
        }
    }
}

/// The table, as the kernel takes it: well formed.
proof fn lemma_key_table_well_formed(t: Escapes)
    requires
        t.escape == '\\',
        t.named@ == key_named(),
    ensures
        well_formed(t),
{
    lemma_code_key('\\');
    reveal_with_fuel(code_of, 7);
}

/// The kernel's table of keys, for the proofs: a ghost `Escapes` over the
/// same five entries the writer uses.
proof fn key_table() -> (t: Escapes)
    ensures
        t.escape == '\\',
        t.named@ == key_named(),
        well_formed(t),
{
    let t = Escapes { escape: '\\', named: &KEY_NAMED };
    assert(t.named@ =~= key_named());
    lemma_key_table_well_formed(t);
    t
}

/// A key's escaped body reads back as the key.
pub proof fn lemma_read_esc(k: Seq<char>)
    ensures
        read_body(esc_body(k)) == Some(k),
{
    let t = key_table();
    lemma_written_esc(t, k);
    lemma_read_body_is_read(t, esc_body(k));
    escape::lemma_read_written(t, k);
}

/// Whatever `read_body` reads, `esc_body` writes back: two escaped bodies
/// that read to one key are the same text, and a text no key writes is read
/// as `None`.
pub proof fn lemma_esc_read(r: Seq<char>)
    requires
        read_body(r) is Some,
    ensures
        esc_body(read_body(r)->Some_0) == r,
{
    let t = key_table();
    lemma_read_body_is_read(t, r);
    escape::lemma_written_read(t, r);
    lemma_written_esc(t, read_body(r)->Some_0);
}

/// A key as a path segment is never empty and does not start with `[`.
proof fn lemma_key_text_head(k: Seq<char>)
    ensures
        key_text(k).len() >= 1,
        key_text(k)[0] != '[',
{
    reveal_with_fuel(esc_body, 2);
}

/// The key's text is not `\e` unless the key is empty, and it is not a lone `*`.
proof fn lemma_key_text_shape(k: Seq<char>)
    requires
        k.len() > 0,
    ensures
        key_text(k) != seq!['\\', 'e'],
        key_text(k) != seq!['*'],
        read_body(key_text(k)) == Some(k),
{
    lemma_read_esc(k);
    reveal_with_fuel(read_body, 3);
    let lone_e = seq!['\\', 'e'];
    let star = seq!['*'];
    assert(read_body(lone_e) is None) by {
        assert(lone_e.len() >= 2);
        assert(!special('e'));
    }
    assert(read_body(star) is None);
}

// ---- Indexes: decimal digits ----
/// An ASCII digit.
pub open spec fn is_dig(c: char) -> bool {
    48 <= c as u32 <= 57
}

/// The value of a digit.
pub open spec fn dv(c: char) -> nat {
    if is_dig(c) {
        (c as u32 - 48) as nat
    } else {
        0
    }
}

/// The digit that writes `d` (below ten).
pub open spec fn dchar(d: nat) -> char {
    ((48 + d) as u8) as char
}

/// Every character of `s` is a digit.
pub open spec fn all_dig(s: Seq<char>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_dig(#[trigger] s[i])
}

/// The value of the digits `s`, unbounded.
pub open spec fn dec(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        dec(s.drop_last()) * 10 + dv(s.last())
    }
}

/// `n` in decimal, with no leading zero.
pub open spec fn num_str(n: nat) -> Seq<char>
    decreases n,
{
    if n < 10 {
        seq![dchar(n)]
    } else {
        num_str(n / 10).push(dchar(n % 10))
    }
}

/// The index `d` writes: a decimal with no leading zero that a `usize` holds.
pub open spec fn index_spec(d: Seq<char>) -> Option<usize> {
    if d.len() == 0 || (d[0] == '0' && d.len() > 1) || !all_dig(d) || dec(d) > usize::MAX {
        None
    } else {
        Some(dec(d) as usize)
    }
}

/// `num_str` is digits, with no leading zero unless it is `0`, and reads
/// back as `n`.
proof fn lemma_num_str(n: nat)
    ensures
        num_str(n).len() >= 1,
        all_dig(num_str(n)),
        dec(num_str(n)) == n,
        num_str(n)[0] == '0' ==> n == 0,
    decreases n,
{
    reveal_with_fuel(dec, 2);
    reveal_with_fuel(num_str, 2);
    if n < 10 {
        let s = seq![dchar(n)];
        assert(s.drop_last() =~= Seq::<char>::empty());
        assert(all_dig(s));
    } else {
        lemma_num_str(n / 10);
        let p = num_str(n / 10);
        let s = p.push(dchar(n % 10));
        assert(s.drop_last() =~= p);
        assert(s.last() == dchar(n % 10));
        assert(all_dig(s)) by {
            assert forall|i: int| 0 <= i < s.len() implies is_dig(#[trigger] s[i]) by {
                if i < p.len() {
                    assert(s[i] == p[i]);
                }
            }
        }
        assert(s[0] == p[0]);
    }
}

/// Digits that start with a non-zero digit have a positive value.
proof fn lemma_dec_positive(s: Seq<char>)
    requires
        s.len() >= 1,
        all_dig(s),
        s[0] != '0',
    ensures
        dec(s) >= 1,
    decreases s.len(),
{
    reveal_with_fuel(dec, 2);
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::<char>::empty());
        assert(s.last() == s[0]);
    } else {
        let p = s.drop_last();
        assert(p[0] == s[0]);
        assert(all_dig(p)) by {
            assert forall|i: int| 0 <= i < p.len() implies is_dig(#[trigger] p[i]) by {
                assert(p[i] == s[i]);
            }
        }
        lemma_dec_positive(p);
    }
}

/// Digits with no leading zero are `num_str` of their value: two indexes
/// read from one number are one text.
proof fn lemma_canonical(s: Seq<char>)
    requires
        s.len() >= 1,
        all_dig(s),
        s[0] != '0' || s.len() == 1,
    ensures
        s == num_str(dec(s)),
    decreases s.len(),
{
    reveal_with_fuel(dec, 2);
    reveal_with_fuel(num_str, 2);
    let c = s.last();
    assert(is_dig(c));
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::<char>::empty());
        assert(c == s[0]);
        assert(dchar(dv(c)) == c);
        assert(s =~= seq![c]);
    } else {
        let p = s.drop_last();
        assert(p[0] == s[0]);
        assert(all_dig(p)) by {
            assert forall|i: int| 0 <= i < p.len() implies is_dig(#[trigger] p[i]) by {
                assert(p[i] == s[i]);
            }
        }
        lemma_canonical(p);
        lemma_dec_positive(p);
        let n = dec(s);
        assert(n == dec(p) * 10 + dv(c));
        assert(dv(c) < 10);
        assert(n / 10 == dec(p));
        assert(n % 10 == dv(c));
        assert(n >= 10);
        assert(dchar(dv(c)) == c);
        assert(p == num_str(dec(p)));
        assert(s =~= p.push(c));
    }
}

/// An index text reads as `n` only when it is `n`'s own decimal.
pub proof fn lemma_index_canonical(d: Seq<char>, n: usize)
    requires
        index_spec(d) == Some(n),
    ensures
        d == num_str(n as nat),
{
    lemma_canonical(d);
}

/// The decimal of `n` reads back as `n`.
pub proof fn lemma_index_of_num(n: usize)
    ensures
        index_spec(num_str(n as nat)) == Some(n),
{
    lemma_num_str(n as nat);
}

// ---- Reading a path: the spec ----
/// The index of the first `]` in `s`, if there is one.
pub open spec fn close_at(s: Seq<char>) -> Option<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == ']' {
        Some(0nat)
    } else {
        match close_at(s.skip(1)) {
            Some(j) => Some(j + 1),
            None => None,
        }
    }
}

/// The length of the key token at the start of `s`: up to a `.` or a `[` that
/// no `\` takes, a `\` taking the character after it.
pub open spec fn tok_len(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 || s[0] == '.' || s[0] == '[' {
        0
    } else if s[0] == '\\' && s.len() >= 2 {
        2 + tok_len(s.skip(2))
    } else {
        1 + tok_len(s.skip(1))
    }
}

/// The segment a key token is: `\e` is the empty key, a lone `*` any key,
/// and any other non-empty token the key its escapes read as; `None` when it
/// reads no key (a bad escape, a bare `]` or `*`).
pub open spec fn key_seg(tok: Seq<char>) -> Option<PatSpec> {
    if tok == seq!['\\', 'e'] {
        Some(PatSpec::Key(Seq::empty()))
    } else if tok == seq!['*'] {
        Some(PatSpec::AnyKey)
    } else if tok.len() == 0 {
        None
    } else {
        match read_body(tok) {
            Some(k) => Some(PatSpec::Key(k)),
            None => None,
        }
    }
}

/// The key at the start of `s`: the token's length and its segment, or `None`.
pub open spec fn key_step(s: Seq<char>) -> Option<(nat, PatSpec)> {
    let k = tok_len(s);
    if k == 0 || k > s.len() {
        None
    } else {
        match key_seg(s.take(k as int)) {
            Some(g) => Some((k, g)),
            None => None,
        }
    }
}

/// The segments of `s`, which starts with one: an index `[n]` (or `[]`), or a
/// key; then what `rest` reads.
pub open spec fn item(s: Seq<char>) -> Option<Seq<PatSpec>>
    decreases s.len(), 0nat,
{
    if s.len() == 0 {
        None
    } else if s[0] == '[' {
        match close_at(s.skip(1)) {
            None => None,
            Some(j) => {
                if j + 2 > s.len() {
                    None
                } else {
                    let body = s.skip(1).take(j as int);
                    let seg = if j == 0 {
                        Some(PatSpec::AnyIndex)
                    } else {
                        match index_spec(body) {
                            Some(n) => Some(PatSpec::Index(n)),
                            None => None,
                        }
                    };
                    match seg {
                        None => None,
                        Some(g) => match rest(s.skip(j as int + 2)) {
                            None => None,
                            Some(r) => Some(seq![g] + r),
                        },
                    }
                }
            },
        }
    } else {
        match key_step(s) {
            None => None,
            Some((k, g)) => match rest(s.skip(k as int)) {
                None => None,
                Some(r) => Some(seq![g] + r),
            },
        }
    }
}

/// What follows a segment: nothing, or a `.` and a key, or an index.
pub open spec fn rest(s: Seq<char>) -> Option<Seq<PatSpec>>
    decreases s.len(), 1nat,
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s[0] == '.' {
        if s.len() == 1 || s[1] == '[' {
            None
        } else {
            item(s.skip(1))
        }
    } else if s[0] == '[' {
        item(s)
    } else {
        None
    }
}

/// `s` as pattern segments, wildcards included: `None` when it is not one.
pub open spec fn parse_spec(s: Seq<char>) -> Option<Seq<PatSpec>> {
    if s.len() == 0 {
        Some(Seq::empty())
    } else {
        item(s)
    }
}

/// A wildcard segment.
pub open spec fn is_wild(p: PatSpec) -> bool {
    p is AnyKey || p is AnyIndex
}

/// No segment of `ps` is a wildcard.
pub open spec fn no_wild(ps: Seq<PatSpec>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !is_wild(#[trigger] ps[i])
}

/// The path segment of a pattern segment (a wildcard has none).
pub open spec fn seg_of(p: PatSpec) -> SegSpec {
    match p {
        PatSpec::Key(k) => SegSpec::Key(k),
        PatSpec::Index(n) => SegSpec::Index(n),
        _ => SegSpec::Index(0),
    }
}

/// The pattern segment of a path segment.
pub open spec fn pat_of(g: SegSpec) -> PatSpec {
    match g {
        SegSpec::Key(k) => PatSpec::Key(k),
        SegSpec::Index(n) => PatSpec::Index(n),
    }
}

/// The path segments of pattern segments.
pub open spec fn segs_of(ps: Seq<PatSpec>) -> Seq<SegSpec> {
    ps.map_values(|p: PatSpec| seg_of(p))
}

/// The pattern segments of path segments.
pub open spec fn pats_of(segs: Seq<SegSpec>) -> Seq<PatSpec> {
    segs.map_values(|g: SegSpec| pat_of(g))
}

/// `s` as path segments: what `split` returns. `None` unless `s` is a path.
pub open spec fn split_spec(s: Seq<char>) -> Option<Seq<SegSpec>> {
    match parse_spec(s) {
        None => None,
        Some(ps) => if no_wild(ps) {
            Some(segs_of(ps))
        } else {
            None
        },
    }
}

// ---- Writing a path: the spec ----
/// The text of segments after the first: a key after a `.`, an index as it is.
pub open spec fn join_rest(segs: Seq<SegSpec>) -> Seq<char>
    decreases segs.len(),
{
    if segs.len() == 0 {
        Seq::empty()
    } else {
        match segs[0] {
            SegSpec::Key(k) => seq!['.'] + key_text(k) + join_rest(segs.skip(1)),
            SegSpec::Index(n) => seq!['['] + num_str(n as nat) + seq![']'] + join_rest(
                segs.skip(1),
            ),
        }
    }
}

/// The path of `segs`: what `join` returns. A first key has no `.` before it.
pub open spec fn join_spec(segs: Seq<SegSpec>) -> Seq<char> {
    if segs.len() > 0 && segs[0] is Key {
        key_text(segs[0]->Key_0) + join_rest(segs.skip(1))
    } else {
        join_rest(segs)
    }
}

// ---- Matching: the spec ----
/// Whether the pattern segment `p` matches the path segment `g`: a literal
/// key or index only itself, `*` any key, `[]` any index.
pub open spec fn seg_match(p: PatSpec, g: SegSpec) -> bool {
    match (p, g) {
        (PatSpec::Key(a), SegSpec::Key(b)) => a == b,
        (PatSpec::Index(a), SegSpec::Index(b)) => a == b,
        (PatSpec::AnyKey, SegSpec::Key(_)) => true,
        (PatSpec::AnyIndex, SegSpec::Index(_)) => true,
        _ => false,
    }
}

/// `p` matches the first segments of `q`, one by one.
pub open spec fn covers_spec(p: Seq<PatSpec>, q: Seq<SegSpec>) -> bool {
    p.len() <= q.len() && forall|i: int| 0 <= i < p.len() ==> #[trigger] seg_match(p[i], q[i])
}

/// `p` matches `q`: as many segments, each matching.
pub open spec fn matches_spec(p: Seq<PatSpec>, q: Seq<SegSpec>) -> bool {
    p.len() == q.len() && covers_spec(p, q)
}

// ---- Proofs about reading ----
/// The first `]`: its place, and nothing before it is one.
proof fn lemma_close_at(s: Seq<char>)
    ensures
        close_at(s) is Some ==> {
            let j = close_at(s)->Some_0;
            j < s.len() && s[j as int] == ']' && forall|i: int| 0 <= i < j ==> s[i] != ']'
        },
        close_at(s) is None ==> forall|i: int| 0 <= i < s.len() ==> s[i] != ']',
    decreases s.len(),
{
    if s.len() > 0 && s[0] != ']' {
        lemma_close_at(s.skip(1));
        if close_at(s.skip(1)) is Some {
            let j = close_at(s.skip(1))->Some_0;
            assert forall|i: int| 0 <= i < j + 1 implies s[i] != ']' by {
                if i > 0 {
                    assert(s.skip(1)[i - 1] == s[i]);
                }
            }
            assert(s.skip(1)[j as int] == s[j as int + 1]);
        } else {
            assert forall|i: int| 0 <= i < s.len() implies s[i] != ']' by {
                if i > 0 {
                    assert(s.skip(1)[i - 1] == s[i]);
                }
            }
        }
    }
}

/// A run of digits, then `]`: the close is right after the digits.
proof fn lemma_close_digits(d: Seq<char>, t: Seq<char>)
    requires
        all_dig(d),
    ensures
        close_at(d + seq![']'] + t) == Some(d.len()),
    decreases d.len(),
{
    let s = d + seq![']'] + t;
    if d.len() == 0 {
        assert(s[0] == ']');
    } else {
        assert(is_dig(d[0]));
        assert(s[0] == d[0]);
        assert(d[0] != ']');
        let d1 = d.skip(1);
        assert(all_dig(d1)) by {
            assert forall|i: int| 0 <= i < d1.len() implies is_dig(#[trigger] d1[i]) by {
                assert(d1[i] == d[i + 1]);
            }
        }
        lemma_close_digits(d1, t);
        assert(s.skip(1) =~= d1 + seq![']'] + t);
    }
}

/// A token is within the text.
proof fn lemma_tok_len_bound(s: Seq<char>)
    ensures
        tok_len(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != '.' && s[0] != '[' {
        if s[0] == '\\' && s.len() >= 2 {
            lemma_tok_len_bound(s.skip(2));
        } else {
            lemma_tok_len_bound(s.skip(1));
        }
    }
}

/// An escaped body is read as a token whole: the token ends after it, however
/// the text goes on.
proof fn lemma_tok_esc(k: Seq<char>, r: Seq<char>)
    ensures
        tok_len(esc_body(k) + r) == esc_body(k).len() + tok_len(r),
    decreases k.len(),
{
    if k.len() == 0 {
        assert(esc_body(k) + r =~= r);
    } else {
        let s = esc_body(k) + r;
        let rest_k = k.skip(1);
        lemma_tok_esc(rest_k, r);
        if special(k[0]) {
            assert(s[0] == '\\');
            assert(s.len() >= 2);
            assert(s.skip(2) =~= esc_body(rest_k) + r);
        } else {
            assert(s[0] == k[0]);
            assert(s[0] != '.' && s[0] != '[' && s[0] != '\\');
            assert(s.skip(1) =~= esc_body(rest_k) + r);
        }
    }
}

/// What follows a segment starts a new one: nothing, a `.` or a `[`.
proof fn lemma_join_rest_head(segs: Seq<SegSpec>)
    ensures
        join_rest(segs).len() == 0 || join_rest(segs)[0] == '.' || join_rest(segs)[0] == '[',
{
    if segs.len() > 0 {
        match segs[0] {
            SegSpec::Key(k) => {
                assert(join_rest(segs)[0] == '.');
            },
            SegSpec::Index(n) => {
                assert(join_rest(segs)[0] == '[');
            },
        }
    }
}

/// A key written as a segment, with a delimiter or the end after it, is
/// read as that key: the token is the whole text of the key.
proof fn lemma_key_step(k: Seq<char>, r: Seq<char>)
    requires
        r.len() == 0 || r[0] == '.' || r[0] == '[',
    ensures
        key_step(key_text(k) + r) == Some((key_text(k).len(), PatSpec::Key(k))),
{
    let s = key_text(k) + r;
    assert(tok_len(r) == 0);
    if k.len() == 0 {
        assert(k =~= Seq::<char>::empty());
        assert(key_text(k) =~= seq!['\\', 'e']);
        assert(s.len() >= 2);
        assert(s[0] == '\\');
        assert(s.skip(2) =~= r);
        assert(tok_len(s) == 2);
        assert(s.take(2) =~= seq!['\\', 'e']);
        assert(key_seg(s.take(2)) == Some(PatSpec::Key(k)));
    } else {
        lemma_tok_esc(k, r);
        lemma_key_text_head(k);
        lemma_key_text_shape(k);
        assert(tok_len(s) == key_text(k).len());
        assert(s.take(key_text(k).len() as int) =~= key_text(k));
        assert(key_seg(key_text(k)) == Some(PatSpec::Key(k)));
    }
}

/// The index `[n]`, with the rest of the path after it, is read as that
/// index, once the rest is read as the segments it is.
proof fn lemma_item_index(n: usize, tail: Seq<SegSpec>)
    ensures
        item(seq!['['] + num_str(n as nat) + seq![']'] + join_rest(tail)) == match rest(
            join_rest(tail),
        ) {
            Some(r) => Some(seq![PatSpec::Index(n)] + r),
            None => None,
        },
{
    let d = num_str(n as nat);
    let t = join_rest(tail);
    let s = seq!['['] + d + seq![']'] + t;
    lemma_num_str(n as nat);
    assert(s[0] == '[');
    assert(s.skip(1) =~= d + seq![']'] + t);
    lemma_close_digits(d, t);
    let j = d.len();
    assert(j >= 1);
    assert(s.skip(1).take(j as int) =~= d);
    assert(s.skip(j as int + 2) =~= t);
    lemma_index_of_num(n);
}

/// A key segment, with the rest of the path after it.
proof fn lemma_item_key(k: Seq<char>, tail: Seq<SegSpec>)
    ensures
        item(key_text(k) + join_rest(tail)) == match rest(join_rest(tail)) {
            Some(r) => Some(seq![PatSpec::Key(k)] + r),
            None => None,
        },
{
    let s = key_text(k) + join_rest(tail);
    lemma_key_text_head(k);
    assert(s[0] == key_text(k)[0]);
    lemma_join_rest_head(tail);
    lemma_key_step(k, join_rest(tail));
    assert(s.skip(key_text(k).len() as int) =~= join_rest(tail));
}

/// A path written by `join_rest` is read back, segment by segment.
proof fn lemma_rest_join(segs: Seq<SegSpec>)
    ensures
        rest(join_rest(segs)) == Some(pats_of(segs)),
    decreases segs.len(), 1nat,
{
    if segs.len() == 0 {
        assert(pats_of(segs) =~= Seq::<PatSpec>::empty());
    } else {
        let tail = segs.skip(1);
        lemma_rest_join(tail);
        assert(pats_of(segs) =~= seq![pat_of(segs[0])] + pats_of(tail));
        match segs[0] {
            SegSpec::Key(k) => {
                let s = join_rest(segs);
                lemma_key_text_head(k);
                assert(s[0] == '.');
                assert(s[1] == key_text(k)[0]);
                assert(s.skip(1) =~= key_text(k) + join_rest(tail));
                lemma_item_key_rest(k, tail);
            },
            SegSpec::Index(n) => {
                lemma_item_index_rest(n, tail);
            },
        }
    }
}

/// `lemma_item_key`, with the rest read as `lemma_rest_join` says.
proof fn lemma_item_key_rest(k: Seq<char>, tail: Seq<SegSpec>)
    ensures
        item(key_text(k) + join_rest(tail)) == Some(seq![PatSpec::Key(k)] + pats_of(tail)),
    decreases tail.len() + 1, 0nat,
{
    lemma_item_key(k, tail);
    lemma_rest_join(tail);
}

/// `lemma_item_index`, with the rest read as `lemma_rest_join` says.
proof fn lemma_item_index_rest(n: usize, tail: Seq<SegSpec>)
    ensures
        item(seq!['['] + num_str(n as nat) + seq![']'] + join_rest(tail)) == Some(
            seq![PatSpec::Index(n)] + pats_of(tail),
        ),
    decreases tail.len() + 1, 0nat,
{
    lemma_item_index(n, tail);
    lemma_rest_join(tail);
}

/// **Round trip.** For every sequence of segments, `split(join(segs))` is
/// `segs`: a path reads back as exactly the sequence it was written from.
pub proof fn theorem_round_trip(segs: Seq<SegSpec>)
    ensures
        split_spec(join_spec(segs)) == Some(segs),
{
    if segs.len() == 0 {
        assert(join_spec(segs) =~= Seq::<char>::empty());
        assert(pats_of(segs) =~= Seq::<PatSpec>::empty());
    } else {
        let tail = segs.skip(1);
        assert(pats_of(segs) =~= seq![pat_of(segs[0])] + pats_of(tail));
        match segs[0] {
            SegSpec::Key(k) => {
                lemma_item_key_rest(k, tail);
                lemma_key_text_head(k);
            },
            SegSpec::Index(n) => {
                lemma_item_index_rest(n, tail);
            },
        }
    }
    let ps = pats_of(segs);
    assert(no_wild(ps)) by {
        assert forall|i: int| 0 <= i < ps.len() implies !is_wild(#[trigger] ps[i]) by {
            assert(ps[i] == pat_of(segs[i]));
        }
    }
    assert(segs_of(ps) =~= segs) by {
        assert forall|i: int| 0 <= i < segs.len() implies segs_of(ps)[i] == #[trigger] segs[i] by {
            assert(ps[i] == pat_of(segs[i]));
        }
    }
}

/// Reading a path back and writing it again gives the same text: the
/// segments `split` returns are written as the text it read.
#[verifier::spinoff_prover]
proof fn lemma_rest_inverse(s: Seq<char>, ps: Seq<PatSpec>)
    requires
        rest(s) == Some(ps),
        no_wild(ps),
    ensures
        join_rest(segs_of(ps)) == s,
    decreases s.len(), 2nat,
{
    if s.len() == 0 {
        assert(ps =~= Seq::<PatSpec>::empty());
        assert(segs_of(ps) =~= Seq::<SegSpec>::empty());
    } else if s[0] == '.' {
        let r = s.skip(1);
        lemma_item_inverse(r, ps);
        let kk = ps[0]->Key_0;
        let segs = segs_of(ps);
        assert(segs[0] == SegSpec::Key(kk));
        assert(segs.skip(1) =~= segs_of(ps.skip(1)));
        assert(s =~= seq!['.'] + r);
    } else {
        lemma_item_inverse(s, ps);
        assert(segs_of(ps)[0] is Index);
    }
}

/// A key token reads as a key segment of its own kind: `\e` the empty key,
/// a lone `*` any key, and any other the key its escapes read as.
proof fn lemma_key_seg_kinds(tok: Seq<char>, g: PatSpec)
    requires
        key_seg(tok) == Some(g),
    ensures
        g is Key || g is AnyKey,
        g is Key ==> (tok == seq!['\\', 'e'] && g->Key_0.len() == 0) || (tok != seq!['\\', 'e']
            && tok != seq!['*'] && tok.len() > 0 && read_body(tok) == Some(g->Key_0)),
{
}

/// A segment and the rest of a list have no wildcard if the list has none.
proof fn lemma_cons_no_wild(g: PatSpec, r: Seq<PatSpec>)
    requires
        no_wild(seq![g] + r),
    ensures
        !is_wild(g),
        no_wild(r),
{
    let ps = seq![g] + r;
    assert(ps[0] == g);
    assert forall|i: int| 0 <= i < r.len() implies !is_wild(#[trigger] r[i]) by {
        assert(ps[i + 1] == r[i]);
    }
}

/// The path segments of a pattern list that starts with `g`.
proof fn lemma_segs_of_cons(g: PatSpec, r: Seq<PatSpec>)
    ensures
        segs_of(seq![g] + r) == seq![seg_of(g)] + segs_of(r),
        segs_of(seq![g] + r).skip(1) == segs_of(r),
{
    assert(segs_of(seq![g] + r) =~= seq![seg_of(g)] + segs_of(r));
    assert(segs_of(seq![g] + r).skip(1) =~= segs_of(r));
}

/// A text with a `[`, then a body, a `]` and the rest, is those parts.
proof fn lemma_split_at_close(s: Seq<char>, j: nat)
    requires
        s.len() > 0,
        s[0] == '[',
        j + 2 <= s.len(),
        s.skip(1)[j as int] == ']',
    ensures
        s == seq!['['] + s.skip(1).take(j as int) + seq![']'] + s.skip(j as int + 2),
{
    assert(s.skip(1)[j as int] == s[j as int + 1]);
    assert(s =~= seq!['['] + s.skip(1).take(j as int) + seq![']'] + s.skip(j as int + 2));
}

/// The text an item was read from is the segments' path: an index.
proof fn lemma_item_inverse_index(s: Seq<char>, ps: Seq<PatSpec>)
    requires
        s.len() > 0,
        s[0] == '[',
        item(s) == Some(ps),
        no_wild(ps),
    ensures
        ps.len() >= 1,
        ps[0] is Index,
        join_spec(segs_of(ps)) == s,
    decreases s.len(), 0nat,
{
    let j = close_at(s.skip(1))->Some_0;
    lemma_close_at(s.skip(1));
    let body = s.skip(1).take(j as int);
    let r = rest(s.skip(j as int + 2))->Some_0;
    let g = ps[0];
    assert(ps =~= seq![g] + r);
    lemma_cons_no_wild(g, r);
    assert(j != 0);
    let n = index_spec(body)->Some_0;
    assert(g == PatSpec::Index(n));
    lemma_index_canonical(body, n);
    lemma_rest_inverse(s.skip(j as int + 2), r);
    lemma_segs_of_cons(g, r);
    lemma_split_at_close(s, j);
    let segs = segs_of(ps);
    assert(segs[0] == SegSpec::Index(n));
    assert(join_spec(segs) == join_rest(segs));
}

/// The text an item was read from is the segments' path: a key.
proof fn lemma_item_inverse_key(s: Seq<char>, ps: Seq<PatSpec>)
    requires
        s.len() > 0,
        s[0] != '[',
        item(s) == Some(ps),
        no_wild(ps),
    ensures
        ps.len() >= 1,
        ps[0] is Key,
        join_spec(segs_of(ps)) == s,
    decreases s.len(), 0nat,
{
    let (k, g) = key_step(s)->Some_0;
    let r = rest(s.skip(k as int))->Some_0;
    assert(ps =~= seq![g] + r);
    assert(!is_wild(g));
    let tok = s.take(k as int);
    assert(k > 0 && k <= s.len());
    lemma_key_seg_kinds(tok, g);
    let kk = g->Key_0;
    assert(g is Key);
    if tok != seq!['\\', 'e'] {
        lemma_esc_read(tok);
        assert(kk.len() > 0) by {
            if kk.len() == 0 {
                assert(esc_body(kk) =~= Seq::<char>::empty());
            }
        }
    } else {
        assert(kk =~= Seq::<char>::empty());
    }
    assert(key_text(kk) == tok);
    lemma_cons_no_wild(g, r);
    lemma_rest_inverse(s.skip(k as int), r);
    lemma_segs_of_cons(g, r);
    let segs = segs_of(ps);
    assert(segs[0] == SegSpec::Key(kk));
    assert(s =~= tok + s.skip(k as int));
}

/// The text an item was read from is the segments' path.
proof fn lemma_item_inverse(s: Seq<char>, ps: Seq<PatSpec>)
    requires
        item(s) == Some(ps),
        no_wild(ps),
    ensures
        ps.len() >= 1,
        s[0] == '[' ==> ps[0] is Index,
        s[0] != '[' ==> ps[0] is Key,
        join_spec(segs_of(ps)) == s,
    decreases s.len(), 1nat,
{
    assert(s.len() > 0);
    if s[0] == '[' {
        lemma_item_inverse_index(s, ps);
    } else {
        lemma_item_inverse_key(s, ps);
    }
}

/// **Nothing malformed is read.** What `split` returns is written back as
/// the text it read: a text that is no path's `join` (a lone `\`, an unclosed
/// `[`, a `\e` beside other characters, a wildcard...) has no segments.
pub proof fn theorem_split_join(s: Seq<char>, segs: Seq<SegSpec>)
    requires
        split_spec(s) == Some(segs),
    ensures
        join_spec(segs) == s,
{
    if s.len() == 0 {
        assert(segs =~= Seq::<SegSpec>::empty());
        assert(join_spec(segs) =~= Seq::<char>::empty());
    } else {
        let ps = parse_spec(s)->Some_0;
        lemma_item_inverse(s, ps);
    }
}

/// **Injective.** Two sequences of segments never join to one text.
pub proof fn theorem_join_injective(a: Seq<SegSpec>, b: Seq<SegSpec>)
    requires
        join_spec(a) == join_spec(b),
    ensures
        a == b,
{
    theorem_round_trip(a);
    theorem_round_trip(b);
}

/// A lone `\` is no path.
pub proof fn lemma_lone_backslash()
    ensures
        split_spec(seq!['\\']) is None,
        split_spec(seq!['a', '\\']) is None,
{
    reveal_with_fuel(tok_len, 3);
    reveal_with_fuel(read_body, 3);
    let lone = seq!['\\'];
    assert(lone.skip(1) =~= Seq::<char>::empty());
    assert(tok_len(lone) == 1);
    assert(lone.take(1) =~= lone);
    assert(read_body(lone) is None);
    let a_lone = seq!['a', '\\'];
    assert(a_lone.skip(1) =~= lone);
    assert(tok_len(a_lone) == 2);
    assert(a_lone.take(2) =~= a_lone);
    assert(read_body(a_lone) is None);
}

/// An unclosed `[` is no path.
pub proof fn lemma_unclosed_index()
    ensures
        split_spec(seq!['[']) is None,
        split_spec(seq!['[', '0']) is None,
        split_spec(seq!['a', '[', '0']) is None,
{
    reveal_with_fuel(tok_len, 3);
    reveal_with_fuel(close_at, 3);
    let open = seq!['['];
    assert(open.skip(1) =~= Seq::<char>::empty());
    let open_0 = seq!['[', '0'];
    assert(open_0.skip(1) =~= seq!['0']);
    assert(seq!['0'].skip(1) =~= Seq::<char>::empty());
    let a_open = seq!['a', '[', '0'];
    assert(a_open.skip(1) =~= open_0);
    assert(tok_len(a_open) == 1);
    assert(a_open.take(1) =~= seq!['a']);
    assert(a_open.skip(1).skip(0) =~= open_0);
    assert(a_open.skip(1).len() > 0);
}

/// A `\e` beside other characters is no path.
pub proof fn lemma_marker_beside()
    ensures
        split_spec(seq!['\\', 'e', 'a']) is None,
        split_spec(seq!['a', '\\', 'e']) is None,
        split_spec(seq!['\\', 'e', '\\', 'e']) is None,
{
    reveal_with_fuel(tok_len, 5);
    reveal_with_fuel(read_body, 5);
    let e_a = seq!['\\', 'e', 'a'];
    assert(e_a.skip(2) =~= seq!['a']);
    assert(seq!['a'].skip(1) =~= Seq::<char>::empty());
    assert(tok_len(e_a) == 3);
    assert(e_a.take(3) =~= e_a);
    assert(read_body(e_a) is None);
    let a_e = seq!['a', '\\', 'e'];
    assert(a_e.skip(1) =~= seq!['\\', 'e']);
    assert(seq!['\\', 'e'].skip(2) =~= Seq::<char>::empty());
    assert(tok_len(a_e) == 3);
    assert(a_e.take(3) =~= a_e);
    assert(read_body(a_e) is None);
    let e_e = seq!['\\', 'e', '\\', 'e'];
    assert(e_e.skip(2) =~= seq!['\\', 'e']);
    assert(tok_len(e_e) == 4);
    assert(e_e.take(4) =~= e_e);
    assert(read_body(e_e) is None);
}

/// A bare `*` is the wildcard for any key; `\*` is the key `*`.
pub proof fn lemma_star()
    ensures
        parse_spec(seq!['*']) == Some(seq![PatSpec::AnyKey]),
        parse_spec(seq!['\\', '*']) == Some(seq![PatSpec::Key(seq!['*'])]),
{
    reveal_with_fuel(tok_len, 3);
    reveal_with_fuel(read_body, 3);
    reveal_with_fuel(item, 2);
    reveal_with_fuel(rest, 2);
    let star = seq!['*'];
    assert(star.skip(1) =~= Seq::<char>::empty());
    assert(tok_len(star) == 1);
    assert(star.take(1) =~= star);
    assert(item(star) == Some(seq![PatSpec::AnyKey]));
    let esc = seq!['\\', '*'];
    assert(esc.skip(2) =~= Seq::<char>::empty());
    assert(tok_len(esc) == 2);
    assert(esc.take(2) =~= esc);
    assert(esc.skip(1) =~= star);
    assert(read_body(esc) == Some(star));
    assert(item(esc) == Some(seq![PatSpec::Key(star)]));
}

// ---- Proofs about matching ----
/// **Covering is matching a prefix.** `p` covers `q` exactly when it matches
/// `q` or one of its prefixes.
pub proof fn theorem_covers_prefix(p: Seq<PatSpec>, q: Seq<SegSpec>)
    ensures
        covers_spec(p, q) <==> exists|n: int|
            0 <= n <= q.len() && matches_spec(p, #[trigger] q.take(n)),
{
    if covers_spec(p, q) {
        let n = p.len() as int;
        assert(matches_spec(p, q.take(n))) by {
            assert forall|i: int| 0 <= i < p.len() implies #[trigger] seg_match(
                p[i],
                q.take(n)[i],
            ) by {
                assert(q.take(n)[i] == q[i]);
            }
        }
    }
    if exists|n: int| 0 <= n <= q.len() && matches_spec(p, #[trigger] q.take(n)) {
        let n = choose|n: int| 0 <= n <= q.len() && matches_spec(p, #[trigger] q.take(n));
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] seg_match(p[i], q[i]) by {
            assert(q.take(n)[i] == q[i]);
        }
    }
}

/// **Covering is monotone.** A pattern that covers a path covers every
/// extension of it: a secret's pattern covers everything below the secret.
pub proof fn theorem_covers_monotone(p: Seq<PatSpec>, q: Seq<SegSpec>, more: Seq<SegSpec>)
    requires
        covers_spec(p, q),
    ensures
        covers_spec(p, q + more),
{
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] seg_match(p[i], (q + more)[i]) by {
        assert((q + more)[i] == q[i]);
    }
}

/// Matching is covering with the same length.
pub proof fn lemma_matches_covers(p: Seq<PatSpec>, q: Seq<SegSpec>)
    requires
        matches_spec(p, q),
    ensures
        covers_spec(p, q),
{
}

/// What each pattern segment matches: a literal key or index only itself,
/// `*` any key and no index, `[]` any index and no key.
pub proof fn lemma_seg_match(a: Seq<char>, n: usize, g: SegSpec)
    ensures
        seg_match(PatSpec::Key(a), g) <==> g == SegSpec::Key(a),
        seg_match(PatSpec::Index(n), g) <==> g == SegSpec::Index(n),
        seg_match(PatSpec::AnyKey, g) <==> g is Key,
        seg_match(PatSpec::AnyIndex, g) <==> g is Index,
{
}

/// `a` and the pieces of `g` written at `at`: a key after the first segment
/// is preceded by `.`.
pub open spec fn piece(at: nat, g: SegSpec) -> Seq<char> {
    match g {
        SegSpec::Key(k) => if at > 0 {
            seq!['.'] + key_text(k)
        } else {
            key_text(k)
        },
        SegSpec::Index(n) => seq!['['] + num_str(n as nat) + seq![']'],
    }
}

/// One more segment of `segs` is written after the ones before it.
proof fn lemma_join_rest_push(a: Seq<SegSpec>, g: SegSpec)
    ensures
        join_rest(a.push(g)) == join_rest(a) + piece(1, g),
    decreases a.len(),
{
    reveal_with_fuel(join_rest, 2);
    if a.len() == 0 {
        let sg = a.push(g);
        assert(sg.len() == 1 && sg[0] == g);
        assert(sg.skip(1) =~= Seq::<SegSpec>::empty());
        assert(join_rest(Seq::<SegSpec>::empty()) =~= Seq::<char>::empty());
        assert(join_rest(a) =~= Seq::<char>::empty());
        match g {
            SegSpec::Key(k) => {
                assert(join_rest(sg) =~= seq!['.'] + key_text(k));
            },
            SegSpec::Index(n) => {
                assert(join_rest(sg) =~= seq!['['] + num_str(n as nat) + seq![']']);
            },
        }
        assert(join_rest(a) + piece(1, g) =~= piece(1, g));
    } else {
        let a1 = a.skip(1);
        lemma_join_rest_push(a1, g);
        assert(a.push(g).skip(1) =~= a1.push(g));
        assert(a.push(g)[0] == a[0]);
        match a[0] {
            SegSpec::Key(k) => {
                assert(join_rest(a.push(g)) =~= seq!['.'] + key_text(k) + (join_rest(a1) + piece(
                    1,
                    g,
                )));
                assert(join_rest(a) + piece(1, g) =~= seq!['.'] + key_text(k) + (join_rest(a1)
                    + piece(1, g)));
            },
            SegSpec::Index(n) => {
                assert(join_rest(a.push(g)) =~= seq!['['] + num_str(n as nat) + seq![']'] + (
                join_rest(a1) + piece(1, g)));
                assert(join_rest(a) + piece(1, g) =~= seq!['['] + num_str(n as nat) + seq![']'] + (
                join_rest(a1) + piece(1, g)));
            },
        }
    }
}

/// One more segment is written after the ones before it, at its place.
proof fn lemma_join_push(a: Seq<SegSpec>, g: SegSpec)
    ensures
        join_spec(a.push(g)) == join_spec(a) + piece(a.len(), g),
{
    reveal_with_fuel(join_rest, 2);
    if a.len() == 0 {
        let sg = a.push(g);
        assert(sg.len() == 1 && sg[0] == g);
        assert(sg.skip(1) =~= Seq::<SegSpec>::empty());
        assert(join_rest(Seq::<SegSpec>::empty()) =~= Seq::<char>::empty());
        assert(join_spec(a) =~= Seq::<char>::empty());
        match g {
            SegSpec::Key(k) => {
                assert(join_spec(sg) =~= key_text(k));
                assert(piece(0, g) =~= key_text(k));
            },
            SegSpec::Index(n) => {
                assert(join_spec(sg) == join_rest(sg));
                assert(join_rest(sg) =~= seq!['['] + num_str(n as nat) + seq![']']);
            },
        }
        assert(join_spec(a) + piece(0, g) =~= piece(0, g));
    } else {
        let a1 = a.skip(1);
        lemma_join_rest_push(a1, g);
        assert(a.push(g).skip(1) =~= a1.push(g));
        assert(a.push(g)[0] == a[0]);
        assert(piece(a.len(), g) == piece(1, g));
        match a[0] {
            SegSpec::Key(k) => {
                assert(join_spec(a.push(g)) =~= key_text(k) + (join_rest(a1) + piece(1, g)));
                assert(join_spec(a) + piece(1, g) =~= key_text(k) + (join_rest(a1) + piece(1, g)));
            },
            SegSpec::Index(n) => {
                assert(join_spec(a.push(g)) == join_rest(a.push(g)));
                assert(join_spec(a) == join_rest(a));
            },
        }
    }
}

/// The monotone prefix: the value of the first `i` digits never exceeds that of
/// the first `j`.
proof fn lemma_dec_take_mono(d: Seq<char>, i: int, j: int)
    requires
        0 <= i <= j <= d.len(),
    ensures
        dec(d.take(i)) <= dec(d.take(j)),
    decreases j - i,
{
    if i < j {
        lemma_dec_take_mono(d, i, j - 1);
        let p = d.take(j);
        assert(p.drop_last() =~= d.take(j - 1));
        reveal_with_fuel(dec, 2);
    }
}

/// `s` with `p` before it, if there is an `s`.
pub open spec fn pre_str(p: Seq<char>, s: Option<Seq<char>>) -> Option<Seq<char>> {
    match s {
        Some(t) => Some(p + t),
        None => None,
    }
}

/// The first `]` of `s` is where it is, when nothing before it is one.
proof fn lemma_close_at_exact(s: Seq<char>, j: nat)
    requires
        j < s.len(),
        s[j as int] == ']',
        forall|i: int| 0 <= i < j ==> s[i] != ']',
    ensures
        close_at(s) == Some(j),
    decreases j,
{
    if j > 0 {
        assert(s[0] != ']');
        let t = s.skip(1);
        assert(t[(j - 1) as int] == s[j as int]);
        assert forall|i: int| 0 <= i < j - 1 implies t[i] != ']' by {
            assert(t[i] == s[i + 1]);
        }
        lemma_close_at_exact(t, (j - 1) as nat);
    }
}

/// With no `]` in `s`, there is no first one.
proof fn lemma_close_at_none(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] != ']',
    ensures
        close_at(s) is None,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.skip(1);
        assert forall|i: int| 0 <= i < t.len() implies t[i] != ']' by {
            assert(t[i] == s[i + 1]);
        }
        lemma_close_at_none(t);
    }
}

/// `p` before the segments `r` reads as, if it reads as some.
pub open spec fn pre_pats(p: Seq<PatSpec>, r: Option<Seq<PatSpec>>) -> Option<Seq<PatSpec>> {
    match r {
        Some(t) => Some(p + t),
        None => None,
    }
}

/// `g` before the segments `r` reads as, if it reads as some.
pub open spec fn pre_cons(g: PatSpec, r: Option<Seq<PatSpec>>) -> Option<Seq<PatSpec>> {
    match r {
        Some(x) => Some(seq![g] + x),
        None => None,
    }
}

/// An item that starts with a key is that key and what follows it.
proof fn lemma_item_key_step(s: Seq<char>, k: nat, g: PatSpec)
    requires
        s.len() > 0,
        s[0] != '[',
        key_step(s) == Some((k, g)),
    ensures
        item(s) == pre_cons(g, rest(s.skip(k as int))),
{
}

/// An item that starts with no key is no item.
proof fn lemma_item_key_none(s: Seq<char>)
    requires
        s.len() > 0,
        s[0] != '[',
        key_step(s) is None,
    ensures
        item(s) is None,
{
}

/// An unclosed `[` starts no item.
proof fn lemma_item_close_none(s: Seq<char>)
    requires
        s.len() > 0,
        s[0] == '[',
        close_at(s.skip(1)) is None,
    ensures
        item(s) is None,
{
}

/// An item that starts with `[`, a body and a `]` is that index and what follows it.
proof fn lemma_item_index_step(s: Seq<char>, j: nat, g: PatSpec)
    requires
        s.len() > 0,
        s[0] == '[',
        close_at(s.skip(1)) == Some(j),
        j + 2 <= s.len(),
        (j == 0 && g == PatSpec::AnyIndex) || (j > 0 && g is Index && index_spec(
            s.skip(1).take(j as int),
        ) == Some(g->Index_0)),
    ensures
        item(s) == pre_cons(g, rest(s.skip(j as int + 2))),
{
}

/// A body that is no index starts no item.
proof fn lemma_item_index_none(s: Seq<char>, j: nat)
    requires
        s.len() > 0,
        s[0] == '[',
        close_at(s.skip(1)) == Some(j),
        j + 2 <= s.len(),
        j > 0,
        index_spec(s.skip(1).take(j as int)) is None,
    ensures
        item(s) is None,
{
}

/// A segment read, the segments before it and what follows it.
proof fn lemma_advance(
    out: Seq<PatSpec>,
    g: PatSpec,
    s0: Seq<char>,
    s2: Seq<char>,
    whole: Option<Seq<PatSpec>>,
)
    requires
        pre_pats(out, item(s0)) == whole,
        item(s0) == pre_cons(g, rest(s2)),
    ensures
        pre_pats(out.push(g), rest(s2)) == whole,
{
    match rest(s2) {
        Some(x) => {
            assert(out + (seq![g] + x) =~= out.push(g) + x);
        },
        None => {},
    }
}

/// What `rest` reads, case by case.
proof fn lemma_rest_cases(s: Seq<char>)
    ensures
        s.len() == 0 ==> rest(s) == Some(Seq::<PatSpec>::empty()),
        s.len() > 0 && s[0] == '.' && (s.len() == 1 || s[1] == '[') ==> rest(s) is None,
        s.len() > 1 && s[0] == '.' && s[1] != '[' ==> rest(s) == item(s.skip(1)),
        s.len() > 0 && s[0] == '[' ==> rest(s) == item(s),
        s.len() > 0 && s[0] != '.' && s[0] != '[' ==> rest(s) is None,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn key(text: &str) -> Segment {
        Segment::Key(text.to_owned())
    }

    fn pat(text: &str) -> Vec<PatSeg> {
        parse_pattern(text).unwrap_or_else(|| panic!("not a pattern: {text:?}"))
    }

    fn path(text: &str) -> Vec<Segment> {
        split(text).unwrap_or_else(|| panic!("not a path: {text:?}"))
    }

    #[test]
    fn a_path_is_keys_joined_by_dots_and_indexes_after_their_list() {
        let segments = [
            key("queries"),
            Segment::Index(0),
            key("query"),
            Segment::Index(12),
        ];
        assert_eq!(join(&segments), "queries[0].query[12]");
        assert_eq!(split("queries[0].query[12]"), Some(segments.to_vec()));
        assert_eq!(
            join(&[key("properties"), key("enabled")]),
            "properties.enabled"
        );
        assert_eq!(join(&[key("properties")]), "properties");
        assert_eq!(join(&[]), "");
        assert_eq!(split(""), Some(Vec::new()));
        assert_eq!(join(&[Segment::Index(3)]), "[3]");
        assert_eq!(split("[3]"), Some(vec![Segment::Index(3)]));
        assert_eq!(
            split("a[1][2].b"),
            Some(vec![
                key("a"),
                Segment::Index(1),
                Segment::Index(2),
                key("b")
            ])
        );
        assert_eq!(
            join(&[key("a"), Segment::Index(1), Segment::Index(2), key("b")]),
            "a[1][2].b"
        );
    }

    #[test]
    fn a_key_holding_a_special_character_is_escaped() {
        assert_eq!(escape("a.b"), "a\\.b");
        assert_eq!(escape("a[0]"), "a\\[0\\]");
        assert_eq!(escape("*"), "\\*");
        assert_eq!(escape("a\\b"), "a\\\\b");
        assert_eq!(escape("é.ü"), "é\\.ü");
        assert_eq!(escape(""), "\\e");
        assert_eq!(escape("e"), "e");
        assert_eq!(escape("plain_key-1"), "plain_key-1");
        assert_eq!(
            join(&[key("a.b"), key("c*"), Segment::Index(1)]),
            "a\\.b.c\\*[1]"
        );
        assert_eq!(join(&[key("a"), key("")]), "a.\\e");
    }

    /// Every key over the special characters, `e` and a letter, up to three
    /// characters, and the empty key.
    fn keys() -> Vec<String> {
        let alphabet = [".", "[", "]", "*", "\\", "e", "a"];
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..3 {
            let mut next = Vec::new();
            for prefix in &layer {
                for letter in alphabet {
                    next.push(format!("{prefix}{letter}"));
                }
            }
            all.extend(next.iter().cloned());
            layer = next;
        }
        all
    }

    #[test]
    fn split_reads_back_what_join_wrote() {
        let keys = keys();
        for first in &keys {
            let one = vec![key(first)];
            assert_eq!(split(&join(&one)), Some(one.clone()), "{first:?}");
        }
        for first in keys.iter().step_by(7) {
            for second in keys.iter().step_by(5) {
                for segments in [
                    vec![key(first), key(second)],
                    vec![key(first), Segment::Index(7), key(second)],
                    vec![
                        Segment::Index(0),
                        key(first),
                        Segment::Index(10),
                        Segment::Index(2),
                    ],
                ] {
                    assert_eq!(
                        split(&join(&segments)),
                        Some(segments.clone()),
                        "{segments:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn join_is_injective() {
        let keys = keys();
        let mut seen = std::collections::BTreeMap::new();
        for first in &keys {
            let one = vec![key(first)];
            assert_eq!(seen.insert(join(&one), one.clone()), None, "{first:?}");
        }
        for first in keys.iter().step_by(3) {
            for second in keys.iter().step_by(3) {
                let two = vec![key(first), key(second)];
                let text = join(&two);
                assert_eq!(seen.insert(text.clone(), two.clone()), None, "{text}");
            }
        }
        // The cases that would collide without the escapes.
        assert_ne!(join(&[key("a.b")]), join(&[key("a"), key("b")]));
        assert_ne!(join(&[key("a[0]")]), join(&[key("a"), Segment::Index(0)]));
        assert_ne!(join(&[key("")]), join(&[]));
        assert_ne!(join(&[key("a"), key("")]), join(&[key("a")]));
    }

    #[test]
    fn text_that_is_not_a_path_does_not_split() {
        for bad in [
            ".",
            "a.",
            ".a",
            "a..b",
            "a.[0]",
            "[",
            "[0",
            "[x]",
            "[01]",
            "[-1]",
            "a]",
            "a\\",
            "a\\x",
            "a*b",
            "**",
            "a[0]b",
            "\\ea",
            "a\\e",
            "[99999999999999999999999]",
            // A wildcard is a pattern's, not a path's.
            "*",
            "[]",
            "a.*",
            "a[]",
        ] {
            assert_eq!(split(bad), None, "{bad:?}");
        }
        // Patterns share the grammar but for the wildcards.
        for bad in [".", "a.", "a..b", "[", "[x]", "a*b", "**", "a\\x"] {
            assert_eq!(parse_pattern(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_pattern_is_its_segments_with_wildcards() {
        assert_eq!(
            parse_pattern("actions[].params"),
            Some(vec![
                PatSeg::Key("actions".into()),
                PatSeg::AnyIndex,
                PatSeg::Key("params".into())
            ])
        );
        assert_eq!(
            parse_pattern("action.*"),
            Some(vec![PatSeg::Key("action".into()), PatSeg::AnyKey])
        );
        assert_eq!(parse_pattern("\\*"), Some(vec![PatSeg::Key("*".into())]));
        assert_eq!(
            parse_pattern("a[2]"),
            Some(vec![PatSeg::Key("a".into()), PatSeg::Index(2)])
        );
        assert_eq!(parse_pattern(""), Some(Vec::new()));
        assert_eq!(
            parse_pattern("a\\.b"),
            Some(vec![PatSeg::Key("a.b".into())])
        );
    }

    #[test]
    fn a_pattern_matches_segment_by_segment() {
        let yes = |p: &str, q: &str| assert!(matches(&pat(p), &path(q)), "{p} {q}");
        let no = |p: &str, q: &str| assert!(!matches(&pat(p), &path(q)), "{p} {q}");
        yes("properties.enabled", "properties.enabled");
        yes("actions[].params", "actions[0].params");
        yes("actions[].params", "actions[17].params");
        yes("action.*", "action.email");
        yes("*", "anything");
        yes("[]", "[4]");
        yes("a[2]", "a[2]");
        yes("", "");
        no("a[2]", "a[3]");
        no("actions[].params", "actions[0].params.token");
        no("actions[].params", "actions[0]");
        no("action.*", "action");
        no("action.*", "action.a.b");
        no("a", "b");
        // `*` is a key, `[]` an index: neither matches the other.
        no("*", "[0]");
        no("[]", "a");
        // A key holding the characters, escaped, matches only itself and `*`.
        yes("a\\.b", "a\\.b");
        no("a\\.b", "a.b");
        yes("*", "a\\.b");
        yes("\\*", "\\*");
        no("\\*", "x");
        no("*", "x.y");
    }

    #[test]
    fn a_pattern_covers_its_path_and_everything_below_it() {
        let yes = |p: &str, q: &str| assert!(covers(&pat(p), &path(q)), "{p} {q}");
        let no = |p: &str, q: &str| assert!(!covers(&pat(p), &path(q)), "{p} {q}");
        yes("message", "message");
        yes("actions[].params", "actions[0].params");
        yes("actions[].params", "actions[0].params.token.value");
        yes("queries", "queries[0].query");
        yes("", "anything");
        yes("action.*", "action.email.to");
        no("action.*", "action");
        no("actions[].params", "actions[0].param");
        no("actions[].params", "actions[0]");
        no("a.b", "a");
        no("message", "messages");
        // A secret under a key holding a `.` stays covered: the key is one
        // segment, not two.
        yes("a\\.b", "a\\.b.token");
        no("a.b", "a\\.b");
        no("a\\.b", "a.b");
        yes("*", "a\\.b.token");
    }

    #[test]
    fn the_text_forms_read_a_pattern_and_match_nothing_when_it_is_not_one() {
        let here = path("a.b");
        assert!(matches_text("a.b", &here));
        assert!(!matches_text("a", &here));
        assert!(covers_text("a", &here));
        assert!(!matches_text("a..b", &here));
        assert!(!covers_text("a..b", &here));
    }
}
