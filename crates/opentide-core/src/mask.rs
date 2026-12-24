//! Masking known secrets and whole-word identifiers out of text, proved with
//! Verus (#2632, `.agents/skills/verus/SKILL.md`): the kernel every place that
//! hides a credential from what it writes uses (the command line's redactor and
//! `share`, the connectors' answers, the cassettes).
//!
//! Plan §3 invariant 9: no credential in a log, a report or a recording. The
//! literal passes this replaces were `str::replace` over the secrets in turn,
//! longest first, which leaks in two ways. Two secrets that overlap
//! (`12345678AB` and `ABCDEFGH` over `12345678ABCDEFGH`) leave the second's
//! tail in clear once the first is replaced; and a mask can join its
//! neighbours into a secret that holds a mask character (`Pr0d-key-admin*` and
//! `swordfish42` over `Pr0d-key-adminswordfish42`, masked by `***`, leave
//! `Pr0d-key-admin***`).
//!
//! Proved for every text and every list of secrets, over bytes, whatever
//! their lengths and the mask's:
//!
//! - [`mask_pass`]: every byte covered by a *live* occurrence of any secret
//!   (one holding at least one byte no mask wrote), those that overlap one
//!   another included, is masked, and every other byte is copied in place with
//!   its flag. The text becomes `render`: each maximal cluster of overlapping
//!   live occurrences (a run) replaced, as a whole, by the mask, whose bytes are
//!   flagged as written by it. On the first pass no byte is flagged, so every
//!   occurrence is live and every byte any secret covers is masked.
//! - [`scrub`]: the passes, from the text with no byte flagged, until no live
//!   occurrence is left; the result is reached by a chain of passes each
//!   meeting `mask_pass`'s contract (`chain`). Every occurrence left lies
//!   wholly in bytes masks wrote, so it reveals nothing of the input, and when
//!   every secret holds a byte the mask does not, none is left at all, and
//!   masking the result again gives it back (idempotent). Text that holds no
//!   secret comes back as it is. It ends: each pass masks only runs that hold
//!   an input byte, so each takes at least one away (`falses`).
//! - [`mask_words`]: an identifier is replaced only as a whole word, with no
//!   word character before it and none after (`prod` does not eat
//!   `production`), the first of the list that matches, left to right.
//! - [`word_tables`]: the tables `mask_words` reads. An ASCII byte makes a
//!   word exactly when it is a letter, a digit, `_` or `-`, and every flag sits
//!   on a char boundary; whether a non-ASCII character makes a word is
//!   `char::is_alphanumeric`'s answer, trusted only to return.
//!
//! Each secret is searched with memchr's substring search (`datasets::find`,
//! trusted: docs/internal/proofs.md), so a pass costs what the searches do.
//!
//! [`mask_secrets`] and [`mask_identifiers`] read and write `str`: a secret
//! begins at a character boundary and ends at one, since both are UTF-8, so
//! the result is UTF-8. A normal build erases the specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_spec::{lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{is_char_boundary, valid_utf8};

/// Whether `pat` occurs in `s` at `i`.
#[verus_spec(r =>
    requires
        i <= s.len(),
    ensures
        r == (pat@.len() <= s@.len() - i && s@.subrange(i as int, (i + pat.len()) as int) == pat@),
)]
pub(crate) fn matches_here(s: &[u8], pat: &[u8], i: usize) -> bool {
    if pat.len() > s.len() - i {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= pat.len(),
            i + pat.len() <= s.len(),
            forall|j: int| 0 <= j < k ==> s@[i as int + j] == pat@[j],
        decreases pat.len() - k,
    ))]
    while k < pat.len() {
        if s[i + k] != pat[k] {
            proof! {
                assert(s@.subrange(i as int, (i + pat.len()) as int)[k as int] == s@[i as int + k]);
            }
            return false;
        }
        k += 1;
    }
    proof! {
        assert(s@.subrange(i as int, (i + pat.len()) as int) =~= pat@);
    }
    true
}

/// Whether `[a, a + n)` holds a byte no mask wrote.
#[verus_spec(r => requires a + n <= mine@.len(), ensures r == live(mine@, a as nat, n as nat))]
fn live_span(mine: &[bool], a: usize, n: usize) -> bool {
    // `a + n` fits: it is at most the slice's length.
    let end = if n <= mine.len() - a {
        a + n
    } else {
        mine.len()
    };
    let mut p = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= p <= end,
            end == a + n,
            end <= mine@.len(),
            forall|q: nat| a <= q < p ==> #[trigger] mine@[q as int],
        decreases end - p,
    ))]
    while p < end {
        if !mine[p] {
            proof! {
                assert(!mine@[p as int] && a <= p as nat && (p as nat) < a + n);
            }
            return true;
        }
        p += 1;
    }
    false
}

/// For each byte, the end of the longest live occurrence of a secret that
/// starts there: each secret's occurrences found with memchr's substring
/// search, so the table costs what the searches do.
#[verus_verify(rlimit(100))]
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    clippy::len_zero,
    reason = "two loops and their proof; Verus reasons about `len`, not `is_empty`"
)]
#[verus_spec(r =>
    requires
        mine@.len() == text@.len(),
    ensures
        r@.len() == text@.len(),
        forall|i: int|
            0 <= i < text@.len() ==> reach_ok(text@, mine@, sv(secrets), i as nat, #[trigger] r@[i] as nat),
)]
fn reach_table(text: &[u8], mine: &[bool], secrets: &[&[u8]]) -> Vec<usize> {
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= text.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == j,
        decreases text.len() - i,
    ))]
    while i < text.len() {
        r.push(i);
        i += 1;
    }
    proof_decl! { let ghost n_text = text@.len(); }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= secrets.len(),
            mine@.len() == text@.len(),
            r@.len() == text@.len(),
            forall|i: int| 0 <= i < text@.len() ==> i <= #[trigger] r@[i] <= text@.len(),
            forall|i: int, j: int|
                0 <= i < text@.len() && 0 <= j < k && #[trigger] live_at(
                    text@,
                    mine@,
                    sv(secrets)[j],
                    i as nat,
                ) ==> i + sv(secrets)[j].len() <= #[trigger] r@[i],
            forall|i: int|
                0 <= i < text@.len() && #[trigger] r@[i] > i ==> exists|j: int|
                    0 <= j < k && #[trigger] live_at(text@, mine@, sv(secrets)[j], i as nat) && i
                        + sv(secrets)[j].len() == r@[i],
        decreases secrets.len() - k,
    ))]
    while k < secrets.len() {
        let s = secrets[k];
        proof! {
            assert(sv(secrets)[k as int] == s@);
        }
        let mut pos: usize = 0;
        if s.len() > 0 {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    pos <= text.len(),
                    s.len() > 0,
                    k < secrets.len(),
                    sv(secrets)[k as int] == s@,
                    mine@.len() == text@.len(),
                    r@.len() == text@.len(),
                    forall|i: int| 0 <= i < text@.len() ==> i <= #[trigger] r@[i] <= text@.len(),
                    forall|i: int, j: int|
                        0 <= i < text@.len() && 0 <= j < k && #[trigger] live_at(
                            text@,
                            mine@,
                            sv(secrets)[j],
                            i as nat,
                        ) ==> i + sv(secrets)[j].len() <= #[trigger] r@[i],
                    forall|a: int|
                        0 <= a < pos && #[trigger] live_at(text@, mine@, s@, a as nat) ==> a
                            + s@.len() <= r@[a],
                    forall|i: int|
                        0 <= i < text@.len() && #[trigger] r@[i] > i ==> exists|j: int|
                            0 <= j <= k && #[trigger] live_at(text@, mine@, sv(secrets)[j], i as nat)
                                && i + sv(secrets)[j].len() == r@[i],
                decreases text.len() - pos,
            ))]
            while pos < text.len() {
                let (_, rest) = text.split_at(pos);
                match crate::datasets::find(rest, s) {
                    None => {
                        proof! {
                            assert forall|a: int|
                                pos <= a < text@.len() implies !#[trigger] occurs_at(
                                text@,
                                s@,
                                a as nat,
                            ) by {
                                if occurs_at(text@, s@, a as nat) {
                                    assert(rest@.subrange(a - pos, a - pos + s@.len()) =~= text@.subrange(
                                        a,
                                        a + s@.len(),
                                    ));
                                    assert(crate::datasets::occurs_at(rest@, s@, a - pos));
                                }
                            }
                        }
                        pos = text.len();
                    }
                    Some(off) => {
                        let a = pos + off;
                        proof! {
                            assert(rest@.subrange(off as int, off + s@.len()) =~= text@.subrange(
                                a as int,
                                a + s@.len(),
                            ));
                            assert(occurs_at(text@, s@, a as nat));
                            assert forall|b: int| pos <= b < a implies !#[trigger] occurs_at(
                                text@,
                                s@,
                                b as nat,
                            ) by {
                                if occurs_at(text@, s@, b as nat) {
                                    assert(rest@.subrange(b - pos, b - pos + s@.len()) =~= text@.subrange(
                                        b,
                                        b + s@.len(),
                                    ));
                                    assert(crate::datasets::occurs_at(rest@, s@, b - pos));
                                }
                            }
                        }
                        let end = a + s.len();
                        proof_decl! { let ghost before = r@; }
                        if live_span(mine, a, s.len()) && end > r[a] {
                            r.set(a, end);
                            proof! {
                                assert(live_at(text@, mine@, sv(secrets)[k as int], a as nat));
                                assert forall|i: int|
                                    0 <= i < text@.len() && #[trigger] r@[i] > i implies exists|j: int|
                                    0 <= j <= k && #[trigger] live_at(
                                        text@,
                                        mine@,
                                        sv(secrets)[j],
                                        i as nat,
                                    ) && i + sv(secrets)[j].len() == r@[i] by {
                                    if i != a {
                                        assert(r@[i] == before[i]);
                                    } else {
                                        assert(0 <= k <= k && live_at(
                                            text@,
                                            mine@,
                                            sv(secrets)[k as int],
                                            i as nat,
                                        ) && i + sv(secrets)[k as int].len() == r@[i]);
                                    }
                                }
                            };
                        }
                        pos = a + 1;
                    }
                }
            }
        }
        proof! {
            assert forall|i: int, j: int|
                0 <= i < text@.len() && 0 <= j < k + 1 && #[trigger] live_at(
                    text@,
                    mine@,
                    sv(secrets)[j],
                    i as nat,
                ) implies i + sv(secrets)[j].len() <= #[trigger] r@[i] by {
                if j == k {
                    assert(live_at(text@, mine@, s@, i as nat));
                }
            }
        }
        k += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < text@.len() implies reach_ok(
            text@,
            mine@,
            sv(secrets),
            i as nat,
            #[trigger] r@[i] as nat,
        ) by {
            assert(i <= r@[i] <= text@.len());
        }
    }
    r
}

/// `text` with every byte any occurrence of any secret covers masked: each
/// maximal cluster of occurrences that overlap one another is replaced, as a
/// whole, by `mask`, and the rest is copied as it is.
#[verus_verify(rlimit(200))]
#[expect(clippy::too_many_lines, reason = "one loop and its proof")]
#[verus_spec(r =>
    requires
        mine@.len() == text@.len(),
    ensures
        exists|runs: Seq<(nat, nat)>|
            #[trigger] pass_runs(text@, mine@, sv(secrets), mask@, r.0@, r.1@, runs),
        r.2 == has_live(text@, mine@, sv(secrets)),
        r.0@.len() == r.1@.len(),
)]
pub fn mask_pass(
    text: &[u8],
    mine: &[bool],
    secrets: &[&[u8]],
    mask: &[u8],
) -> (Vec<u8>, Vec<bool>, bool) {
    let table = reach_table(text, mine, secrets);
    let mut out: Vec<u8> = Vec::new();
    let mut out_mine: Vec<bool> = Vec::new();
    let mut any = false;
    proof_decl! { let ghost mut runs: Seq<(nat, nat)> = Seq::empty(); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= text.len(),
            runs_ok(runs, i as nat),
            out@ == render(text@, runs, mask@, i as nat),
            mine@.len() == text@.len(),
            table@.len() == text@.len(),
            forall|q: int|
                0 <= q < text@.len() ==> reach_ok(text@, mine@, sv(secrets), q as nat, #[trigger] table@[q] as nat),
            out_mine@ == render(mine@, runs, written(mask@.len()), i as nat),
            any == (runs.len() > 0),
            forall|p: nat| #[trigger] in_run(runs, p) ==> covers_live(text@, mine@, sv(secrets), p),
            forall|p: nat|
                p < i && !in_run(runs, p) ==> !#[trigger] covers_live(text@, mine@, sv(secrets), p),
            forall|x: int|
                0 <= x < runs.len() ==> holds_live(text@, mine@, sv(secrets),
                    (#[trigger] runs[x]).0,
                    runs[x].1,
                ),
            forall|a: nat, k: int|
                a < i && 0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k],
                    a,
                ) ==> a + sv(secrets)[k].len() <= i,
        decreases text.len() - i,
    ))]
    while i < text.len() {
        let r = table[i];
        proof! {
            assert(reach_ok(text@, mine@, sv(secrets), i as nat, table@[i as int] as nat));
        }
        if r == i {
            out.push(text[i]);
            out_mine.push(mine[i]);
            proof! {
                assert(render(mine@, runs, written(mask@.len()), i as nat + 1) =~= render(mine@, runs, written(mask@.len()), i as nat).push(mine@[i as int])) by {
                    if runs.len() > 0 {
                        assert(mine@.subrange(runs.last().1 as int, i as int + 1) =~= mine@.subrange(
                            runs.last().1 as int,
                            i as int,
                        ).push(mine@[i as int]));
                    } else {
                        assert(mine@.take(i as int + 1) =~= mine@.take(i as int).push(mine@[i as int]));
                    }
                }
                let n = runs.len() as int;
                assert(render(text@, runs, mask@, i as nat + 1) =~= render(text@, runs, mask@, i as nat).push(text@[i as int])) by {
                    if runs.len() > 0 {
                        assert(text@.subrange(runs.last().1 as int, i as int + 1) =~= text@.subrange(
                            runs.last().1 as int,
                            i as int,
                        ).push(text@[i as int]));
                    } else {
                        assert(text@.take(i as int + 1) =~= text@.take(i as int).push(text@[i as int]));
                    }
                }
                assert forall|p: nat| p < i + 1 && !in_run(runs, p) implies !#[trigger] covers_live(text@, mine@, sv(secrets),
                    p,
                ) by {
                    if p == i {
                        if covers_live(text@, mine@, sv(secrets), p) {
                            let k = choose|k: int, a: nat|
                                0 <= k < sv(secrets).len() && live_at(text@, mine@, sv(secrets)[k], a)
                                    && a <= p && p < a + sv(secrets)[k].len();
                            assert(false);
                        }
                    }
                }
            }
            i += 1;
        } else {
            let mut j = i + 1;
            let mut end = r;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < j <= end <= text.len(),
                    table@.len() == text@.len(),
                    forall|q: int|
                        0 <= q < text@.len() ==> reach_ok(text@, mine@, sv(secrets), q as nat, #[trigger] table@[q] as nat),
                    r <= end,
                    r > i,
                    exists|k: int|
                        0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k],
                            i as nat,
                        ) && i + sv(secrets)[k].len() == r,
                    forall|p: nat| i <= p < end ==> covers_live(text@, mine@, sv(secrets), p),
                    forall|a: nat, k: int|
                        i <= a < j && 0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k],
                            a,
                        ) ==> a + sv(secrets)[k].len() <= end,
                decreases text.len() - j,
            ))]
            while j < end {
                let reach = table[j];
                proof! {
                    assert(reach_ok(text@, mine@, sv(secrets), j as nat, table@[j as int] as nat));
                }
                if reach > end {
                    proof! {
                        let k = choose|k: int|
                            0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k],
                                j as nat,
                            ) && j + sv(secrets)[k].len() == reach;
                        assert forall|p: nat| i <= p < reach implies covers_live(text@, mine@, sv(secrets), p) by {
                            if p >= end {
                                assert(live_at(text@, mine@, sv(secrets)[k], j as nat));
                            }
                        }
                    }
                    end = reach;
                }
                j += 1;
            }
            proof_decl! { let ghost old_runs = runs; }
            proof_decl! { let ghost old_out = out@; }
            proof_decl! { let ghost old_mine = out_mine@; }
            out.extend_from_slice(mask);
            let mut q: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    q <= mask.len(),
                    out_mine@ == old_mine + written(q as nat),
                decreases mask.len() - q,
            ))]
            while q < mask.len() {
                out_mine.push(true);
                q += 1;
                proof! {
                    assert(out_mine@ =~= old_mine + written(q as nat));
                };
            }
            any = true;
            proof! {
                assert(render(mine@, runs.push((i as nat, end as nat)), written(mask@.len()), end as nat) =~= render(
                    mine@,
                    runs,
                    written(mask@.len()),
                    i as nat,
                ) + written(mask@.len()) + mine@.subrange(end as int, end as int)) by {
                    assert(runs.push((i as nat, end as nat)).drop_last() =~= runs);
                }
                assert(mine@.subrange(end as int, end as int) =~= Seq::<bool>::empty());
                assert(out_mine@ =~= old_mine + written(mask@.len()));
                runs = runs.push((i as nat, end as nat));
                assert(j == end);
                assert(runs.drop_last() =~= old_runs);
                assert(runs.last() == (i as nat, end as nat));
                assert(render(text@, runs, mask@, end as nat) =~= render(
                    text@,
                    old_runs,
                    mask@,
                    i as nat,
                ) + mask@ + text@.subrange(end as int, end as int));
                assert(text@.subrange(end as int, end as int) =~= Seq::<u8>::empty());
                assert(out@ =~= old_out + mask@);
                assert(runs_ok(runs, end as nat)) by {
                    assert forall|x: int, y: int| 0 <= x < y < runs.len() implies #[trigger] runs[x].1
                        <= #[trigger] runs[y].0 by {
                        assert(runs_ok(old_runs, i as nat));
                        assert(forall|z: int|
                            0 <= z < old_runs.len() ==> #[trigger] old_runs[z].1 <= i as nat);
                        assert(runs[x] == old_runs[x]);
                        if y < old_runs.len() {
                            assert(runs[y] == old_runs[y]);
                        }
                    }
                    assert forall|x: int| 0 <= x < runs.len() implies #[trigger] runs[x].0 < runs[x].1 by {
                        if x < old_runs.len() {
                            assert(runs[x] == old_runs[x]);
                        }
                    }
                    assert forall|x: int| 0 <= x < runs.len() implies #[trigger] runs[x].1 <= end by {
                        if x < old_runs.len() {
                            assert(runs[x] == old_runs[x]);
                        }
                    }
                }
                let k0 = choose|k: int|
                    0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k], i as nat)
                        && i + sv(secrets)[k].len() == r;
                assert(holds_live(text@, mine@, sv(secrets), i as nat, end as nat)) by {
                    assert(live_at(text@, mine@, sv(secrets)[k0], i as nat));
                }
                assert forall|x: int| 0 <= x < runs.len() implies holds_live(text@, mine@, sv(secrets),
                    (#[trigger] runs[x]).0,
                    runs[x].1,
                ) by {
                    if x < old_runs.len() {
                        assert(runs[x] == old_runs[x]);
                    }
                }
                assert forall|p: nat| #[trigger] in_run(runs, p) implies covers_live(text@, mine@, sv(secrets),
                    p,
                ) by {
                    let x = choose|x: int| 0 <= x < runs.len() && #[trigger] runs[x].0 <= p && p < runs[x].1;
                    if x < old_runs.len() {
                        assert(runs[x] == old_runs[x]);
                        assert(in_run(old_runs, p));
                    }
                }
                assert forall|p: nat| p < end && !in_run(runs, p) implies !#[trigger] covers_live(text@, mine@, sv(secrets),
                    p,
                ) by {
                    if p < i {
                        assert(!in_run(old_runs, p)) by {
                            if in_run(old_runs, p) {
                                let x = choose|x: int| 0 <= x < old_runs.len() && #[trigger] old_runs[x].0 <= p && p < old_runs[x].1;
                                assert(runs[x] == old_runs[x]);
                                assert(in_run(runs, p));
                            }
                        }
                    } else {
                        assert(runs[runs.len() - 1].0 <= p && p < runs[runs.len() - 1].1);
                        assert(in_run(runs, p));
                    }
                }
            }
            i = end;
        }
    }
    proof! {
        assert(pass_runs(text@, mine@, sv(secrets), mask@, out@, out_mine@, runs));
        lemma_render_len(text@, mine@, runs, mask@, written(mask@.len()), text@.len());
        if has_live(text@, mine@, sv(secrets)) {
            let (k, a) = choose|k: int, a: nat|
                0 <= k < sv(secrets).len() && #[trigger] live_at(text@, mine@, sv(secrets)[k], a);
            assert(covers_live(text@, mine@, sv(secrets), a));
            assert(in_run(runs, a));
        }
        if runs.len() > 0 {
            assert(holds_live(text@, mine@, sv(secrets), runs[0].0, runs[0].1));
        }
    }
    let result = (out, out_mine, any);
    proof! {
        assert(pass_runs(text@, mine@, sv(secrets), mask@, result.0@, result.1@, runs));
    }
    result
}

/// `text` with every secret masked, and then every occurrence that holds
/// something of the input masked again, until none does: a mask can join its
/// neighbours into a secret (a secret holding `*`, masked by `***`). The
/// passes are a chain of [`mask_pass`] from `text` with no byte written by a
/// mask; each one masks a run only where a live occurrence is, which takes at
/// least one input byte away, so it ends for every secret and every mask.
#[verus_verify(rlimit(100))]
#[verus_spec(out =>
    ensures
        exists|texts: Seq<Seq<u8>>, mines: Seq<Seq<bool>>|
            {
                &&& #[trigger] chain(texts, mines, sv(secrets), mask@)
                &&& texts[0] == text@
                &&& mines[0] == all_input(text@.len())
                &&& texts.last() == out@
                &&& mines.last().len() == out@.len()
                &&& !has_live(out@, mines.last(), sv(secrets))
                &&& forall|p: int|
                    0 <= p < out@.len() && #[trigger] mines.last()[p] ==> mask@.contains(out@[p])
            },
        !has_occurrence(text@, sv(secrets)) ==> out@ == text@,
        !made_of_mask(sv(secrets), mask@) ==> !has_occurrence(out@, sv(secrets)),
)]
pub fn scrub(text: &[u8], secrets: &[&[u8]], mask: &[u8]) -> Vec<u8> {
    let mut cur: Vec<u8> = Vec::new();
    cur.extend_from_slice(text);
    let mut mine: Vec<bool> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mine.len() <= text.len(),
            mine@ == all_input(mine@.len()),
        decreases text.len() - mine.len(),
    ))]
    while mine.len() < text.len() {
        mine.push(false);
        proof! {
            assert(mine@ =~= all_input(mine@.len()));
        };
    }
    proof_decl! { let ghost mut texts: Seq<Seq<u8>> = seq![cur@]; }
    proof_decl! { let ghost mut mines: Seq<Seq<bool>> = seq![mine@]; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cur@.len() == mine@.len(),
            chain(texts, mines, sv(secrets), mask@),
            texts[0] == text@,
            mines[0] == all_input(text@.len()),
            texts.last() == cur@,
            mines.last() == mine@,
            forall|p: int| 0 <= p < cur@.len() && #[trigger] mine@[p] ==> mask@.contains(cur@[p]),
            !has_occurrence(text@, sv(secrets)) ==> cur@ == text@ && mine@ == all_input(text@.len()),
        decreases falses(mine@),
    ))]
    loop {
        let (next, next_mine, any) = mask_pass(&cur, &mine, secrets, mask);
        if !any {
            proof! {
                if !made_of_mask(sv(secrets), mask@) && has_occurrence(cur@, sv(secrets)) {
                    let (k, a) = choose|k: int, a: nat|
                        0 <= k < sv(secrets).len() && #[trigger] occurs_at(cur@, sv(secrets)[k], a);
                    let s = sv(secrets)[k];
                    if !live(mine@, a, s.len()) {
                        assert(mask_bytes_only(s, mask@)) by {
                        assert forall|j: int| 0 <= j < s.len() implies mask@.contains(#[trigger] s[j]) by {
                            assert(cur@.subrange(a as int, (a + s.len()) as int)[j] == cur@[a + j]);
                            let q: nat = (a + j) as nat;
                            assert(mine@[q as int]);
                        }
                        }
                    }
                    assert(live_at(cur@, mine@, s, a));
                }
            }
            return cur;
        }
        proof! {
            let runs = choose|runs: Seq<(nat, nat)>|
                #[trigger] pass_runs(cur@, mine@, sv(secrets), mask@, next@, next_mine@, runs);
            assert(pass(cur@, mine@, sv(secrets), mask@, next@, next_mine@));
            lemma_render_mine(cur@, mine@, runs, mask@, cur@.len());
            assert forall|x: int|
                0 <= x < runs.len() implies exists|p: int|
                    (#[trigger] runs[x]).0 <= p < runs[x].1 && !mine@[p] by {
                assert(holds_live(cur@, mine@, sv(secrets), runs[x].0, runs[x].1));
                let (k, a) = choose|k: int, a: nat|
                    0 <= k < sv(secrets).len() && #[trigger] live_at(cur@, mine@, sv(secrets)[k], a)
                        && runs[x].0 <= a && a + sv(secrets)[k].len() <= runs[x].1;
                let p = choose|p: nat| a <= p < a + sv(secrets)[k].len() && !#[trigger] mine@[p as int];
                assert(runs[x].0 <= p as int && (p as int) < runs[x].1 && !mine@[p as int]);
            }
            let (k, a) = choose|k: int, a: nat|
                0 <= k < sv(secrets).len() && #[trigger] live_at(cur@, mine@, sv(secrets)[k], a);
            assert(covers_live(cur@, mine@, sv(secrets), a));
            assert(in_run(runs, a));
            lemma_render_falses(mine@, runs, mask@.len(), cur@.len());
            assert(mine@.take(cur@.len() as int) =~= mine@);
            if !has_occurrence(text@, sv(secrets)) {
                assert(occurs_at(cur@, sv(secrets)[k], a));
            }
            let old_texts = texts;
            let old_mines = mines;
            texts = texts.push(next@);
            mines = mines.push(next_mine@);
            assert forall|i: int| 0 <= i < texts.len() - 1 implies #[trigger] pass(
                texts[i],
                mines[i],
                sv(secrets),
                mask@,
                texts[i + 1],
                mines[i + 1],
            ) by {
                if i < old_texts.len() - 1 {
                    assert(pass(old_texts[i], old_mines[i], sv(secrets), mask@, old_texts[i + 1], old_mines[i + 1]));
                }
            }
        }
        cur = next;
        mine = next_mine;
    }
}

/// The end of the longest identifier that starts at byte `i` of `text` as a
/// whole word, or `i` when none does.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
#[verus_spec(r =>
    requires
        i < text.len(),
        word_before.len() == text.len() + 1,
        word_at.len() == text.len() + 1,
    ensures
        word_reach(text@, sv(ids), word_before@, word_at@, i as nat, r as nat),
)]
fn word_end(text: &[u8], ids: &[&[u8]], word_before: &[bool], word_at: &[bool], i: usize) -> usize {
    let mut end = i;
    if i > 0 && word_before[i] {
        return end;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= ids.len(),
            i <= end <= text.len(),
            i < text.len(),
            word_before.len() == text.len() + 1,
            word_at.len() == text.len() + 1,
            !(i > 0 && word_before@[i as int]),
            end > i ==> ident_run(text@, sv(ids), word_before@, word_at@, i as nat, end as nat),
            forall|j: int|
                0 <= j < k && #[trigger] occurs_at(text@, sv(ids)[j], i as nat) && whole_word(
                    word_before@,
                    word_at@,
                    i as nat,
                    i as nat + sv(ids)[j].len(),
                    text@.len(),
                ) ==> i + sv(ids)[j].len() <= end,
        decreases ids.len() - k,
    ))]
    while k < ids.len() {
        let id = ids[k];
        proof! {
            assert(sv(ids)[k as int] == id@);
        }
        if id.len() > end - i
            && matches_here(text, id, i)
            && !(id.len() < text.len() - i && word_at[i + id.len()])
        {
            end = i + id.len();
            proof! {
                assert(occurs_at(text@, sv(ids)[k as int], i as nat));
            }
        }
        k += 1;
    }
    end
}

/// `text` with every byte of each identifier that is a whole word (no word
/// char just before it, none just after) masked: each maximal cluster of
/// identifiers that overlap one another is replaced, as a whole, by `mask`,
/// and the rest is copied as it is. `prod` does not eat `production`; of
/// `acme.corp` and `corp.internal`, `acme.corp.internal` leaves nothing.
#[verus_verify(rlimit(100))]
#[expect(clippy::too_many_lines, reason = "one loop and its proof")]
#[verus_spec(out =>
    requires
        word_before.len() == text.len() + 1,
        word_at.len() == text.len() + 1,
    ensures
        exists|runs: Seq<(nat, nat)>|
            #[trigger] word_runs(text@, sv(ids), word_before@, word_at@, mask@, out@, runs),
)]
pub fn mask_words(
    text: &[u8],
    ids: &[&[u8]],
    word_before: &[bool],
    word_at: &[bool],
    mask: &[u8],
) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    proof_decl! { let ghost mut runs: Seq<(nat, nat)> = Seq::empty(); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= text.len(),
            word_before.len() == text.len() + 1,
            word_at.len() == text.len() + 1,
            runs_ok(runs, i as nat),
            out@ == render(text@, runs, mask@, i as nat),
            forall|p: nat| #[trigger] in_run(runs, p) ==> covers_word(
                text@,
                sv(ids),
                word_before@,
                word_at@,
                p,
            ),
            forall|p: nat|
                p < i && !in_run(runs, p) ==> !#[trigger] covers_word(
                    text@,
                    sv(ids),
                    word_before@,
                    word_at@,
                    p,
                ),
            forall|a: nat, e: nat|
                a < i && #[trigger] ident_run(text@, sv(ids), word_before@, word_at@, a, e) ==> e
                    <= i,
        decreases text.len() - i,
    ))]
    while i < text.len() {
        let first = word_end(text, ids, word_before, word_at, i);
        if first == i {
            out.push(text[i]);
            proof! {
                assert(render(text@, runs, mask@, i as nat + 1) =~= render(
                    text@,
                    runs,
                    mask@,
                    i as nat,
                ).push(text@[i as int])) by {
                    if runs.len() > 0 {
                        assert(text@.subrange(runs.last().1 as int, i as int + 1) =~= text@.subrange(
                            runs.last().1 as int,
                            i as int,
                        ).push(text@[i as int]));
                    } else {
                        assert(text@.take(i as int + 1) =~= text@.take(i as int).push(
                            text@[i as int],
                        ));
                    }
                }
                assert(!covers_word(text@, sv(ids), word_before@, word_at@, i as nat)) by {
                    if covers_word(text@, sv(ids), word_before@, word_at@, i as nat) {
                        let (a, e) = choose|a: nat, e: nat|
                            #[trigger] ident_run(text@, sv(ids), word_before@, word_at@, a, e) && a
                                <= i && i < e;
                        lemma_word_reach(text@, sv(ids), word_before@, word_at@, a, e, first as nat);
                    }
                }
                assert forall|a: nat, e: nat|
                    a < i + 1 && #[trigger] ident_run(
                        text@,
                        sv(ids),
                        word_before@,
                        word_at@,
                        a,
                        e,
                    ) implies e <= i + 1 by {
                    if a == i {
                        lemma_word_reach(text@, sv(ids), word_before@, word_at@, a, e, first as nat);
                    }
                }
            }
            i += 1;
        } else {
            let mut j = i + 1;
            let mut end = first;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < j <= end <= text.len(),
                    word_before.len() == text.len() + 1,
                    word_at.len() == text.len() + 1,
                    forall|p: nat|
                        i <= p < end ==> #[trigger] covers_word(
                            text@,
                            sv(ids),
                            word_before@,
                            word_at@,
                            p,
                        ),
                    forall|a: nat, e: nat|
                        a < j && #[trigger] ident_run(
                            text@,
                            sv(ids),
                            word_before@,
                            word_at@,
                            a,
                            e,
                        ) ==> e <= end,
                decreases text.len() - j,
            ))]
            while j < end {
                let reach = word_end(text, ids, word_before, word_at, j);
                proof! {
                    assert forall|a: nat, e: nat|
                        a < j + 1 && #[trigger] ident_run(
                            text@,
                            sv(ids),
                            word_before@,
                            word_at@,
                            a,
                            e,
                        ) implies e <= end || e <= reach by {
                        if a == j {
                            lemma_word_reach(text@, sv(ids), word_before@, word_at@, a, e, reach as nat);
                        }
                    }
                }
                if reach > end {
                    proof! {
                        assert forall|p: nat| i <= p < reach implies #[trigger] covers_word(
                            text@,
                            sv(ids),
                            word_before@,
                            word_at@,
                            p,
                        ) by {
                            if p >= end {
                                assert(ident_run(
                                    text@,
                                    sv(ids),
                                    word_before@,
                                    word_at@,
                                    j as nat,
                                    reach as nat,
                                ));
                            }
                        }
                    }
                    end = reach;
                }
                j += 1;
            }
            proof_decl! { let ghost old_runs = runs; }
            proof_decl! { let ghost old_out = out@; }
            out.extend_from_slice(mask);
            proof! {
                runs = runs.push((i as nat, end as nat));
                assert(runs.drop_last() =~= old_runs);
                assert(runs.last() == (i as nat, end as nat));
                assert(text@.subrange(end as int, end as int) =~= Seq::<u8>::empty());
                assert(render(text@, runs, mask@, end as nat) =~= render(
                    text@,
                    old_runs,
                    mask@,
                    i as nat,
                ) + mask@ + text@.subrange(end as int, end as int));
                assert(out@ =~= old_out + mask@);
                assert(runs_ok(runs, end as nat)) by {
                    assert(forall|z: int|
                        0 <= z < old_runs.len() ==> #[trigger] old_runs[z].1 <= i as nat);
                    assert forall|x: int, y: int| 0 <= x < y < runs.len() implies #[trigger] runs[x].1
                        <= #[trigger] runs[y].0 by {
                        assert(runs[x] == old_runs[x]);
                        if y < old_runs.len() {
                            assert(runs[y] == old_runs[y]);
                        }
                    }
                    assert forall|x: int| 0 <= x < runs.len() implies #[trigger] runs[x].0 < runs[x].1 by {
                        if x < old_runs.len() {
                            assert(runs[x] == old_runs[x]);
                        }
                    }
                    assert forall|x: int| 0 <= x < runs.len() implies #[trigger] runs[x].1 <= end by {
                        if x < old_runs.len() {
                            assert(runs[x] == old_runs[x]);
                        }
                    }
                }
                assert forall|p: nat| #[trigger] in_run(runs, p) implies covers_word(
                    text@,
                    sv(ids),
                    word_before@,
                    word_at@,
                    p,
                ) by {
                    let x = choose|x: int|
                        0 <= x < runs.len() && #[trigger] runs[x].0 <= p && p < runs[x].1;
                    if x < old_runs.len() {
                        assert(runs[x] == old_runs[x]);
                        assert(in_run(old_runs, p));
                    }
                }
                assert forall|p: nat| p < end && !in_run(runs, p) implies !#[trigger] covers_word(
                    text@,
                    sv(ids),
                    word_before@,
                    word_at@,
                    p,
                ) by {
                    if p < i {
                        if in_run(old_runs, p) {
                            let x = choose|x: int|
                                0 <= x < old_runs.len() && #[trigger] old_runs[x].0 <= p && p
                                    < old_runs[x].1;
                            assert(runs[x] == old_runs[x]);
                            assert(in_run(runs, p));
                        }
                    } else {
                        assert(runs[runs.len() - 1].0 <= p && p < runs[runs.len() - 1].1);
                        assert(in_run(runs, p));
                    }
                }
            }
            i = end;
        }
    }
    proof! {
        assert(word_runs(text@, sv(ids), word_before@, word_at@, mask@, out@, runs));
    }
    out
}

/// Whether the non-ASCII character that starts at byte `at` of `text` makes a
/// word: `char::is_alphanumeric`, whose answer no proof reads (it is only
/// specified to return, `opentide_spec::std_specs`).
#[verus_spec(requires is_char_boundary(text.spec_bytes(), at as int))]
fn alphanumeric_at(text: &str, at: usize) -> bool {
    let (_, rest) = text.split_at(at);
    let mut chars = rest.chars();
    match chars.next() {
        Some(c) => c.is_alphanumeric(),
        None => false,
    }
}

/// The width of the UTF-8 character whose lead byte is `b`.
#[verus_spec(r => ensures r == lead_width(b))]
fn width(b: u8) -> usize {
    if b < 0x80 {
        1
    } else if b < 0xe0 {
        2
    } else if b < 0xf0 {
        3
    } else {
        4
    }
}

/// The word tables of `text`, `(word_before, word_at)`: `word_at[i]` when the
/// character that starts at byte `i` makes a word, `word_before[i]` when the
/// one that ends there does. An ASCII byte makes a word exactly when it is a
/// letter, a digit, `_` or `-` (`ascii_word`); another character when
/// `char::is_alphanumeric` says so. Every flag sits on a char boundary.
#[verus_spec(r =>
    ensures
        r.0@.len() == text.spec_bytes().len() + 1,
        r.1@.len() == text.spec_bytes().len() + 1,
        forall|i: int|
            0 <= i < text.spec_bytes().len() && #[trigger] text.spec_bytes()[i] < 0x80u8 ==> r.1@[i]
                == ascii_word(text.spec_bytes()[i]) && r.0@[i + 1] == ascii_word(text.spec_bytes()[i]),
        forall|i: int|
            0 <= i <= text.spec_bytes().len() && #[trigger] r.1@[i] ==> is_char_boundary(
                text.spec_bytes(),
                i,
            ),
        forall|i: int|
            0 <= i <= text.spec_bytes().len() && #[trigger] r.0@[i] ==> is_char_boundary(
                text.spec_bytes(),
                i,
            ),
)]
pub fn word_tables(text: &str) -> (Vec<bool>, Vec<bool>) {
    let bytes = text.as_bytes();
    proof_decl! { let ghost b = bytes@; }
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        vstd::utf8::is_char_boundary_start_end_of_seq(b);
    }
    let n = bytes.len();
    let mut before: Vec<bool> = Vec::new();
    let mut at_: Vec<bool> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            before@.len() <= n + 1,
            at_@.len() == before@.len(),
            forall|i: int| 0 <= i < before@.len() ==> !#[trigger] before@[i],
            forall|i: int| 0 <= i < at_@.len() ==> !#[trigger] at_@[i],
        decreases n + 1 - before.len(),
    ))]
    while before.len() <= n {
        before.push(false);
        at_.push(false);
    }
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == b.len(),
            bytes@ == b,
            b == text.spec_bytes(),
            valid_utf8(b),
            at <= n,
            is_char_boundary(b, at as int),
            before@.len() == n + 1,
            at_@.len() == n + 1,
            forall|i: int| at < i <= n ==> !#[trigger] before@[i],
            forall|i: int| at <= i <= n ==> !#[trigger] at_@[i],
            forall|i: int|
                0 <= i < at && #[trigger] b[i] < 0x80u8 ==> at_@[i] == ascii_word(b[i]) && before@[i
                    + 1] == ascii_word(b[i]),
            forall|i: int| 0 <= i <= n && #[trigger] at_@[i] ==> is_char_boundary(b, i),
            forall|i: int| 0 <= i <= n && #[trigger] before@[i] ==> is_char_boundary(b, i),
        decreases n - at,
    ))]
    while at < n {
        let lead = bytes[at];
        let w = width(lead);
        proof! {
            lemma_char_end(b, at as int);
            assert forall|i: int| at < i < at + w implies !(#[trigger] b[i] < 0x80u8) by {
                if b[i] < 0x80u8 {
                    lemma_ascii_char(b, i);
                    lemma_char_within(b, at as int, i);
                }
            }
        }
        let word = if w == 1 {
            matches!(lead, 0x30..=0x39 | 0x41..=0x5a | 0x61..=0x7a | 0x5f | 0x2d)
        } else {
            alphanumeric_at(text, at)
        };
        proof_decl! { let ghost old_before = before@; }
        proof_decl! { let ghost old_at = at_@; }
        if word {
            at_.set(at, true);
            before.set(at + w, true);
        }
        proof! {
            assert forall|i: int|
                0 <= i < at + w && #[trigger] b[i] < 0x80u8 implies at_@[i] == ascii_word(b[i])
                && before@[i + 1] == ascii_word(b[i]) by {
                if i == at {
                    assert(lead == b[i]);
                    assert(w == 1);
                    assert(word == ascii_word(b[i]));
                } else if i > at {
                    assert(!(b[i] < 0x80u8));
                } else {
                    assert(old_at[i] == ascii_word(b[i]) && old_before[i + 1] == ascii_word(b[i]));
                    assert(i + 1 <= at);
                    if word {
                        assert(i != at + w - 1 || i + 1 != at + w);
                    }
                }
            }
            assert forall|i: int| 0 <= i <= n && #[trigger] at_@[i] implies is_char_boundary(b, i) by {
                if i != at {
                    assert(at_@[i] == old_at[i]);
                }
            }
            assert forall|i: int| 0 <= i <= n && #[trigger] before@[i] implies is_char_boundary(
                b,
                i,
            ) by {
                if i != at + w {
                    assert(before@[i] == old_before[i]);
                }
            }
        }
        at += w;
    }
    (before, at_)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The secrets as byte sequences.
pub open spec fn sv(secrets: &[&[u8]]) -> Seq<Seq<u8>> {
    Seq::new(secrets@.len(), |k: int| secrets@[k]@)
}

/// A secret occurs in `text` at `i`.
pub open spec fn occurs_at(text: Seq<u8>, s: Seq<u8>, i: nat) -> bool {
    s.len() > 0 && i + s.len() <= text.len() && text.subrange(i as int, (i + s.len()) as int) == s
}

/// Some occurrence of some secret covers the byte at `p`.
pub open spec fn covers(text: Seq<u8>, secrets: Seq<Seq<u8>>, p: nat) -> bool {
    exists|k: int, a: nat|
        0 <= k < secrets.len() && #[trigger] occurs_at(text, secrets[k], a) && a <= p && p < a
            + secrets[k].len()
}

/// Some secret occurs in `text`.
pub open spec fn has_occurrence(text: Seq<u8>, secrets: Seq<Seq<u8>>) -> bool {
    exists|k: int, a: nat| 0 <= k < secrets.len() && #[trigger] occurs_at(text, secrets[k], a)
}

/// At least one byte of `[a, a + n)` was not written by a mask: it holds
/// something of the input.
pub open spec fn live(mine: Seq<bool>, a: nat, n: nat) -> bool {
    exists|p: nat| a <= p < a + n && !#[trigger] mine[p as int]
}

/// A secret occurs at `a` and holds something of the input.
pub open spec fn live_at(text: Seq<u8>, mine: Seq<bool>, s: Seq<u8>, a: nat) -> bool {
    occurs_at(text, s, a) && live(mine, a, s.len())
}

/// Some live occurrence of some secret covers the byte at `p`.
pub open spec fn covers_live(
    text: Seq<u8>,
    mine: Seq<bool>,
    secrets: Seq<Seq<u8>>,
    p: nat,
) -> bool {
    exists|k: int, a: nat|
        0 <= k < secrets.len() && #[trigger] live_at(text, mine, secrets[k], a) && a <= p && p < a
            + secrets[k].len()
}

/// Some secret occurs live in `text`.
pub open spec fn has_live(text: Seq<u8>, mine: Seq<bool>, secrets: Seq<Seq<u8>>) -> bool {
    exists|k: int, a: nat| 0 <= k < secrets.len() && #[trigger] live_at(text, mine, secrets[k], a)
}

/// A whole live occurrence of a secret lies in `[start, end)`.
pub open spec fn holds_live(
    text: Seq<u8>,
    mine: Seq<bool>,
    secrets: Seq<Seq<u8>>,
    start: nat,
    end: nat,
) -> bool {
    exists|k: int, a: nat|
        0 <= k < secrets.len() && #[trigger] live_at(text, mine, secrets[k], a) && start <= a && a
            + secrets[k].len() <= end
}

/// `r` is the end of the longest live occurrence at `i`, or `i` when none.
pub open spec fn reach_ok(
    text: Seq<u8>,
    mine: Seq<bool>,
    secrets: Seq<Seq<u8>>,
    i: nat,
    r: nat,
) -> bool {
    &&& i <= r <= text.len()
    &&& forall|k: int|
        0 <= k < secrets.len() && #[trigger] live_at(text, mine, secrets[k], i) ==> i
            + secrets[k].len() <= r
    &&& r > i ==> exists|k: int|
        0 <= k < secrets.len() && #[trigger] live_at(text, mine, secrets[k], i) && i
            + secrets[k].len() == r
}

/// No mask wrote any byte: every occurrence is live.
pub open spec fn all_input(n: nat) -> Seq<bool> {
    Seq::new(n, |_p: int| false)
}

/// What a mask writes: `n` bytes, each written by it.
pub open spec fn written(n: nat) -> Seq<bool> {
    Seq::new(n, |_p: int| true)
}

// ---------------------------------------------------------------------------
// One pass.
/// Runs `[start, end)` of a text of `upto` bytes, each non-empty, in order,
/// none overlapping the next.
pub open spec fn runs_ok(runs: Seq<(nat, nat)>, upto: nat) -> bool {
    &&& forall|i: int| 0 <= i < runs.len() ==> #[trigger] runs[i].0 < runs[i].1
    &&& forall|i: int, j: int|
        0 <= i < j < runs.len() ==> #[trigger] runs[i].1 <= #[trigger] runs[j].0
    &&& forall|i: int| 0 <= i < runs.len() ==> #[trigger] runs[i].1 <= upto
}

/// The byte `p` lies in one of `runs`.
pub open spec fn in_run(runs: Seq<(nat, nat)>, p: nat) -> bool {
    exists|i: int| 0 <= i < runs.len() && #[trigger] runs[i].0 <= p && p < runs[i].1
}

/// The first `upto` bytes of `text` with each of `runs` replaced by `mask`.
pub open spec fn render<T>(text: Seq<T>, runs: Seq<(nat, nat)>, mask: Seq<T>, upto: nat) -> Seq<T>
    decreases runs.len(),
{
    if runs.len() == 0 {
        text.take(upto as int)
    } else {
        let run = runs.last();
        render(text, runs.drop_last(), mask, run.0) + mask + text.subrange(
            run.1 as int,
            upto as int,
        )
    }
}

/// The bytes of `s` no mask wrote.
pub open spec fn falses(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        falses(s.drop_last()) + if s.last() {
            0nat
        } else {
            1nat
        }
    }
}

/// `falses` of a concatenation is the sum.
proof fn lemma_falses_concat(a: Seq<bool>, b: Seq<bool>)
    ensures
        falses(a + b) == falses(a) + falses(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_falses_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A mask's bytes are all written by it.
proof fn lemma_falses_written(n: nat)
    ensures
        falses(written(n)) == 0,
    decreases n,
{
    if n > 0 {
        lemma_falses_written((n - 1) as nat);
        assert(written(n).drop_last() =~= written((n - 1) as nat));
    }
}

/// A sequence with a byte no mask wrote counts it.
proof fn lemma_falses_some(s: Seq<bool>, p: int)
    requires
        0 <= p < s.len(),
        !s[p],
    ensures
        falses(s) >= 1,
    decreases s.len(),
{
    if p < s.len() - 1 {
        lemma_falses_some(s.drop_last(), p);
    }
}

/// `runs` well formed below `upto` are well formed below the last one's start.
proof fn lemma_runs_prefix(runs: Seq<(nat, nat)>, upto: nat)
    requires
        runs_ok(runs, upto),
        runs.len() > 0,
    ensures
        runs_ok(runs.drop_last(), runs.last().0),
        runs.last().0 < runs.last().1 <= upto,
{
    let prev = runs.drop_last();
    let run = runs.last();
    assert(runs[runs.len() - 1] == run);
    assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].1 <= run.0 by {
        assert(prev[x] == runs[x]);
    }
    assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].0 < prev[x].1 by {
        assert(prev[x] == runs[x]);
    }
    assert forall|x: int, y: int| 0 <= x < y < prev.len() implies #[trigger] prev[x].1
        <= #[trigger] prev[y].0 by {
        assert(prev[x] == runs[x] && prev[y] == runs[y]);
    }
}

/// Rendering the text and the mask-written flags over the same runs keeps
/// them in step: one flag a byte, and a byte flagged written is a byte of the
/// mask when every flagged byte of the input was.
proof fn lemma_render_mine(
    text: Seq<u8>,
    mine: Seq<bool>,
    runs: Seq<(nat, nat)>,
    mask: Seq<u8>,
    upto: nat,
)
    requires
        runs_ok(runs, upto),
        upto <= text.len(),
        mine.len() == text.len(),
        forall|p: int| 0 <= p < upto && #[trigger] mine[p] ==> mask.contains(text[p]),
    ensures
        render(text, runs, mask, upto).len() == render(mine, runs, written(mask.len()), upto).len(),
        forall|p: int|
            0 <= p < render(text, runs, mask, upto).len() && #[trigger] render(
                mine,
                runs,
                written(mask.len()),
                upto,
            )[p] ==> mask.contains(render(text, runs, mask, upto)[p]),
    decreases runs.len(),
{
    let rt = render(text, runs, mask, upto);
    let rm = render(mine, runs, written(mask.len()), upto);
    if runs.len() == 0 {
        assert forall|p: int| 0 <= p < rt.len() && #[trigger] rm[p] implies mask.contains(
            rt[p],
        ) by {
            assert(rm[p] == mine[p] && rt[p] == text[p]);
        }
    } else {
        lemma_runs_prefix(runs, upto);
        let prev = runs.drop_last();
        let run = runs.last();
        lemma_render_mine(text, mine, prev, mask, run.0);
        let a = render(text, prev, mask, run.0);
        let b = render(mine, prev, written(mask.len()), run.0);
        let ta = text.subrange(run.1 as int, upto as int);
        let tb = mine.subrange(run.1 as int, upto as int);
        assert(rt == a + mask + ta);
        assert(rm == b + written(mask.len()) + tb);
        assert forall|p: int| 0 <= p < rt.len() && #[trigger] rm[p] implies mask.contains(
            rt[p],
        ) by {
            if p < a.len() {
                assert(rm[p] == b[p] && rt[p] == a[p]);
            } else if p < a.len() + mask.len() {
                assert(rt[p] == mask[p - a.len()]);
            } else {
                let q = p - a.len() - mask.len();
                assert(rm[p] == tb[q] && rt[p] == ta[q]);
                assert(tb[q] == mine[run.1 + q] && ta[q] == text[run.1 + q]);
            }
        }
    }
}

/// The text and the flags rendered over the same runs have one length.
proof fn lemma_render_len(
    text: Seq<u8>,
    mine: Seq<bool>,
    runs: Seq<(nat, nat)>,
    mask: Seq<u8>,
    w: Seq<bool>,
    upto: nat,
)
    requires
        runs_ok(runs, upto),
        upto <= text.len(),
        mine.len() == text.len(),
        w.len() == mask.len(),
    ensures
        render(text, runs, mask, upto).len() == render(mine, runs, w, upto).len(),
    decreases runs.len(),
{
    if runs.len() > 0 {
        lemma_runs_prefix(runs, upto);
        lemma_render_len(text, mine, runs.drop_last(), mask, w, runs.last().0);
    }
}

/// Each run that holds a byte no mask wrote takes at least that byte away
/// from the input's: the measure the passes decrease.
proof fn lemma_render_falses(mine: Seq<bool>, runs: Seq<(nat, nat)>, n: nat, upto: nat)
    requires
        runs_ok(runs, upto),
        upto <= mine.len(),
        forall|x: int|
            0 <= x < runs.len() ==> exists|p: int|
                (#[trigger] runs[x]).0 <= p < runs[x].1 && !mine[p],
    ensures
        falses(render(mine, runs, written(n), upto)) + runs.len() <= falses(mine.take(upto as int)),
    decreases runs.len(),
{
    if runs.len() > 0 {
        lemma_runs_prefix(runs, upto);
        let prev = runs.drop_last();
        let run = runs.last();
        assert forall|x: int| 0 <= x < prev.len() implies exists|p: int|
            (#[trigger] prev[x]).0 <= p < prev[x].1 && !mine[p] by {
            assert(prev[x] == runs[x]);
        }
        lemma_render_falses(mine, prev, n, run.0);
        let head = mine.take(run.0 as int);
        let mid = mine.subrange(run.0 as int, run.1 as int);
        let tail = mine.subrange(run.1 as int, upto as int);
        assert(mine.take(upto as int) =~= head + mid + tail);
        lemma_falses_concat(head + mid, tail);
        lemma_falses_concat(head, mid);
        let b = render(mine, prev, written(n), run.0);
        lemma_falses_concat(b + written(n), tail);
        lemma_falses_concat(b, written(n));
        lemma_falses_written(n);
        assert(runs[runs.len() - 1] == run);
        let p = choose|p: int| run.0 <= p < run.1 && !mine[p];
        assert(mid[p - run.0] == mine[p]);
        lemma_falses_some(mid, p - run.0);
    }
}

/// One pass over `text`, whose bytes `mine` says a mask wrote, gives `out`
/// and `out_mine` by `runs`: every byte a live occurrence of a secret covers
/// is in a run, every run holds one and is replaced by `mask`, and every other
/// byte is copied in place with its flag.
pub open spec fn pass_runs(
    text: Seq<u8>,
    mine: Seq<bool>,
    secrets: Seq<Seq<u8>>,
    mask: Seq<u8>,
    out: Seq<u8>,
    out_mine: Seq<bool>,
    runs: Seq<(nat, nat)>,
) -> bool {
    &&& runs_ok(runs, text.len())
    &&& out == render(text, runs, mask, text.len())
    &&& out_mine == render(mine, runs, written(mask.len()), text.len())
    &&& forall|p: nat| #[trigger] in_run(runs, p) ==> covers_live(text, mine, secrets, p)
    &&& forall|p: nat|
        p < text.len() && #[trigger] covers_live(text, mine, secrets, p) ==> in_run(runs, p)
    &&& forall|x: int|
        0 <= x < runs.len() ==> holds_live(text, mine, secrets, (#[trigger] runs[x]).0, runs[x].1)
}

/// One pass of [`mask_pass`] leads from `text` to `out`.
pub open spec fn pass(
    text: Seq<u8>,
    mine: Seq<bool>,
    secrets: Seq<Seq<u8>>,
    mask: Seq<u8>,
    out: Seq<u8>,
    out_mine: Seq<bool>,
) -> bool {
    exists|runs: Seq<(nat, nat)>| #[trigger]
        pass_runs(text, mine, secrets, mask, out, out_mine, runs)
}

/// Each text of `texts` is the pass of the one before.
pub open spec fn chain(
    texts: Seq<Seq<u8>>,
    mines: Seq<Seq<bool>>,
    secrets: Seq<Seq<u8>>,
    mask: Seq<u8>,
) -> bool {
    &&& texts.len() == mines.len()
    &&& texts.len() >= 1
    &&& forall|i: int|
        0 <= i < texts.len() - 1 ==> #[trigger] pass(
            texts[i],
            mines[i],
            secrets,
            mask,
            texts[i + 1],
            mines[i + 1],
        )
}

/// Every byte of `s` is a byte of the mask.
pub open spec fn mask_bytes_only(s: Seq<u8>, mask: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> mask.contains(#[trigger] s[j])
}

/// Some secret is made of the mask's bytes alone: only such a secret can lie
/// wholly in what masks wrote.
pub open spec fn made_of_mask(secrets: Seq<Seq<u8>>, mask: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < secrets.len() && #[trigger] mask_bytes_only(secrets[k], mask)
}

// ---------------------------------------------------------------------------
// Whole words.
/// `[start, end)` is a whole word of `text`: no word char just before it and
/// none just after, as `word_before[i]` (the char that ends at `i` is a word
/// char) and `word_at[i]` (the char that starts at `i` is) say.
pub open spec fn whole_word(
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    start: nat,
    end: nat,
    len: nat,
) -> bool {
    &&& !(start > 0 && word_before[start as int])
    &&& !(end < len && word_at[end as int])
}

/// `[start, end)` is an identifier of the list, and a whole word.
pub open spec fn ident_run(
    text: Seq<u8>,
    ids: Seq<Seq<u8>>,
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    start: nat,
    end: nat,
) -> bool {
    &&& exists|k: int|
        0 <= k < ids.len() && #[trigger] occurs_at(text, ids[k], start) && start + ids[k].len()
            == end
    &&& whole_word(word_before, word_at, start, end, text.len())
}

/// Whether an identifier of the list, a whole word, covers byte `p`.
pub open spec fn covers_word(
    text: Seq<u8>,
    ids: Seq<Seq<u8>>,
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    p: nat,
) -> bool {
    exists|a: nat, e: nat|
        #[trigger] ident_run(text, ids, word_before, word_at, a, e) && a <= p && p < e
}

/// `end` is the end of the longest identifier that starts at `i` as a whole
/// word, or `i` when none does.
pub open spec fn word_reach(
    text: Seq<u8>,
    ids: Seq<Seq<u8>>,
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    i: nat,
    end: nat,
) -> bool {
    &&& i <= end <= text.len()
    &&& end > i ==> ident_run(text, ids, word_before, word_at, i, end)
    &&& forall|j: int|
        0 <= j < ids.len() && #[trigger] occurs_at(text, ids[j], i) && whole_word(
            word_before,
            word_at,
            i,
            i + ids[j].len(),
            text.len(),
        ) ==> i + ids[j].len() <= end
}

/// `out` is `text` with `runs` masked, which hold exactly the bytes a listed
/// identifier covers as a whole word: none of one is left, and nothing else
/// is taken.
pub open spec fn word_runs(
    text: Seq<u8>,
    ids: Seq<Seq<u8>>,
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    mask: Seq<u8>,
    out: Seq<u8>,
    runs: Seq<(nat, nat)>,
) -> bool {
    &&& runs_ok(runs, text.len())
    &&& out == render(text, runs, mask, text.len())
    &&& forall|p: nat| #[trigger] in_run(runs, p) ==> covers_word(text, ids, word_before, word_at, p)
    &&& forall|p: nat|
        p < text.len() && !in_run(runs, p) ==> !#[trigger] covers_word(
            text,
            ids,
            word_before,
            word_at,
            p,
        )
}

/// Every identifier that starts at `a` as a whole word ends by its reach.
proof fn lemma_word_reach(
    text: Seq<u8>,
    ids: Seq<Seq<u8>>,
    word_before: Seq<bool>,
    word_at: Seq<bool>,
    a: nat,
    e: nat,
    end: nat,
)
    requires
        ident_run(text, ids, word_before, word_at, a, e),
        word_reach(text, ids, word_before, word_at, a, end),
    ensures
        e <= end,
{
    let k = choose|k: int|
        0 <= k < ids.len() && #[trigger] occurs_at(text, ids[k], a) && a + ids[k].len() == e;
    assert(occurs_at(text, ids[k], a));
}

/// An ASCII byte that makes a word: a letter, a digit, `_` or `-`.
pub open spec fn ascii_word(b: u8) -> bool {
    (0x30u8 <= b <= 0x39u8) || (0x41u8 <= b <= 0x5au8) || (0x61u8 <= b <= 0x7au8) || b == 0x5fu8
        || b == 0x2du8
}

} // verus!

/// The text of bytes a masking pass wrote. They are UTF-8: the text and the
/// mask are, and a secret (itself UTF-8) starts at a character boundary and
/// ends at one, so a pass copies and replaces whole characters.
fn text_of(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes)
        .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned())
}

/// `text` with every occurrence of every secret replaced by `mask`, the
/// occurrences that overlap one another as one ([`mask_pass`]); when every
/// secret is longer than `mask`, again until the result holds no secret
/// ([`scrub`]). An empty secret is no secret.
#[must_use]
pub fn mask_secrets(text: &str, secrets: &[&str], mask: &str) -> String {
    let secrets: Vec<&[u8]> = secrets.iter().map(|secret| secret.as_bytes()).collect();
    text_of(scrub(text.as_bytes(), &secrets, mask.as_bytes()))
}

/// `text` with every identifier that is a whole word replaced by `mask`
/// ([`mask_words`]), over the word tables [`word_tables`] builds: a word is
/// made of letters, digits, `_` and `-`, and of the other characters
/// `char::is_alphanumeric` takes.
#[must_use]
pub fn mask_identifiers(text: &str, identifiers: &[&str], mask: &str) -> String {
    let ids: Vec<&[u8]> = identifiers.iter().map(|id| id.as_bytes()).collect();
    let (word_before, word_at) = word_tables(text);
    text_of(mask_words(
        text.as_bytes(),
        &ids,
        &word_before,
        &word_at,
        mask.as_bytes(),
    ))
}

#[cfg(test)]
mod tests {
    use super::{mask_identifiers, mask_secrets, word_tables};

    /// What the literal pass was: each secret replaced in turn.
    fn sequential(text: &str, secrets: &[&str], mask: &str) -> String {
        secrets
            .iter()
            .fold(text.to_owned(), |text, secret| text.replace(secret, mask))
    }

    #[test]
    fn overlapping_secrets_are_masked_whole() {
        // Longest first, the sequential pass left `CDEFGH` in clear.
        let secrets = ["12345678AB", "ABCDEFGH"];
        assert_eq!(sequential("12345678ABCDEFGH", &secrets, "***"), "***CDEFGH");
        assert_eq!(mask_secrets("12345678ABCDEFGH", &secrets, "***"), "***");
        assert_eq!(
            mask_secrets("a 12345678ABCDEFGH b ABCDEFGH", &secrets, "***"),
            "a *** b ***"
        );
    }

    #[test]
    fn overlapping_identifiers_are_masked_whole() {
        // Left to right, the second of two that overlap kept its tail (#4755).
        let text = "host acme.corp.internal up";
        for ids in [
            ["corp.internal", "acme.corp"],
            ["acme.corp", "corp.internal"],
        ] {
            assert_eq!(mask_identifiers(text, &ids, "***"), "host *** up");
        }
        // The longest that starts there, wherever the list has it.
        for ids in [["acme", "acme.corp"], ["acme.corp", "acme"]] {
            assert_eq!(mask_identifiers("acme.corp acme", &ids, "***"), "*** ***");
        }
        // One inside another, and one reached only through a third.
        let ids = ["a.b.c", "b", "c.d", "d.e"];
        assert_eq!(mask_identifiers("x a.b.c.d.e.f", &ids, "***"), "x ***.f");
        // An overlap that is no whole word masks nothing more.
        let ids = ["acme.corp", "corp.int"];
        assert_eq!(
            mask_identifiers("acme.corp.internal", &ids, "***"),
            "***.internal"
        );
        // Two that only touch are two.
        assert_eq!(mask_identifiers("(a)(b)", &["(a)", "(b)"], "***"), "******");
    }

    #[test]
    fn a_mask_that_joins_a_secret_is_masked_again() {
        // `***` after `swordfish42` made `Pr0d-key-admin***`, which holds
        // the first secret.
        let secrets = ["Pr0d-key-admin*", "swordfish42"];
        let once = sequential("Pr0d-key-adminswordfish42", &secrets, "***");
        assert!(once.contains("Pr0d-key-admin*"), "{once}");
        let masked = mask_secrets("Pr0d-key-adminswordfish42", &secrets, "***");
        assert!(
            secrets.iter().all(|secret| !masked.contains(secret)),
            "{masked}"
        );
        // Masking is idempotent.
        assert_eq!(mask_secrets(&masked, &secrets, "***"), masked);
    }

    #[test]
    fn a_short_secret_does_not_stop_a_mask_joined_secret_from_being_masked() {
        // A secret no longer than the mask turned every later pass off, so
        // the mask after `Pr0d-key-admin` re-formed the first secret.
        let secrets = ["Pr0d-key-admin*", "ab"];
        let masked = mask_secrets("Pr0d-key-adminab", &secrets, "***");
        assert!(!masked.contains("Pr0d-key-admin*"), "{masked}");
        assert!(!masked.contains("ab"), "{masked}");
        // A secret made of the mask's own bytes ends masked once.
        assert_eq!(mask_secrets("x***y", &["***"], "***"), "x***y");
        assert_eq!(mask_secrets("x**y", &["**"], "***"), "x***y");
    }

    #[test]
    fn a_short_secret_is_masked_in_one_pass_and_text_without_one_is_kept() {
        assert_eq!(
            mask_secrets("aaa bbb", &["aaa"], "REDACTED"),
            "REDACTED bbb"
        );
        assert_eq!(
            mask_secrets("nothing here", &["secret!!"], "***"),
            "nothing here"
        );
        assert_eq!(mask_secrets("", &["secret!!"], "***"), "");
        assert_eq!(mask_secrets("x", &[], "***"), "x");
        assert_eq!(mask_secrets("x", &[""], "***"), "x");
    }

    #[test]
    fn apart_secrets_are_masked_as_the_sequential_pass_masked_them() {
        let mut state = 0x2545_F491_4F6C_DD1D_u64;
        let mut next = |below: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state % below).unwrap_or(0)
        };
        let pieces = ["alpha-key", "x", " ", "é日😀", "tok3n-xyz", "\n", "beta"];
        let secrets = ["alpha-key", "tok3n-xyz"];
        for _ in 0..2000 {
            let text: String = (0..next(12)).map(|_| pieces[next(7)]).collect();
            // No overlap is possible between these two secrets and the
            // pieces, so the sequential pass is right here.
            assert_eq!(
                mask_secrets(&text, &secrets, "***"),
                sequential(&text, &secrets, "***"),
                "{text:?}"
            );
        }
    }

    #[test]
    fn no_secret_survives_whatever_the_secrets_and_the_text() {
        // Every secret holds a byte the mask lacks (`a` or `b`), so none can
        // lie in what masks wrote: none is left, however short, and the
        // passes end. Masking the result again changes nothing.
        fn next(state: &mut u64, below: u64) -> usize {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            usize::try_from(*state % below).unwrap_or(0)
        }
        fn word(state: &mut u64, max: u64, live: bool) -> String {
            let alphabet = ['a', 'b', '*'];
            let n = next(state, max);
            let mut w: String = (0..=n).map(|_| alphabet[next(state, 3)]).collect();
            if live && !w.contains(['a', 'b']) {
                w.push('a');
            }
            w
        }
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        for _ in 0..3000 {
            let count = next(&mut state, 3);
            let secrets: Vec<String> = (0..=count).map(|_| word(&mut state, 4, true)).collect();
            let text = word(&mut state, 16, false);
            let refs: Vec<&str> = secrets.iter().map(String::as_str).collect();
            let masked = mask_secrets(&text, &refs, "**");
            for secret in &secrets {
                assert!(
                    !masked.contains(secret.as_str()),
                    "{text:?} {secrets:?} -> {masked:?}"
                );
            }
            assert_eq!(
                mask_secrets(&masked, &refs, "**"),
                masked,
                "{text:?} {secrets:?}"
            );
        }
    }

    #[test]
    fn the_word_tables_follow_the_word_rule_on_char_boundaries() {
        let rule = |c: char| c.is_alphanumeric() || c == '_' || c == '-';
        let mut text: String = (0u8..0x80).map(char::from).collect();
        text.push_str("é日😀ß٣ ‿");
        let (before, at) = word_tables(&text);
        assert_eq!(before.len(), text.len() + 1);
        assert_eq!(at.len(), text.len() + 1);
        for i in 0..=text.len() {
            if let (Some(after), Some(upto)) = (text.get(i..), text.get(..i)) {
                let starts = after.chars().next().is_some_and(rule);
                let ends = upto.chars().next_back().is_some_and(rule);
                assert_eq!(at[i], starts, "at {i}");
                assert_eq!(before[i], ends, "before {i}");
            } else {
                assert!(!at[i] && !before[i], "{i}");
            }
        }
    }

    #[test]
    fn an_identifier_is_masked_only_as_a_whole_word() {
        let ids = ["prod", "production"];
        assert_eq!(
            mask_identifiers("prod production-x xprod prod_ (prod) prod", &ids, "***"),
            "*** production-x xprod prod_ (***) ***"
        );
        // The first of the list wins, as the scan took them.
        assert_eq!(
            mask_identifiers("production", &["production", "prod"], "***"),
            "***"
        );
        assert_eq!(mask_identifiers("é prod é", &ids, "***"), "é *** é");
        assert_eq!(mask_identifiers("éprod prod", &ids, "***"), "éprod ***");
    }
}
