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
//! Proved for every text and every list of secrets, over bytes:
//!
//! - [`mask_pass`]: every byte covered by an occurrence of any secret, those
//!   that overlap one another included, is masked, and every other byte is
//!   copied in place. The text becomes `render`: each maximal cluster of
//!   overlapping occurrences (a run) replaced, as a whole, by the mask.
//! - [`scrub`]: when every secret is longer than the mask, the passes repeat
//!   until no secret occurs in the result, which then holds none (a secret
//!   with a mask character included), and masking text that holds none gives
//!   the text back: masking is idempotent. It ends: each pass takes bytes away.
//! - [`mask_words`]: an identifier is replaced only as a whole word, with no
//!   word character before it and none after (`prod` does not eat
//!   `production`), the first of the list that matches, left to right.
//!   Whether a character is a word character is read from the two tables the
//!   caller builds, which is the one thing here that is not proved.
//!
//! [`mask_secrets`] and [`mask_identifiers`] read and write `str`: a secret
//! begins at a character boundary and ends at one, since both are UTF-8, so
//! the result is UTF-8. A normal build erases the specs and proofs.

use vstd::prelude::*;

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

/// Whether `pat` occurs in `s` at `i`.
fn matches_here(s: &[u8], pat: &[u8], i: usize) -> (r: bool)
    requires
        i <= s.len(),
    ensures
        r == (pat@.len() <= s@.len() - i && s@.subrange(i as int, (i + pat.len()) as int) == pat@),
{
    if pat.len() > s.len() - i {
        return false;
    }
    let mut k: usize = 0;
    while k < pat.len()
        invariant
            k <= pat.len(),
            i + pat.len() <= s.len(),
            forall|j: int| 0 <= j < k ==> s@[i as int + j] == pat@[j],
        decreases pat.len() - k,
    {
        if s[i + k] != pat[k] {
            proof {
                assert(s@.subrange(i as int, (i + pat.len()) as int)[k as int] == s@[i as int + k]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(s@.subrange(i as int, (i + pat.len()) as int) =~= pat@);
    }
    true
}

/// The end of the longest secret that occurs at `i`; `i` when none does.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
fn reach_at(text: &[u8], secrets: &[&[u8]], i: usize) -> (r: usize)
    requires
        i <= text.len(),
    ensures
        i <= r <= text.len(),
        forall|k: int|
            0 <= k < sv(secrets).len() && #[trigger] occurs_at(text@, sv(secrets)[k], i as nat)
                ==> i + sv(secrets)[k].len() <= r,
        r > i ==> exists|k: int|
            0 <= k < sv(secrets).len() && #[trigger] occurs_at(text@, sv(secrets)[k], i as nat)
                && i + sv(secrets)[k].len() == r,
        r == i ==> forall|k: int|
            0 <= k < sv(secrets).len() ==> !#[trigger] occurs_at(text@, sv(secrets)[k], i as nat),
{
    let mut r = i;
    let mut k: usize = 0;
    while k < secrets.len()
        invariant
            k <= secrets.len(),
            i <= r <= text.len(),
            forall|j: int|
                0 <= j < k && #[trigger] occurs_at(text@, sv(secrets)[j], i as nat) ==> i
                    + sv(secrets)[j].len() <= r,
            r > i ==> exists|j: int|
                0 <= j < k && #[trigger] occurs_at(text@, sv(secrets)[j], i as nat) && i
                    + sv(secrets)[j].len() == r,
            r == i ==> forall|j: int|
                0 <= j < k ==> !#[trigger] occurs_at(text@, sv(secrets)[j], i as nat),
        decreases secrets.len() - k,
    {
        let s = secrets[k];
        proof {
            assert(sv(secrets)[k as int] == s@);
        }
        let ghost before = r;
        if s.len() > 0 && matches_here(text, s, i) {
            if i + s.len() > r {
                r = i + s.len();
            }
            proof {
                assert(occurs_at(text@, sv(secrets)[k as int], i as nat));
            };
        }
        proof {
            if r != before {
                assert(0 <= k as int && k < k + 1 && occurs_at(text@, sv(secrets)[k as int], i as nat)
                    && i + sv(secrets)[k as int].len() == r);
            }
            assert forall|j: int| 0 <= j < k + 1 && #[trigger] occurs_at(
                text@,
                sv(secrets)[j],
                i as nat,
            ) implies i + sv(secrets)[j].len() <= r by {}
        }
        k += 1;
    }
    r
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

/// A whole occurrence of a secret lies in `[start, end)`.
pub open spec fn holds_occurrence(text: Seq<u8>, secrets: Seq<Seq<u8>>, start: nat, end: nat) -> bool {
    exists|k: int, a: nat|
        0 <= k < secrets.len() && #[trigger] occurs_at(text, secrets[k], a) && start <= a && a
            + secrets[k].len() <= end
}

/// The byte `p` lies in one of `runs`.
pub open spec fn in_run(runs: Seq<(nat, nat)>, p: nat) -> bool {
    exists|i: int| 0 <= i < runs.len() && #[trigger] runs[i].0 <= p && p < runs[i].1
}

/// The first `upto` bytes of `text` with each of `runs` replaced by `mask`.
pub open spec fn render(text: Seq<u8>, runs: Seq<(nat, nat)>, mask: Seq<u8>, upto: nat) -> Seq<u8>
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

/// `text` with every byte any occurrence of any secret covers masked: each
/// maximal cluster of occurrences that overlap one another is replaced, as a
/// whole, by `mask`, and the rest is copied as it is.
#[verifier::rlimit(200)]
#[expect(clippy::too_many_lines, reason = "one loop and its proof")]
pub fn mask_pass(text: &[u8], secrets: &[&[u8]], mask: &[u8]) -> (out: Vec<u8>)
    ensures
        exists|runs: Seq<(nat, nat)>|
            {
                &&& #[trigger] runs_ok(runs, text@.len())
                &&& out@ == render(text@, runs, mask@, text@.len())
                &&& forall|p: nat| #[trigger] in_run(runs, p) ==> covers(text@, sv(secrets), p)
                &&& forall|p: nat|
                    p < text@.len() && #[trigger] covers(text@, sv(secrets), p) ==> in_run(runs, p)
                &&& forall|x: int|
                    0 <= x < runs.len() ==> holds_occurrence(
                        text@,
                        sv(secrets),
                        (#[trigger] runs[x]).0,
                        runs[x].1,
                    )
            },
{
    let mut out: Vec<u8> = Vec::new();
    let ghost mut runs: Seq<(nat, nat)> = Seq::empty();
    let mut i: usize = 0;
    while i < text.len()
        invariant
            i <= text.len(),
            runs_ok(runs, i as nat),
            out@ == render(text@, runs, mask@, i as nat),
            forall|p: nat| #[trigger] in_run(runs, p) ==> covers(text@, sv(secrets), p),
            forall|p: nat|
                p < i && !in_run(runs, p) ==> !#[trigger] covers(text@, sv(secrets), p),
            forall|x: int|
                0 <= x < runs.len() ==> holds_occurrence(
                    text@,
                    sv(secrets),
                    (#[trigger] runs[x]).0,
                    runs[x].1,
                ),
            forall|a: nat, k: int|
                a < i && 0 <= k < sv(secrets).len() && #[trigger] occurs_at(
                    text@,
                    sv(secrets)[k],
                    a,
                ) ==> a + sv(secrets)[k].len() <= i,
        decreases text.len() - i,
    {
        let r = reach_at(text, secrets, i);
        if r == i {
            out.push(text[i]);
            proof {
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
                assert forall|p: nat| p < i + 1 && !in_run(runs, p) implies !#[trigger] covers(
                    text@,
                    sv(secrets),
                    p,
                ) by {
                    if p == i {
                        if covers(text@, sv(secrets), p) {
                            let k = choose|k: int, a: nat|
                                0 <= k < sv(secrets).len() && occurs_at(text@, sv(secrets)[k], a)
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
            while j < end
                invariant
                    i < j <= end <= text.len(),
                    r <= end,
                    r > i,
                    exists|k: int|
                        0 <= k < sv(secrets).len() && #[trigger] occurs_at(
                            text@,
                            sv(secrets)[k],
                            i as nat,
                        ) && i + sv(secrets)[k].len() == r,
                    forall|p: nat| i <= p < end ==> covers(text@, sv(secrets), p),
                    forall|a: nat, k: int|
                        i <= a < j && 0 <= k < sv(secrets).len() && #[trigger] occurs_at(
                            text@,
                            sv(secrets)[k],
                            a,
                        ) ==> a + sv(secrets)[k].len() <= end,
                decreases text.len() - j,
            {
                let reach = reach_at(text, secrets, j);
                if reach > end {
                    proof {
                        let k = choose|k: int|
                            0 <= k < sv(secrets).len() && #[trigger] occurs_at(
                                text@,
                                sv(secrets)[k],
                                j as nat,
                            ) && j + sv(secrets)[k].len() == reach;
                        assert forall|p: nat| i <= p < reach implies covers(text@, sv(secrets), p) by {
                            if p >= end {
                                assert(occurs_at(text@, sv(secrets)[k], j as nat));
                            }
                        }
                    }
                    end = reach;
                }
                j += 1;
            }
            let ghost old_runs = runs;
            let ghost old_out = out@;
            out.extend_from_slice(mask);
            proof {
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
                    0 <= k < sv(secrets).len() && #[trigger] occurs_at(text@, sv(secrets)[k], i as nat)
                        && i + sv(secrets)[k].len() == r;
                assert(holds_occurrence(text@, sv(secrets), i as nat, end as nat)) by {
                    assert(occurs_at(text@, sv(secrets)[k0], i as nat));
                }
                assert forall|x: int| 0 <= x < runs.len() implies holds_occurrence(
                    text@,
                    sv(secrets),
                    (#[trigger] runs[x]).0,
                    runs[x].1,
                ) by {
                    if x < old_runs.len() {
                        assert(runs[x] == old_runs[x]);
                    }
                }
                assert forall|p: nat| #[trigger] in_run(runs, p) implies covers(
                    text@,
                    sv(secrets),
                    p,
                ) by {
                    let x = choose|x: int| 0 <= x < runs.len() && #[trigger] runs[x].0 <= p && p < runs[x].1;
                    if x < old_runs.len() {
                        assert(runs[x] == old_runs[x]);
                        assert(in_run(old_runs, p));
                    }
                }
                assert forall|p: nat| p < end && !in_run(runs, p) implies !#[trigger] covers(
                    text@,
                    sv(secrets),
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
    out
}


/// Some secret occurs in `text`.
pub fn any_occurrence(text: &[u8], secrets: &[&[u8]]) -> (b: bool)
    ensures
        b == has_occurrence(text@, sv(secrets)),
{
    let mut i: usize = 0;
    while i < text.len()
        invariant
            i <= text.len(),
            forall|a: nat, k: int|
                a < i && 0 <= k < sv(secrets).len() ==> !#[trigger] occurs_at(
                    text@,
                    sv(secrets)[k],
                    a,
                ),
        decreases text.len() - i,
    {
        let r = reach_at(text, secrets, i);
        if r > i {
            return true;
        }
        i += 1;
    }
    proof {
        assert forall|k: int, a: nat| 0 <= k < sv(secrets).len() implies !#[trigger] occurs_at(
            text@,
            sv(secrets)[k],
            a,
        ) by {
            if a >= text@.len() {
                assert(!occurs_at(text@, sv(secrets)[k], a));
            }
        }
    }
    false
}

/// Each pass of `render` that has a run takes at least one byte away.
proof fn lemma_render_shrinks(text: Seq<u8>, runs: Seq<(nat, nat)>, mask: Seq<u8>, upto: nat)
    requires
        runs_ok(runs, upto),
        upto <= text.len(),
        forall|x: int| 0 <= x < runs.len() ==> (#[trigger] runs[x]).1 - runs[x].0 > mask.len(),
    ensures
        render(text, runs, mask, upto).len() + runs.len() <= upto,
    decreases runs.len(),
{
    if runs.len() > 0 {
        let run = runs.last();
        let prev = runs.drop_last();
        assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].1 - prev[x].0 > mask.len() by {
            assert(prev[x] == runs[x]);
        }
        assert(runs_ok(prev, run.0)) by {
            assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].1 <= run.0 by {
                assert(prev[x] == runs[x]);
            }
            assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].0 < prev[x].1 by {
                assert(prev[x] == runs[x]);
            }
            assert forall|x: int, y: int| 0 <= x < y < prev.len() implies #[trigger] prev[x].1 <= #[trigger] prev[y].0 by {
                assert(prev[x] == runs[x] && prev[y] == runs[y]);
            }
        }
        assert(run.0 <= text.len());
        lemma_render_shrinks(text, prev, mask, run.0);
        assert(runs[runs.len() - 1].1 - runs[runs.len() - 1].0 > mask.len());
    }
}

/// `text` with every secret masked, and again, until none is left: a mask
/// can join its neighbours into a secret (a secret holding `*`, masked by
/// `***`), so one pass is not enough. Each pass of secrets all longer than
/// the mask takes bytes away, so it ends.
pub fn scrub(text: &[u8], secrets: &[&[u8]], mask: &[u8]) -> (out: Vec<u8>)
    requires
        forall|k: int| 0 <= k < sv(secrets).len() ==> (#[trigger] sv(secrets)[k]).len() > mask@.len(),
    ensures
        !has_occurrence(out@, sv(secrets)),
        !has_occurrence(text@, sv(secrets)) ==> out@ == text@,
        out@.len() <= text@.len(),
{
    let mut cur: Vec<u8> = Vec::new();
    cur.extend_from_slice(text);
    while any_occurrence(&cur, secrets)
        invariant
            cur@.len() <= text@.len(),
            forall|k: int|
                0 <= k < sv(secrets).len() ==> (#[trigger] sv(secrets)[k]).len() > mask@.len(),
            !has_occurrence(text@, sv(secrets)) ==> cur@ == text@,
        decreases cur.len(),
    {
        let next = mask_pass(&cur, secrets, mask);
        proof {
            let runs = choose|runs: Seq<(nat, nat)>|
                {
                    &&& #[trigger] runs_ok(runs, cur@.len())
                    &&& next@ == render(cur@, runs, mask@, cur@.len())
                    &&& forall|p: nat| #[trigger] in_run(runs, p) ==> covers(cur@, sv(secrets), p)
                    &&& forall|p: nat|
                        p < cur@.len() && #[trigger] covers(cur@, sv(secrets), p) ==> in_run(runs, p)
                    &&& forall|x: int|
                        0 <= x < runs.len() ==> holds_occurrence(
                            cur@,
                            sv(secrets),
                            (#[trigger] runs[x]).0,
                            runs[x].1,
                        )
                };
            assert forall|x: int| 0 <= x < runs.len() implies (#[trigger] runs[x]).1 - runs[x].0
                > mask@.len() by {
                assert(holds_occurrence(cur@, sv(secrets), runs[x].0, runs[x].1));
                let k = choose|k: int, a: nat|
                    0 <= k < sv(secrets).len() && occurs_at(cur@, sv(secrets)[k], a) && runs[x].0
                        <= a && a + sv(secrets)[k].len() <= runs[x].1;
            }
            lemma_render_shrinks(cur@, runs, mask@, cur@.len());
            assert(has_occurrence(cur@, sv(secrets)));
            let (k, a) = choose|k: int, a: nat|
                0 <= k < sv(secrets).len() && occurs_at(cur@, sv(secrets)[k], a);
            assert(covers(cur@, sv(secrets), a));
            assert(in_run(runs, a));
            assert(runs.len() > 0);
            assert(has_occurrence(text@, sv(secrets)));
        }
        cur = next;
    }
    cur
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

/// `text` with each identifier that is a whole word replaced by `mask`: left
/// to right, at each position the first identifier of the list that starts
/// there, has no word char before it and none after it. `prod` does not eat
/// `production`.
#[expect(
    clippy::too_many_lines,
    clippy::len_zero,
    reason = "one loop and its proof; Verus reasons about `len`, not `is_empty`"
)]
pub fn mask_words(
    text: &[u8],
    ids: &[&[u8]],
    word_before: &[bool],
    word_at: &[bool],
    mask: &[u8],
) -> (out: Vec<u8>)
    requires
        word_before.len() == text.len() + 1,
        word_at.len() == text.len() + 1,
    ensures
        exists|runs: Seq<(nat, nat)>|
            {
                &&& #[trigger] runs_ok(runs, text@.len())
                &&& out@ == render(text@, runs, mask@, text@.len())
                &&& forall|x: int|
                    0 <= x < runs.len() ==> ident_run(
                        text@,
                        sv(ids),
                        word_before@,
                        word_at@,
                        (#[trigger] runs[x]).0,
                        runs[x].1,
                    )
            },
{
    let mut out: Vec<u8> = Vec::new();
    let ghost mut runs: Seq<(nat, nat)> = Seq::empty();
    let mut i: usize = 0;
    while i < text.len()
        invariant
            i <= text.len(),
            word_before.len() == text.len() + 1,
            word_at.len() == text.len() + 1,
            runs_ok(runs, i as nat),
            out@ == render(text@, runs, mask@, i as nat),
            forall|x: int|
                0 <= x < runs.len() ==> ident_run(
                    text@,
                    sv(ids),
                    word_before@,
                    word_at@,
                    (#[trigger] runs[x]).0,
                    runs[x].1,
                ),
        decreases text.len() - i,
    {
        let mut found: Option<usize> = None;
        let ghost mut which: int = 0;
        if !(i > 0 && word_before[i]) {
            let mut k: usize = 0;
            while k < ids.len() && found.is_none()
                invariant
                    k <= ids.len(),
                    i < text.len(),
                    word_at.len() == text.len() + 1,
                    found is Some ==> (0 <= which < sv(ids).len() && occurs_at(
                        text@,
                        sv(ids)[which],
                        i as nat,
                    ) && found->Some_0 == sv(ids)[which].len() && i + found->Some_0 <= text.len()
                        && !(i + found->Some_0 < text.len() && word_at@[i + found->Some_0])),
                decreases ids.len() - k,
            {
                let id = ids[k];
                proof {
                    assert(sv(ids)[k as int] == id@);
                }
                if id.len() > 0 && matches_here(text, id, i) && !(id.len() < text.len() - i
                    && word_at[i + id.len()])
                {
                    found = Some(id.len());
                    proof {
                        which = k as int;
                        assert(occurs_at(text@, sv(ids)[k as int], i as nat));
                    };
                }
                k += 1;
            }
        }
        match found {
            Some(len) => {
                let ghost old_runs = runs;
                let ghost old_out = out@;
                out.extend_from_slice(mask);
                proof {
                    runs = runs.push((i as nat, (i + len) as nat));
                    assert(runs.drop_last() =~= old_runs);
                    assert(runs.last() == (i as nat, (i + len) as nat));
                    assert(text@.subrange((i + len) as int, (i + len) as int) =~= Seq::<u8>::empty());
                    assert(render(text@, runs, mask@, (i + len) as nat) =~= render(
                        text@,
                        old_runs,
                        mask@,
                        i as nat,
                    ) + mask@ + text@.subrange((i + len) as int, (i + len) as int));
                    assert(out@ =~= old_out + mask@);
                    assert(!(i > 0 && word_before@[i as int]));
                    assert(whole_word(word_before@, word_at@, i as nat, (i + len) as nat, text@.len()));
                    assert(runs_ok(runs, (i + len) as nat)) by {
                        assert(runs_ok(old_runs, i as nat));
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
                        assert forall|x: int| 0 <= x < runs.len() implies #[trigger] runs[x].1 <= i + len by {
                            if x < old_runs.len() {
                                assert(runs[x] == old_runs[x]);
                            }
                        }
                    }
                    assert forall|x: int| 0 <= x < runs.len() implies ident_run(
                        text@,
                        sv(ids),
                        word_before@,
                        word_at@,
                        (#[trigger] runs[x]).0,
                        runs[x].1,
                    ) by {
                        if x < old_runs.len() {
                            assert(runs[x] == old_runs[x]);
                        } else {
                            assert(runs[x] == (i as nat, (i + len) as nat));
                            assert(occurs_at(text@, sv(ids)[which], i as nat));
                        }
                    }
                }
                i += len;
            },
            None => {
                out.push(text[i]);
                proof {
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
                }
                i += 1;
            },
        }
    }
    out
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
    let out = if secrets.iter().all(|secret| secret.len() > mask.len()) {
        scrub(text.as_bytes(), &secrets, mask.as_bytes())
    } else {
        mask_pass(text.as_bytes(), &secrets, mask.as_bytes())
    };
    text_of(out)
}

/// `text` with every identifier that is a whole word replaced by `mask`
/// ([`mask_words`]); `is_word` says which characters make a word.
#[must_use]
pub fn mask_identifiers(
    text: &str,
    identifiers: &[&str],
    mask: &str,
    is_word: fn(char) -> bool,
) -> String {
    let ids: Vec<&[u8]> = identifiers.iter().map(|id| id.as_bytes()).collect();
    let mut word_before = vec![false; text.len() + 1];
    let mut word_at = vec![false; text.len() + 1];
    for (at, c) in text.char_indices() {
        if is_word(c) {
            word_at[at] = true;
            word_before[at + c.len_utf8()] = true;
        }
    }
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
    use super::{mask_identifiers, mask_secrets};

    fn word(c: char) -> bool {
        c.is_alphanumeric() || c == '_' || c == '-'
    }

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
    fn an_identifier_is_masked_only_as_a_whole_word() {
        let ids = ["prod", "production"];
        assert_eq!(
            mask_identifiers(
                "prod production-x xprod prod_ (prod) prod",
                &ids,
                "***",
                word
            ),
            "*** production-x xprod prod_ (***) ***"
        );
        // The first of the list wins, as the scan took them.
        assert_eq!(
            mask_identifiers("production", &["production", "prod"], "***", word),
            "***"
        );
        assert_eq!(mask_identifiers("é prod é", &ids, "***", word), "é *** é");
        assert_eq!(
            mask_identifiers("éprod prod", &ids, "***", word),
            "éprod ***"
        );
    }
}
