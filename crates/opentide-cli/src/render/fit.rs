//! Where a job summary is cut, proved with Verus (#2666,
//! `.agents/skills/verus/SKILL.md`): the kernel under `summary::fit`.
//!
//! GitHub drops a step summary over its limit, and the report vanishes from
//! the job page, so a summary over it is cut at a line, with a note saying so,
//! and every `<details>` the cut leaves open is closed. Proved for every text
//! and every limit, from the lines the text splits into ([`plan`]):
//!
//! - **The text itself when it fits.** `Plan::Whole` exactly when it is at
//!   most `limit` bytes.
//! - **At most `limit` bytes otherwise**, when the limit holds the note and its
//!   newline (`cut_len`): the first `kept` whole lines joined by newlines, one
//!   closing `</details>` for each `<details>` the kept lines leave open, a
//!   newline, the note. No `<details>` stays open: the closers are the open
//!   ones, however deep they nest (`open_blocks`; the cut used to close one).
//! - **As many lines as fit** (`kept < lines` means line `kept + 1` did not).
//!
//! The counts are `str::matches`'s: leftmost and not overlapping
//! (`count`). A normal build erases the specs and proofs.

use vstd::prelude::*;

/// `<details>`, as the cut searches for it.
#[verus_verify]
const OPEN: [u8; 9] = [60, 100, 101, 116, 97, 105, 108, 115, 62];

/// `</details>`.
#[verus_verify]
const CLOSE: [u8; 10] = [60, 47, 100, 101, 116, 97, 105, 108, 115, 62];

/// Whether `pat` occurs in `s` at `i`.
#[verus_spec(r => requires i <= s.len(), ensures r == matches_at(s@, pat@, i as nat))]
fn matches_here(s: &[u8], pat: &[u8], i: usize) -> bool {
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

/// How many times `pat` occurs in `s`.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
#[verus_spec(n => ensures n == count(s@, pat@), n <= s.len())]
pub fn count_matches(s: &[u8], pat: &[u8]) -> usize {
    let mut i: usize = 0;
    let mut n: usize = 0;
    proof! {
        lemma_count_bounded(s@, pat@, 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s.len(),
            n + count_from(s@, pat@, i as nat) <= s@.len(),
            n <= i,
            count(s@, pat@) == n + count_from(s@, pat@, i as nat),
        decreases s.len() - i,
    ))]
    while i < s.len() {
        if pat.len() > 0 && matches_here(s, pat, i) {
            proof! {
                lemma_count_bounded(s@, pat@, (i + pat.len()) as nat);
            }
            n += 1;
            i += pat.len();
        } else {
            i += 1;
        }
    }
    n
}

/// The cut for `lines`, the lines of a text of `total` bytes, to be at most
/// `limit` bytes with a note of `note_len` bytes at its end.
///
/// The text itself when `total <= limit`. Otherwise the most whole lines that
/// leave room for what follows them (a `</details>` for each `<details>` they
/// leave open, and the note), and as many `</details>` as `<details>` left
/// open: the cut is at most `limit` bytes when `limit` holds the note and its
/// newline.
#[expect(
    clippy::implicit_saturating_sub,
    reason = "Verus reasons about comparisons, not `saturating_sub`"
)]
#[verus_spec(p =>
    ensures
        (total <= limit) == (p is Whole),
        p is Cut ==> ({
            let ls = Seq::new(lines@.len(), |i: int| lines@[i]@);
            let kept = p->Cut_kept as nat;
            let closers = p->Cut_closers as nat;
            &&& kept <= lines@.len()
            &&& closers == open_blocks(ls, kept)
            &&& sum_opens(ls, kept) <= sum_closes(ls, kept) + closers
            &&& note_len + 1 <= limit ==> cut_len(ls, kept, note_len as nat) <= limit
            &&& kept < lines@.len() ==> !fits(ls, kept + 1, limit as nat, note_len as nat)
        }),
)]
pub fn plan(lines: &[&[u8]], total: usize, limit: usize, note_len: usize) -> Plan {
    if total <= limit {
        return Plan::Whole;
    }
    proof_decl! { let ghost ls = Seq::new(lines@.len(), |i: int| lines@[i]@); }
    let mut kept: usize = 0;
    let mut used: usize = 0;
    let mut opens: usize = 0;
    let mut closes: usize = 0;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            kept <= lines.len(),
            done ==> (kept < lines.len() ==> !fits(ls, kept as nat + 1, limit as nat, note_len as nat)),
            ls == Seq::new(lines@.len(), |i: int| lines@[i]@),
            used == sum_used(ls, kept as nat),
            opens == sum_opens(ls, kept as nat),
            closes == sum_closes(ls, kept as nat),
            used <= limit,
            opens <= used,
            closes <= used,
            kept > 0 ==> fits(ls, kept as nat, limit as nat, note_len as nat),
        decreases lines.len() - kept, if done { 0int } else { 1int },
    ))]
    while !done && kept < lines.len() {
        let line = lines[kept];
        if line.len() >= limit || used > limit - line.len() - 1 {
            proof! {
                assert(sum_used(ls, kept as nat + 1) == used + line.len() + 1);
                assert(ls[kept as int] == line@);
            }
            done = true;
            continue;
        }
        let o = count_matches(line, &OPEN);
        let c = count_matches(line, &CLOSE);
        proof! {
            assert(ls[kept as int] == line@);
        }
        let new_used = used + line.len() + 1;
        let new_opens = opens + o;
        let new_closes = closes + c;
        let blocks: usize = if new_opens > new_closes {
            new_opens - new_closes
        } else {
            0
        };
        let reserve: u128 = if blocks > 1 { 11 * blocks as u128 } else { 11 };
        let spent: u128 = new_used as u128 + reserve + 1 + note_len as u128;
        proof! {
            assert(sum_used(ls, kept as nat + 1) == used + line.len() + 1);
            assert(sum_opens(ls, kept as nat + 1) == opens + o);
            assert(sum_closes(ls, kept as nat + 1) == closes + c);
        }
        if spent > limit as u128 {
            proof! {
                assert(open_blocks(ls, kept as nat + 1) == blocks);
            }
            done = true;
            continue;
        }
        kept += 1;
        used = new_used;
        opens = new_opens;
        closes = new_closes;
    }
    let blocks: usize = if opens > closes { opens - closes } else { 0 };
    Plan::Cut {
        kept,
        closers: blocks,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `<details>`.
pub open spec fn open_tag() -> Seq<u8> {
    seq![60u8, 100u8, 101u8, 116u8, 97u8, 105u8, 108u8, 115u8, 62u8]
}

/// `</details>`.
pub open spec fn close_tag() -> Seq<u8> {
    seq![60u8, 47u8, 100u8, 101u8, 116u8, 97u8, 105u8, 108u8, 115u8, 62u8]
}

/// Whether `pat` occurs in `s` at `i`.
pub open spec fn matches_at(s: Seq<u8>, pat: Seq<u8>, i: nat) -> bool {
    i + pat.len() <= s.len() && s.subrange(i as int, (i + pat.len()) as int) == pat
}

/// The matches of `pat` in `s` from `i`, as `str::matches` finds them: the
/// leftmost first, none overlapping the one before.
pub open spec fn count_from(s: Seq<u8>, pat: Seq<u8>, i: nat) -> nat
    decreases s.len() - i,
{
    if i >= s.len() {
        0
    } else if matches_at(s, pat, i) && pat.len() > 0 {
        1 + count_from(s, pat, i + pat.len())
    } else {
        count_from(s, pat, i + 1)
    }
}

/// How many times `pat` occurs in `s`.
pub open spec fn count(s: Seq<u8>, pat: Seq<u8>) -> nat {
    count_from(s, pat, 0)
}

proof fn lemma_count_bounded(s: Seq<u8>, pat: Seq<u8>, i: nat)
    requires
        i <= s.len(),
    ensures
        count_from(s, pat, i) <= s.len() - i,
    decreases s.len() - i,
{
    if i < s.len() {
        if matches_at(s, pat, i) && pat.len() > 0 {
            lemma_count_bounded(s, pat, i + pat.len());
        } else {
            lemma_count_bounded(s, pat, i + 1);
        }
    }
}

// ---------------------------------------------------------------------------
// Where to cut.
/// The bytes the first `k` lines take when each is followed by a newline.
pub open spec fn sum_used(ls: Seq<Seq<u8>>, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        sum_used(ls, (k - 1) as nat) + ls[k as int - 1].len() + 1
    }
}

/// The `<details>` in the first `k` lines.
pub open spec fn sum_opens(ls: Seq<Seq<u8>>, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        sum_opens(ls, (k - 1) as nat) + count(ls[k as int - 1], open_tag())
    }
}

/// The `</details>` in the first `k` lines.
pub open spec fn sum_closes(ls: Seq<Seq<u8>>, k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        sum_closes(ls, (k - 1) as nat) + count(ls[k as int - 1], close_tag())
    }
}

/// The `<details>` the first `k` lines leave open: what the cut closes.
pub open spec fn open_blocks(ls: Seq<Seq<u8>>, k: nat) -> nat {
    if sum_opens(ls, k) > sum_closes(ls, k) {
        (sum_opens(ls, k) - sum_closes(ls, k)) as nat
    } else {
        0
    }
}

/// The bytes of the cut: the first `k` lines joined by newlines, a `\n` and a
/// `</details>` for each block left open, a newline, the note.
pub open spec fn cut_len(ls: Seq<Seq<u8>>, k: nat, note_len: nat) -> nat {
    (if k == 0 {
        0
    } else {
        (sum_used(ls, k) - 1) as nat
    }) + 11 * open_blocks(ls, k) + 1 + note_len
}

/// Whether the first `k` lines fit, with room for a closing `</details>` (at
/// least one, as the cut always reserved) for each block left open.
pub open spec fn fits(ls: Seq<Seq<u8>>, k: nat, limit: nat, note_len: nat) -> bool {
    sum_used(ls, k) + 11 * (if open_blocks(ls, k) > 1 {
        open_blocks(ls, k)
    } else {
        1
    }) + 1 + note_len <= limit
}

/// What to do with a Markdown text of `total` bytes and a limit.
pub enum Plan {
    /// It fits: as it is.
    Whole,
    /// Cut it after `kept` lines, and close `closers` `<details>`.
    Cut { kept: usize, closers: usize },
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_text_within_its_limit_is_kept_whole() {
        assert!(matches!(plan(&[b"abc"], 3, 3, 1), Plan::Whole));
    }
}
