//! The work bound of a lexer (#2711): a ghost count of the bytes its scans read, and the
//! lemma that scans each paid for by the token they cut add up to a linear total.
//!
//! A lexer keeps a [`Work`] in its memo. A scan adds what it reads to `reads`, and the
//! furthest byte any scan has read to `front`. A scan from `start` that returns the token's
//! `end` is [`paid`] when it reads at most `k` bytes for each byte of the token, and otherwise
//! only bytes past the front it has not read before (a memo's scan reads each byte once, so
//! `front` pays for it). Tokens tile the source, so over a whole source the reads are at most
//! `(k + f) * len` ([`lemma_chain_bound`]), with `f` the number of independent fronts.

use vstd::prelude::*;

verus! {

/// The bytes a lexer's scans have read, and the sum of the furthest byte each of its memos
/// has read to.
pub ghost struct Work {
    /// The bytes read so far, every scan's.
    pub reads: int,
    /// The reading's front: the bytes no memoised scan will read again.
    pub front: int,
}

/// No work done.
pub open spec fn no_work() -> Work {
    Work { reads: 0, front: 0 }
}

/// A scan from `start` that returns the token's `end` is paid for: the front never moves
/// back, and what the scan reads is at most `k` bytes for each byte of its token, and what the
/// front moved.
pub open spec fn paid(k: int, before: Work, after: Work, start: int, end: int) -> bool {
    &&& before.front <= after.front
    &&& before.reads <= after.reads
    &&& after.reads - before.reads <= k * (end - start) + (after.front - before.front)
}

/// The work of a run that has cut the source up to `pos`, of `n` bytes: the reads are at most
/// `k` for each byte cut, and what the front has moved, and the front is within `f` times the
/// source and `d` more (a budget the lexer spends whatever the source, such as a fuel).
pub open spec fn owes_slack(k: int, f: int, d: int, w: Work, pos: int, n: int) -> bool {
    &&& 0 <= w.reads <= k * pos + w.front
    &&& 0 <= w.front <= f * n + d
}

/// [`owes_slack`] with no slack.
pub open spec fn owes(k: int, f: int, w: Work, pos: int, n: int) -> bool {
    owes_slack(k, f, 0, w, pos, n)
}

/// A paid scan keeps the run's work within bound, if the front stays within `f` times the
/// source and `d`.
pub proof fn lemma_paid_step_slack(
    k: int,
    f: int,
    d: int,
    before: Work,
    after: Work,
    start: int,
    end: int,
    n: int,
)
    requires
        0 <= k,
        0 <= start <= end <= n,
        owes_slack(k, f, d, before, start, n),
        paid(k, before, after, start, end),
        after.front <= f * n + d,
    ensures
        owes_slack(k, f, d, after, end, n),
{
    assert(k * (end - start) == k * end - k * start) by (nonlinear_arith);
    assert(k * start <= k * end) by (nonlinear_arith)
        requires
            0 <= k,
            start <= end,
    ;
}

/// [`lemma_paid_step_slack`] with no slack.
pub proof fn lemma_paid_step(
    k: int,
    f: int,
    before: Work,
    after: Work,
    start: int,
    end: int,
    n: int,
)
    requires
        0 <= k,
        0 <= start <= end <= n,
        owes(k, f, before, start, n),
        paid(k, before, after, start, end),
        after.front <= f * n,
    ensures
        owes(k, f, after, end, n),
{
    lemma_paid_step_slack(k, f, 0, before, after, start, end, n);
}

/// A run that has cut the whole source has read at most `k + f` times its length and the
/// slack.
pub proof fn lemma_owes_total_slack(k: int, f: int, d: int, w: Work, n: int)
    requires
        0 <= k,
        0 <= n,
        owes_slack(k, f, d, w, n, n),
    ensures
        w.reads <= (k + f) * n + d,
{
    assert((k + f) * n == k * n + f * n) by (nonlinear_arith);
}

/// [`lemma_owes_total_slack`] with no slack.
pub proof fn lemma_owes_total(k: int, f: int, w: Work, n: int)
    requires
        0 <= k,
        0 <= n,
        owes(k, f, w, n, n),
    ensures
        w.reads <= (k + f) * n,
{
    lemma_owes_total_slack(k, f, 0, w, n);
}

/// The starts of the scans of a run over `n` bytes: the token `i` is cut from `start(i)`
/// to `ends[i]`.
pub open spec fn start_of(ends: Seq<int>, i: int) -> int {
    if i == 0 {
        0
    } else {
        ends[i - 1]
    }
}

/// A run's record: each token cut from where the last ended, at or after it, within the
/// source; `works[i]` is the work before token `i`, and each scan is paid for.
pub open spec fn chain_paid_slack(
    k: int,
    f: int,
    d: int,
    n: int,
    ends: Seq<int>,
    works: Seq<Work>,
) -> bool {
    &&& works.len() == ends.len() + 1
    &&& works[0] == no_work()
    &&& forall|i: int|
        0 <= i < ends.len() ==> {
            &&& 0 <= start_of(ends, i) <= #[trigger] ends[i] <= n
            &&& paid(k, works[i], works[i + 1], start_of(ends, i), ends[i])
            &&& works[i + 1].front <= f * n + d
        }
}

/// [`chain_paid_slack`] with no slack.
pub open spec fn chain_paid(k: int, f: int, n: int, ends: Seq<int>, works: Seq<Work>) -> bool {
    chain_paid_slack(k, f, 0, n, ends, works)
}

/// A run whose scans are each paid for, and whose tokens tile the source of `n` bytes (the
/// last one ends at `n`, or there is none and `n` is zero), reads at most `(k + f) * n + d`
/// bytes in all.
pub proof fn lemma_chain_bound_slack(
    k: int,
    f: int,
    d: int,
    n: int,
    ends: Seq<int>,
    works: Seq<Work>,
)
    requires
        0 <= k,
        0 <= f,
        0 <= d,
        0 <= n,
        chain_paid_slack(k, f, d, n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
    ensures
        works.last().reads <= (k + f) * n + d,
{
    lemma_chain_owes(k, f, d, n, ends, works, ends.len() as int);
    if ends.len() == 0 {
        assert(works.last() == no_work());
    }
    lemma_owes_total_slack(k, f, d, works.last(), n);
}

/// [`lemma_chain_bound_slack`] with no slack: at most `(k + f) * n` bytes.
pub proof fn lemma_chain_bound(k: int, f: int, n: int, ends: Seq<int>, works: Seq<Work>)
    requires
        0 <= k,
        0 <= f,
        0 <= n,
        chain_paid(k, f, n, ends, works),
        ends.len() == 0 ==> n == 0,
        ends.len() > 0 ==> ends.last() == n,
    ensures
        works.last().reads <= (k + f) * n,
{
    lemma_chain_bound_slack(k, f, 0, n, ends, works);
}

/// A run owes the bound at the end of its `m`th token.
proof fn lemma_chain_owes(k: int, f: int, d: int, n: int, ends: Seq<int>, works: Seq<Work>, m: int)
    requires
        0 <= k,
        0 <= f,
        0 <= d,
        0 <= n,
        chain_paid_slack(k, f, d, n, ends, works),
        0 <= m <= ends.len(),
    ensures
        owes_slack(
            k,
            f,
            d,
            works[m],
            if m == 0 {
                0
            } else {
                ends[m - 1]
            },
            n,
        ),
    decreases m,
{
    if m == 0 {
        assert(works[0] == no_work());
        assert(0 <= f * n) by (nonlinear_arith)
            requires
                0 <= f,
                0 <= n,
        ;
    } else {
        lemma_chain_owes(k, f, d, n, ends, works, m - 1);
        let i = m - 1;
        lemma_paid_step_slack(k, f, d, works[i], works[i + 1], start_of(ends, i), ends[i], n);
    }
}

} // verus!
