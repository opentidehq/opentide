//! Pacing requests to a tenant's rate limit: at most so many calls in any
//! rolling window, counted per key ([`Pacer`]), on a [`Clock`] a test can
//! replace. Bitdefender GravityZone paces its rule writes per API key,
//! Exabeam every request of the process under one key.
//!
//! Proved with Verus (#2622, `.agents/skills/verus/SKILL.md`): the decision
//! [`Pacer::reserve`] makes on a key's calls, the lock held, is
//! [`Rate::decide`], over nanoseconds as `u128`. It is the reference step
//! `step` (drop the calls a window old or more, grant when fewer than
//! `limit` remain); on a monotone clock, every run of steps on a key grants
//! at most `limit` calls in any window of `window` (`theorem_paced`); and a
//! refusal's wait is positive and at most the window, after which the same
//! call is granted when no other was (so [`Pacer::wait`] never spins on a
//! zero wait). A normal build erases the specs and proofs.

use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use tokio_util::sync::CancellationToken;
use vstd::prelude::*;

use crate::connector::BoxFuture;
use crate::deadline::{duration, nanos};
use crate::error::ConnectorError;

verus! {

/// How long before `now` a call at `at` was made: none when `at` is later
/// (a clock that went back).
pub open spec fn since(now: u128, at: u128) -> int {
    if now >= at {
        now - at
    } else {
        0
    }
}

/// The calls of `made` still counted at `now`: its oldest dropped while it
/// is `window` old or more.
pub open spec fn expire(made: Seq<u128>, now: u128, window: u128) -> Seq<u128>
    decreases made.len(),
{
    if made.len() > 0 && since(now, made[0]) >= window {
        expire(made.drop_first(), now, window)
    } else {
        made
    }
}

/// How many calls `expire` drops.
pub open spec fn dropped(made: Seq<u128>, now: u128, window: u128) -> nat
    decreases made.len(),
{
    if made.len() > 0 && since(now, made[0]) >= window {
        1 + dropped(made.drop_first(), now, window)
    } else {
        0
    }
}

/// One call at `now` on a key whose counted calls are `made`: the calls
/// counted after it, and whether it was granted (fewer than `limit` calls
/// still counted).
pub open spec fn step(made: Seq<u128>, limit: nat, window: u128, now: u128) -> (Seq<u128>, bool) {
    let live = expire(made, now, window);
    if live.len() < limit {
        (live.push(now), true)
    } else {
        (live, false)
    }
}

/// The calls on one key at the times `nows`, from none: the calls counted
/// after the last, and the times of every call granted.
pub open spec fn run(nows: Seq<u128>, limit: nat, window: u128) -> (Seq<u128>, Seq<u128>)
    decreases nows.len(),
{
    if nows.len() == 0 {
        (Seq::empty(), Seq::empty())
    } else {
        let before = run(nows.drop_last(), limit, window);
        let after = step(before.0, limit, window, nows.last());
        (after.0, if after.1 { before.1.push(nows.last()) } else { before.1 })
    }
}

/// The grants of `grants` in the half-open window `[lo, hi)`.
pub open spec fn count_in(grants: Seq<u128>, lo: int, hi: int) -> nat
    decreases grants.len(),
{
    if grants.len() == 0 {
        0
    } else {
        count_in(grants.drop_last(), lo, hi) + if lo <= grants.last() < hi {
            1nat
        } else {
            0nat
        }
    }
}

/// At most `limit` grants in any window of `window`.
pub open spec fn paced(grants: Seq<u128>, limit: nat, window: u128) -> bool {
    forall|t: int| #[trigger] count_in(grants, t, t + window) <= limit
}

/// A clock that never goes back.
pub open spec fn monotone(nows: Seq<u128>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < nows.len() ==> nows[i] <= nows[j]
}

/// Every call of `made` was at or before `now`.
pub open spec fn all_at_or_before(made: Seq<u128>, now: u128) -> bool {
    forall|i: int| 0 <= i < made.len() ==> #[trigger] made[i] <= now
}

/// `expire` drops the first `dropped` calls, each a window old or more,
/// and keeps the rest, whose first is not.
proof fn lemma_expire(made: Seq<u128>, now: u128, window: u128)
    ensures
        dropped(made, now, window) <= made.len(),
        expire(made, now, window) == made.subrange(dropped(made, now, window) as int, made.len() as int),
        forall|i: int|
            0 <= i < dropped(made, now, window) ==> since(now, #[trigger] made[i]) >= window,
        dropped(made, now, window) < made.len() ==> since(
            now,
            made[dropped(made, now, window) as int],
        ) < window,
    decreases made.len(),
{
    if made.len() > 0 && since(now, made[0]) >= window {
        let rest = made.drop_first();
        lemma_expire(rest, now, window);
        assert(made.subrange(dropped(made, now, window) as int, made.len() as int) =~= rest.subrange(
            dropped(rest, now, window) as int,
            rest.len() as int,
        ));
        assert forall|i: int| 0 <= i < dropped(made, now, window) implies since(
            now,
            #[trigger] made[i],
        ) >= window by {
            if i > 0 {
                assert(made[i] == rest[i - 1]);
            }
        }
    } else {
        assert(made.subrange(0, made.len() as int) =~= made);
    }
}

/// A call appended counts in the windows that hold it.
proof fn lemma_count_push(grants: Seq<u128>, at: u128, lo: int, hi: int)
    ensures
        count_in(grants.push(at), lo, hi) == count_in(grants, lo, hi) + if lo <= at < hi {
            1nat
        } else {
            0nat
        },
{
    assert(grants.push(at).drop_last() =~= grants);
}

/// Grants before `lo` count in no window from `lo`: when the first `m` are,
/// at most the other `len - m` count.
proof fn lemma_count_after(grants: Seq<u128>, m: int, lo: int, hi: int)
    requires
        0 <= m <= grants.len(),
        forall|i: int| 0 <= i < m ==> #[trigger] grants[i] < lo,
    ensures
        count_in(grants, lo, hi) <= grants.len() - m,
    decreases grants.len(),
{
    if grants.len() > 0 {
        let rest = grants.drop_last();
        if m == grants.len() {
            lemma_count_after(rest, m - 1, lo, hi);
        } else {
            lemma_count_after(rest, m, lo, hi);
        }
    }
}

/// What a run of calls keeps: the counted calls are the latest grants; the
/// grants are in order, none after `last`; every grant no longer counted is
/// a window old or more at `last`.
pub open spec fn held(made: Seq<u128>, grants: Seq<u128>, last: u128, window: u128) -> bool {
    &&& made.len() <= grants.len()
    &&& made == grants.subrange(grants.len() - made.len(), grants.len() as int)
    &&& forall|i: int, j: int| 0 <= i <= j < grants.len() ==> grants[i] <= grants[j]
    &&& all_at_or_before(grants, last)
    &&& forall|i: int|
        0 <= i < grants.len() - made.len() ==> since(last, #[trigger] grants[i]) >= window
}

/// One more call, at `now`, no earlier than `last`, keeps the run held and
/// paced.
proof fn lemma_step(
    made: Seq<u128>,
    grants: Seq<u128>,
    last: u128,
    now: u128,
    limit: nat,
    window: u128,
)
    requires
        held(made, grants, last, window),
        paced(grants, limit, window),
        last <= now,
    ensures
        ({
            let after = step(made, limit, window, now);
            let granted = if after.1 {
                grants.push(now)
            } else {
                grants
            };
            held(after.0, granted, now, window) && paced(granted, limit, window)
        }),
{
    lemma_expire(made, now, window);
    let d = dropped(made, now, window) as int;
    let k = grants.len() - made.len();
    let live = expire(made, now, window);
    // Every grant before the live ones is a window old or more at `now`.
    assert forall|i: int| 0 <= i < k + d implies since(now, #[trigger] grants[i]) >= window by {
        if i >= k {
            assert(grants[i] == made[i - k]);
        } else {
            assert(grants[i] <= last);
        }
    }
    assert(live =~= grants.subrange(k + d, grants.len() as int));
    let after = step(made, limit, window, now);
    if after.1 {
        let granted = grants.push(now);
        assert(after.0 =~= granted.subrange(granted.len() - after.0.len(), granted.len() as int));
        assert forall|t: int| #[trigger] count_in(granted, t, t + window) <= limit by {
            lemma_count_push(grants, now, t, t + window);
            if t <= now < t + window {
                // The grants a window old at `now` are before `t`.
                assert forall|i: int| 0 <= i < k + d implies #[trigger] grants[i] < t by {
                    assert(grants[i] <= last);
                }
                lemma_count_after(grants, k + d, t, t + window);
            }
        }
        assert(all_at_or_before(granted, now)) by {
            assert forall|i: int| 0 <= i < granted.len() implies #[trigger] granted[i] <= now by {
                if i < grants.len() {
                    assert(granted[i] == grants[i]);
                }
            }
        }
        assert forall|i: int| 0 <= i < granted.len() - after.0.len() implies since(
            now,
            #[trigger] granted[i],
        ) >= window by {
            assert(granted[i] == grants[i]);
        }
    } else {
        assert forall|i: int| 0 <= i < grants.len() implies #[trigger] grants[i] <= now by {
            assert(grants[i] <= last);
        }
    }
}

/// On a monotone clock, every run of calls on a key grants at most `limit`
/// calls in any window of `window`.
pub proof fn theorem_paced(nows: Seq<u128>, limit: nat, window: u128)
    requires
        monotone(nows),
    ensures
        paced(run(nows, limit, window).1, limit, window),
        nows.len() > 0 ==> held(run(nows, limit, window).0, run(nows, limit, window).1, nows.last(), window),
    decreases nows.len(),
{
    if nows.len() > 0 {
        let before = nows.drop_last();
        assert(monotone(before));
        theorem_paced(before, limit, window);
        let prior = run(before, limit, window);
        let last = if before.len() > 0 {
            before.last()
        } else {
            0
        };
        if before.len() == 0 {
            assert(prior.0 =~= Seq::<u128>::empty() && prior.1 =~= Seq::<u128>::empty());
            assert(prior.1.subrange(0, 0) =~= prior.0);
            assert(held(prior.0, prior.1, 0, window));
            assert forall|t: int| #[trigger] count_in(prior.1, t, t + window) <= limit by {}
        }
        assert(last <= nows.last());
        lemma_step(prior.0, prior.1, last, nows.last(), limit, window);
    }
}

/// A key's rate: at most `limit` calls, at least one, in any window of
/// `window` nanoseconds.
#[derive(Clone, Copy, Debug)]
pub struct Rate {
    limit: usize,
    window: u128,
}

impl Rate {
    /// The calls allowed per window.
    pub closed spec fn limit(self) -> nat {
        self.limit as nat
    }

    /// The window, in nanoseconds.
    pub closed spec fn window(self) -> u128 {
        self.window
    }

    /// A rate allows a call.
    #[verifier::type_invariant]
    spec fn allows_one(self) -> bool {
        self.limit >= 1
    }

    /// `limit` calls (one when 0) per `window` nanoseconds.
    pub fn new(limit: usize, window: u128) -> (r: Self)
        ensures
            r.limit() == if limit == 0 {
                1
            } else {
                limit as nat
            },
            r.window() == window,
    {
        Self { limit: if limit == 0 { 1 } else { limit }, window }
    }

    /// The decision on a call at `now` on a key whose counted calls are
    /// `made` (the pacer's lock held): `None`, and the call counted, when
    /// it may go now; else how long to wait.
    ///
    /// It is the reference `step`. A wait is positive and at most the
    /// window; on a clock that did not go back, the same call after it is
    /// granted when no other was in between.
    #[expect(
        clippy::len_zero,
        reason = "vstd specifies `VecDeque::len`, not `VecDeque::is_empty`"
    )]
    pub fn decide(&self, made: &mut VecDeque<u128>, now: u128) -> (r: Option<u128>)
        ensures
            final(made)@ == step(old(made)@, self.limit(), self.window(), now).0,
            (r is None) == step(old(made)@, self.limit(), self.window(), now).1,
            r matches Some(w) ==> 0 < w <= self.window(),
            r matches Some(w) ==> (old(made)@.len() <= self.limit() && all_at_or_before(
                old(made)@,
                now,
            ) && now + w <= u128::MAX) ==> step(
                final(made)@,
                self.limit(),
                self.window(),
                (now + w) as u128,
            ).1,
    {
        proof {
            use_type_invariant(self);
            lemma_expire(old(made)@, now, self.window);
        }
        while made.len() > 0 && now.saturating_sub(made[0]) >= self.window
            invariant
                expire(made@, now, self.window) == expire(old(made)@, now, self.window),
                made@.len() <= old(made)@.len(),
                old(made)@.subrange(old(made)@.len() - made@.len(), old(made)@.len() as int)
                    == made@,
            decreases made@.len(),
        {
            proof {
                let rest = made@.drop_first();
                assert(old(made)@.subrange(old(made)@.len() - rest.len(), old(made)@.len() as int)
                    =~= rest);
            }
            made.pop_front();
        }
        proof {
            assert(expire(made@, now, self.window) == made@);
        }
        if made.len() < self.limit {
            made.push_back(now);
            return None;
        }
        let first = made[0];
        let age = now.saturating_sub(first);
        let wait = self.window - age;
        proof {
            let live = made@;
            if old(made)@.len() <= self.limit && all_at_or_before(old(made)@, now) && now + wait
                <= u128::MAX {
                let later = (now + wait) as u128;
                assert(live[0] <= now);
                assert(since(later, live[0]) >= self.window);
                lemma_expire(live, later, self.window);
                lemma_expire(live.drop_first(), later, self.window);
                assert(expire(live, later, self.window) == expire(live.drop_first(), later, self.window));
            }
        }
        Some(wait)
    }
}

} // verus!

/// What sleeps and tells the time: tokio's clock in a run, a recorded one
/// in tests.
pub trait Clock: Send + Sync {
    /// Now, from the clock's own start.
    fn now(&self) -> Duration;

    /// Waits `duration`, or returns [`ConnectorError::Cancelled`] when the
    /// run is cancelled first.
    fn sleep<'a>(
        &'a self,
        duration: Duration,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>>;
}

/// tokio's clock, so a test may pause it (`tokio::time::pause`), read from
/// when the clock was made.
#[derive(Debug)]
pub struct SystemClock {
    start: tokio::time::Instant,
}

impl Default for SystemClock {
    fn default() -> Self {
        Self {
            start: tokio::time::Instant::now(),
        }
    }
}

impl Clock for SystemClock {
    fn now(&self) -> Duration {
        tokio::time::Instant::now().saturating_duration_since(self.start)
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        Box::pin(async move {
            tokio::select! {
                () = tokio::time::sleep(duration) => Ok(()),
                () = cancel.cancelled() => Err(ConnectorError::Cancelled),
            }
        })
    }
}

/// At most `limit` calls per key in any rolling `window`, on its clock.
pub struct Pacer {
    /// Each key's calls still counted, in nanoseconds on the clock.
    calls: Mutex<HashMap<u64, VecDeque<u128>>>,
    rate: Rate,
    window: Duration,
    clock: Arc<dyn Clock>,
}

impl std::fmt::Debug for Pacer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Pacer")
            .field("limit", &self.rate.limit)
            .field("window", &self.window)
            .finish_non_exhaustive()
    }
}

impl Pacer {
    /// A pacer of `limit` calls per `window` on the [`SystemClock`].
    pub fn new(limit: usize, window: Duration) -> Self {
        Self::with_clock(limit, window, Arc::new(SystemClock::default()))
    }

    /// A pacer of `limit` calls per `window` on `clock`.
    pub fn with_clock(limit: usize, window: Duration, clock: Arc<dyn Clock>) -> Self {
        Self {
            calls: Mutex::new(HashMap::new()),
            rate: Rate::new(limit, nanos(window)),
            window,
            clock,
        }
    }

    /// The calls allowed per window.
    pub fn limit(&self) -> usize {
        self.rate.limit
    }

    /// The span of time [`limit`](Self::limit) calls are allowed in.
    pub fn window(&self) -> Duration {
        self.window
    }

    /// The clock the pacer, and a rate limit's wait, run on.
    pub fn clock(&self) -> &dyn Clock {
        self.clock.as_ref()
    }

    /// How long to wait before a call on `key` at `now`, or `None` (and the
    /// call counted) when it may go now.
    pub fn reserve(&self, key: u64, now: Duration) -> Option<Duration> {
        let mut calls = self
            .calls
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        // The decision is `Rate::decide`'s, proved.
        self.rate
            .decide(calls.entry(key).or_default(), nanos(now))
            .map(duration)
    }

    /// Waits until a call on `key` fits in the window, and counts it.
    ///
    /// # Errors
    ///
    /// [`ConnectorError::Cancelled`] when the run is cancelled first.
    pub async fn wait(&self, key: u64, cancel: &CancellationToken) -> Result<(), ConnectorError> {
        loop {
            // A wait is never zero (`Rate::decide`): each round sleeps, and
            // after it the call is granted unless another took its place.
            match self.reserve(key, self.clock.now()) {
                None => return Ok(()),
                Some(pause) => self.clock.sleep(pause, cancel).await?,
            }
        }
    }

    /// Forgets every call counted.
    pub fn reset(&self) {
        self.calls
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(seconds: u64) -> Duration {
        Duration::from_secs(seconds)
    }

    #[test]
    fn calls_are_counted_per_key_in_a_rolling_window() {
        let pacer = Pacer::new(5, at(60));
        for second in 0..5 {
            assert_eq!(pacer.reserve(1, at(second)), None);
        }
        assert_eq!(pacer.reserve(1, at(10)), Some(at(50)));
        assert_eq!(pacer.reserve(2, at(10)), None);
        assert_eq!(pacer.reserve(1, at(60)), None);
        assert_eq!(pacer.reserve(1, at(60)), Some(at(1)));
        pacer.reset();
        assert_eq!(pacer.reserve(1, at(60)), None);
    }
}
