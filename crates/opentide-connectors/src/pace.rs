//! Pacing requests to a tenant's rate limit: at most so many calls in any
//! rolling window, counted per key ([`Pacer`]), on a [`Clock`] a test can
//! replace. Bitdefender GravityZone paces its rule writes per API key,
//! Exabeam every request of the process under one key.
//!
//! Proved with Verus (#2622, `.agents/skills/verus/SKILL.md`): the decision
//! [`Pacer::reserve`] makes on a key's calls, the lock held, is
//! [`Rate::decide`], over nanoseconds as `u128`. It is the reference step
//! `step` (drop the calls a window old or more, grant when fewer than
//! `limit` remain), at the time `reserve` reads from the clock with the lock
//! held. Each key's [`Calls`] keeps the latest of those times, and a reading
//! earlier than it is taken as it, so the times a key's decisions are made
//! at never go back, whatever the clock does: on tokio's monotone clock,
//! read under the lock, that never happens, and the time is the clock's.
//! Over those times, the grants on a key (a ghost log every decision
//! extends) are at most `limit` in any window of `window` (`paced`, the
//! invariant `Calls::wf` that every decision keeps; `theorem_paced` is the
//! same over any monotone sequence of times). A refusal's wait is positive
//! and at most the window, after which the same call is granted when no
//! other was (so [`Pacer::wait`] never spins on a zero wait). A normal build
//! erases the specs and proofs.

use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use tokio_util::sync::CancellationToken;
use vstd::prelude::*;

use crate::connector::BoxFuture;
use crate::deadline::{duration, nanos};
use crate::error::ConnectorError;

/// A key's rate: at most `limit` calls, at least one, in any window of
/// `window` nanoseconds.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Rate {
    limit: usize,
    window: u128,
}

#[verus_verify]
impl Rate {
    /// `limit` calls (one when 0) per `window` nanoseconds.
    #[verus_spec(r =>
        ensures
            r.limit() == if limit == 0 {
                1
            } else {
                limit as nat
            },
            r.window() == window,
    )]
    pub fn new(limit: usize, window: u128) -> Self {
        Self {
            limit: if limit == 0 { 1 } else { limit },
            window,
        }
    }

    /// The decision on a call at `now` on a key whose counted calls are
    /// `made`: `None`, and the call counted, when it may go now; else how
    /// long to wait.
    ///
    /// It is the reference `step`. A wait is positive, at most the window and
    /// no longer than it must be (the same call before it ends is not
    /// granted); when no call of `made` is after `now`, the same call after it
    /// is granted when no other was in between.
    #[expect(
        clippy::len_zero,
        reason = "vstd specifies `VecDeque::len`, not `VecDeque::is_empty`"
    )]
    #[verus_spec(r =>
        ensures
            final(made)@ == step(old(made)@, self.limit(), self.window(), now).0,
            (r is None) == step(old(made)@, self.limit(), self.window(), now).1,
            r matches Some(w) ==> 0 < w <= self.window(),
            r matches Some(w) ==> forall|t: u128|
                now <= t < now + w ==> !(#[trigger] step(
                    final(made)@,
                    self.limit(),
                    self.window(),
                    t,
                ).1),
            r matches Some(w) ==> (old(made)@.len() <= self.limit() && all_at_or_before(
                old(made)@,
                now,
            ) && now + w <= u128::MAX) ==> step(
                final(made)@,
                self.limit(),
                self.window(),
                (now + w) as u128,
            ).1,
    )]
    fn decide_at(&self, made: &mut VecDeque<u128>, now: u128) -> Option<u128> {
        proof! {
            use_type_invariant(self);
            lemma_expire(old(made)@, now, self.window);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                expire(made@, now, self.window) == expire(old(made)@, now, self.window),
                made@.len() <= old(made)@.len(),
                old(made)@.subrange(old(made)@.len() - made@.len(), old(made)@.len() as int)
                    == made@,
            decreases made@.len(),
        ))]
        while made.len() > 0 && now.saturating_sub(made[0]) >= self.window {
            proof! {
                let rest = made@.drop_first();
                assert(old(made)@.subrange(old(made)@.len() - rest.len(), old(made)@.len() as int)
                    =~= rest);
            }
            made.pop_front();
        }
        proof! {
            assert(expire(made@, now, self.window) == made@);
        }
        if made.len() < self.limit {
            made.push_back(now);
            return None;
        }
        let first = made[0];
        let age = now.saturating_sub(first);
        let wait = self.window - age;
        proof! {
            let live = made@;
            assert forall|t: u128| now <= t < now + wait implies !(#[trigger] step(
                live,
                self.limit(),
                self.window(),
                t,
            ).1) by {
                assert(since(t, live[0]) < self.window);
                assert(expire(live, t, self.window) == live);
            }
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

    /// The decision on a call on the key whose calls are `calls`, at `now`
    /// as the clock read it with the pacer's lock held (or at the key's
    /// latest time, when the clock reads earlier): `None`, and the call
    /// counted and logged as granted, when it may go now; else how long to
    /// wait.
    ///
    /// It is the reference `step` at that time, and it keeps `Calls::wf`:
    /// the grants logged on the key, over every decision so far, are at most
    /// `limit` in any window of `window`. A wait is positive, at most the
    /// window and the shortest one: before it ends no call is granted, and
    /// the same call after it is granted when no other was in
    /// between.
    #[verus_spec(r =>
        requires
            old(calls).wf(*self),
        ensures
            final(calls).wf(*self),
            paced(final(calls).grants(), self.limit(), self.window()),
            ({
                let at = if now < old(calls).last() {
                    old(calls).last()
                } else {
                    now
                };
                let after = step(old(calls).made(), self.limit(), self.window(), at);
                &&& final(calls).last() == at
                &&& at >= now && at >= old(calls).last()
                &&& final(calls).made() == after.0
                &&& (r is None) == after.1
                &&& r is None ==> final(calls).grants() == old(calls).grants().push(at)
                &&& r is Some ==> final(calls).grants() == old(calls).grants()
                &&& r matches Some(w) ==> 0 < w <= self.window()
                &&& r matches Some(w) ==> forall|t: u128|
                    at <= t < at + w ==> !(#[trigger] step(
                        final(calls).made(),
                        self.limit(),
                        self.window(),
                        t,
                    ).1)
                &&& r matches Some(w) ==> forall|t: u128|
                    at + w <= t ==> #[trigger] step(
                        final(calls).made(),
                        self.limit(),
                        self.window(),
                        t,
                    ).1
            }),
    )]
    pub fn decide(&self, calls: &mut Calls, now: u128) -> Option<u128> {
        let at = std::cmp::max(calls.last, now);
        proof_decl! { let ghost before = *calls; }
        proof! {
            // The counted calls are the latest grants, none after `at`.
            let k = before.grants@.len() - before.made@.len();
            assert forall|i: int| 0 <= i < before.made@.len() implies #[trigger] before.made@[i]
                <= at by {
                assert(before.made@[i] == before.grants@[k + i]);
            }
            lemma_step(before.made@, before.grants@, before.last, at, self.limit(), self.window);
            use_type_invariant(self);
            lemma_expire(before.made@, at, self.window);
        }
        let r = self.decide_at(&mut calls.made, at);
        calls.last = at;
        if r.is_none() {
            proof! { calls.grants = Ghost(before.grants@.push(at)); }
        }
        proof! {
            assert(calls.made@.len() <= self.limit);
            if let Some(w) = r {
                if at + w <= u128::MAX {
                    assert forall|t: u128| at + w <= t implies #[trigger] step(
                        calls.made@,
                        self.limit(),
                        self.window(),
                        t,
                    ).1 by {
                        lemma_dropped_grows(calls.made@, (at + w) as u128, t, self.window);
                        lemma_expire(calls.made@, (at + w) as u128, self.window);
                        lemma_expire(calls.made@, t, self.window);
                    }
                }
            }
        }
        r
    }
}

/// One key's calls, as the pacer holds them under its lock: those still
/// counted, the latest time a decision on the key was made at, and (ghost,
/// erased from a build) every call granted on the key.
#[verus_verify]
pub struct Calls {
    made: VecDeque<u128>,
    last: u128,
    /// Every call granted on the key, at the time it was granted.
    #[cfg(verus_keep_ghost_body)]
    grants: Ghost<Seq<u128>>,
}

#[verus_verify]
impl Calls {
    /// No call yet on a key, whatever its rate.
    #[verus_spec(r =>
        ensures
            forall|rate: Rate| #[trigger] r.wf(rate),
            r.grants() == Seq::<u128>::empty(),
            r.made() == Seq::<u128>::empty(),
    )]
    pub fn new() -> Self {
        proof_with! { grants: Ghost(Seq::empty()) }
        let r = Self {
            made: VecDeque::new(),
            last: 0,
        };
        proof! {
            assert(r.grants@.subrange(0, 0) =~= r.made@);
            assert forall|rate: Rate| #[trigger] r.wf(rate) by {
                assert forall|t: int| #[trigger]
                    count_in(r.grants@, t, t + rate.window()) <= rate.limit() by {}
            }
        }
        r
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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
        (
            after.0,
            if after.1 {
                before.1.push(nows.last())
            } else {
                before.1
            },
        )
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
        expire(made, now, window) == made.subrange(
            dropped(made, now, window) as int,
            made.len() as int,
        ),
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
        assert(made.subrange(dropped(made, now, window) as int, made.len() as int)
            =~= rest.subrange(dropped(rest, now, window) as int, rest.len() as int));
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

/// A later time drops at least the calls an earlier one drops.
proof fn lemma_dropped_grows(made: Seq<u128>, early: u128, late: u128, window: u128)
    requires
        early <= late,
    ensures
        dropped(made, early, window) <= dropped(made, late, window),
    decreases made.len(),
{
    if made.len() > 0 && since(early, made[0]) >= window {
        lemma_dropped_grows(made.drop_first(), early, late, window);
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
        nows.len() > 0 ==> held(
            run(nows, limit, window).0,
            run(nows, limit, window).1,
            nows.last(),
            window,
        ),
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
}

impl Calls {
    /// The calls still counted.
    pub closed spec fn made(self) -> Seq<u128> {
        self.made@
    }

    /// The latest time a decision on the key was made at.
    pub closed spec fn last(self) -> u128 {
        self.last
    }

    /// Every call granted on the key, in order.
    pub closed spec fn grants(self) -> Seq<u128> {
        self.grants@
    }

    /// What every decision on `rate` keeps: the counted calls are the
    /// latest grants and at most `limit`, every other grant is a window old
    /// or more, no grant is after the latest time, and the grants are at
    /// most `limit` in any window of `window`.
    pub closed spec fn wf(self, rate: Rate) -> bool {
        &&& held(self.made@, self.grants@, self.last, rate.window())
        &&& paced(self.grants@, rate.limit(), rate.window())
        &&& self.made@.len() <= rate.limit()
    }
}

} // verus!

impl Default for Calls {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Calls {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Calls")
            .field("counted", &self.made.len())
            .finish_non_exhaustive()
    }
}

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
    /// Each key's calls ([`Calls`]), in nanoseconds on the clock.
    calls: Mutex<HashMap<u64, Calls>>,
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

    /// How long to wait before a call on `key` now, or `None` (and the call
    /// counted) when it may go now.
    ///
    /// The clock is read with the lock held, so on a monotone clock each
    /// key's decisions are made in the order of their times, even when tasks
    /// share the pacer (Exabeam's and Bitdefender's).
    pub fn reserve(&self, key: u64) -> Option<Duration> {
        let mut calls = self
            .calls
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let now = nanos(self.clock.now());
        // The decision is `Rate::decide`'s, proved; a key's `Calls` starts
        // empty (`wf` on every rate) and is decided on this pacer's one rate.
        self.rate
            .decide(calls.entry(key).or_default(), now)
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
            match self.reserve(key) {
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

    /// `Debug` names the limit and the window of a pacer, and the count of a
    /// key's calls: what a log line or an assertion shows.
    #[test]
    fn a_pacer_and_its_counts_print_their_limits() {
        let pacer = Pacer::with_clock(5, at(60), Arc::new(Manual::default()));
        assert_eq!(format!("{pacer:?}"), "Pacer { limit: 5, window: 60s, .. }");
        assert_eq!(format!("{:?}", Calls::new()), "Calls { counted: 0, .. }");
    }

    fn at(seconds: u64) -> Duration {
        Duration::from_secs(seconds)
    }

    /// A clock a test sets.
    #[derive(Default)]
    struct Manual(Mutex<Duration>);

    impl Manual {
        fn set(&self, now: Duration) {
            *self.0.lock().unwrap() = now;
        }
    }

    impl Clock for Manual {
        fn now(&self) -> Duration {
            *self.0.lock().unwrap()
        }

        fn sleep<'a>(
            &'a self,
            duration: Duration,
            _cancel: &'a CancellationToken,
        ) -> BoxFuture<'a, Result<(), ConnectorError>> {
            *self.0.lock().unwrap() += duration;
            Box::pin(async { Ok(()) })
        }
    }

    #[test]
    fn calls_are_counted_per_key_in_a_rolling_window() {
        let clock = Arc::new(Manual::default());
        let pacer = Pacer::with_clock(5, at(60), clock.clone());
        for second in 0..5 {
            clock.set(at(second));
            assert_eq!(pacer.reserve(1), None);
        }
        clock.set(at(10));
        assert_eq!(pacer.reserve(1), Some(at(50)));
        assert_eq!(pacer.reserve(2), None);
        clock.set(at(60));
        assert_eq!(pacer.reserve(1), None);
        assert_eq!(pacer.reserve(1), Some(at(1)));
        pacer.reset();
        assert_eq!(pacer.reserve(1), None);
    }

    /// A clock that reads earlier than a key's latest decision is taken at
    /// that decision's time: the key's times never go back, so a refused
    /// call's wait still ends in a grant (#2622).
    #[test]
    fn a_clock_that_goes_back_is_taken_at_the_keys_latest_time() {
        let clock = Arc::new(Manual::default());
        let pacer = Pacer::with_clock(1, at(60), clock.clone());
        clock.set(at(100));
        assert_eq!(pacer.reserve(1), None);
        clock.set(at(30));
        assert_eq!(pacer.reserve(1), Some(at(60)));
        clock.set(at(160));
        assert_eq!(pacer.reserve(1), None);
    }
}
