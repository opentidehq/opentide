//! When a request is sent again.
//!
//! One policy for every connector that retries at the transport
//! ([`RetryPolicy::standard`]): up to three retries, waiting 0.5 s, 1 s and
//! 2 s (or what the answer's `Retry-After` asks, at most [`MAX_BACKOFF`]).
//! What is retried depends on whether sending the request twice is safe:
//!
//! - A connection that could not be made ([`Outcome::NotSent`]: DNS, refused,
//!   the proxy's tunnel, the connect timeout) is retried for every method:
//!   the request never left, so the tenant cannot have acted on it. A TLS
//!   handshake that refused the tenant's certificate is not: it would be
//!   refused again ([`Outcome::Failed`]).
//! - A transient answer (408, 429, 502, 503, 504) is retried only for an
//!   idempotent request: by default a `GET`, `HEAD`, `OPTIONS`, `PUT` or
//!   `DELETE`. A `PUT` that replaces a resource it names by id (a watchlist,
//!   a report) and a `DELETE` leave the tenant as the first copy did. A
//!   connector marks a request idempotent or not whatever its method
//!   ([`Request::set_idempotent`](crate::transport::Request::set_idempotent)):
//!   Sysdig's `PUT`s send back the tenant's object with the `version` it
//!   held, so a second copy after the tenant applied the first names a stale
//!   version, and are not. `POST` and `PATCH` create rules, start search
//!   jobs and run JSON-RPC calls: the tenant may have acted on a request it
//!   answered with a 502, so they are sent once, and the answer is the
//!   caller's to read.
//! - A `POST` that only reads a query and answers it in the same call
//!   creates nothing on the tenant, so a second copy leaves it as the first
//!   did, and the connector marks it idempotent (#3425): a Log Analytics
//!   query (Sentinel, `/v1/workspaces/{id}/query`), a Graph advanced hunting
//!   query (Microsoft Defender, `/security/runHuntingQuery`), Splunk's search
//!   parser (`search/v2/parser`), Carbon Black Cloud's `search_validation`,
//!   Graylog's query check and search (`/api/search/validate`,
//!   `/api/search/messages`), and the searches and checks Elastic sends to
//!   Elasticsearch (`_query`, `_search`, `_eql/search`). Entra ID's token
//!   `POST` is marked the same way: issuing a token changes nothing. A
//!   `POST` that starts a search job (Splunk's `search/jobs`, Carbon Black
//!   Cloud's `search_jobs`, CrowdStrike's query jobs, a SentinelOne
//!   PowerQuery) leaves a job on the tenant, and is still sent once. A deploy
//!   write never is marked.
//! - Any other answer, a 500 included, is returned at once: a server error
//!   that is not a gateway's or a rate limit's does not go away on its own.
//! - A request sent and not answered within the tenant's timeout is not
//!   sent again: the same search would take as long again (a Sentinel query
//!   may take 300 s), and `validate --live` counts the timeouts in a row to
//!   find a tenant that does not answer.
//!
//! An answer still transient after the last retry is returned as the
//! answer, not raised: the connectors read its status and body to say what
//! the tenant or its gateway said.
//!
//! The platforms whose clients wait out their tenant's rate limits
//! themselves (Bitdefender GravityZone, Exabeam, Google Security
//! Operations) mount [`RetryPolicy::none`], so the two never stack. The
//! first two wait with a policy of their own ([`RetryPolicy::rate_limited`],
//! [`RetryPolicy::wait_out`]): a rate-limited request was not executed, so
//! it is sent again whatever its method.
//!
//! Proved with Verus (#2629, `.agents/skills/verus/SKILL.md`): the policy is
//! `wait_nanos`, over the kernel's view of an attempt (`Ended`), and every
//! send loop ([`HttpClient::send`](crate::HttpClient::send),
//! [`RetryPolicy::wait_out`], Datadog's and Google SecOps' own) is a driver
//! of `Resends::next`, a state machine that says send, wait or stop, with
//! a ghost count of its sends. A wait is given only after a send
//! `may_resend` allows (one that never left, one refused for a rate limit,
//! or an idempotent request answered with a transient status), and only
//! while fewer than `max_retries` resends were made, so a request is sent at
//! most `max_retries + 1` times and a `POST` or `PATCH` the tenant answered,
//! a 502 included, is sent once. Every backoff ([`backoff_nanos`]:
//! `base_delay * 2^retry`, at most [`MAX_BACKOFF`], no overflow, never
//! shorter for a later retry: `lemma_backoff_monotone`) and every wait given
//! is at most [`MAX_BACKOFF`] (`cargo xtask verify`). Reading the header (a number, an HTTP-date) and the HTTP stack
//! are the edge, outside the proof. A normal build erases the specs and
//! proofs.

use std::time::Duration;

use http::{Method, StatusCode};
use tokio_util::sync::CancellationToken;
use vstd::prelude::*;

use crate::deadline::{NANOS_PER_SEC, duration, nanos};
use crate::error::ConnectorError;
use crate::pace::Clock;

/// The longest wait before a retry, and the longest `Retry-After` honoured:
/// one tenant cannot hold a run for an unbounded time.
pub const MAX_BACKOFF: Duration = Duration::from_secs(120);

/// The standard policy's wait before its first retry.
pub const STANDARD_FIRST_DELAY: Duration = Duration::from_millis(500);

/// [`MAX_BACKOFF`] in nanoseconds.
#[verus_verify]
pub const MAX_BACKOFF_NANOS: u128 = 120_000_000_000;

/// How an attempt ended, as the policy reads it: the kernel's view of an
/// [`Outcome`], or of an [`Attempt::RateLimited`].
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ended {
    /// No connection was made: the request was not sent.
    NotSent,
    /// An answer: its status, and the wait its `Retry-After` asks, in
    /// nanoseconds, when it has one that reads.
    Answer {
        /// Its status.
        status: u16,
        /// Its `Retry-After`, read ([`retry_after_nanos`]).
        retry_after: Option<u128>,
    },
    /// The tenant refused the request for its rate limit, so did not
    /// execute it, asking for this wait when it named one.
    RateLimited {
        /// Its `Retry-After`, read ([`retry_after_nanos`]).
        retry_after: Option<u128>,
    },
    /// Any other failure, a read timeout or a refused certificate included.
    Failed,
}

/// Whether `status` says the request may succeed if sent again.
#[verus_spec(r => ensures r == transient(status))]
pub fn is_transient_status(status: u16) -> bool {
    status == 408 || status == 429 || status == 502 || status == 503 || status == 504
}

/// The wait a `Retry-After` of `asked` nanoseconds is honoured with.
#[verus_spec(r => ensures r == honoured(asked as int), r <= MAX_BACKOFF_NANOS)]
pub fn honour(asked: u128) -> u128 {
    if asked < MAX_BACKOFF_NANOS {
        asked
    } else {
        MAX_BACKOFF_NANOS
    }
}

/// The wait before retry `retry` (0 for the first): `base * 2^retry`
/// nanoseconds, at most [`MAX_BACKOFF_NANOS`], for every base and retry.
#[verus_spec(r => ensures r == backoff_of(base as int, retry as nat), r <= MAX_BACKOFF_NANOS)]
pub fn backoff_nanos(base: u128, retry: u32) -> u128 {
    proof! {
        assert(pow2(0) == 1);
        assert(base * pow2(0) == base);
    }
    let mut delay = if base < MAX_BACKOFF_NANOS {
        base
    } else {
        MAX_BACKOFF_NANOS
    };
    let mut i: u32 = 0;
    // Doubled until the cap: a few dozen rounds at most for a base of one
    // nanosecond, none for a zero base.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= retry,
            delay == backoff_of(base as int, i as nat),
        decreases retry - i,
    ))]
    while i < retry && 0 < delay && delay < MAX_BACKOFF_NANOS {
        proof! {
            lemma_pow2_grows(0, i as nat);
            assert(base * pow2((i + 1) as nat) == 2 * (base * pow2(i as nat))) by (nonlinear_arith);
        }
        let doubled = delay * 2;
        delay = if doubled < MAX_BACKOFF_NANOS {
            doubled
        } else {
            MAX_BACKOFF_NANOS
        };
        i += 1;
    }
    proof! {
        if i < retry {
            lemma_backoff_settles(base as int, i as nat, retry as nat);
        }
    }
    delay
}

/// The wait before sending a request again after `ended`, when `retried`
/// resends were already made, on a policy of `max_retries` resends from a
/// base of `base` nanoseconds: `None` when it is not sent again.
///
/// A wait is given exactly when `may_resend` allows it and fewer than
/// `max_retries` resends were made; it is the backoff, a `Retry-After`
/// honoured (on 429 and 503, and on a rate limit), or a rate limit's
/// `base` honoured; every one is at most [`MAX_BACKOFF_NANOS`].
#[verus_spec(w =>
    ensures
        w is Some <==> (may_resend(idempotent, ended) && retried < max_retries),
        w matches Some(d) ==> d == wait_of(base as int, ended, retried as nat),
        w matches Some(d) ==> d <= MAX_BACKOFF_NANOS,
)]
pub(crate) fn wait_nanos(
    max_retries: u32,
    base: u128,
    idempotent: bool,
    ended: Ended,
    retried: u32,
) -> Option<u128> {
    if retried >= max_retries {
        return None;
    }
    match ended {
        Ended::NotSent => Some(backoff_nanos(base, retried)),
        Ended::Answer {
            status,
            retry_after,
        } => {
            if !(idempotent && is_transient_status(status)) {
                return None;
            }
            match retry_after {
                Some(asked) if status == 429 || status == 503 => Some(honour(asked)),
                _ => Some(backoff_nanos(base, retried)),
            }
        }
        Ended::RateLimited { retry_after } => match retry_after {
            Some(asked) => Some(honour(asked)),
            None => Some(honour(base)),
        },
        Ended::Failed => None,
    }
}

/// What a send loop does next (`Resends::next`).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step<T> {
    /// Send the request; `last` when no other send can follow it, so the
    /// loop may move the request into it.
    Send {
        /// No send follows this one.
        last: bool,
    },
    /// Wait this many nanoseconds, then ask again.
    Wait(u128),
    /// The request is not sent again: here is what the last send brought.
    Stop(T),
}

#[verus_verify]
impl Resends {
    /// The resends made so far.
    #[verus_spec(r => ensures r == self.resent().len())]
    pub(crate) fn retried(&self) -> u32 {
        proof! {
            use_type_invariant(self);
        }
        self.retried
    }
}

/// The sends of one request, as a send loop drives them: it asks
/// `Resends::next` what to do, sends on `Step::Send`, hands the next
/// call how that send ended and what it brought, waits on `Step::Wait`,
/// and returns what `Step::Stop` gives back.
#[verus_verify]
pub(crate) struct Resends {
    max_retries: u32,
    base: u128,
    idempotent: bool,
    retried: u32,
    /// A send is out: its end is what the next call reads.
    out: bool,
    /// The loop was told to stop.
    stopped: bool,
    /// How each send that was followed by another ended, in order.
    #[cfg(verus_keep_ghost_body)]
    resent: Ghost<Seq<Ended>>,
    /// The sends so far.
    #[cfg(verus_keep_ghost_body)]
    sends: Ghost<nat>,
}

#[verus_verify]
impl Resends {
    /// No send yet, on a policy of `max_retries` resends from a base of
    /// `base` nanoseconds, for a request that is `idempotent` or not.
    #[verus_spec(r =>
        ensures
            r.resent() == Seq::<Ended>::empty(),
            r.sends() == 0,
            r.max_retries() == max_retries,
            r.idempotent() == idempotent,
            !r.out() && !r.stopped(),
    )]
    pub(crate) fn new(max_retries: u32, base: u128, idempotent: bool) -> Self {
        proof_with! { resent: Ghost(Seq::empty()), sends: Ghost(0) }
        Self {
            max_retries,
            base,
            idempotent,
            retried: 0,
            out: false,
            stopped: false,
        }
    }

    /// What the loop does next, given how the send that is out ended and
    /// what it brought (`None` before the first send and after a wait).
    ///
    /// A send is given first and after each wait, flagged `last` when no
    /// other can follow it. The send out is followed by a wait exactly when
    /// `wait_nanos` gives one (`may_resend` allows its end, and fewer than
    /// `max_retries` resends were made), and else by a stop, which hands
    /// back what it brought. So at most `max_retries + 1` sends, every one
    /// but the first after a send `may_resend` allows: a `POST` or `PATCH`
    /// the tenant answered, a 502 included, is never sent again. A call
    /// that reports nothing while a send is out (no loop makes one) changes
    /// nothing and waits nothing.
    #[verus_spec(r =>
        ensures
            final(self).max_retries() == old(self).max_retries(),
            final(self).idempotent() == old(self).idempotent(),
            final(self).base() == old(self).base(),
            final(self).sends() <= final(self).max_retries() + 1,
            final(self).sends() <= final(self).resent().len() + 1,
            forall|i: int|
                0 <= i < final(self).resent().len() ==> may_resend(
                    final(self).idempotent(),
                    #[trigger] final(self).resent()[i],
                ),
            old(self).resent().is_prefix_of(final(self).resent()),
            r is Send ==> final(self).sends() == old(self).sends() + 1 && final(self).sends()
                == final(self).resent().len() + 1,
            r matches Step::Send { last } ==> last == (final(self).sends() == final(self).max_retries()
                + 1),
            !(r is Send) ==> final(self).sends() == old(self).sends(),
            r matches Step::Wait(d) ==> d <= MAX_BACKOFF_NANOS,
            // After a send, the wait is `wait_nanos`'s for how it ended.
            r matches Step::Wait(d) ==> (if old(self).out() && last is Some {
                d == wait_of(old(self).base(), last.unwrap().0, old(self).resent().len())
            } else {
                d == 0
            }),
            r matches Step::Wait(d) ==> d == 0 || ({
                let (ended, _) = last.unwrap();
                &&& last is Some
                &&& wait_nanos_spec(
                    old(self).max_retries(),
                    old(self).idempotent(),
                    ended,
                    old(self).resent().len(),
                )
                &&& final(self).resent() == old(self).resent().push(ended)
            }),
            r is Stop ==> last is Some && r == Step::Stop(last.unwrap().1),
            // Exactly when: a send while none is out, and after one a wait
            // when `wait_nanos` gives one and a stop when it gives none.
            r is Send <==> !old(self).out() && !old(self).stopped(),
            old(self).out() && last is Some ==> (r is Wait) == wait_nanos_spec(
                old(self).max_retries(),
                old(self).idempotent(),
                last.unwrap().0,
                old(self).resent().len(),
            ),
            old(self).stopped() && last is Some ==> r is Stop,
            final(self).out() == (r is Send || (old(self).out() && last is None)),
            final(self).stopped() == (old(self).stopped() || r is Stop),
            // A `POST` or `PATCH` is sent again only after a send that never
            // left or that a rate limit refused: never after an answer.
            !final(self).idempotent() ==> forall|i: int|
                0 <= i < final(self).resent().len() ==> (#[trigger] final(self).resent()[i] is NotSent
                    || final(self).resent()[i] is RateLimited),
    )]
    pub(crate) fn next<T>(&mut self, last: Option<(Ended, T)>) -> Step<T> {
        proof! {
            use_type_invariant(&*self);
        }
        if self.stopped {
            return match last {
                Some((_, brought)) => Step::Stop(brought),
                None => Step::Wait(0),
            };
        }
        if !self.out {
            proof_decl! { let ghost sends = self.sends@ + 1; }
            // One assignment: the state and the count move together.
            proof_with! { resent: Ghost(self.resent@), sends: Ghost(sends) }
            let call_1 = Self {
                max_retries: self.max_retries,
                base: self.base,
                idempotent: self.idempotent,
                retried: self.retried,
                out: true,
                stopped: false,
            };
            *self = call_1;
            proof! {
                use_type_invariant(&*self);
            }
            return Step::Send {
                last: self.retried >= self.max_retries,
            };
        }
        let Some((ended, brought)) = last else {
            return Step::Wait(0);
        };
        match wait_nanos(
            self.max_retries,
            self.base,
            self.idempotent,
            ended,
            self.retried,
        ) {
            Some(wait) => {
                proof_decl! { let ghost resent = self.resent@.push(ended); }
                proof! {
                    assert forall|i: int| 0 <= i < resent.len() implies may_resend(
                        self.idempotent,
                        #[trigger] resent[i],
                    ) by {
                        if i < self.resent@.len() {
                            assert(resent[i] == self.resent@[i]);
                        }
                    }
                    assert(self.resent@.is_prefix_of(resent));
                }
                proof_with! { resent: Ghost(resent), sends: Ghost(self.sends@) }
                let call_2 = Self {
                    max_retries: self.max_retries,
                    base: self.base,
                    idempotent: self.idempotent,
                    retried: self.retried + 1,
                    out: false,
                    stopped: false,
                };
                *self = call_2;
                proof! {
                    use_type_invariant(&*self);
                }
                Step::Wait(wait)
            }
            None => {
                proof_with! { resent: Ghost(self.resent@), sends: Ghost(self.sends@) }
                let call_3 = Self {
                    max_retries: self.max_retries,
                    base: self.base,
                    idempotent: self.idempotent,
                    retried: self.retried,
                    out: false,
                    stopped: true,
                };
                *self = call_3;
                proof! {
                    use_type_invariant(&*self);
                    assert(self.resent@.is_prefix_of(self.resent@));
                }
                Step::Stop(brought)
            }
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The smaller of `a` and `b`.
pub open spec fn min(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

/// The statuses that say a request may succeed if sent again.
pub open spec fn transient(status: u16) -> bool {
    status == 408 || status == 429 || status == 502 || status == 503 || status == 504
}

/// What may be sent again: a request that never left, one the tenant
/// refused for its rate limit (it was not executed), or an idempotent one
/// it answered with a transient status. Nothing else: a `POST` or `PATCH`
/// that got any answer, a 502 included, reached the tenant.
pub(crate) open spec fn may_resend(idempotent: bool, ended: Ended) -> bool {
    match ended {
        Ended::NotSent => true,
        Ended::Answer { status, .. } => idempotent && transient(status),
        Ended::RateLimited { .. } => true,
        Ended::Failed => false,
    }
}

/// `2^n`.
pub open spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * pow2((n - 1) as nat)
    }
}

/// The backoff before retry `retry`: `base * 2^retry` nanoseconds, at most
/// [`MAX_BACKOFF_NANOS`].
pub open spec fn backoff_of(base: int, retry: nat) -> int {
    min(base * pow2(retry), MAX_BACKOFF_NANOS as int)
}

/// The wait a `Retry-After` of `asked` nanoseconds is honoured with: at most
/// [`MAX_BACKOFF_NANOS`].
pub open spec fn honoured(asked: int) -> int {
    min(asked, MAX_BACKOFF_NANOS as int)
}

/// The wait before a request that `ended` so is sent again, after `retried`
/// resends: a `Retry-After` honoured (on 429 and 503, and on a rate limit), a
/// rate limit's `base` honoured, else the backoff.
pub(crate) open spec fn wait_of(base: int, ended: Ended, retried: nat) -> int {
    match ended {
        Ended::RateLimited { retry_after: Some(asked) } => honoured(asked as int),
        Ended::RateLimited { retry_after: None } => honoured(base),
        Ended::Answer { status, retry_after: Some(asked) } if status == 429 || status
            == 503 => honoured(asked as int),
        _ => backoff_of(base, retried),
    }
}

/// Whether `wait_nanos` gives a wait: `may_resend` allows the end, and
/// fewer than `max_retries` resends were made.
pub(crate) open spec fn wait_nanos_spec(
    max_retries: nat,
    idempotent: bool,
    ended: Ended,
    retried: nat,
) -> bool {
    may_resend(idempotent, ended) && retried < max_retries
}

/// `2^n` is positive and grows with `n`.
proof fn lemma_pow2_grows(m: nat, n: nat)
    requires
        m <= n,
    ensures
        1 <= pow2(m) <= pow2(n),
    decreases n,
{
    if n > m {
        lemma_pow2_grows(m, (n - 1) as nat);
    } else if n > 0 {
        lemma_pow2_grows(0, (n - 1) as nat);
    }
}

/// The backoff never shrinks as the retries grow: `backoff_of(base, m) <=
/// backoff_of(base, n)` for `m <= n`.
pub proof fn lemma_backoff_monotone(base: int, m: nat, n: nat)
    requires
        base >= 0,
        m <= n,
    ensures
        backoff_of(base, m) <= backoff_of(base, n),
{
    lemma_pow2_grows(m, n);
    assert(base * pow2(m) <= base * pow2(n)) by (nonlinear_arith)
        requires
            base >= 0,
            pow2(m) <= pow2(n),
    ;
}

/// Once the backoff is zero or capped, it stays so: a zero base never
/// waits, and a capped one is capped for every later retry.
proof fn lemma_backoff_settles(base: int, i: nat, retry: nat)
    requires
        base >= 0,
        i <= retry,
        backoff_of(base, i) == 0 || backoff_of(base, i) >= MAX_BACKOFF_NANOS,
    ensures
        backoff_of(base, i) == backoff_of(base, retry),
{
    lemma_pow2_grows(i, retry);
    lemma_pow2_grows(0, i);
    if backoff_of(base, i) == 0 {
        assert(base == 0) by (nonlinear_arith)
            requires
                base * pow2(i) == 0,
                pow2(i) >= 1,
        ;
        assert(base * pow2(retry) == 0) by (nonlinear_arith)
            requires
                base == 0,
        ;
    } else {
        assert(base * pow2(i) <= base * pow2(retry)) by (nonlinear_arith)
            requires
                base >= 0,
                pow2(i) <= pow2(retry),
        ;
    }
}

impl Resends {
    /// How each send that was followed by another ended: every send but
    /// the last.
    pub(crate) closed spec fn resent(self) -> Seq<Ended> {
        self.resent@
    }

    /// The `Step::Send`s given so far.
    pub(crate) closed spec fn sends(self) -> nat {
        self.sends@
    }

    /// The resends the policy allows.
    pub(crate) closed spec fn max_retries(self) -> nat {
        self.max_retries as nat
    }

    /// Whether a send is out: given, and not reported yet.
    pub(crate) closed spec fn out(self) -> bool {
        self.out
    }

    /// Whether a stop was given.
    pub(crate) closed spec fn stopped(self) -> bool {
        self.stopped
    }

    /// The policy's base wait, in nanoseconds.
    pub(crate) closed spec fn base(self) -> int {
        self.base as int
    }

    /// Whether the request is idempotent.
    pub(crate) closed spec fn idempotent(self) -> bool {
        self.idempotent
    }

    /// At most `max_retries` resends, each after a send that `may_resend`
    /// allows; every send but the first follows one of them.
    #[verifier::type_invariant]
    spec fn counted(self) -> bool {
        &&& self.retried <= self.max_retries
        &&& self.resent@.len() == self.retried
        &&& forall|i: int|
            0 <= i < self.resent@.len() ==> may_resend(self.idempotent, #[trigger] self.resent@[i])
        &&& self.sends@ == self.retried + if self.out || self.stopped {
            1nat
        } else {
            0nat
        }
        &&& !(self.out && self.stopped)
    }
}

} // verus!

// The kernel's nanoseconds are the constant it names.
const _: () = assert!(MAX_BACKOFF.as_nanos() == MAX_BACKOFF_NANOS);

impl std::fmt::Debug for Resends {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Resends")
            .field("max_retries", &self.max_retries)
            .field("retried", &self.retried)
            .field("idempotent", &self.idempotent)
            .finish_non_exhaustive()
    }
}

/// How often, and after how long, a request is sent again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetryPolicy {
    /// Retries after the first attempt; 0 sends once.
    pub max_retries: u32,
    /// The wait before the first retry; each next one doubles, up to
    /// [`MAX_BACKOFF`].
    pub base_delay: Duration,
}

/// How one attempt ended, as far as a retry is concerned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome<'a> {
    /// An answer, with its `Retry-After` header when it has one.
    Answer {
        /// Its status.
        status: StatusCode,
        /// Its `Retry-After`, as sent.
        retry_after: Option<&'a str>,
    },
    /// No connection was made: the request was not sent.
    NotSent,
    /// Any other failure, a read timeout or a refused certificate included:
    /// never retried.
    Failed,
}

impl Outcome<'_> {
    /// The kernel's view of the outcome (`Ended`): *now* reads a
    /// `Retry-After` given as a date.
    pub(crate) fn ended(self, now: jiff::Timestamp) -> Ended {
        match self {
            Outcome::Answer {
                status,
                retry_after,
            } => Ended::Answer {
                status: status.as_u16(),
                retry_after: retry_after.and_then(|value| retry_after_nanos(value, now)),
            },
            Outcome::NotSent => Ended::NotSent,
            Outcome::Failed => Ended::Failed,
        }
    }
}

/// [`Outcome::may_have_run`] of an answer of `status`, for the send loops
/// that read their answers themselves.
pub(crate) fn answer_may_have_run(status: u16) -> bool {
    status != 429
}

impl Outcome<'_> {
    /// Whether the tenant may have run an attempt that ended so: any answer
    /// but a rate limit's refusal (a gateway's may hide a request the tenant
    /// took), and any failure once the request may have left. The one place
    /// that decides it for every send loop
    /// ([`Response::earlier_copy_may_have_run`](crate::transport::Response::earlier_copy_may_have_run)).
    pub(crate) fn may_have_run(self) -> bool {
        match self {
            Outcome::Answer { status, .. } => answer_may_have_run(status.as_u16()),
            Outcome::NotSent => false,
            Outcome::Failed => true,
        }
    }
}

impl RetryPolicy {
    /// No retry: the request is sent once.
    pub const fn none() -> Self {
        Self {
            max_retries: 0,
            base_delay: Duration::ZERO,
        }
    }

    /// The connectors' policy: three retries, 0.5 s first.
    pub const fn standard() -> Self {
        Self {
            max_retries: 3,
            base_delay: STANDARD_FIRST_DELAY,
        }
    }

    /// The sends of one request on this policy (`Resends`).
    pub(crate) fn resends(&self, idempotent: bool) -> Resends {
        Resends::new(self.max_retries, nanos(self.base_delay), idempotent)
    }

    /// Whether sending *method* twice leaves the tenant as sending it once.
    pub fn is_idempotent(method: &Method) -> bool {
        [
            Method::GET,
            Method::HEAD,
            Method::OPTIONS,
            Method::PUT,
            Method::DELETE,
        ]
        .contains(method)
    }

    /// Whether *status* says the request may succeed if sent again.
    pub fn is_transient(status: StatusCode) -> bool {
        is_transient_status(status.as_u16())
    }

    /// The wait before retry number *retry* (0 for the first):
    /// `base_delay * 2^retry`, at most [`MAX_BACKOFF`] ([`backoff_nanos`]).
    pub fn backoff(&self, retry: u32) -> Duration {
        duration(backoff_nanos(nanos(self.base_delay), retry))
    }

    /// How long to wait before sending a *method* request again after
    /// *outcome*, when *retried* retries were already made; `None` when it
    /// is not sent again. *now* reads a `Retry-After` given as a date.
    pub fn wait(
        &self,
        method: &Method,
        outcome: Outcome<'_>,
        retried: u32,
        now: jiff::Timestamp,
    ) -> Option<Duration> {
        self.wait_for(Self::is_idempotent(method), outcome, retried, now)
    }

    /// [`wait`](Self::wait) for a request whose idempotency is known
    /// ([`Request::is_idempotent`](crate::transport::Request::is_idempotent)):
    /// a transient answer is retried only when *idempotent* (`wait_nanos`).
    pub fn wait_for(
        &self,
        idempotent: bool,
        outcome: Outcome<'_>,
        retried: u32,
        now: jiff::Timestamp,
    ) -> Option<Duration> {
        wait_nanos(
            self.max_retries,
            nanos(self.base_delay),
            idempotent,
            outcome.ended(now),
            retried,
        )
        .map(duration)
    }
}

/// One attempt at a request a rate limit may refuse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attempt<T> {
    /// The tenant took the request: what came of it.
    Done(T),
    /// The tenant refused it for its rate limit, with the answer's
    /// `Retry-After` when it has one.
    RateLimited(Option<String>),
}

impl RetryPolicy {
    /// A rate limit's policy: up to *max_retries* resends, each after the
    /// answer's `Retry-After`, else after *wait*; either at most
    /// [`MAX_BACKOFF`].
    pub const fn rate_limited(max_retries: u32, wait: Duration) -> Self {
        Self {
            max_retries,
            base_delay: wait,
        }
    }

    /// The wait before resending a rate-limited request after *retried*
    /// resends, or `None` when they are spent: the `Retry-After` it was
    /// answered with ([`parse_retry_after`]), else `base_delay`, at most
    /// [`MAX_BACKOFF`] (`wait_nanos` on `Ended::RateLimited`).
    pub fn rate_limit_wait(
        &self,
        retry_after: Option<&str>,
        retried: u32,
        now: jiff::Timestamp,
    ) -> Option<Duration> {
        wait_nanos(
            self.max_retries,
            nanos(self.base_delay),
            false,
            rate_limited(retry_after, now),
            retried,
        )
        .map(duration)
    }

    /// Sends with *attempt* until the tenant takes the request, waiting on
    /// *clock* between rate-limited attempts
    /// ([`rate_limit_wait`](Self::rate_limit_wait)). `Ok(None)` when it is
    /// still rate limited after the last resend.
    ///
    /// # Errors
    ///
    /// What *attempt* returns, or [`ConnectorError::Cancelled`] when the run
    /// is cancelled during a wait.
    pub async fn wait_out<T, E, F, Fut>(
        &self,
        clock: &dyn Clock,
        cancel: &CancellationToken,
        mut attempt: F,
    ) -> Result<Option<T>, E>
    where
        F: FnMut() -> Fut,
        Fut: Future<Output = Result<Attempt<T>, E>>,
        E: From<ConnectorError>,
    {
        // The sends are `Resends::next`'s, proved: at most `max_retries`
        // resends, each after a rate limit's refusal.
        let mut sends = self.resends(false);
        let mut last = None;
        loop {
            match sends.next(last.take()) {
                Step::Send { .. } => match attempt().await? {
                    Attempt::Done(done) => return Ok(Some(done)),
                    Attempt::RateLimited(retry_after) => {
                        let ended = rate_limited(retry_after.as_deref(), jiff::Timestamp::now());
                        last = Some((ended, ()));
                    }
                },
                Step::Wait(wait) => clock.sleep(duration(wait), cancel).await?,
                Step::Stop(()) => return Ok(None),
            }
        }
    }
}

/// A rate limit's refusal, as the kernel reads it.
fn rate_limited(retry_after: Option<&str>, now: jiff::Timestamp) -> Ended {
    Ended::RateLimited {
        retry_after: retry_after.and_then(|value| retry_after_nanos(value, now)),
    }
}

impl Default for RetryPolicy {
    fn default() -> Self {
        Self::none()
    }
}

/// A `Retry-After` value (RFC 9110): seconds, or an HTTP-date (zero when
/// past); at most [`MAX_BACKOFF`] ([`honour`]). `None` when it is neither.
pub fn parse_retry_after(value: &str, now: jiff::Timestamp) -> Option<Duration> {
    retry_after_nanos(value, now).map(|asked| duration(honour(asked)))
}

/// The wait a `Retry-After` value asks, in nanoseconds, before it is
/// honoured ([`honour`]): seconds, or an HTTP-date (zero when past). `None`
/// when it is neither.
pub fn retry_after_nanos(value: &str, now: jiff::Timestamp) -> Option<u128> {
    let value = value.trim();
    match value.parse::<u64>() {
        Ok(seconds) => Some(u128::from(seconds) * NANOS_PER_SEC),
        Err(_) => {
            let when = jiff::fmt::rfc2822::parse(value).ok()?.timestamp();
            Some(nanos(
                Duration::try_from(when.duration_since(now)).unwrap_or(Duration::ZERO),
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The statuses that say a request may succeed if sent again: a timeout,
    /// a rate limit and the gateway's three; not a plain server error.
    #[test]
    fn exactly_five_statuses_are_transient() {
        for status in 100..600 {
            assert_eq!(
                RetryPolicy::is_transient(StatusCode::from_u16(status).unwrap()),
                matches!(status, 408 | 429 | 502 | 503 | 504),
                "{status}"
            );
        }
    }

    /// `Debug` shows a send loop's budget and what it has used.
    #[test]
    fn the_send_loop_prints_its_budget() {
        assert_eq!(
            format!("{:?}", RetryPolicy::standard().resends(true)),
            "Resends { max_retries: 3, retried: 0, idempotent: true, .. }"
        );
    }

    fn now() -> jiff::Timestamp {
        "2026-11-11T12:00:00Z".parse().unwrap()
    }

    fn answer(status: u16) -> Outcome<'static> {
        Outcome::Answer {
            status: StatusCode::from_u16(status).unwrap(),
            retry_after: None,
        }
    }

    /// A request marked not idempotent is not retried after an answer,
    /// whatever its method; one never sent still is.
    #[test]
    fn a_request_marked_not_idempotent_is_not_retried_after_an_answer() {
        let policy = RetryPolicy::standard();
        assert_eq!(policy.wait_for(false, answer(503), 0, now()), None);
        assert_eq!(
            policy.wait_for(false, Outcome::NotSent, 0, now()),
            Some(Duration::from_millis(500))
        );
        let mut request = crate::transport::Request::new(
            Method::PUT,
            url::Url::parse("https://tenant.invalid/r/1").unwrap(),
        );
        assert!(request.is_idempotent());
        request.set_idempotent(false);
        assert!(!request.clone().is_idempotent());
    }

    #[test]
    fn only_idempotent_methods_are_retried_after_the_request_was_sent() {
        let policy = RetryPolicy::standard();
        for method in [Method::POST, Method::PATCH] {
            for outcome in [answer(503), answer(502), answer(429), Outcome::Failed] {
                assert_eq!(policy.wait(&method, outcome, 0, now()), None, "{method}");
            }
            assert_eq!(
                policy.wait(&method, Outcome::NotSent, 0, now()),
                Some(Duration::from_millis(500)),
                "a request that never left may be sent: {method}"
            );
        }
        for method in [
            Method::GET,
            Method::HEAD,
            Method::OPTIONS,
            Method::PUT,
            Method::DELETE,
        ] {
            for outcome in [
                answer(408),
                answer(429),
                answer(502),
                answer(503),
                answer(504),
                Outcome::NotSent,
            ] {
                assert!(
                    policy.wait(&method, outcome, 0, now()).is_some(),
                    "{method}"
                );
            }
            for outcome in [answer(200), answer(400), answer(404), answer(500)] {
                assert_eq!(policy.wait(&method, outcome, 0, now()), None);
            }
            assert_eq!(policy.wait(&method, Outcome::Failed, 0, now()), None);
        }
    }

    #[test]
    fn the_waits_double_and_stop_after_the_last_retry() {
        let policy = RetryPolicy::standard();
        let waits: Vec<_> = (0..4)
            .map(|retried| policy.wait(&Method::GET, answer(503), retried, now()))
            .collect();
        assert_eq!(
            waits,
            [
                Some(Duration::from_millis(500)),
                Some(Duration::from_secs(1)),
                Some(Duration::from_secs(2)),
                None
            ]
        );
        assert_eq!(
            RetryPolicy::none().wait(&Method::GET, Outcome::NotSent, 0, now()),
            None
        );
        let slow = RetryPolicy {
            max_retries: 40,
            base_delay: Duration::from_secs(60),
        };
        assert_eq!(slow.backoff(1), MAX_BACKOFF);
        assert_eq!(slow.backoff(39), MAX_BACKOFF);
    }

    /// `base_delay * 2^retry` is zero for a zero base, however many retries
    /// (#2629): `2^retry` past `u32` is no reason to wait the longest.
    #[test]
    fn a_zero_base_never_waits() {
        let at_once = RetryPolicy::rate_limited(40, Duration::ZERO);
        for retry in [0, 1, 31, 32, 39, u32::MAX] {
            assert_eq!(at_once.backoff(retry), Duration::ZERO, "{retry}");
        }
        let tiny = RetryPolicy::rate_limited(40, Duration::from_nanos(1));
        assert_eq!(
            tiny.backoff(32),
            MAX_BACKOFF.min(Duration::from_nanos(1 << 32))
        );
        assert_eq!(tiny.backoff(u32::MAX), MAX_BACKOFF);
    }

    #[test]
    fn retry_after_is_honoured_on_429_and_503_and_capped() {
        let policy = RetryPolicy::standard();
        let with = |status: u16, value: &'static str| Outcome::Answer {
            status: StatusCode::from_u16(status).unwrap(),
            retry_after: Some(value),
        };
        assert_eq!(
            policy.wait(&Method::GET, with(429, "7"), 0, now()),
            Some(Duration::from_secs(7))
        );
        assert_eq!(
            policy.wait(
                &Method::GET,
                with(503, "Wed, 11 Nov 2026 12:00:30 GMT"),
                0,
                now()
            ),
            Some(Duration::from_secs(30))
        );
        assert_eq!(
            policy.wait(&Method::GET, with(503, "3600"), 0, now()),
            Some(MAX_BACKOFF)
        );
        // Not a status it means anything on, or not a value: the backoff.
        assert_eq!(
            policy.wait(&Method::GET, with(502, "7"), 0, now()),
            Some(Duration::from_millis(500))
        );
        assert_eq!(
            policy.wait(&Method::GET, with(429, "soon"), 0, now()),
            Some(Duration::from_millis(500))
        );
        assert_eq!(
            parse_retry_after("Wed, 11 Nov 2026 11:00:00 GMT", now()),
            Some(Duration::ZERO)
        );
        assert_eq!(parse_retry_after("-3", now()), None);
    }

    #[test]
    fn a_rate_limit_waits_as_asked_else_its_default_until_the_resends_are_spent() {
        let policy = RetryPolicy::rate_limited(2, Duration::from_secs(60));
        assert_eq!(
            policy.rate_limit_wait(Some("7"), 0, now()),
            Some(Duration::from_secs(7))
        );
        assert_eq!(
            policy.rate_limit_wait(Some("Wed, 11 Nov 2026 12:00:30 GMT"), 1, now()),
            Some(Duration::from_secs(30))
        );
        assert_eq!(
            policy.rate_limit_wait(Some("86400"), 0, now()),
            Some(MAX_BACKOFF)
        );
        assert_eq!(
            policy.rate_limit_wait(Some("soon"), 0, now()),
            Some(Duration::from_secs(60))
        );
        assert_eq!(
            policy.rate_limit_wait(None, 1, now()),
            Some(Duration::from_secs(60))
        );
        assert_eq!(policy.rate_limit_wait(Some("7"), 2, now()), None);
    }

    /// A rate limit with no usable `Retry-After` waits its policy's wait,
    /// at most [`MAX_BACKOFF`] like every other wait (#2629, #2622): a
    /// policy built with `Duration::MAX` no longer waits forever.
    #[test]
    fn a_rate_limits_default_wait_is_capped() {
        let policy = RetryPolicy::rate_limited(2, Duration::MAX);
        assert_eq!(policy.rate_limit_wait(None, 0, now()), Some(MAX_BACKOFF));
        assert_eq!(
            policy.rate_limit_wait(Some("soon"), 1, now()),
            Some(MAX_BACKOFF)
        );
        assert_eq!(
            RetryPolicy::rate_limited(2, Duration::from_secs(121)).rate_limit_wait(None, 0, now()),
            Some(MAX_BACKOFF)
        );
    }
}
