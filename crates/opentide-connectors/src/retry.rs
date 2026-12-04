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
//!   connector marks a request that is not idempotent whatever its method
//!   ([`Request::set_idempotent`](crate::transport::Request::set_idempotent)):
//!   Sysdig's `PUT`s send back the tenant's object with the `version` it
//!   held, so a second copy after the tenant applied the first names a stale
//!   version. `POST` and `PATCH` create rules, start searches and run
//!   JSON-RPC calls: the tenant may have acted on a request it answered with
//!   a 502, so they are sent once, and the answer is the caller's to read.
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

use std::time::Duration;

use http::{Method, StatusCode};
use tokio_util::sync::CancellationToken;

use crate::error::ConnectorError;
use crate::pace::Clock;

/// The longest wait before a retry, and the longest `Retry-After` honoured:
/// one tenant cannot hold a run for an unbounded time.
pub const MAX_BACKOFF: Duration = Duration::from_secs(120);

/// The standard policy's wait before its first retry.
pub const STANDARD_FIRST_DELAY: Duration = Duration::from_millis(500);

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
        matches!(status.as_u16(), 408 | 429 | 502 | 503 | 504)
    }

    /// The wait before retry number *retry* (0 for the first):
    /// `base_delay * 2^retry`, at most [`MAX_BACKOFF`].
    pub fn backoff(&self, retry: u32) -> Duration {
        // Doubled until the cap: `2^retry` itself would overflow past 31
        // retries, where a base of a few nanoseconds is still under it.
        let mut delay = self.base_delay.min(MAX_BACKOFF);
        for _ in 0..retry {
            if delay.is_zero() || delay >= MAX_BACKOFF {
                break;
            }
            delay = delay.saturating_mul(2);
        }
        delay.min(MAX_BACKOFF)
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
    /// a transient answer is retried only when *idempotent*.
    pub fn wait_for(
        &self,
        idempotent: bool,
        outcome: Outcome<'_>,
        retried: u32,
        now: jiff::Timestamp,
    ) -> Option<Duration> {
        if retried >= self.max_retries {
            return None;
        }
        let backoff = self.backoff(retried);
        match outcome {
            Outcome::NotSent => Some(backoff),
            Outcome::Answer {
                status,
                retry_after,
            } if idempotent && Self::is_transient(status) => Some(
                matches!(status.as_u16(), 429 | 503)
                    .then(|| retry_after.and_then(|value| parse_retry_after(value, now)))
                    .flatten()
                    .unwrap_or(backoff),
            ),
            Outcome::Answer { .. } | Outcome::Failed => None,
        }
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
    /// answer's `Retry-After` (at most [`MAX_BACKOFF`]), else after *wait*.
    pub const fn rate_limited(max_retries: u32, wait: Duration) -> Self {
        Self {
            max_retries,
            base_delay: wait,
        }
    }

    /// The wait before resending a rate-limited request after *retried*
    /// resends, or `None` when they are spent: the `Retry-After` it was
    /// answered with ([`parse_retry_after`]), else `base_delay`.
    pub fn rate_limit_wait(
        &self,
        retry_after: Option<&str>,
        retried: u32,
        now: jiff::Timestamp,
    ) -> Option<Duration> {
        (retried < self.max_retries).then(|| {
            retry_after
                .and_then(|value| parse_retry_after(value, now))
                .unwrap_or(self.base_delay)
        })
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
        let mut retried = 0;
        loop {
            let retry_after = match attempt().await? {
                Attempt::Done(done) => return Ok(Some(done)),
                Attempt::RateLimited(retry_after) => retry_after,
            };
            let Some(wait) =
                self.rate_limit_wait(retry_after.as_deref(), retried, jiff::Timestamp::now())
            else {
                return Ok(None);
            };
            clock.sleep(wait, cancel).await?;
            retried += 1;
        }
    }
}

impl Default for RetryPolicy {
    fn default() -> Self {
        Self::none()
    }
}

/// A `Retry-After` value (RFC 9110): seconds, or an HTTP-date (zero when
/// past); at most [`MAX_BACKOFF`]. `None` when it is neither.
pub fn parse_retry_after(value: &str, now: jiff::Timestamp) -> Option<Duration> {
    let value = value.trim();
    let seconds = match value.parse::<u64>() {
        Ok(seconds) => Duration::from_secs(seconds),
        Err(_) => {
            let when = jiff::fmt::rfc2822::parse(value).ok()?.timestamp();
            Duration::try_from(when.duration_since(now)).unwrap_or(Duration::ZERO)
        }
    };
    Some(seconds.min(MAX_BACKOFF))
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
