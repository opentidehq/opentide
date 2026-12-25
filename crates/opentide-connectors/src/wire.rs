//! Verus: proved in #5276
//!
//! What a connector sends while it deploys, as the proofs see it: the one
//! trusted model of the network, for every connector.
//!
//! A [`Wire`] is one tenant's line for one piece of work: one rule's deploy,
//! one listing, one clean-up. It is opened with a **licence**, a ghost
//! predicate that says which request may leave, given what was sent on the
//! wire before. [`Wire::send`] asks for it (`requires`), so a request nobody
//! licensed does not verify, wherever the code that sends it is, and whether
//! or not the future is dropped at the next `.await`. The licence is the
//! connector's promise, in one place, to be read without the code.
//!
//! What came back is evidence: after an answer, `happened` holds of the
//! exchange, for good. Only [`Wire::send`] gives it, so a licence that asks for
//! an answer ("a listing that was read whole and holds no rule of ours") can
//! only be met after that answer came. Evidence outlives the wire: a type can
//! carry it as its invariant (a listing kept for the run does).
//!
//! Evidence has an order too. Every exchange began and ended at a time of the
//! process, and [`Wire::now`] gives a [`Stamp`] of the time: one listing "begun
//! after" an answer is one whose stamp is not older than the stamp taken after
//! that answer, whichever wires they were on.
//!
//! How a call reaches the tenant is the connector's [`Carrier`]: [`Plain`], the
//! crate's own request, or a client that waits out its vendor's rate limits.
//!
//! What is trusted is here and small: that a carrier sends the call it is given,
//! once or as its retries send it again, and answers with what
//! came back; that stamps grow; and that a body is JSON or not whoever asks
//! ([`Answer::json`]). What the vendor does with a request is not modelled. A
//! failed send says nothing: the tenant may have taken it.
//!
//! Tests hold the trusted part, which no proof does: `wire_tests.rs` that the
//! request on the network is the call, `tests/wire.rs` that only the functions
//! it names open a wire, under the licence it names, or send beside one. A normal build erases the ghost code.

use std::sync::atomic::{AtomicU64, Ordering};

use opentide_compile::json::Json;
use vstd::prelude::*;

use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext};
use crate::error::ConnectorError;
use crate::transport::Method;

/// The HTTP method of a [`Call`].
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verb {
    /// `GET`: reads.
    Get,
    /// `POST`.
    Post,
    /// `PUT`.
    Put,
    /// `DELETE`.
    Delete,
}

impl Verb {
    /// The method of a request.
    pub(crate) const fn method(self) -> Method {
        match self {
            Self::Get => Method::GET,
            Self::Post => Method::POST,
            Self::Put => Method::PUT,
            Self::Delete => Method::DELETE,
        }
    }
}

/// One request: what the proofs know of it. Its headers are the line's.
#[verus_verify]
#[derive(Debug)]
pub(crate) struct Call {
    /// The method.
    pub(crate) verb: Verb,
    /// The address, whole.
    pub(crate) url: String,
    /// The body, sent as it is.
    pub(crate) body: Option<Vec<u8>>,
}

/// A header every call of a line carries.
#[verus_verify]
#[derive(Clone)]
pub(crate) struct Header {
    /// Its name.
    pub(crate) name: &'static str,
    /// Its value.
    pub(crate) value: String,
    /// Whether the value is a credential, masked in whatever is quoted.
    secret: bool,
}

impl Header {
    /// The header *name*, whose *value* is no secret.
    pub(crate) const fn plain(name: &'static str, value: String) -> Self {
        Self {
            name,
            value,
            secret: false,
        }
    }

    /// The header *name*, whose *value* is a credential.
    pub(crate) const fn credential(name: &'static str, value: String) -> Self {
        Self {
            name,
            value,
            secret: true,
        }
    }
}

/// What takes a call to a tenant: the client and the headers of every call. A
/// carrier sends the call as it is, or as often as its retries send it again,
/// and answers with what came back last.
pub(crate) trait Carrier<E>: Sync {
    /// Sends *call* and reads its answer whole, whatever its status.
    fn carry(&self, call: Call) -> BoxFuture<'_, Result<Answer, E>>;
}

/// The crate's own request: *cx*'s client, *headers* on every call.
pub(crate) struct Plain<'a> {
    cx: TenantContext<'a>,
    headers: &'a [Header],
}

impl<'a> Plain<'a> {
    /// Calls to *cx*'s tenant, *headers* on each.
    pub(crate) const fn new(cx: TenantContext<'a>, headers: &'a [Header]) -> Self {
        Self { cx, headers }
    }
}

impl Carrier<ConnectorError> for Plain<'_> {
    // unproved(library): the request goes out by reqwest, which Verus does not read;
    // `src/wire_tests.rs` holds that it is the call byte for byte
    fn carry(&self, call: Call) -> BoxFuture<'_, Result<Answer, ConnectorError>> {
        let mut request = self.cx.http.request(call.verb.method(), &call.url);
        for header in self.headers {
            request = if header.secret {
                request.secret_header(header.name, header.value.clone())
            } else {
                request.header(header.name, header.value.clone())
            };
        }
        if let Some(body) = call.body {
            request = request.body(body);
        }
        Box::pin(crate::answer::exchange(self.cx, request))
    }
}

/// How a tenant is reached, by its carrier; `E` is why a call fails. It sends
/// nothing by itself.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(E))]
pub(crate) struct Line<'a, E = ConnectorError> {
    carrier: &'a dyn Carrier<E>,
}

#[verus_verify]
impl<E> Clone for Line<'_, E> {
    #[verus_spec(r => ensures r == *self)]
    fn clone(&self) -> Self {
        *self
    }
}

#[verus_verify]
impl<E> Copy for Line<'_, E> {}

impl<'a, E> Line<'a, E> {
    /// The line that *carrier* is.
    pub(crate) const fn new(carrier: &'a dyn Carrier<E>) -> Self {
        Self { carrier }
    }
}

/// How many stamps this process gave.
static STAMPS: AtomicU64 = AtomicU64::new(0);

/// A time of this process: later stamps are larger.
#[verus_verify(external_body)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
#[derive(Clone, Copy)]
pub(crate) struct Stamp(u64);

#[verus_verify]
impl Stamp {
    /// Whether this one was not taken before *other*.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == (other@ <= self@))]
    pub(crate) fn since(self, other: Stamp) -> bool {
        other.0 <= self.0
    }
}

/// A line that is open, under a licence.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(E))]
pub(crate) struct Wire<'a, E = ConnectorError> {
    line: Line<'a, E>,
}

#[verus_verify]
impl<'a, E> Wire<'a, E> {
    /// *line*, open under `license`, nothing sent yet.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        with
            Ghost(license): Ghost<License>,
        ensures
            r.license() == license,
            r.log() == Seq::<Exchange>::empty(),
    )]
    pub(crate) fn open(line: Line<'a, E>) -> Self {
        Self { line }
    }

    /// The time: after every call sent on the wire was answered, and before
    /// any that it sends next.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).license() == old(self).license(),
            final(self).log() == old(self).log(),
            old(self).time() <= r@ <= final(self).time(),
            forall|i: int|
                0 <= i < old(self).log().len() ==> (#[trigger] old(self).log()[i]).ended < r@,
    )]
    pub(crate) fn now(&mut self) -> Stamp {
        Stamp(STAMPS.fetch_add(1, Ordering::SeqCst) + 1)
    }

    /// Sends *call* and reads its answer whole, whatever its status.
    ///
    /// # Errors
    ///
    /// The tenant could not be reached, or the run was cancelled: whether the
    /// tenant took the call is not known.
    // unproved(library): the request goes out by reqwest, which Verus does not read;
    // `src/wire_tests.rs` holds that it is the call byte for byte
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            (old(self).license())(old(self).log(), call@),
        ensures
            final(self).license() == old(self).license(),
            final(self).log() == old(self).log().push(final(self).log().last()),
            final(self).log().last().sent == call@,
            final(self).log().last().reply == match r {
                Ok(answer) => Some(answer@),
                Err(_) => None,
            },
            old(self).time() <= final(self).log().last().began <= final(self).log().last().ended
                <= final(self).time(),
            r is Ok ==> happened(final(self).log().last()),
    )]
    pub(crate) async fn send(&mut self, call: Call) -> Result<Answer, E> {
        self.line.carrier.carry(call).await
    }
}

/// Whether *body* is JSON.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (json_of(body@) is Some))]
pub(crate) fn is_json(body: &[u8]) -> bool {
    serde_json::from_slice::<Json>(body).is_ok()
}

/// *body* read as JSON; `None` when it is not JSON.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == json_of(body@))]
pub(crate) fn parsed(body: &[u8]) -> Option<Json> {
    serde_json::from_slice(body).ok()
}

/// Whether *status* is a success.
#[verus_spec(r => ensures r == success(status))]
#[expect(clippy::manual_range_contains, reason = "Verus reads the comparisons")]
pub(crate) fn succeeded(status: u16) -> bool {
    200 <= status && status < 300
}

// The model. Ghost only, erased from a normal build.
verus! {

/// A [`Call`], as sent.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct Sent {
    pub(crate) verb: Verb,
    pub(crate) url: Seq<char>,
    pub(crate) body: Option<Seq<u8>>,
}

/// An [`Answer`], as it came.
#[cfg(verus_keep_ghost)]
pub ghost struct Reply {
    pub status: u16,
    pub body: Seq<u8>,
    /// An earlier copy of the call may have been taken
    /// ([`Answer::earlier_copy_may_have_run`]).
    pub resent: bool,
}

/// A call and what came of it, no reply when the send failed; and the times of
/// the process it was sent and answered, or given up, at.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct Exchange {
    pub(crate) sent: Sent,
    pub(crate) reply: Option<Reply>,
    pub(crate) began: nat,
    pub(crate) ended: nat,
}

/// Which call may leave, after those of the log.
#[cfg(verus_keep_ghost)]
pub(crate) type License = spec_fn(Seq<Exchange>, Sent) -> bool;

/// This exchange took place, in this process, on some wire: a fact only
/// [`Wire::send`] gives, for an answer that came.
pub(crate) uninterp spec fn happened(exchange: Exchange) -> bool;

/// The JSON `body` is, `None` when it is not JSON.
pub uninterp spec fn json_of(body: Seq<u8>) -> Option<Json>;

#[cfg(verus_keep_ghost)]
impl View for Call {
    type V = Sent;

    open(crate) spec fn view(&self) -> Sent {
        Sent {
            verb: self.verb,
            url: self.url@,
            body: match self.body {
                Some(body) => Some(body@),
                None => None,
            },
        }
    }
}

#[cfg(verus_keep_ghost)]
impl View for Answer {
    type V = Reply;

    open spec fn view(&self) -> Reply {
        Reply { status: self.status, body: self.body@, resent: self.earlier_copy_may_have_run }
    }
}

#[cfg(verus_keep_ghost)]
impl View for Stamp {
    type V = nat;

    uninterp spec fn view(&self) -> nat;
}

impl<E> Wire<'_, E> {
    /// The licence it was opened under.
    pub(crate) uninterp spec fn license(&self) -> License;

    /// What was sent on it, in order.
    pub(crate) uninterp spec fn log(&self) -> Seq<Exchange>;

    /// A time of the process nothing it sent began after.
    pub(crate) uninterp spec fn time(&self) -> nat;
}

/// Whether `status` is a success.
pub(crate) open(crate) spec fn success(status: u16) -> bool {
    200 <= status < 300
}

/// The `GET` of `url`.
pub(crate) open(crate) spec fn got(url: Seq<char>) -> Sent {
    Sent { verb: Verb::Get, url, body: None }
}

/// A licence to read and never write.
pub(crate) open(crate) spec fn reads_only() -> License {
    |log: Seq<Exchange>, sent: Sent| sent.verb is Get
}

/// Whether `log` holds no call by `verb`.
pub(crate) open(crate) spec fn none_by(log: Seq<Exchange>, verb: Verb) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).sent.verb != verb
}

/// The tenant's client and settings: opaque.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTenantContext<'a>(TenantContext<'a>);

/// A failure to reach a tenant: carried, never read.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConnectorError(ConnectorError);

} // verus!

#[cfg(test)]
#[path = "wire_tests.rs"]
mod tests;
