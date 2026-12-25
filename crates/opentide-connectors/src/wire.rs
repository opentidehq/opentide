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
//! What is trusted is here and small: that `send` sends the call it is given,
//! once or as [`retry`](crate::retry) sends it again, and answers with what
//! came back; and that a body is JSON or not whoever asks
//! ([`Answer::json`]). What the vendor does with a request is not modelled. A
//! failed send says nothing: the tenant may have taken it.
//!
//! Tests hold the trusted part, which no proof does: `wire_tests.rs` that the
//! request on the network is the call, `tests/wire.rs` that only the functions
//! it names open a wire, under the licence it names, or send beside one. A normal build erases the ghost code.

use opentide_compile::json::Json;
use vstd::prelude::*;

use crate::answer::Answer;
use crate::connector::TenantContext;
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

/// How a tenant is reached: its client and the headers of every call. It
/// sends nothing by itself.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(crate) struct Line<'a> {
    cx: TenantContext<'a>,
    headers: &'a [Header],
}

impl<'a> Line<'a> {
    /// The line to *cx*'s tenant, *headers* on every call.
    pub(crate) fn new(cx: TenantContext<'a>, headers: &'a [Header]) -> Self {
        Self { cx, headers }
    }
}

/// A line that is open, under a licence.
#[verus_verify(external_body)]
pub(crate) struct Wire<'a> {
    line: Line<'a>,
}

#[verus_verify]
impl<'a> Wire<'a> {
    /// *line*, open under `license`, nothing sent yet.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        with
            Ghost(license): Ghost<License>,
        ensures
            r.license() == license,
            r.log() == Seq::<Exchange>::empty(),
    )]
    pub(crate) fn open(line: Line<'a>) -> Self {
        Self { line }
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
            final(self).log() == old(self).log().push(
                Exchange {
                    sent: call@,
                    reply: match r {
                        Ok(answer) => Some(answer@),
                        Err(_) => None,
                    },
                },
            ),
            r is Ok ==> happened(final(self).log().last()),
    )]
    pub(crate) async fn send(&mut self, call: Call) -> Result<Answer, ConnectorError> {
        let method = match call.verb {
            Verb::Get => Method::GET,
            Verb::Post => Method::POST,
            Verb::Put => Method::PUT,
            Verb::Delete => Method::DELETE,
        };
        let Line { cx, headers } = self.line;
        let mut request = cx.http.request(method, &call.url);
        for header in headers {
            request = if header.secret {
                request.secret_header(header.name, header.value.clone())
            } else {
                request.header(header.name, header.value.clone())
            };
        }
        if let Some(body) = call.body {
            request = request.body(body);
        }
        crate::answer::exchange(cx, request).await
    }
}

/// Whether *body* is JSON.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (json_of(body@) is Some))]
pub(crate) fn is_json(body: &[u8]) -> bool {
    serde_json::from_slice::<Json>(body).is_ok()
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
}

/// A call and what came of it: no reply when the send failed.
#[cfg(verus_keep_ghost)]
pub(crate) ghost struct Exchange {
    pub(crate) sent: Sent,
    pub(crate) reply: Option<Reply>,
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
        Reply { status: self.status, body: self.body@ }
    }
}

impl Wire<'_> {
    /// The licence it was opened under.
    pub(crate) uninterp spec fn license(&self) -> License;

    /// What was sent on it, in order.
    pub(crate) uninterp spec fn log(&self) -> Seq<Exchange>;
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
