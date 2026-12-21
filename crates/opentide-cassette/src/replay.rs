//! Replaying a cassette with wiremock: each recorded answer is served to the
//! request in its place, in order, and [`Replay::verify`] then asserts that
//! the requests received are the recorded ones once normalised
//! ([`crate::redact`]), in the same order.
//!
//! Requests are compared for what they mean, not for the bytes one HTTP
//! library writes:
//!
//! - **Method**: the same.
//! - **URL** ([`same_url`]): the same scheme, user info, host, port and
//!   fragment; the same path segments once percent-decoded (`%7E` is `~`,
//!   `%2f` is `%2F`; an encoded `/` stays inside its segment); the same
//!   query parameters once decoded as `application/x-www-form-urlencoded`
//!   (`+` and `%20` are both a space), names in any order, a repeated name's
//!   values in the order sent.
//! - **Headers**: the same set, after [`crate::redact`] and leaving out
//!   [`IDENTITY_HEADERS`] on both sides, the headers in which a client library
//!   names itself or its telemetry and stamps a fresh correlation id.
//!   Authorization, content type, `Accept` and every other header are
//!   compared by value.
//!   On a request to an OAuth2 token endpoint, `Accept` is left out on both
//!   sides too: the endpoint answers JSON whatever it says (RFC 6749 §5.1).
//! - **Body**: a form body (the recorded request's `Content-Type` is
//!   `application/x-www-form-urlencoded`) as its decoded fields
//!   ([`same_form`]), as the query, but for [`IGNORED_FORM_FIELDS`] in a
//!   request to Entra ID's token endpoint; a JSON
//!   body as the same data
//!   ([`same_body`]): key order, spacing and escapes are layout; any other
//!   body byte for byte.
//! - **Order**: the requests in the order recorded, but for the requests
//!   a client may leave out ([`optional`]): a `POST` to an OAuth2 token
//!   endpoint that repeats an earlier recorded one (the same URL and
//!   body), where the recording client signed in again and the replayed one
//!   still holds a valid token (the first sign-in of every pass is never
//!   optional); and a `GET` of Entra ID's OpenID Provider configuration
//!   (`https://login.microsoftonline.com/…/.well-known/openid-configuration`),
//!   the discovery MSAL made before a client-credentials sign-in, which
//!   needs none.
//!
//! A cassette replays as many times as it is run through: after its last
//! interaction the next request is compared with its first. Each pass must
//! be whole: a test that runs a command twice must send the scenario's
//! requests each time (an optional one aside).

use std::sync::{Mutex, PoisonError};

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop, lemma_div_pos_is_pos, lemma_fundamental_div_mod, lemma_mod_bound,
    lemma_mod_decreases, lemma_mod_multiples_vanish, lemma_mod_twice, lemma_small_mod,
};
use vstd::prelude::*;
use wiremock::{Mock, MockServer, Respond, ResponseTemplate};

use crate::cassette::{self, Body, Cassette, Interaction};
use crate::redact::Redaction;

/// The status a request gets when it is not the one the cassette expects
/// next, so the client fails rather than reading a wrong answer.
pub const MISMATCH_STATUS: u16 = 599;

/// A cassette served by a wiremock server.
pub struct Replay {
    server: MockServer,
    cassette: Cassette,
    redaction: Redaction,
    origin: Option<String>,
}

impl std::fmt::Debug for Replay {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Replay")
            .field("uri", &self.server.uri())
            .field("scenario", &self.cassette.scenario)
            .finish_non_exhaustive()
    }
}

/// The request wiremock received, as a cassette request: its origin is the
/// one the proxy names in [`crate::ORIGIN_HEADER`], else *origin* (a client
/// pointed at the replay server itself), else the server's own.
pub fn received(
    request: &wiremock::Request,
    origin: Option<&str>,
    redaction: &Redaction,
) -> cassette::Request {
    let header_origin = request
        .headers
        .get(crate::ORIGIN_HEADER)
        .and_then(|value| value.to_str().ok());
    let base = header_origin.or(origin).map_or_else(
        || {
            let url = &request.url;
            crate::origin(url)
        },
        str::to_owned,
    );
    let mut path = request.url.path().to_owned();
    if let Some(query) = request.url.query() {
        path.push('?');
        path.push_str(query);
    }
    let headers = request
        .headers
        .iter()
        .filter_map(|(name, value)| Some((name.as_str(), value.to_str().ok()?)));
    cassette::Request {
        method: request.method.as_str().to_owned(),
        url: redaction.url(&format!("{base}{path}")),
        headers: redaction.request_headers(headers),
        body: Body::from_bytes(&redaction.body(&request.body)),
    }
}

/// Whether *request* reached the replay server the way its client's requests
/// do: always when a client is pointed straight at it (*origin* named), and,
/// behind the replaying proxy (no *origin*), only when the proxy forwarded it,
/// which it does naming the origin in [`crate::ORIGIN_HEADER`].
///
/// Anything else came straight to the server's loopback port from another
/// program: a test of another process whose own server on that port is gone
/// (a port it bound and released to mean "nothing listens here", whose
/// client retries a refused connection) can reach a replay server the
/// system later gave the same port. Such a request is answered
/// [`MISMATCH_STATUS`] and is not one of the client's (#3749).
fn forwarded(request: &wiremock::Request, origin: Option<&str>) -> bool {
    origin.is_some() || request.headers.contains_key(crate::ORIGIN_HEADER)
}

/// Whether the client may leave out the request at *position* of the
/// cassette's cycle (interaction `position % len`): a `POST` to an OAuth2
/// token endpoint (a path ending in `/oauth2/token` or
/// `/oauth2/v2.0/token`) whose URL and body an earlier interaction of the
/// same pass already holds. A client that keeps its token until it nearly
/// expires does not sign in again where the recording client did; the
/// first sign-in of each pass is never optional.
pub fn optional(interactions: &[Interaction], position: usize) -> bool {
    let len = interactions.len();
    if len == 0 {
        return false;
    }
    let request = &interactions[position % len].request;
    if request.method == "GET" && is_entra_discovery(&request.url) {
        return true;
    }
    if request.method != "POST" || !is_token_endpoint(&request.url) {
        return false;
    }
    // Within its own pass only: each pass signs in at least once, as each
    // run of a command starts with no token.
    interactions[..position % len].iter().any(|earlier| {
        earlier.request.method == request.method
            && earlier.request.url == request.url
            && earlier.request.body == request.body
    })
}

/// The path of *url*, empty when it is not a URL.
fn path_of(url: &str) -> String {
    url::Url::parse(url)
        .map(|url| url.path().to_owned())
        .unwrap_or_default()
}

/// Whether *url* is an OAuth2 token endpoint: its path ends in
/// `/oauth2/token` or `/oauth2/v2.0/token`.
fn is_token_endpoint(url: &str) -> bool {
    let path = path_of(url);
    path.ends_with("/oauth2/token") || path.ends_with("/oauth2/v2.0/token")
}

/// Entra ID's sign-in host, the only one whose OpenID discovery and MSAL
/// form fields the matcher passes over.
const ENTRA_HOST: &str = "login.microsoftonline.com";

/// Whether *url* is on [`ENTRA_HOST`] over HTTPS.
fn on_entra(url: &str) -> bool {
    url::Url::parse(url)
        .is_ok_and(|url| url.scheme() == "https" && url.host_str() == Some(ENTRA_HOST))
}

/// Whether *url* is Entra ID's OpenID Provider configuration
/// (`https://login.microsoftonline.com/…/.well-known/openid-configuration`).
fn is_entra_discovery(url: &str) -> bool {
    on_entra(url) && path_of(url).ends_with("/.well-known/openid-configuration")
}

/// Serves each request the answer of an interaction it can be, nearest after
/// the last one served, following every alignment the requests so far allow
/// ([`Turn`]).
struct Sequence {
    interactions: Vec<Interaction>,
    /// Which interactions a client may leave out ([`optional`]).
    optional: Vec<bool>,
    turn: Mutex<Turn>,
    redaction: Redaction,
    origin: Option<String>,
}

impl Respond for Sequence {
    fn respond(&self, request: &wiremock::Request) -> ResponseTemplate {
        if !forwarded(request, self.origin.as_deref()) {
            // Named on stderr (nextest keeps it with the test's output), so a
            // recurrence of #3749 says where the stray came: its method and
            // path, never a header or body.
            eprintln!(
                "opentide-cassette: ignored a request that did not come through the proxy: {} {}",
                request.method,
                request.url.path()
            );
            return ResponseTemplate::new(MISMATCH_STATUS)
                .set_body_string("not a request of this replay's proxy");
        }
        let got = received(request, self.origin.as_deref(), &self.redaction);
        let interactions = &self.interactions;
        let row = same_row(interactions, std::slice::from_ref(&got), 0);
        let mut turn = self.turn.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(k) = turn.serve(&self.optional, &row)
            && let Some(interaction) = interactions.get(k)
        {
            let answer = &interaction.response;
            let mut template = ResponseTemplate::new(answer.status);
            for (name, value) in &answer.headers {
                template = template.append_header(name.as_str(), value.as_str());
            }
            return template.set_body_bytes(answer.body.bytes());
        }
        ResponseTemplate::new(MISMATCH_STATUS)
            .set_body_string("not the request the cassette expects here")
    }
}

impl std::fmt::Display for Mismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "request {}: {}", self.index + 1, self.detail)
    }
}

impl Replay {
    /// Serves *cassette*. *origin* is the origin a client pointed straight
    /// at the server stands for (`https://tenant.example`); `None` when the
    /// replay proxy sits in front and names it.
    pub async fn start(cassette: Cassette, redaction: Redaction, origin: Option<String>) -> Self {
        let server = MockServer::builder().start().await;
        Mock::given(wiremock::matchers::any())
            .respond_with(Sequence {
                interactions: cassette.interactions.clone(),
                optional: optionals(&cassette.interactions),
                turn: Mutex::new(Turn::new(cassette.interactions.len())),
                redaction: redaction.clone(),
                origin: origin.clone(),
            })
            .mount(&server)
            .await;
        Self {
            server,
            cassette,
            redaction,
            origin,
        }
    }

    /// The server's base URL (`http://127.0.0.1:<port>`).
    pub fn uri(&self) -> String {
        self.server.uri()
    }

    /// The requests received, normalised: the client's, so not one that came
    /// past the proxy in front of the server (one without
    /// [`crate::ORIGIN_HEADER`] when no origin is named).
    pub async fn requests(&self) -> Vec<cassette::Request> {
        self.server
            .received_requests()
            .await
            .unwrap_or_default()
            .iter()
            .filter(|request| forwarded(request, self.origin.as_deref()))
            .map(|request| received(request, self.origin.as_deref(), &self.redaction))
            .collect()
    }

    /// Every difference between the requests received and the cassette's,
    /// played as many whole times as the requests need (at least once),
    /// the optional requests ([`optional`]) left out where the client did.
    pub async fn verify(&self) -> Vec<Mismatch> {
        verify(&self.cassette.interactions, &self.requests().await)
    }
}

/// Whether request `i` is interaction `k`. Trusted: it is `same_spec`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        i < actual.len(),
        k < interactions.len(),
    ensures
        r == same_spec(interactions@, actual@, i as int, k as int),
)]
fn same_at(interactions: &[Interaction], actual: &[cassette::Request], i: usize, k: usize) -> bool {
    differences(&interactions[k].request, &actual[i]).is_none()
}

/// Whether a client may leave out interaction `k`. Trusted: it is `optional_spec`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        k < interactions.len(),
    ensures
        r == optional_spec(interactions@, k as int),
)]
fn optional_at(interactions: &[Interaction], k: usize) -> bool {
    optional(interactions, k)
}

/// What differs between interaction `k` and request `i`, for a report: it claims nothing.
#[verus_verify(external_body)]
fn differs(
    interactions: &[Interaction],
    actual: &[cassette::Request],
    k: usize,
    i: usize,
) -> String {
    match (interactions.get(k), actual.get(i)) {
        (Some(want), Some(got)) => differences(&want.request, got).unwrap_or_default(),
        _ => String::new(),
    }
}

/// The report of request `i`, which no interaction can be: it claims nothing.
#[verus_verify(external_body)]
fn unexpected(actual: &[cassette::Request], i: usize) -> String {
    actual.get(i).map_or_else(String::new, |got| {
        format!(
            "{} {} was sent and is not in the cassette",
            got.method, got.url
        )
    })
}

/// The report of interaction `k`, recorded and never sent: it claims nothing.
#[verus_verify(external_body)]
fn never_sent(interactions: &[Interaction], k: usize) -> String {
    interactions.get(k).map_or_else(String::new, |want| {
        format!(
            "{} {} was recorded and never sent",
            want.request.method, want.request.url
        )
    })
}

/// What a request was compared with, when it differed.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch {
    /// The request's place in the run (0-based).
    pub index: usize,
    /// What differs.
    pub detail: String,
}

/// `len` flags, all clear.
#[verus_spec(r => ensures r.len() == len, forall|c: int| 0 <= c < len ==> !#[trigger] r@[c])]
fn falses(len: usize) -> Vec<bool> {
    let mut r: Vec<bool> = Vec::with_capacity(len);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r.len() <= len,
            forall|c: int| 0 <= c < r.len() ==> !#[trigger] r@[c],
        decreases len - r.len(),
    ))]
    while r.len() < len {
        r.push(false);
    }
    r
}

/// Which interactions a client may leave out.
#[verus_spec(r =>
    ensures
        reads_optional(interactions.len() as int, optional_of(interactions@), r@),
)]
fn optionals(interactions: &[Interaction]) -> Vec<bool> {
    let len = interactions.len();
    let mut r: Vec<bool> = Vec::with_capacity(len);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == interactions.len(),
            r.len() <= len,
            forall|k: int| 0 <= k < r.len() ==> #[trigger] r@[k] == optional_spec(interactions@, k),
        decreases len - r.len(),
    ))]
    while r.len() < len {
        let k = r.len();
        r.push(optional_at(interactions, k));
    }
    r
}

/// Which interactions request `i` is.
#[verus_spec(r =>
    requires
        i < actual.len(),
    ensures
        reads_same(interactions.len() as int, same_of(interactions@, actual@), i as int, r@),
)]
fn same_row(interactions: &[Interaction], actual: &[cassette::Request], i: usize) -> Vec<bool> {
    let len = interactions.len();
    let mut r: Vec<bool> = Vec::with_capacity(len);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == interactions.len(),
            i < actual.len(),
            r.len() <= len,
            forall|k: int|
                0 <= k < r.len() ==> #[trigger] r@[k] == same_spec(interactions@, actual@, i as int, k),
        decreases len - r.len(),
    ))]
    while r.len() < len {
        let k = r.len();
        r.push(same_at(interactions, actual, i, k));
    }
    r
}

/// The interaction after `c` in the cycle.
#[verus_spec(r =>
    requires
        c < len,
    ensures
        r < len,
        pred(len as int, r as int) == c,
)]
fn next_class(c: usize, len: usize) -> usize {
    if c + 1 == len { 0 } else { c + 1 }
}

/// Position `k + t` of the cycle, for `k` and `t` below `len`, as an interaction.
#[verus_spec(c =>
    requires
        k < len,
        t < len,
    ensures
        c < len,
        c as int == (k + t) % (len as int),
)]
fn wrap(k: usize, t: usize, len: usize) -> usize {
    if t < len - k {
        proof! {
            lemma_small_mod((k + t) as nat, len as nat);
        }
        k + t
    } else {
        proof! {
            lemma_mod_multiples_vanish(1, k + t - len, len as int);
            lemma_small_mod((k + t - len) as nat, len as nat);
        }
        t - (len - k)
    }
}

/// Marks in `hits` each interaction the request flagged by `row` can land on looking from
/// interaction `k`: on, while the interactions passed over are optional, for one cycle at most.
#[verus_spec(
    requires
        0 < opt.len(),
        row.len() == opt.len(),
        old(hits).len() == opt.len(),
        k < opt.len(),
    ensures
        final(hits).len() == opt.len(),
        forall|c: int|
            0 <= c < opt.len() ==> #[trigger] final(hits)@[c] == (old(hits)@[c] || lands_from(
                opt@,
                row@,
                k as int,
                c,
            )),
)]
fn walk(opt: &[bool], row: &[bool], k: usize, hits: &mut Vec<bool>) {
    let len = opt.len();
    proof_decl! { let ghost l = len as int; }
    proof_decl! { let ghost start = old(hits)@; }
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < len == opt.len() == row.len() == hits.len(),
            l == len,
            k < len,
            t <= len,
            start.len() == len,
            start == old(hits)@,
            run(opt@, k as int, t as int),
            forall|c: int|
                0 <= c < len ==> #[trigger] hits@[c] == (start[c] || exists|t2: int|
                    0 <= t2 < t && #[trigger] lands_by(opt@, row@, k as int, t2, c)),
        decreases len - t,
    ))]
    while t < len {
        let c = wrap(k, t, len);
        proof_decl! { let ghost before = hits@; }
        if row[c] {
            hits.set(c, true);
        }
        proof! {
            assert forall|c2: int| 0 <= c2 < len implies #[trigger] hits@[c2] == (start[c2] || exists|
                t2: int,
            | 0 <= t2 < t + 1 && #[trigger] lands_by(opt@, row@, k as int, t2, c2)) by {
                assert(lands_by(opt@, row@, k as int, t as int, c2) == (row@[c as int] && c2
                    == c));
                if exists|t2: int|
                    0 <= t2 < t + 1 && #[trigger] lands_by(opt@, row@, k as int, t2, c2) {
                    let t2 = choose|t2: int|
                        0 <= t2 < t + 1 && #[trigger] lands_by(opt@, row@, k as int, t2, c2);
                    if t2 < t {
                        assert(before[c2]);
                    }
                }
            }
        }
        if !opt[c] {
            proof! {
                assert(!skips(opt@, k + t));
                assert forall|c2: int| 0 <= c2 < len implies #[trigger] hits@[c2] == (start[c2]
                    || lands_from(opt@, row@, k as int, c2)) by {
                    if lands_from(opt@, row@, k as int, c2) {
                        let t2 = choose|t2: int| #[trigger] lands_by(opt@, row@, k as int, t2, c2);
                        if t2 > t {
                            assert(skips(opt@, k + t));
                        }
                        assert(0 <= t2 < t + 1);
                    }
                }
                assert forall|c2: int| 0 <= c2 < len implies #[trigger] hits@[c2] == (old(
                    hits,
                )@[c2] || lands_from(opt@, row@, k as int, c2)) by {
                    assert(start[c2] == old(hits)@[c2]);
                }
            }
            return;
        }
        proof! {
            assert(skips(opt@, k + t));
            assert forall|p: int| k <= p < k + t + 1 implies #[trigger] skips(opt@, p) by {
                if p < k + t {
                    assert(skips(opt@, p));
                }
            }
        }
        t += 1;
    }
    proof! {
        assert forall|c2: int| 0 <= c2 < len implies #[trigger] hits@[c2] == (start[c2]
            || lands_from(opt@, row@, k as int, c2)) by {
            if lands_from(opt@, row@, k as int, c2) {
                let t2 = choose|t2: int| #[trigger] lands_by(opt@, row@, k as int, t2, c2);
                assert(0 <= t2 < t);
            }
        }
    };
}

/// The interactions the request flagged by `row` can land on, from what the requests before it
/// can have landed on (`last`, or nothing when `fresh`).
#[verus_spec(hits =>
    requires
        0 < opt.len(),
        row.len() == opt.len(),
        last.len() == opt.len(),
    ensures
        hits.len() == opt.len(),
        forall|c: int| 0 <= c < opt.len() ==> #[trigger] hits@[c] == hit(opt@, row@, last@, fresh, c),
)]
fn advance(opt: &[bool], row: &[bool], last: &[bool], fresh: bool) -> Vec<bool> {
    let len = opt.len();
    let mut hits = falses(len);
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < len == opt.len() == row.len() == last.len() == hits.len(),
            k <= len,
            forall|c: int|
                0 <= c < len ==> #[trigger] hits@[c] == exists|k2: int|
                    0 <= k2 < k && #[trigger] source(last@, fresh, k2) && lands_from(opt@, row@, k2, c),
        decreases len - k,
    ))]
    while k < len {
        let from = if fresh {
            k == 0
        } else {
            last[if k == 0 { len - 1 } else { k - 1 }]
        };
        proof! { assert(from == source(last@, fresh, k as int)); }
        proof_decl! { let ghost before = hits@; }
        if from {
            walk(opt, row, k, &mut hits);
        }
        proof! {
            assert forall|c: int| 0 <= c < len implies #[trigger] hits@[c] == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] source(last@, fresh, k2) && lands_from(
                    opt@,
                    row@,
                    k2,
                    c,
                ) by {
                if exists|k2: int|
                    0 <= k2 < k + 1 && #[trigger] source(last@, fresh, k2) && lands_from(
                        opt@,
                        row@,
                        k2,
                        c,
                    ) {
                    let k2 = choose|k2: int|
                        0 <= k2 < k + 1 && #[trigger] source(last@, fresh, k2) && lands_from(
                            opt@,
                            row@,
                            k2,
                            c,
                        );
                    if k2 < k {
                        assert(before[c]);
                    }
                }
            }
        }
        k += 1;
    }
    proof! {
        assert forall|c: int|
            0 <= c < len implies #[trigger] hits@[c] == hit(opt@, row@, last@, fresh, c) by {
            if hit(opt@, row@, last@, fresh, c) {
                let k2 = choose|k2: int|
                    0 <= k2 < opt.len() && #[trigger] source(last@, fresh, k2) && lands_from(
                        opt@,
                        row@,
                        k2,
                        c,
                    );
                assert(0 <= k2 < k);
            }
        }
    }
    hits
}

/// The flagged interaction nearest after `from`, going round the cycle: `None` when none is.
#[verus_spec(r =>
    requires
        from < hits.len(),
    ensures
        r is Some ==> r->Some_0 < hits.len() && hits@[r->Some_0 as int] && forall|c: int|
            0 <= c < hits.len() && #[trigger] hits@[c] ==> dist(
                hits.len() as int,
                from as int,
                r->Some_0 as int,
            ) <= dist(hits.len() as int, from as int, c),
        r is None ==> forall|c: int| 0 <= c < hits.len() ==> !#[trigger] hits@[c],
)]
fn earliest(hits: &[bool], from: usize) -> Option<usize> {
    let len = hits.len();
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == hits.len(),
            from < len,
            t <= len,
            forall|c: int|
                0 <= c < len && dist(len as int, from as int, c) < t ==> !#[trigger] hits@[c],
        decreases len - t,
    ))]
    while t < len {
        let c = if t < len - from {
            from + t
        } else {
            t - (len - from)
        };
        proof! { assert(dist(len as int, from as int, c as int) == t); }
        if hits[c] {
            return Some(c);
        }
        t += 1;
    }
    None
}

/// The first interaction from `from` on, round the cycle, that a client may not leave out.
#[verus_spec(r => requires from < opt.len(), ensures r is Some ==> r->Some_0 < opt.len())]
fn first_due(opt: &[bool], from: usize) -> Option<usize> {
    let len = opt.len();
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == opt.len(),
            from < len,
            t <= len,
        decreases len - t,
    ))]
    while t < len {
        let c = wrap(from, t, len);
        if !opt[c] {
            return Some(c);
        }
        t += 1;
    }
    None
}

/// Where the optional interactions at the end of the cycle begin: every one from `r` on is
/// optional, and the one before `r` is not.
#[verus_spec(r =>
    ensures
        r <= opt.len(),
        forall|j: int| r <= j < opt.len() ==> #[trigger] opt@[j],
        r > 0 ==> !opt@[r - 1],
)]
fn settled(opt: &[bool]) -> usize {
    let mut r = opt.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= opt.len(),
            forall|j: int| r <= j < opt.len() ==> #[trigger] opt@[j],
        decreases r,
    ))]
    while r > 0 && opt[r - 1] {
        r -= 1;
    }
    r
}

/// Whether the requests so far are whole passes (`accepts`).
#[verus_spec(r =>
    requires
        0 < opt.len(),
        last.len() == opt.len(),
    ensures
        r == accepts(opt@, last@, fresh),
)]
fn accepted(opt: &[bool], last: &[bool], fresh: bool) -> bool {
    let len = opt.len();
    let lo = settled(opt);
    proof_decl! { let ghost l = len as int; }
    proof! {
        assert forall|k: int| 0 <= k < l implies #[trigger] done(opt@, fresh, k) == (due(
            l,
            fresh,
            k,
        ) >= lo) by {
            if due(l, fresh, k) < lo {
                assert(!opt@[lo - 1]);
            }
        }
    }
    if fresh {
        proof! {
            if accepts(opt@, last@, fresh) {
                let k = choose|k: int|
                    0 <= k < opt.len() && #[trigger] source(last@, fresh, k) && done(opt@, fresh, k);
                assert(k == 0);
            }
            if lo == 0 {
                assert(source(last@, fresh, 0));
                assert(done(opt@, fresh, 0));
            }
        }
        return lo == 0;
    }
    let mut c: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < len == opt.len() == last.len(),
            l == len,
            !fresh,
            lo <= len,
            c <= len,
            forall|k: int| 0 <= k < l ==> #[trigger] done(opt@, fresh, k) == (due(l, fresh, k) >= lo),
            forall|k: int|
                0 <= k < len && pred(l, k) < c ==> !(#[trigger] source(last@, fresh, k) && done(
                    opt@,
                    fresh,
                    k,
                )),
        decreases len - c,
    ))]
    while c < len {
        let k = next_class(c, len);
        if last[c] && (k == 0 || k >= lo) {
            proof! {
                assert(source(last@, fresh, k as int));
                assert(done(opt@, fresh, k as int));
            }
            return true;
        }
        proof! {
            assert forall|k2: int|
                0 <= k2 < len && pred(l, k2) < c + 1 implies !(#[trigger] source(last@, fresh, k2) && done(
                opt@,
                fresh,
                k2,
            )) by {
                if pred(l, k2) == c {
                    assert(k2 == k);
                }
            }
        }
        c += 1;
    }
    proof! {
        if accepts(opt@, last@, fresh) {
            let k = choose|k: int|
                0 <= k < opt.len() && #[trigger] source(last@, fresh, k) && done(opt@, fresh, k);
            assert(pred(l, k) < c);
        }
    }
    false
}

/// Where a replay is in its cassette's cycle: what the requests served so far can have landed
/// on (`last`; nothing when `fresh`), and the interaction after the last one served (`from`).
#[verus_verify]
pub(crate) struct Turn {
    /// The interactions the last request served can have landed on.
    pub(crate) last: Vec<bool>,
    /// No request served yet.
    pub(crate) fresh: bool,
    /// The interaction after the last one served.
    pub(crate) from: usize,
}

#[verus_verify]
impl Turn {
    /// No request served yet, on a cassette of `len` interactions.
    #[verus_spec(r => ensures r.last.len() == len, r.fresh, r.from == 0)]
    pub(crate) fn new(len: usize) -> Turn {
        Turn {
            last: falses(len),
            fresh: true,
            from: 0,
        }
    }

    /// The interaction that answers a request, which is the interactions `row` flags (`opt`:
    /// the optional ones): of those it can land on, from anything the requests served so far
    /// can have landed on, the nearest after the last one served. The turn moves on to all of
    /// them. `None`, the turn as it was, when it can land on none, or the flags are not one
    /// per interaction.
    #[verus_spec(r =>
        ensures
            r is None ==> final(self).last@ == old(self).last@ && final(self).fresh == old(self).fresh
                && final(self).from == old(self).from,
            0 < opt.len() && row.len() == opt.len() && old(self).last.len() == opt.len() && old(
                self,
            ).from < opt.len() ==> ((r is None) == forall|c: int|
                0 <= c < opt.len() ==> !#[trigger] hit(
                    opt@,
                    row@,
                    old(self).last@,
                    old(self).fresh,
                    c,
                )),
            r is Some ==> {
                let c = r->Some_0 as int;
                &&& c < opt.len()
                &&& hit(opt@, row@, old(self).last@, old(self).fresh, c)
                &&& forall|c2: int|
                    0 <= c2 < opt.len() && #[trigger] hit(
                        opt@,
                        row@,
                        old(self).last@,
                        old(self).fresh,
                        c2,
                    ) ==> dist(opt.len() as int, old(self).from as int, c) <= dist(
                        opt.len() as int,
                        old(self).from as int,
                        c2,
                    )
                &&& forall|c2: int|
                    0 <= c2 < opt.len() ==> #[trigger] final(self).last@[c2] == hit(
                        opt@,
                        row@,
                        old(self).last@,
                        old(self).fresh,
                        c2,
                    )
                &&& !final(self).fresh
                &&& pred(opt.len() as int, final(self).from as int) == c
            },
    )]
    pub(crate) fn serve(&mut self, opt: &[bool], row: &[bool]) -> Option<usize> {
        let len = opt.len();
        if len == 0 || row.len() != len || self.last.len() != len || self.from >= len {
            return None;
        }
        let hits = advance(opt, row, &self.last, self.fresh);
        proof! {
            assert forall|c: int| 0 <= c < len implies #[trigger] hit(
                opt@,
                row@,
                old(self).last@,
                old(self).fresh,
                c,
            ) == hits@[c] by {}
        }
        match earliest(&hits, self.from) {
            Some(c) => {
                self.last = hits;
                self.fresh = false;
                self.from = next_class(c, len);
                Some(c)
            }
            None => None,
        }
    }
}

/// Every difference between *actual* and *interactions* played as many whole times as *actual*
/// needs (at least once), the optional interactions ([`optional`]) left out wherever an
/// alignment needs: none exactly when the requests are whole passes of the recording, in order,
/// with only optional interactions left out (`passes`, proved). Each request is followed against
/// every interaction the requests before it can have landed on; one that can land on none is a
/// difference, reported against the first interaction due, and the replay goes on from there. An
/// interaction due at the end that was never sent is a difference too.
#[expect(
    clippy::too_many_lines,
    reason = "the loop's invariant and its proof: the code itself is a few dozen lines"
)]
#[verus_spec(r =>
    ensures
        (r.len() == 0) == passes(
            interactions.len() as int,
            actual.len() as int,
            same_of(interactions@, actual@),
            optional_of(interactions@),
        ),
)]
pub fn verify(interactions: &[Interaction], actual: &[cassette::Request]) -> Vec<Mismatch> {
    let len = interactions.len();
    let n = actual.len();
    proof_decl! { let ghost l = len as int; }
    proof_decl! { let ghost m = same_of(interactions@, actual@); }
    proof_decl! { let ghost o = optional_of(interactions@); }
    let mut mismatches: Vec<Mismatch> = Vec::new();
    if len == 0 {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                mismatches.len() == i,
            decreases n - i,
        ))]
        while i < n {
            mismatches.push(Mismatch {
                index: i,
                detail: unexpected(actual, i),
            });
            i += 1;
        }
        proof! {
            if n == 0 {
                assert(aligned(l, 0, m, o, Seq::empty()));
            }
        }
        return mismatches;
    }
    let opt = optionals(interactions);
    let mut last = falses(len);
    let mut fresh = true;
    let mut from: usize = 0;
    proof_decl! { let ghost mut failed = false; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < len == interactions.len() == opt.len() == last.len(),
            l == len,
            n == actual.len(),
            m == same_of(interactions@, actual@),
            o == optional_of(interactions@),
            i <= n,
            from < len,
            reads_optional(l, o, opt@),
            failed ==> mismatches.len() > 0,
            !failed ==> mismatches.len() == 0 && state(l, m, o, i as int, last@, fresh) && source(
                last@,
                fresh,
                from as int,
            ),
            passes(l, n as int, m, o) ==> !failed,
        decreases n - i,
    ))]
    while i < n {
        let row = same_row(interactions, actual, i);
        let hits = advance(&opt, &row, &last, fresh);
        proof! {
            if !failed {
                assert forall|c: int| 0 <= c < l implies #[trigger] hits@[c] == class_landed(
                    l,
                    m,
                    o,
                    i + 1,
                    c,
                ) by {
                    lemma_step(l, m, o, i as int, opt@, row@, last@, fresh, c);
                }
            }
        }
        match earliest(&hits, from) {
            Some(c) => {
                last = hits;
                fresh = false;
                from = next_class(c, len);
            }
            None => {
                proof! {
                    if passes(l, n as int, m, o) {
                        let pos = choose|pos: Seq<int>| #[trigger] aligned(l, n as int, m, o, pos);
                        lemma_take(l, m, o, n as int, pos, i + 1);
                        lemma_start_nonneg(l, m, o, n as int, pos, i as int);
                        let q = pos[i as int];
                        assert(pos.take(i + 1)[i as int] == q);
                        assert(landed_at(l, m, o, i + 1, q));
                        lemma_mod_bound(q, l);
                        assert(class_landed(l, m, o, i + 1, q % l));
                        assert(hits@[q % l]);
                    }
                }
                proof! {
                    failed = true;
                }
                match first_due(&opt, from) {
                    Some(c) => {
                        mismatches.push(Mismatch {
                            index: i,
                            detail: differs(interactions, actual, c, i),
                        });
                        last = falses(len);
                        last.set(c, true);
                        fresh = false;
                        from = next_class(c, len);
                    }
                    None => {
                        mismatches.push(Mismatch {
                            index: i,
                            detail: unexpected(actual, i),
                        });
                    }
                }
            }
        }
        i += 1;
    }
    proof! {
        if !failed {
            lemma_accepts(l, m, o, n as int, opt@, last@, fresh);
        }
    }
    if !accepted(&opt, &last, fresh) {
        let start = if fresh {
            0
        } else if from == 0 {
            len
        } else {
            from
        };
        proof! { assert(start == due(l, fresh, from as int)); }
        proof_decl! { let ghost before = mismatches.len(); }
        let mut j = start;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == opt.len(),
                start <= j <= len,
                before <= mismatches.len(),
                (exists|j2: int| start <= j2 < j && !#[trigger] opt@[j2]) ==> mismatches.len() > 0,
            decreases len - j,
        ))]
        while j < len {
            if !opt[j] {
                mismatches.push(Mismatch {
                    index: n.saturating_add(j - start),
                    detail: never_sent(interactions, j),
                });
            }
            j += 1;
        }
        proof! {
            if !failed {
                assert(!done(opt@, fresh, from as int));
                let j2 = choose|j2: int| due(l, fresh, from as int) <= j2 < l && !#[trigger] opt@[j2];
                assert(start <= j2 < j && !opt@[j2]);
            }
        };
    }
    mismatches
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The alignment, proved (#2636). A request is compared with the cassette's interactions through
// two trusted adapters, `same_at` (request `i` is interaction `k`: `differences` finds none) and
// `optional_at` (a client may leave interaction `k` out: `optional`); everything else is proved.
// Position `p` of the cassette's cycle is interaction `p % len`. The replay follows every
// alignment at once: the set of interactions the requests so far can have landed on, at most
// `len` of them, so a request is never tied to one guess about an optional interaction.
/// The cassette's interactions, opaque: the proof reads them only through the adapters.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInteraction(Interaction);

/// The requests sent, opaque: the proof reads them only through the adapters.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRequest(cassette::Request);

/// Whether request `i` of `actual` is interaction `k` of `interactions`: `differences` finds
/// none. `same_at` computes it (trusted, docs/internal/proofs.md).
pub uninterp spec fn same_spec(
    interactions: Seq<Interaction>,
    actual: Seq<cassette::Request>,
    i: int,
    k: int,
) -> bool;

/// Whether a client may leave out interaction `k` of `interactions`: `optional`. `optional_at`
/// computes it (trusted, docs/internal/proofs.md).
pub uninterp spec fn optional_spec(interactions: Seq<Interaction>, k: int) -> bool;

/// `same_spec` of a recording and the requests sent, as the relation the alignment reads.
pub open spec fn same_of(interactions: Seq<Interaction>, actual: Seq<cassette::Request>) -> spec_fn(
    int,
    int,
) -> bool {
    |i: int, k: int| same_spec(interactions, actual, i, k)
}

/// `optional_spec` of a recording, as the predicate the alignment reads.
pub open spec fn optional_of(interactions: Seq<Interaction>) -> spec_fn(int) -> bool {
    |k: int| optional_spec(interactions, k)
}

/// Position `p` may be passed over: interaction `p % len` is optional.
pub open spec fn passed(len: int, optional: spec_fn(int) -> bool, p: int) -> bool {
    optional(p % len)
}

/// Looking from position `start`, request `i` lands at `q`: it is interaction `q % len`, and
/// every interaction from `start` to `q` is optional.
pub open spec fn lands(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    i: int,
    start: int,
    q: int,
) -> bool {
    &&& start <= q
    &&& same(i, q % len)
    &&& forall|p: int| start <= p < q ==> #[trigger] passed(len, optional, p)
}

/// Where request `i` is looked for: position 0 for the first, else the one after the last
/// request's.
pub open spec fn start_of(pos: Seq<int>, i: int) -> int {
    if i == 0 {
        0
    } else {
        pos[i - 1] + 1
    }
}

/// The end of the pass position `at` is in, at least one pass in: the first multiple of `len`
/// at or after `at`, and `len` for `at` up to `len`.
pub open spec fn pass_end(len: int, at: int) -> int {
    if at <= len {
        len
    } else {
        (at - 1) / len * len + len
    }
}

/// `pos` lands requests `0..n`: each at its position, looked for from the one after the last
/// request's.
pub open spec fn landed(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    pos: Seq<int>,
) -> bool {
    &&& pos.len() == n
    &&& forall|i: int|
        0 <= i < n ==> #[trigger] lands(len, same, optional, i, start_of(pos, i), pos[i])
}

/// `pos` aligns requests `0..n`: they land at its positions, and every interaction from the
/// one after the last request's to the end of that pass is optional.
pub open spec fn aligned(
    len: int,
    n: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    pos: Seq<int>,
) -> bool {
    &&& landed(len, same, optional, n, pos)
    &&& len > 0 ==> forall|p: int|
        start_of(pos, n) <= p < pass_end(len, start_of(pos, n)) ==> #[trigger] optional(p % len)
}

/// The requests `0..n` are whole passes of the recording (at least one), in order, with only
/// optional interactions left out: some alignment says so, whichever it is.
pub open spec fn passes(
    len: int,
    n: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
) -> bool {
    &&& len > 0 || n == 0
    &&& exists|pos: Seq<int>| #[trigger] aligned(len, n, same, optional, pos)
}

/// Requests `0..n` (`n > 0`) can land with the last at position `q`.
pub open spec fn landed_at(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    q: int,
) -> bool {
    exists|pos: Seq<int>| #[trigger] landed(len, same, optional, n, pos) && pos[n - 1] == q
}

/// Requests `0..n` can land so that request `n` is looked for from position `s`.
pub open spec fn starts(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    s: int,
) -> bool {
    if n == 0 {
        s == 0
    } else {
        landed_at(len, same, optional, n, s - 1)
    }
}

/// Requests `0..n` (`n > 0`) can land with the last on interaction `c`.
pub open spec fn class_landed(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    c: int,
) -> bool {
    exists|q: int| #[trigger] landed_at(len, same, optional, n, q) && q % len == c
}

/// Position `p` of the cycle is optional, by the flags `opt`.
pub open spec fn skips(opt: Seq<bool>, p: int) -> bool {
    opt[p % opt.len() as int]
}

/// From interaction `k`, the positions `k..k + t` are all optional.
pub open spec fn run(opt: Seq<bool>, k: int, t: int) -> bool {
    forall|p: int| k <= p < k + t ==> #[trigger] skips(opt, p)
}

/// Looking from interaction `k`, a request that is the interactions `row` flags lands `t`
/// positions on, on interaction `c`, passing over optional ones only.
pub open spec fn lands_by(opt: Seq<bool>, row: Seq<bool>, k: int, t: int, c: int) -> bool {
    &&& 0 <= t < opt.len()
    &&& run(opt, k, t)
    &&& row[(k + t) % opt.len() as int]
    &&& (k + t) % opt.len() as int == c
}

/// Looking from interaction `k`, the request can land on interaction `c`.
pub open spec fn lands_from(opt: Seq<bool>, row: Seq<bool>, k: int, c: int) -> bool {
    exists|t: int| #[trigger] lands_by(opt, row, k, t, c)
}

/// The interaction before `k` in the cycle.
pub open spec fn pred(len: int, k: int) -> int {
    if k == 0 {
        len - 1
    } else {
        k - 1
    }
}

/// The next request may be looked for from interaction `k`: the first, when none was sent
/// (`fresh`), else the one after an interaction the last request can have landed on (`last`).
pub open spec fn source(last: Seq<bool>, fresh: bool, k: int) -> bool {
    if fresh {
        k == 0
    } else {
        last[pred(last.len() as int, k)]
    }
}

/// The next request, which is the interactions `row` flags, can land on interaction `c`.
pub open spec fn hit(opt: Seq<bool>, row: Seq<bool>, last: Seq<bool>, fresh: bool, c: int) -> bool {
    exists|k: int|
        0 <= k < opt.len() && #[trigger] source(last, fresh, k) && lands_from(opt, row, k, c)
}

/// `last` and `fresh` are what requests `0..i` can have landed on: nothing (`fresh`, no request
/// yet), or the interactions some alignment of them lands the last on.
pub open spec fn state(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    i: int,
    last: Seq<bool>,
    fresh: bool,
) -> bool {
    &&& last.len() == len
    &&& fresh == (i == 0)
    &&& i > 0 ==> forall|c: int|
        0 <= c < len ==> #[trigger] last[c] == class_landed(len, same, optional, i, c)
}

/// The flags `opt` are `optional` of each interaction.
pub open spec fn reads_optional(len: int, optional: spec_fn(int) -> bool, opt: Seq<bool>) -> bool {
    &&& opt.len() == len
    &&& forall|k: int| 0 <= k < len ==> #[trigger] opt[k] == optional(k)
}

/// The flags `row` are `same` of request `i` and each interaction.
pub open spec fn reads_same(
    len: int,
    same: spec_fn(int, int) -> bool,
    i: int,
    row: Seq<bool>,
) -> bool {
    &&& row.len() == len
    &&& forall|k: int| 0 <= k < len ==> #[trigger] row[k] == same(i, k)
}

/// The first interaction still due in the pass when the next request would be looked for from
/// `k`: all of them before any request (`fresh`), none at the start of a later pass.
pub open spec fn due(len: int, fresh: bool, k: int) -> int {
    if fresh {
        0
    } else if k == 0 {
        len
    } else {
        k
    }
}

/// Every interaction due from `k` to the end of its pass is optional.
pub open spec fn done(opt: Seq<bool>, fresh: bool, k: int) -> bool {
    forall|j: int| due(opt.len() as int, fresh, k) <= j < opt.len() ==> #[trigger] opt[j]
}

/// The requests so far are whole passes: from some interaction they can be followed by, the
/// rest of its pass is optional.
pub open spec fn accepts(opt: Seq<bool>, last: Seq<bool>, fresh: bool) -> bool {
    exists|k: int| 0 <= k < opt.len() && #[trigger] source(last, fresh, k) && done(opt, fresh, k)
}

/// How far interaction `c` is past interaction `from`, going round the cycle.
pub open spec fn dist(len: int, from: int, c: int) -> int {
    if c >= from {
        c - from
    } else {
        c + len - from
    }
}

/// Adding to a remainder: `(a % len + b) % len` is `(a + b) % len`.
proof fn lemma_mod_add(len: int, a: int, b: int)
    requires
        0 < len,
    ensures
        (a % len + b) % len == (a + b) % len,
{
    lemma_add_mod_noop(a, b, len);
    lemma_add_mod_noop(a % len, b, len);
    lemma_mod_twice(a, len);
}

/// The interaction after position `q`'s: `(q + 1) % len` is the one after `q % len`.
proof fn lemma_mod_next(len: int, q: int, k: int)
    requires
        0 < len,
        0 <= k < len,
    ensures
        ((q + 1) % len == k) == (q % len == pred(len, k)),
{
    lemma_mod_add(len, q, 1);
    lemma_mod_bound(q, len);
    let r = q % len;
    if r + 1 < len {
        lemma_small_mod((r + 1) as nat, len as nat);
    } else {
        assert(r + 1 == len);
        lemma_mod_multiples_vanish(1, 0, len);
        lemma_small_mod(0, len as nat);
    }
}

/// Each request of an alignment is looked for from a position at or after 0.
proof fn lemma_start_nonneg(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    pos: Seq<int>,
    j: int,
)
    requires
        landed(len, same, optional, n, pos),
        0 <= j <= n,
    ensures
        start_of(pos, j) >= 0,
        j < n ==> pos[j] >= 0,
    decreases j,
{
    if j > 0 {
        lemma_start_nonneg(len, same, optional, n, pos, j - 1);
        assert(lands(len, same, optional, j - 1, start_of(pos, j - 1), pos[j - 1]));
    }
    if j < n {
        assert(lands(len, same, optional, j, start_of(pos, j), pos[j]));
    }
}

/// The first `j` requests of an alignment land as they do in it.
proof fn lemma_take(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    pos: Seq<int>,
    j: int,
)
    requires
        landed(len, same, optional, n, pos),
        0 <= j <= n,
    ensures
        landed(len, same, optional, j, pos.take(j)),
        start_of(pos.take(j), j) == start_of(pos, j),
{
    let s = pos.take(j);
    assert forall|t: int| 0 <= t <= j implies #[trigger] start_of(s, t) == start_of(pos, t) by {
        if t > 0 {
            assert(s[t - 1] == pos[t - 1]);
        }
    }
    assert forall|i: int| 0 <= i < j implies #[trigger] lands(
        len,
        same,
        optional,
        i,
        start_of(s, i),
        s[i],
    ) by {
        assert(lands(len, same, optional, i, start_of(pos, i), pos[i]));
        assert(start_of(s, i) == start_of(pos, i));
        assert(s[i] == pos[i]);
    }
}

/// One more request landed after an alignment.
proof fn lemma_push(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    pos: Seq<int>,
    q: int,
)
    requires
        landed(len, same, optional, n, pos),
        lands(len, same, optional, n, start_of(pos, n), q),
    ensures
        landed(len, same, optional, n + 1, pos.push(q)),
        pos.push(q)[n] == q,
{
    let s = pos.push(q);
    assert forall|t: int| 0 <= t <= n implies #[trigger] start_of(s, t) == start_of(pos, t) by {
        if t > 0 {
            assert(s[t - 1] == pos[t - 1]);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] lands(
        len,
        same,
        optional,
        i,
        start_of(s, i),
        s[i],
    ) by {
        if i < n {
            assert(lands(len, same, optional, i, start_of(pos, i), pos[i]));
            assert(s[i] == pos[i]);
        }
    }
}

/// The interactions the next request may be looked for from are those after some landing of
/// the requests so far, modulo the cycle.
proof fn lemma_source(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    i: int,
    last: Seq<bool>,
    fresh: bool,
    k: int,
)
    requires
        0 < len,
        0 <= i,
        0 <= k < len,
        state(len, same, optional, i, last, fresh),
    ensures
        source(last, fresh, k) == exists|s: int| #[trigger]
            starts(len, same, optional, i, s) && s % len == k,
{
    if i == 0 {
        if k == 0 {
            lemma_small_mod(0, len as nat);
            assert(starts(len, same, optional, i, 0));
        }
        if exists|s: int| #[trigger] starts(len, same, optional, i, s) && s % len == k {
            let s = choose|s: int| #[trigger] starts(len, same, optional, i, s) && s % len == k;
            lemma_small_mod(0, len as nat);
            assert(s == 0);
        }
    } else {
        let pk = pred(len, k);
        assert(last[pk] == class_landed(len, same, optional, i, pk));
        if source(last, fresh, k) {
            let q = choose|q: int| #[trigger] landed_at(len, same, optional, i, q) && q % len == pk;
            lemma_mod_next(len, q, k);
            assert(starts(len, same, optional, i, q + 1));
        }
        if exists|s: int| #[trigger] starts(len, same, optional, i, s) && s % len == k {
            let s = choose|s: int| #[trigger] starts(len, same, optional, i, s) && s % len == k;
            lemma_mod_next(len, s - 1, k);
            assert(landed_at(len, same, optional, i, s - 1));
            assert(class_landed(len, same, optional, i, pk));
        }
    }
}

/// A turn: the next request (`i`) can land on interaction `c` from what the requests so far
/// can have landed on exactly when some alignment of requests `0..=i` lands the last on `c`.
proof fn lemma_step(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    i: int,
    opt: Seq<bool>,
    row: Seq<bool>,
    last: Seq<bool>,
    fresh: bool,
    c: int,
)
    requires
        0 < len,
        0 <= i,
        0 <= c < len,
        state(len, same, optional, i, last, fresh),
        reads_optional(len, optional, opt),
        reads_same(len, same, i, row),
    ensures
        hit(opt, row, last, fresh, c) == class_landed(len, same, optional, i + 1, c),
{
    if hit(opt, row, last, fresh, c) {
        let k = choose|k: int|
            0 <= k < opt.len() && #[trigger] source(last, fresh, k) && lands_from(opt, row, k, c);
        let t = choose|t: int| #[trigger] lands_by(opt, row, k, t, c);
        lemma_source(len, same, optional, i, last, fresh, k);
        let s = choose|s: int| #[trigger] starts(len, same, optional, i, s) && s % len == k;
        let pos: Seq<int> = if i == 0 {
            Seq::empty()
        } else {
            choose|pos: Seq<int>| #[trigger]
                landed(len, same, optional, i, pos) && pos[i - 1] == s - 1
        };
        assert(landed(len, same, optional, i, pos));
        assert(start_of(pos, i) == s);
        lemma_start_nonneg(len, same, optional, i, pos, i);
        let q = s + t;
        lemma_mod_add(len, s, t);
        lemma_mod_bound(k + t, len);
        assert forall|p: int| s <= p < q implies #[trigger] passed(len, optional, p) by {
            let u = p - s;
            assert(skips(opt, k + u));
            lemma_mod_add(len, s, u);
            lemma_mod_bound(k + u, len);
        }
        assert(lands(len, same, optional, i, s, q));
        lemma_push(len, same, optional, i, pos, q);
        assert(landed_at(len, same, optional, i + 1, q));
    }
    if class_landed(len, same, optional, i + 1, c) {
        let q = choose|q: int| #[trigger] landed_at(len, same, optional, i + 1, q) && q % len == c;
        let pos = choose|pos: Seq<int>| #[trigger]
            landed(len, same, optional, i + 1, pos) && pos[i] == q;
        let s = start_of(pos, i);
        lemma_take(len, same, optional, i + 1, pos, i);
        lemma_start_nonneg(len, same, optional, i + 1, pos, i);
        if i > 0 {
            assert(pos.take(i)[i - 1] == pos[i - 1]);
            assert(landed_at(len, same, optional, i, s - 1));
        }
        assert(starts(len, same, optional, i, s));
        let k = s % len;
        lemma_mod_bound(s, len);
        lemma_source(len, same, optional, i, last, fresh, k);
        assert(source(last, fresh, k));
        assert(lands(len, same, optional, i, s, q));
        let d = q - s;
        let t = d % len;
        lemma_mod_bound(d, len);
        lemma_mod_decreases(d as nat, len as nat);
        assert forall|p: int| k <= p < k + t implies #[trigger] skips(opt, p) by {
            let u = p - k;
            assert(passed(len, optional, s + u));
            lemma_mod_add(len, s, u);
            lemma_mod_bound(p, len);
        }
        lemma_add_mod_noop(s, d, len);
        lemma_mod_bound(k + t, len);
        assert(lands_by(opt, row, k, t, c));
        assert(lands_from(opt, row, k, c));
    }
}

/// Positions `s..pass_end(len, s)` are the interactions due from `s % len`, past the first
/// request.
proof fn lemma_final(len: int, optional: spec_fn(int) -> bool, s: int)
    requires
        0 < len,
        0 < s,
    ensures
        (forall|p: int| s <= p < pass_end(len, s) ==> #[trigger] optional(p % len)) == (forall|
            j: int,
        |
            due(len, false, s % len) <= j < len ==> #[trigger] optional(j)),
{
    let x = s - 1;
    let a = x / len;
    let r = x % len;
    lemma_fundamental_div_mod(x, len);
    lemma_mod_bound(x, len);
    assert(0 <= a) by {
        lemma_div_pos_is_pos(x, len);
    }
    assert(a * len == len * a) by (nonlinear_arith);
    // The pass is positions `a * len .. a * len + len`; `s` is `a * len + r + 1` in it.
    assert(pass_end(len, s) == len * a + len) by {
        if s <= len {
            lemma_small_mod(x as nat, len as nat);
            lemma_fundamental_div_mod(x, len);
            assert(a == 0) by (nonlinear_arith)
                requires
                    x == len * a + x % len,
                    x % len == x,
                    0 < len,
            ;
        }
    }
    assert(s == len * a + r + 1);
    assert forall|j: int| 0 <= j < len implies #[trigger] ((len * a + j) % len) == j by {
        lemma_mod_multiples_vanish(a, j, len);
        lemma_small_mod(j as nat, len as nat);
    }
    if r + 1 < len {
        assert((len * a + (r + 1)) % len == r + 1);
        assert(s == len * a + (r + 1));
        assert(s % len == r + 1);
    } else {
        lemma_mod_multiples_vanish(a + 1, 0, len);
        lemma_small_mod(0, len as nat);
        assert(len * (a + 1) == len * a + len) by (nonlinear_arith);
        assert(s == len * (a + 1) + 0);
        assert(s % len == 0);
    }
    if forall|p: int| s <= p < pass_end(len, s) ==> #[trigger] optional(p % len) {
        assert forall|j: int| due(len, false, s % len) <= j < len implies #[trigger] optional(
            j,
        ) by {
            let p = len * a + j;
            assert((len * a + j) % len == j);
            assert(p % len == j);
            assert(optional(p % len));
        }
    }
    if forall|j: int| due(len, false, s % len) <= j < len ==> #[trigger] optional(j) {
        assert forall|p: int| s <= p < pass_end(len, s) implies #[trigger] optional(p % len) by {
            let j = p - len * a;
            assert((len * a + j) % len == j);
            assert(p == len * a + j);
            assert(p % len == j);
            assert(optional(j));
        }
    }
}

/// The requests sent are whole passes exactly when, from an interaction they can be followed
/// by, the rest of its pass is optional.
proof fn lemma_accepts(
    len: int,
    same: spec_fn(int, int) -> bool,
    optional: spec_fn(int) -> bool,
    n: int,
    opt: Seq<bool>,
    last: Seq<bool>,
    fresh: bool,
)
    requires
        0 < len,
        0 <= n,
        state(len, same, optional, n, last, fresh),
        reads_optional(len, optional, opt),
    ensures
        passes(len, n, same, optional) == accepts(opt, last, fresh),
{
    if passes(len, n, same, optional) {
        let pos = choose|pos: Seq<int>| #[trigger] aligned(len, n, same, optional, pos);
        let s = start_of(pos, n);
        lemma_start_nonneg(len, same, optional, n, pos, n);
        if n > 0 {
            assert(landed_at(len, same, optional, n, pos[n - 1]));
            lemma_start_nonneg(len, same, optional, n, pos, n - 1);
        }
        assert(starts(len, same, optional, n, s));
        let k = s % len;
        lemma_mod_bound(s, len);
        lemma_source(len, same, optional, n, last, fresh, k);
        assert(source(last, fresh, k));
        if n == 0 {
            lemma_small_mod(0, len as nat);
            assert forall|j: int| due(len, fresh, k) <= j < len implies #[trigger] opt[j] by {
                lemma_small_mod(j as nat, len as nat);
                assert(optional(j % len));
            }
        } else {
            lemma_final(len, optional, s);
            assert forall|j: int| due(len, fresh, k) <= j < len implies #[trigger] opt[j] by {
                assert(optional(j));
            }
        }
        assert(done(opt, fresh, k));
    }
    if accepts(opt, last, fresh) {
        let k = choose|k: int|
            0 <= k < opt.len() && #[trigger] source(last, fresh, k) && done(opt, fresh, k);
        lemma_source(len, same, optional, n, last, fresh, k);
        let s = choose|s: int| #[trigger] starts(len, same, optional, n, s) && s % len == k;
        let pos: Seq<int> = if n == 0 {
            Seq::empty()
        } else {
            choose|pos: Seq<int>| #[trigger]
                landed(len, same, optional, n, pos) && pos[n - 1] == s - 1
        };
        assert(landed(len, same, optional, n, pos));
        assert(start_of(pos, n) == s);
        if n == 0 {
            assert forall|p: int| s <= p < pass_end(len, s) implies #[trigger] optional(
                p % len,
            ) by {
                lemma_small_mod(p as nat, len as nat);
                assert(opt[p]);
            }
        } else {
            lemma_start_nonneg(len, same, optional, n, pos, n - 1);
            lemma_final(len, optional, s);
            assert forall|j: int| due(len, false, s % len) <= j < len implies #[trigger] optional(
                j,
            ) by {
                assert(opt[j]);
            }
        }
        assert(aligned(len, n, same, optional, pos));
    }
}

} // verus!

/// Every difference between *expected* and *actual*, in order.
pub fn compare(expected: &[&cassette::Request], actual: &[cassette::Request]) -> Vec<Mismatch> {
    let mut mismatches = Vec::new();
    for index in 0..expected.len().max(actual.len()) {
        let detail = match (expected.get(index), actual.get(index)) {
            (Some(want), Some(got)) => differences(want, got),
            (Some(want), None) => Some(format!(
                "{} {} was recorded and never sent",
                want.method, want.url
            )),
            (None, Some(got)) => Some(format!(
                "{} {} was sent and is not in the cassette",
                got.method, got.url
            )),
            (None, None) => None,
        };
        if let Some(detail) = detail {
            mismatches.push(Mismatch { index, detail });
        }
    }
    mismatches
}

/// What differs between two requests, the first field that does.
fn differences(want: &cassette::Request, got: &cassette::Request) -> Option<String> {
    if want.method != got.method {
        return Some(format!(
            "method {} was recorded, {} sent",
            want.method, got.method
        ));
    }
    if !same_url(&want.url, &got.url) {
        return Some(format!("URL {} was recorded, {} sent", want.url, got.url));
    }
    let (mut want_headers, mut got_headers) = (meaningful(&want.headers), meaningful(&got.headers));
    if is_token_endpoint(&want.url) {
        want_headers.retain(|(name, _)| name != "accept");
        got_headers.retain(|(name, _)| name != "accept");
    }
    if want_headers != got_headers {
        return Some(format!(
            "headers {want_headers:?} were recorded, {got_headers:?} sent"
        ));
    }
    let (want_body, got_body) = (want.body.bytes(), got.body.bytes());
    let same = if is_form(&want.headers) && on_entra(&want.url) && is_token_endpoint(&want.url) {
        want_body == got_body || form_fields(&want_body) == form_fields(&got_body)
    } else if is_form(&want.headers) {
        same_form(&want_body, &got_body)
    } else {
        same_body(&want_body, &got_body)
    };
    if !same {
        let at = want_body
            .iter()
            .zip(&got_body)
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| want_body.len().min(got_body.len()));
        return Some(format!(
            "bodies differ at byte {at}: recorded {:?}, sent {:?}",
            String::from_utf8_lossy(&want_body),
            String::from_utf8_lossy(&got_body)
        ));
    }
    None
}

/// Request headers a client library adds to name itself, report its
/// telemetry or correlate one request in its logs: MSAL's `x-client-*` and
/// `x-ms-lib-capability`, the request ids of MSAL and azure-core. They carry
/// no meaning for the platform, each library writes its own (a fresh id per
/// request), so the matcher leaves them out on both sides. Only such headers
/// belong here: never one that authenticates, negotiates content or selects
/// an API version.
pub const IDENTITY_HEADERS: [&str; 10] = [
    "client-request-id",
    "return-client-request-id",
    "x-ms-client-request-id",
    "x-client-sku",
    "x-client-ver",
    "x-client-os",
    "x-client-cpu",
    "x-client-current-telemetry",
    "x-client-last-telemetry",
    "x-ms-lib-capability",
];

/// *headers* (names in lower case, as recorded) without [`IDENTITY_HEADERS`].
fn meaningful(headers: &[(String, String)]) -> Vec<&(String, String)> {
    headers
        .iter()
        .filter(|(name, _)| !IDENTITY_HEADERS.contains(&name.as_str()))
        .collect()
}

/// The form media type.
const FORM: &str = "application/x-www-form-urlencoded";

/// Whether *headers* say the body is [`FORM`].
fn is_form(headers: &[(String, String)]) -> bool {
    headers.iter().any(|(name, value)| {
        name == "content-type"
            && value
                .split(';')
                .next()
                .is_some_and(|kind| kind.trim().eq_ignore_ascii_case(FORM))
    })
}

/// Whether a URL sent names what the recorded one does: the same scheme,
/// user info, host, port and fragment, the same percent-decoded path
/// segments and the same decoded query parameters ([`same_form`]). Two
/// texts that are not both URLs match only when equal.
pub fn same_url(want: &str, got: &str) -> bool {
    if want == got {
        return true;
    }
    let (Ok(want), Ok(got)) = (url::Url::parse(want), url::Url::parse(got)) else {
        return false;
    };
    want.scheme() == got.scheme()
        && want.username() == got.username()
        && want.password() == got.password()
        && want.host_str() == got.host_str()
        && want.port_or_known_default() == got.port_or_known_default()
        && want.fragment() == got.fragment()
        && segments(&want) == segments(&got)
        && same_form(
            want.query().unwrap_or_default().as_bytes(),
            got.query().unwrap_or_default().as_bytes(),
        )
}

/// The path of *url*, split at its `/` and each segment percent-decoded.
fn segments(url: &url::Url) -> Vec<Vec<u8>> {
    url.path()
        .split('/')
        .map(|segment| percent_encoding::percent_decode_str(segment).collect())
        .collect()
}

/// Whether two `application/x-www-form-urlencoded` texts (a form body, a query string) hold the same
/// fields once decoded: `+` and `%20`, `~` and `%7E`, `%2f` and `%2F` are
/// the same. Names may come in any order; the values of a repeated name must
/// come in the same order. A value is compared as text: `True` is not
/// `true`.
pub fn same_form(want: &[u8], got: &[u8]) -> bool {
    want == got || fields(want) == fields(got)
}

/// Form body fields that only a client library sends and the server ignores,
/// left out on both sides of a `POST` to Entra ID's token endpoint (and
/// nowhere else): `client_info`, which MSAL adds to ask for account
/// information that Entra ID does not return for the client-credentials
/// grant.
pub const IGNORED_FORM_FIELDS: [&str; 1] = ["client_info"];

/// A form body's decoded fields ([`fields`]) without
/// [`IGNORED_FORM_FIELDS`].
fn form_fields(text: &[u8]) -> Vec<(String, String)> {
    let mut fields = fields(text);
    fields.retain(|(name, _)| !IGNORED_FORM_FIELDS.contains(&name.as_str()));
    fields
}

/// The decoded fields of a form text, ordered by name (a stable sort: a
/// repeated name's values stay in the order they came).
fn fields(text: &[u8]) -> Vec<(String, String)> {
    let mut fields: Vec<(String, String)> =
        url::form_urlencoded::parse(text).into_owned().collect();
    fields.sort_by(|a, b| a.0.cmp(&b.0));
    fields
}

/// Whether a request body sent says what the recorded one does: the same
/// bytes, or, when both are JSON, the same data. JSON is compared as values:
/// object keys in any order, any spacing, any escape (`\u00e9` or `é`); a
/// string that itself holds a JSON object or array (a rule passed as text)
/// is compared the same way. A body that is not JSON matches only byte for
/// byte.
pub fn same_body(want: &[u8], got: &[u8]) -> bool {
    if want == got {
        return true;
    }
    match (json(want), json(got)) {
        (Some(want), Some(got)) => same_value(&want, &got),
        _ => false,
    }
}

/// *bytes* as JSON, when they are.
fn json(bytes: &[u8]) -> Option<serde_json::Value> {
    serde_json::from_slice(bytes).ok()
}

/// A JSON object or array held as text in a string.
fn embedded(text: &str) -> Option<serde_json::Value> {
    let trimmed = text.trim_start();
    if !(trimmed.starts_with('{') || trimmed.starts_with('[')) {
        return None;
    }
    serde_json::from_str(text).ok()
}

/// Whether two JSON values hold the same data.
fn same_value(want: &serde_json::Value, got: &serde_json::Value) -> bool {
    use serde_json::Value;
    match (want, got) {
        (Value::Object(want), Value::Object(got)) => {
            want.len() == got.len()
                && want
                    .iter()
                    .all(|(key, value)| got.get(key).is_some_and(|other| same_value(value, other)))
        }
        (Value::Array(want), Value::Array(got)) => {
            want.len() == got.len()
                && want
                    .iter()
                    .zip(got)
                    .all(|(value, other)| same_value(value, other))
        }
        (Value::String(want), Value::String(got)) => {
            want == got
                || matches!(
                    (embedded(want), embedded(got)),
                    (Some(want), Some(got)) if same_value(&want, &got)
                )
        }
        _ => want == got,
    }
}
