//! A backtester that answers from closures, for the executor's tests: no
//! network, every answer a test chooses, and a record of what was asked, how
//! many at once and when.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use opentide_connectors::backtest::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest, UnsupportedScope,
};
use opentide_connectors::connector::{BoxFuture, TenantContext};
use opentide_connectors::error::ConnectorError;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;

/// What a closure answers to the `n`th (from 0) request of its kind.
pub type Reply<Request, Answer> =
    Box<dyn Fn(usize, &Request) -> Result<Answer, ConnectorError> + Send + Sync>;

/// What a closure answers to the sources a rule names: what the replay reads,
/// a rule it cannot replay, or the tenant's own error.
pub type ScopeReply = Box<
    dyn Fn(&[String]) -> Result<Result<Vec<String>, UnsupportedScope>, ConnectorError>
        + Send
        + Sync,
>;

/// A backtester of closures. Every method waits `delay` (on tokio's clock, so
/// a paused one skips it) before it answers.
pub struct Fake {
    pub limits: Limits,
    /// Whether it counts the sources a rule's block names
    /// ([`Backtester::counts_scope_source`]).
    pub counts_scope: bool,
    pub retention: Option<Duration>,
    /// An error the retention request answers instead, when set.
    pub retention_error: Option<fn() -> ConnectorError>,
    /// How long each source keeps its data: what a retention request that names
    /// sources answers (the shortest of the ones it names), else `retention`.
    pub retention_by_source: Vec<(String, Duration)>,
    pub delay: Duration,
    pub rows: Reply<RowsRequest, Rows>,
    pub bins: Reply<BinsRequest, Bins>,
    pub source: Reply<SourceRequest, SourceEvents>,
    pub native: Reply<NativeRequest, NativeAlerts>,
    /// The sources a replay reads (`Backtester::scope`): what it names, as is,
    /// until a test sets it.
    pub scope: ScopeReply,
    /// The requests asked, as `rows`, `bins`, `source` or `native`, in the
    /// order they began.
    pub asked: Mutex<Vec<&'static str>>,
    /// When each began, on tokio's clock.
    pub began: Mutex<Vec<tokio::time::Instant>>,
    /// How many retention requests were asked.
    pub retention_calls: AtomicUsize,
    /// The sources each retention request was asked for.
    pub retention_asked: Mutex<Vec<Vec<String>>>,
    rows_calls: AtomicUsize,
    bins_calls: AtomicUsize,
    source_calls: AtomicUsize,
    native_calls: AtomicUsize,
    in_flight: AtomicUsize,
    settled: AtomicUsize,
    /// The most requests that were in flight at once.
    pub most_in_flight: AtomicUsize,
}

/// What a closure of a kind nobody planned answers.
fn nothing<Request, Answer>(kind: &'static str) -> Reply<Request, Answer> {
    Box::new(move |_, _| panic!("a {kind} request nobody expected"))
}

impl Fake {
    /// A backtester with `limits` that answers every kind with a panic until a
    /// test sets it.
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            counts_scope: false,
            // Ten years: a tenant whose retention clips nothing, so a test that is
            // not about retention is not told it was unknown (`retention_unknown`).
            retention: Some(Duration::from_hours(10 * 365 * 24)),
            retention_error: None,
            retention_by_source: Vec::new(),
            delay: Duration::ZERO,
            rows: nothing("rows"),
            bins: nothing("bins"),
            source: nothing("source"),
            native: nothing("native"),
            scope: Box::new(|scope| Ok(Ok(scope.to_vec()))),
            asked: Mutex::new(Vec::new()),
            began: Mutex::new(Vec::new()),
            retention_calls: AtomicUsize::new(0),
            retention_asked: Mutex::new(Vec::new()),
            rows_calls: AtomicUsize::new(0),
            bins_calls: AtomicUsize::new(0),
            source_calls: AtomicUsize::new(0),
            native_calls: AtomicUsize::new(0),
            in_flight: AtomicUsize::new(0),
            settled: AtomicUsize::new(0),
            most_in_flight: AtomicUsize::new(0),
        }
    }

    /// How many of each kind were asked: rows, bins, source, native.
    pub fn calls(&self) -> (usize, usize, usize, usize) {
        (
            self.rows_calls.load(Ordering::SeqCst),
            self.bins_calls.load(Ordering::SeqCst),
            self.source_calls.load(Ordering::SeqCst),
            self.native_calls.load(Ordering::SeqCst),
        )
    }

    /// How many times the executor waited for what the backtester left
    /// running (`Backtester::settle`).
    pub fn settled(&self) -> usize {
        self.settled.load(Ordering::SeqCst)
    }

    /// How many requests of every kind were asked.
    pub fn total(&self) -> usize {
        let (a, b, c, d) = self.calls();
        a + b + c + d
    }

    async fn serve<T>(&self, kind: &'static str, answer: impl FnOnce() -> T) -> T {
        self.asked.lock().unwrap().push(kind);
        self.began.lock().unwrap().push(tokio::time::Instant::now());
        let now = self.in_flight.fetch_add(1, Ordering::SeqCst) + 1;
        self.most_in_flight.fetch_max(now, Ordering::SeqCst);
        // Dropped with the request when it is cancelled or runs out of time.
        let _leave = Leave(&self.in_flight);
        tokio::time::sleep(self.delay).await;
        answer()
    }
}

struct Leave<'a>(&'a AtomicUsize);

impl Drop for Leave<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Backtester for Fake {
    fn limits(&self) -> Limits {
        self.limits
    }

    fn settle(&self) -> BoxFuture<'_, Vec<String>> {
        self.settled.fetch_add(1, Ordering::SeqCst);
        Box::pin(async { Vec::new() })
    }

    fn counts_scope_source(&self) -> bool {
        self.counts_scope
    }

    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: jiff::Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async move {
            self.retention_calls.fetch_add(1, Ordering::SeqCst);
            self.retention_asked.lock().unwrap().push(sources.to_vec());
            if let Some(error) = self.retention_error {
                return Err(error());
            }
            let named = self
                .retention_by_source
                .iter()
                .filter(|(name, _)| sources.contains(name))
                .map(|(_, kept)| *kept)
                .min();
            Ok(named.or(self.retention))
        })
    }

    fn rows<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(async move {
            let n = self.rows_calls.fetch_add(1, Ordering::SeqCst);
            self.serve("rows", || (self.rows)(n, request)).await
        })
    }

    fn bins<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(async move {
            let n = self.bins_calls.fetch_add(1, Ordering::SeqCst);
            self.serve("bins", || (self.bins)(n, request)).await
        })
    }

    fn source_events<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async move {
            let n = self.source_calls.fetch_add(1, Ordering::SeqCst);
            self.serve("source", || (self.source)(n, request)).await
        })
    }

    fn native<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(async move {
            let n = self.native_calls.fetch_add(1, Ordering::SeqCst);
            self.serve("native", || (self.native)(n, request)).await
        })
    }

    fn scope<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        scope: &'a [String],
    ) -> BoxFuture<'a, Result<Result<Vec<String>, UnsupportedScope>, ConnectorError>> {
        Box::pin(async move { self.serve("scope", || (self.scope)(scope)).await })
    }
}

/// A tenant of `platform` named `name`, with a client that never connects,
/// and the run's cancellation. The executor shares a tenant's concurrency
/// by its name: a test uses a name of its own.
pub struct Rig {
    pub tenant: Tenant,
    pub http: HttpClient,
    pub cancel: CancellationToken,
}

impl Rig {
    pub fn new(name: &str) -> Self {
        Self::on("sentinel", name)
    }

    /// A tenant of `platform` named `name`.
    pub fn on(platform: &str, name: &str) -> Self {
        let env = Environment::from_pairs(Vec::<(String, String)>::new());
        let tenant = Tenant::from_setup(
            platform,
            name,
            &opentide_core::json::Object::new(),
            &env,
            opentide_connectors::credentials::Mode::Counting,
            &HttpSettings::default(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            tenant,
            http,
            cancel: CancellationToken::new(),
        }
    }

    pub fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }
}
