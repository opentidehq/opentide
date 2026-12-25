//! Elastic's backtester (`specs/backtest.md`, Platforms; issue 11b of epic
//! #3632): **native**. Kibana replays the rule itself, carrying the executor's
//! state, so the per-run cap, threshold, new terms, EQL sequences, suppression
//! and document dedup across runs are Elastic's own. opentide sends the
//! compiled rule to the rule preview and counts the alerts the preview raised.
//!
//! # The native path
//!
//! [`Backtester::native`] gets a window of up to a UTC day
//! ([`Limits::native_chunk`]) and splits it into preview calls itself.
//! One call is `POST /api/detection_engine/rules/preview` with the compiled
//! rule, `timeframeEnd` and `invocationCount`, then the alerts of that preview
//! read from `.preview.alerts-security.alerts-<space>` by
//! `kibana.alert.rule.uuid = previewId`. An alert counts in the UTC day of its
//! `@timestamp`.
//!
//! - **The grid.** The window holds a run at every `interval` from its start
//!   (`n = ceil(length / interval)` runs). Kibana's preview runs at
//!   `timeframeEnd - j * interval` for `j < invocationCount`, the last at
//!   `timeframeEnd` (RFC 0023 Appendix A.4; not recorded from a tenant), so a
//!   call that replays runs `m ..= m + k - 1` sends `timeframeEnd = start +
//!   (m + k - 1) * interval`, and its alerts are read in
//!   `[start + m * interval, start + (m + k) * interval)` clamped to the
//!   window. Adjacent calls, and adjacent chunks, tile: an alert at a boundary
//!   counts once, in the call whose run it is.
//! - **Calls.** One call has [`PREVIEW_TIMEOUT`] for all its runs. The first
//!   call replays [`FIRST_CALL_INVOCATIONS`] runs and the rest are sized from
//!   how long it took ([`invocations_per_call`]). Kibana carries no
//!   suppression state from one call to the next: each call after the first,
//!   and each chunk after the first, reports its start in `state_resets`.
//! - **A gateway that cuts a long call** (502 or 504 in front of Kibana) is
//!   [`ConnectorError::Inconclusive`], not `unreachable`: the tenant answered.
//!   The planner reads it as "the call was too long" and shrinks
//!   [`invocations_per_call`], it does not give up on the tenant.
//! - **Building blocks are not counted** (spec, "What counts as an alert"): a
//!   rule with a `building_block_type` is not previewed, and an EQL sequence's
//!   building-block alerts are read but not counted, except toward the rule's
//!   per-run cap, as Kibana's `max_signals` counts them.
//! - **Machine learning** rules are refused (`Unsupported` by the extractor,
//!   spec A.13): the preview would not say whether the job is running.
//! - **Lower bounds.** `isAborted` is `aborted` and stops the calls, keeping
//!   what was counted. A run at the rule's `max_signals`, Kibana's own
//!   "maximum alert limit" warning is `truncated`: the count is a lower bound,
//!   never complete. A noisy preview is not: a count has no document cap
//!   (a `terms` aggregation of one bucket gives the busiest run's alerts for
//!   the per-run cap). Any
//!   other warning in a preview's log (an index pattern that matches nothing,
//!   a shard failure) is [`ConnectorError::Inconclusive`] in fixed words, so a
//!   count of 0 over a source that does not exist is not a complete 0.
//!   `NativeAlerts` has no `partial` flag; see the PR for #3650.
//! - **Deduplication.** One preview index holds one document per `_id`, so a
//!   count needs no deduplication. Kibana writes an ES|QL alert's `_id` from
//!   the source document's, so an ES|QL query that does not keep `_id` raises
//!   an alert per run for the same document, and the preview reproduces it.
//!
//! The preview is the one `POST` that writes, into the preview index; the
//! credential needs the `.preview.alerts-security.alerts-<space>` index
//! privilege, which a read-only credential lacks: its `403`, or the log error
//! Kibana returns for the privilege, is [`ConnectorError::Forbidden`], so the
//! executor falls back to the replay below with fidelity `replayed` (or, for a
//! rule that has none, [`ConnectorError::Unsupported`] is the result's reason).
//! Kibana also checks `read` on the concrete backing indices,
//! `.internal.preview.alerts-security.alerts-<space>-*`, before it runs the
//! preview, and answers `200` with its own "Missing "read" privileges" log
//! error when either is missing (#3877).
//! A `401` is [`ConnectorError::Authentication`]: nothing falls back from it.
//! Kibana's log has no error code, so the log error is told by its text: it
//! must say `security_exception` or `unauthorized`, or be Kibana's "missing
//! ... privileges" message, and name the preview index (`.preview.alerts`,
//! which `.internal.preview.alerts` contains, or `preview-index`).
//!
//! # The replay
//!
//! [`Backtester::rows`], [`Backtester::bins`] and [`Backtester::source_events`]
//! read Elasticsearch (`_search`, `_eql/search`, `_query`, `_count`) over the
//! rule's `index` patterns (`scope`), else the tenant's `index` list: Lucene
//! and ES|QL (and EQL events for rows). A rule on a data view is resolved
//! before any search ([`Backtester::scope`]): over the view's `title` when it
//! defines no runtime fields, else `unsupported` (see `resolve_scope`); the
//! native preview runs it as deployed. Kibana KQL runs only inside Kibana, so
//! it is not replayed. A search that answers
//! `is_partial`, `is_running`, `timed_out` or with a failed shard is `partial`.
//! The transport does not retry these reads: the executor's pacer owns the
//! retries of a 429 or a 5xx, so `Limits` bounds the real load.
//!
//! # Read-only
//!
//! `FORBIDDEN` lists what this file must never name: the write endpoints, the
//! verbs that are never a read (`PUT`, `DELETE`, `PATCH`), and the helpers
//! that send a rule's create, replace and delete (the rules endpoint is the
//! prefix of the preview's path, so its path cannot be named). Every query is
//! a `POST`, so `POST` is not on it.
//!
//! A failure's text is the error class and the HTTP status, fixed: the
//! tenant's own words never reach a result (drift's rule).

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::{Clock, Observation};
use opentide_core::LanguageId;
use serde_json::{Value, json};

use super::{
    AlertStore, Backtester, Bin, Bins, BinsRequest, CLOSING_SPAN, Closures, DayCount, Invocation,
    Limits, NativeAlerts, NativeRequest, Rows, RowsRequest, SourceEvents, SourceOrigin,
    SourceRequest, UnsupportedScope,
};
use opentide_compile::backtest::extract::DATA_VIEW_SCOPE_PREFIX;

use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::elastic::{Client, Elastic, PLATFORM, client, utc_ms};
use crate::error::{ConnectorError, is_inconclusive};
use crate::run_time;
use crate::segment::seg;

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Detection engine bulk actions: `run` and `fill_gaps` raise real alerts
    // and fire the rule's actions; `delete`, `enable`, `edit` change rules.
    "_bulk_action",
    "fill_gaps",
    // Rule create, replace and delete: the connector's helpers that send
    // `POST`, `PUT` and `DELETE` to the rules endpoint (its path is the
    // prefix of the preview's, so it is named by the helper, not the path).
    "create_rule",
    "update_rule",
    "delete_rule",
    "rule_query",
    ".rules()",
    // A read is a `POST` or a `GET`; these verbs are never one.
    "Method::PUT",
    "Method::DELETE",
    "Method::PATCH",
    // Rule import and bulk create; any bulk write to Elasticsearch.
    "_bulk",
    "rules/_import",
    // Alert status, tags and assignees; exceptions and lists; cases; saved
    // objects.
    "/api/detection_engine/signals",
    "/api/exception_lists",
    "/api/lists",
    "/api/cases",
    "saved_objects",
    // The actions and alerting APIs: connectors, running or enabling a rule.
    "/api/actions",
    "/api/alerting",
    "_run_soon",
    // Machine learning: starting a datafeed or opening a job.
    "_ml/",
    // Elasticsearch writes.
    "/_doc",
    "/_create",
    "_reindex",
    "_update_by_query",
    "_delete_by_query",
];

/// How long one preview call may run: Kibana's `PREVIEW_TIMEOUT_SECONDS`, 60,
/// for all the invocations of the call (code-verified, RFC 0023 Appendix A.4).
pub const PREVIEW_TIMEOUT: Duration = Duration::from_secs(60);

/// How long the client waits for a preview call: Kibana's own timeout, which it
/// answers `isAborted` after, and a margin for the answer to arrive.
pub const PREVIEW_WAIT: Duration = Duration::from_secs(75);

/// The most rows one replay query holds: Elasticsearch's `max_result_window`,
/// the largest `size` one search takes.
pub const MAX_ROWS: u64 = 10_000;

/// The runs of a window's first preview call: few enough to finish well inside
/// [`PREVIEW_TIMEOUT`], and the sample the next calls are sized from.
pub const FIRST_CALL_INVOCATIONS: u32 = 6;

/// The window one `native` request holds: a UTC day, so daily counts stay
/// whole. The backtester splits it into preview calls itself.
pub const NATIVE_CHUNK: Duration = Duration::from_hours(24);

/// Kibana's default `max_signals` (`scheduling.max_alerts`), the per-run cap of
/// a rule that names none.
const DEFAULT_MAX_SIGNALS: u64 = 100;

/// A rule's `interval` when it names none (Kibana's default).
const DEFAULT_INTERVAL_SECONDS: u64 = 300;

/// The most buckets a count asks Elasticsearch for.
const MAX_BUCKETS: u64 = 10_000;

/// Elastic's backtester is [`Elastic`]'s.
impl Backtester for Elastic {
    fn counts_scope_source(&self) -> bool {
        true
    }

    fn limits(&self) -> Limits {
        Limits {
            max_span: Duration::from_hours(24),
            max_rows: MAX_ROWS,
            native_chunk: Some(NATIVE_CHUNK),
            // Below the cluster's search thread pool, which production shares.
            concurrency: 2,
            per_minute: None,
            request_timeout: PREVIEW_WAIT,
        }
    }

    /// Elasticsearch keeps data per index lifecycle policy, which this
    /// credential is not asked to read. What the rule's sources hold is: the
    /// oldest `@timestamp` of each index pattern, which is where the data
    /// starts, and so where the effective window does.
    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        now: Timestamp,
        sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(data_age(cx, now, sources))
    }

    /// The patterns are the rule's own, asked once for each set of them.
    fn retention_reads_sources(&self) -> bool {
        true
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(rows(cx, request))
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(bins(cx, request))
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(source_events(cx, request))
    }

    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(native(cx, request))
    }

    fn scope<'a>(
        &'a self,
        cx: TenantContext<'a>,
        scope: &'a [String],
    ) -> BoxFuture<'a, Result<Result<Vec<String>, UnsupportedScope>, ConnectorError>> {
        Box::pin(resolve_scope(cx, scope))
    }
}

/// Elastic's alert store is the detection alerts index of the tenant's space.
impl AlertStore for Elastic {
    fn count<'a>(
        &'a self,
        cx: TenantContext<'a>,
        rule_id: &'a str,
        window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<u64, ConnectorError>> {
        Box::pin(real_alerts(cx, rule_id, window))
    }

    fn closures<'a>(
        &'a self,
        cx: TenantContext<'a>,
        rule_id: &'a str,
        window: &'a TimeWindow,
    ) -> BoxFuture<'a, Result<Option<Closures>, ConnectorError>> {
        Box::pin(async move { real_closures(cx, rule_id, window).await.map(Some) })
    }
}

/// The alerts of the rule `rule_id` over `window` that `real_alerts` counts and
/// `real_closures` reads the closing of: the one query, so that both speak of
/// the same alerts. The rule's `rule_id`, the window's half-open `@timestamp`,
/// and no building-block alert (`alerts_search`'s `counted`).
fn alerts_of(rule_id: &str, window: &TimeWindow) -> Value {
    json!({"bool": {
        "filter": [
            {"term": {"kibana.alert.rule.rule_id": rule_id}},
            span_filter(window),
        ],
        "must_not": [{"exists": {"field": "kibana.alert.building_block_type"}}],
    }})
}

/// The alerts Kibana raised for the rule `rule_id` (the UUID a deploy gives it
/// as its `rule_id`) over `window`, counted in `.alerts-security.alerts-<space>`
/// by their `@timestamp`, as the preview's are, without the building-block alerts the
/// preview's count leaves out. Closed and acknowledged alerts count: they were raised. Read with the tenant's `[tenants.backtest]`
/// credential, one `_count`, sent once.
///
/// A `401` is the credential (`Authentication`); a `403`, which a credential
/// without the `read` privilege on the alerts index gets, and an index that does
/// not exist (a space that never raised an alert, or a Kibana that never
/// created it) are the tenant having no alert store this credential can read
/// ([`ConnectorError::Forbidden`], [`ConnectorError::Unsupported`]): the
/// calibration says `no_alert_store`, never a count of 0.
async fn real_alerts(
    cx: TenantContext<'_>,
    rule_id: &str,
    window: &TimeWindow,
) -> Result<u64, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let client = client(cx)?;
    let index = format!(".alerts-security.alerts-{}", client.space);
    let url = client.es(&format!("/{}/_count", seg(&cx.tenant.label, &index)?));
    // The backtest counts no building-block alert (`alerts_search`'s `counted`):
    // the store does not either, so both sides measure the same thing.
    let body = json(json!({"query": alerts_of(rule_id, window)}));
    let answer = client
        .call_for(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&body),
            false,
            None,
            false,
        )
        .await?;
    if answer.status == 404 && is_missing_index(&answer) {
        return Err(unsupported(
            tenant,
            "the tenant has no alerts index for the space, so no alert store to count in",
        ));
    }
    let value = read(&answer, tenant, "alert count")?;
    // A count that lost a shard counted part of the alerts: not a count at all.
    if request_partial(&value) {
        return Err(ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            answer.status,
            format!(
                "Elastic's count of the alerts on {tenant} lost a shard, so its count is not known"
            ),
            None,
        ));
    }
    value
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| unreadable(tenant, "alert count"))
}

/// How the alerts `real_alerts` counts were closed: their number, and the most
/// of them that were closed within one [`CLOSING_SPAN`] (`Closures::bulk_closed`
/// decides what is a bulk close). Read from `kibana.alert.workflow_status` and
/// `kibana.alert.workflow_status_updated_at`, the time of the last change of
/// status, so that of an alert that is `closed` it is the time it was closed.
/// One `_search` with no hits, sent once, with the credential `real_alerts`
/// uses; its failures are `real_alerts`'s.
///
/// The closing times are grouped in two histograms of [`CLOSING_SPAN`]-wide
/// buckets, one aligned on the even half-spans and one shifted by half a span,
/// so that closes are not split by a bucket's end (a run of closes lasting
/// half a span or less lies in one bucket of one of them); the peak is
/// the fullest bucket of either. An alert closed before Kibana 8.12 has no
/// `workflow_status_updated_at` (the field was added to the alert document
/// then), and is in no bucket: a rule closed in bulk on an older Kibana is
/// counted, which the calibration says of a store that cannot show it.
/// **Unverified against a live tenant**: the aggregation's answer shape is
/// the documented one, but no cluster has run it here.
async fn real_closures(
    cx: TenantContext<'_>,
    rule_id: &str,
    window: &TimeWindow,
) -> Result<Closures, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let client = client(cx)?;
    let index = format!(".alerts-security.alerts-{}", client.space);
    let peak_of = |offset: u64| {
        json!({
            "filter": {"term": {"kibana.alert.workflow_status": "closed"}},
            "aggs": {
                "when": {"date_histogram": {
                    "field": "kibana.alert.workflow_status_updated_at",
                    "fixed_interval": format!("{CLOSING_SPAN}s"),
                    "offset": format!("{offset}s"),
                    "min_doc_count": 1,
                }},
                "peak": {"max_bucket": {"buckets_path": "when>_count"}},
            },
        })
    };
    let body = json!({
        "size": 0,
        "track_total_hits": true,
        "query": alerts_of(rule_id, window),
        "aggs": {"even": peak_of(0), "shifted": peak_of(CLOSING_SPAN / 2)},
    });
    let answer = search(&client, cx, &index, "_search", body).await?;
    if answer.status == 404 && is_missing_index(&answer) {
        return Err(unsupported(
            tenant,
            "the tenant has no alerts index for the space, so no alert store to count in",
        ));
    }
    let value = read(&answer, tenant, "alert closures")?;
    if request_partial(&value) {
        return Err(ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            answer.status,
            format!(
                "Elastic's read of the closed alerts on {tenant} lost a shard, so it is not known"
            ),
            None,
        ));
    }
    let alerts = value
        .pointer("/hits/total/value")
        .and_then(Value::as_u64)
        .ok_or_else(|| unreadable(tenant, "alert closures"))?;
    // A histogram with no bucket has no peak: `max_bucket`'s value is `null`.
    let peak = |name: &str| -> Result<u64, ConnectorError> {
        let found = value
            .pointer(&format!("/aggregations/{name}/peak/value"))
            .ok_or_else(|| unreadable(tenant, "alert closures"))?;
        match found {
            Value::Null => Ok(0),
            // The value is a double holding a whole count.
            // A whole number prints without a point, so a negative or a
            // fractional value (or text) is not a count and does not parse.
            other => other
                .as_f64()
                .and_then(|count| count.to_string().parse::<u64>().ok())
                .ok_or_else(|| unreadable(tenant, "alert closures")),
        }
    };
    Ok(Closures {
        alerts,
        peak: peak("even")?.max(peak("shifted")?),
    })
}

/// The index patterns a replay reads for `scope`: the patterns the block names
/// as they are, and for a rule on a data view (the marker,
/// [`DATA_VIEW_SCOPE_PREFIX`]) the view's `title`, which is its index pattern,
/// read with the same `GET` `validate --live` sends. **Unverified for exotic
/// views**: that the title is the whole of what a view reads (a view of an
/// alias, a cross-cluster pattern, one whose indices Kibana filters).
///
/// A view with runtime fields cannot be replayed by a plain search, and a view
/// that is refused (`403` or `404`, which a read-only credential may get) or is
/// not a view is not known: both are [`UnsupportedScope`], so that a read-only
/// credential does not fail the gate. A `401`, a credential that is not set, a
/// tenant that cannot be reached and a cancelled run are the tenant's, and a
/// rate limit, a gateway answer, a server error and no answer in time did not
/// answer: they are errors the executor maps as it maps a search's (the quota,
/// a timeout). The read is sent once: the transport does not resend it.
async fn resolve_scope(
    cx: TenantContext<'_>,
    scope: &[String],
) -> Result<Result<Vec<String>, UnsupportedScope>, ConnectorError> {
    let Some(view) = scope
        .iter()
        .find_map(|entry| entry.strip_prefix(DATA_VIEW_SCOPE_PREFIX))
    else {
        return Ok(Ok(scope.to_vec()));
    };
    let client = client(cx)?;
    // Sent once (`data_view_once`): a resend would not pass the executor's
    // pacer. Any failure to get an answer is the tenant's or the read's as for
    // a search (a cancelled run, a credential, a timeout), which the executor
    // maps.
    let answer = client.data_view_once(cx, view).await?;
    match answer.status {
        200 => {}
        // A key that is wrong or revoked is a credential, as for every other
        // read: not an unsupported rule.
        401 => {
            return Err(ConnectorError::authentication(
                PLATFORM,
                &cx.tenant.label.tenant,
                Some(401),
                format!(
                    "Elastic refused the credential for the data view read on {} (HTTP 401)",
                    cx.tenant.label.tenant
                ),
            ));
        }
        // A read-only credential Kibana does not let see the view (403), or a
        // view that is not there (404), is a rule this replay cannot read the
        // indices of.
        403 | 404 => return Ok(Err(UnsupportedScope::DataViewUnreadable)),
        // A rate limit, a gateway, a server error: the read did not answer,
        // which is not a verdict on the rule. The executor maps the class as it
        // does for a search (a 429 is the quota, a gateway answer a timeout).
        status if is_inconclusive(status) => {
            return Err(ConnectorError::inconclusive(
                PLATFORM,
                &cx.tenant.label.tenant,
                status,
                format!(
                    "Elastic answered the data view read on {} with HTTP {status}",
                    cx.tenant.label.tenant
                ),
                None,
            ));
        }
        _ => return Ok(Err(UnsupportedScope::DataViewUnreadable)),
    }
    let Ok(body) = serde_json::from_slice::<Value>(&answer.body) else {
        return Ok(Err(UnsupportedScope::DataViewUnreadable));
    };
    // Kibana answers `{"data_view": {...}}`; accept the view itself too.
    let data = body
        .get("data_view")
        .filter(|data| data.is_object())
        .unwrap_or(&body);
    let runtime_fields = data
        .get("runtimeFieldMap")
        .and_then(Value::as_object)
        .is_some_and(|fields| !fields.is_empty());
    if runtime_fields {
        return Ok(Err(UnsupportedScope::DataViewRuntimeFields));
    }
    let patterns: Vec<String> = data
        .get("title")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|pattern| !pattern.is_empty())
        .map(str::to_owned)
        .collect();
    if patterns.is_empty() {
        return Ok(Err(UnsupportedScope::DataViewUnreadable));
    }
    Ok(Ok(patterns))
}

// ---- where the data starts ----

/// The hour the age of the data is rounded up to, so that two runs of one day
/// agree on where the data starts.
const AGE_STEP_SECS: u64 = 3600;

/// How far back the search for where the data starts looks, as Graylog's does
/// (`OLDEST_HORIZON`): the longest window is 90 days, so data older than this
/// adds nothing, and the search stays cheap on an index that holds years.
const START_HORIZON: Duration = Duration::from_hours(91 * 24);

/// A hit's `@timestamp`: the `fields` the search asked for (the date as
/// Elasticsearch formats it), else the `_source`, as text or as epoch
/// milliseconds.
fn hit_time(hit: &Value) -> Option<Timestamp> {
    let value = hit
        .pointer("/fields/@timestamp/0")
        .or_else(|| {
            hit.get("fields")
                .and_then(|fields| fields.get("@timestamp"))
        })
        .filter(|value| !value.is_array())
        .or_else(|| {
            hit.get("_source")
                .and_then(|source| field(source, "@timestamp"))
        })?;
    match value {
        Value::String(text) => text.parse().ok(),
        Value::Number(millis) => Timestamp::from_millisecond(millis.as_i64()?).ok(),
        _ => None,
    }
}

/// How far back the data of `sources` starts: the oldest `@timestamp` of each
/// index pattern within [`START_HORIZON`] (a size-1 search sorted ascending),
/// the youngest of those starts winning, rounded up to the hour. A rule that
/// names no source reads the tenant's `index` list; a data view is its index
/// pattern. `None`, the retention unknown (`retention_unknown`, and the rule
/// is measured all the same), when no pattern holds an event, none can be
/// named, a start is in the future, or a search is refused, cut, partial or
/// unreadable.
///
/// # Errors
///
/// What stops the whole run: no answer at all (the tenant is unreachable), or a
/// cancel.
async fn data_age(
    cx: TenantContext<'_>,
    now: Timestamp,
    sources: &[String],
) -> Result<Option<Duration>, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let named: Vec<String> = if sources.is_empty() {
        cx.tenant.list("index").to_vec()
    } else {
        sources.to_vec()
    };
    if named.is_empty() {
        return Ok(None);
    }
    let Ok(patterns) = resolve_scope(cx, &named).await? else {
        return Ok(None);
    };
    let client = client(cx)?;
    let horizon = now.checked_sub(START_HORIZON).unwrap_or(now);
    let mut starts = Vec::new();
    for pattern in &patterns {
        // A pattern that matches nothing is not an error here: it holds no data.
        let answer = search(
            &client,
            cx,
            pattern,
            "_search?ignore_unavailable=true&allow_no_indices=true",
            json!({
                "size": 1,
                "track_total_hits": false,
                "_source": ["@timestamp"],
                "fields": [{"field": "@timestamp", "format": "strict_date_optional_time"}],
                "sort": [{"@timestamp": {"order": "asc", "unmapped_type": "date"}}],
                "query": {"range": {"@timestamp": {
                    "gte": utc_z(horizon),
                    "lte": utc_z(now),
                    "format": "strict_date_optional_time",
                }}},
            }),
        )
        .await?;
        // A credential the tenant does not accept is the tenant's, not this
        // search's: it halts the tenant at once, as every other request does.
        // A refused (403), partial or unreadable answer says nothing of where
        // the data starts: the retention is unknown, never a guess from the others.
        let value = match read(&answer, tenant, "data start") {
            Ok(value) => value,
            Err(error @ ConnectorError::Authentication { .. }) => return Err(error),
            Err(_) => return Ok(None),
        };
        if request_partial(&value) {
            return Ok(None);
        }
        let Some(hits) = value.pointer("/hits/hits").and_then(Value::as_array) else {
            return Ok(None);
        };
        if let Some(hit) = hits.first() {
            let Some(start) = hit_time(hit).filter(|start| *start <= now) else {
                return Ok(None);
            };
            starts.push(start);
        }
    }
    // The data of the rule starts where the youngest pattern's does.
    let Some(start) = starts.into_iter().max() else {
        return Ok(None);
    };
    let age = u64::try_from(now.duration_since(start).as_secs()).unwrap_or(0);
    Ok(Some(Duration::from_secs(
        age.div_ceil(AGE_STEP_SECS).saturating_mul(AGE_STEP_SECS),
    )))
}

// ---- chunks ----

/// How many invocations fit in one preview call, from a call that ran
/// `invocations` of them in `measured`: as many as [`PREVIEW_TIMEOUT`] allows at
/// that pace, at least one. A call that took no measurable time says nothing,
/// so it keeps its count.
#[must_use]
pub fn invocations_per_call(invocations: u32, measured: Duration) -> u32 {
    if measured.is_zero() {
        return invocations.max(1);
    }
    let fits = PREVIEW_TIMEOUT.as_nanos() * u128::from(invocations) / measured.as_nanos();
    u32::try_from(fits).unwrap_or(u32::MAX).max(1)
}

/// How many preview calls `total` invocations take at `per_call` each.
#[must_use]
pub fn calls_needed(total: u32, per_call: u32) -> u32 {
    total.div_ceil(per_call.max(1))
}

/// A rule's `interval` in seconds: Kibana's 5 minutes when it names none or
/// names one that is not a duration (zero included: Elastic's duration
/// refuses it where zero is not allowed).
fn interval_seconds(compiled: &Json) -> u64 {
    compiled
        .get("interval")
        .and_then(Json::as_str)
        .and_then(|text| opentide_compile::duration::elastic_seconds(text, false).ok())
        .and_then(|seconds| u64::try_from(seconds).ok())
        .unwrap_or(DEFAULT_INTERVAL_SECONDS)
}

/// The runs a window holds at the rule's `interval`: at least one.
fn runs_in(compiled: &Json, window: &TimeWindow) -> u64 {
    let length = u64::try_from(window.seconds()).unwrap_or(1);
    length.div_ceil(interval_seconds(compiled)).max(1)
}

/// Whether the rule is a machine learning rule.
fn is_machine_learning(compiled: &Json) -> bool {
    compiled.get("type").and_then(Json::as_str) == Some("machine_learning")
}

/// Whether the rule is a building block, which an alert budget does not count.
fn is_building_block(compiled: &Json) -> bool {
    compiled
        .get("building_block_type")
        .is_some_and(Json::is_filled)
}

/// The rule's per-run cap.
fn max_signals(compiled: &Json) -> u64 {
    compiled
        .get("max_signals")
        .and_then(Json::as_i64)
        .and_then(|cap| u64::try_from(cap).ok())
        .filter(|cap| *cap > 0)
        .unwrap_or(DEFAULT_MAX_SIGNALS)
}

// ---- failures ----

/// What went wrong with an answer, in fixed words: the class and the status,
/// never the tenant's text.
fn failure(tenant: &str, what: &str, status: u16) -> ConnectorError {
    match status {
        // A credential the tenant does not accept: nothing falls back from it.
        401 => ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!("Elastic refused the credential for the {what} on {tenant} (HTTP {status})"),
        ),
        // A credential it knows but that may not do this: a plan that needs less
        // can still measure the rule (spec 1.9).
        403 => ConnectorError::forbidden(
            PLATFORM,
            tenant,
            format!("Elastic refused the credential for the {what} on {tenant} (HTTP {status})"),
        ),
        status if is_inconclusive(status) => ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Elastic answered the {what} on {tenant} with HTTP {status}"),
            None,
        ),
        status => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Elastic refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// How many characters of what Elastic said a refusal quotes.
const QUOTE_CHARS: usize = 300;

/// What a refusal of a native call says besides its class: the request
/// refused (method and path, the Kibana space's prefix included; never the
/// host, a query string or a credential), the status it was answered with and
/// a bounded excerpt of what Elastic said, with the credentials masked. The
/// words are the tenant's, so they reach a result only for `query_rejected`,
/// where the next run has to name the refused call (#3877).
struct Refusal<'a> {
    client: &'a Client,
    answer: &'a Answer,
    tenant: &'a str,
    what: &'a str,
    /// `POST /s/soc/api/detection_engine/rules/preview`.
    request: String,
}

impl<'a> Refusal<'a> {
    /// The refusal of the `POST` to *url* that *answer* answered.
    fn new(
        client: &'a Client,
        answer: &'a Answer,
        tenant: &'a str,
        what: &'a str,
        url: &str,
    ) -> Self {
        let path = url::Url::parse(url)
            .map(|url| url.path().to_owned())
            .unwrap_or_default();
        Self {
            client,
            answer,
            tenant,
            what,
            request: format!("POST {path}"),
        }
    }

    /// `error` as it is, unless it is a refusal: then that refusal with the
    /// request, the status and what Elastic answered.
    fn of(&self, error: ConnectorError) -> ConnectorError {
        if !matches!(error, ConnectorError::Refused { .. }) {
            return error;
        }
        let (tenant, what) = (self.tenant, self.what);
        let said = format!("{} answered HTTP {}", self.request, self.answer.status);
        let message = if self.answer.status == 200 {
            format!(
                "Elastic answered the {what} on {tenant} with a body that cannot be read: {said}"
            )
        } else {
            format!("Elastic refused the {what} on {tenant}: {said}")
        };
        self.refused(message, &self.answer.text())
    }

    /// The preview ran and said, in its log, that the rule failed.
    fn log_error(&self, errors: &[String]) -> ConnectorError {
        let tenant = self.tenant;
        let message = format!(
            "Elastic reported an error running the rule preview on {tenant}: {} answered HTTP {}",
            self.request, self.answer.status
        );
        self.refused(message, &errors.join("; "))
    }

    fn refused(&self, message: String, said: &str) -> ConnectorError {
        ConnectorError::refused(
            PLATFORM,
            self.tenant,
            Some(self.answer.status),
            message,
            self.quote(said),
        )
    }

    /// *said* on one line, masked, cut at [`QUOTE_CHARS`] characters; `None`
    /// when it says nothing.
    fn quote(&self, said: &str) -> Option<String> {
        let masked = self.client.quotable(self.answer, said);
        let line = masked.split_whitespace().collect::<Vec<_>>().join(" ");
        let mut chars = line.chars();
        let head: String = chars.by_ref().take(QUOTE_CHARS).collect();
        if head.is_empty() {
            None
        } else if chars.next().is_some() {
            Some(format!("{head}…"))
        } else {
            Some(head)
        }
    }
}

/// What a refused native Elastic call says: the request, the status and the
/// excerpt of Elastic's answer, as the refusal made them. `None` for any other
/// error, which says nothing of Elastic's words.
#[must_use]
pub fn refused_call(error: &ConnectorError) -> Option<String> {
    match error {
        ConnectorError::Refused { platform, .. } if platform == PLATFORM => Some(error.text()),
        _ => None,
    }
}

/// A refusal of the backtester's own, in fixed words.
fn unsupported(tenant: &str, message: &str) -> ConnectorError {
    ConnectorError::unsupported(PLATFORM, tenant, format!("{message} (elastic '{tenant}')"))
}

/// An answer that is not the shape its API has.
fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Elastic answered the {what} on {tenant} with a body that cannot be read"),
        None,
    )
}

/// The answer's JSON, or the failure its status is.
fn read(answer: &Answer, tenant: &str, what: &str) -> Result<Value, ConnectorError> {
    if answer.status != 200 {
        return Err(failure(tenant, what, answer.status));
    }
    serde_json::from_slice(&answer.body).map_err(|_| unreadable(tenant, what))
}

fn json(value: Value) -> Json {
    serde_json::from_value(value).unwrap_or(Json::Null)
}

/// `a.b.c` of an Elasticsearch `_source`: as one flat key (alert documents
/// are written so) or as nested objects.
fn field<'v>(source: &'v Value, path: &str) -> Option<&'v Value> {
    if let Some(flat) = source.get(path) {
        return Some(flat);
    }
    path.split('.')
        .try_fold(source, |value, key| value.get(key))
}

/// A field's value as the text a group key holds: strings as they are, other
/// scalars as written, the first of an array.
fn text(value: Option<&Value>) -> String {
    match value {
        Some(Value::String(text)) => text.clone(),
        Some(Value::Array(items)) => text(items.first()),
        Some(Value::Null) | None => String::new(),
        Some(other) => other.to_string(),
    }
}

fn parse_time(value: Option<&Value>) -> Option<Timestamp> {
    value?.as_str()?.parse().ok()
}

// ---- native ----

/// `start` plus `seconds`.
fn after(start: Timestamp, seconds: u64, tenant: &str) -> Result<Timestamp, ConnectorError> {
    i64::try_from(seconds)
        .ok()
        .and_then(|seconds| {
            start
                .checked_add(jiff::SignedDuration::from_secs(seconds))
                .ok()
        })
        .ok_or_else(|| unsupported(tenant, "the window is beyond the dates Elastic reads"))
}

// unproved(pending #5281)
async fn native(
    cx: TenantContext<'_>,
    request: &NativeRequest,
) -> Result<NativeAlerts, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    if is_machine_learning(&request.compiled) {
        return Err(unsupported(
            tenant,
            "a machine_learning rule is not previewed: its backtest is unsupported",
        ));
    }
    if is_building_block(&request.compiled) {
        return Ok(NativeAlerts::default());
    }
    let client = client(cx)?;
    let window = request.window;
    let interval = interval_seconds(&request.compiled);
    let total = runs_in(&request.compiled, &window);
    let cap = max_signals(&request.compiled);
    let mut out = NativeAlerts {
        state_resets: state_resets(request.invocation, &window),
        ..NativeAlerts::default()
    };
    let mut done = 0_u64;
    let mut size = u64::from(FIRST_CALL_INVOCATIONS);
    while done < total {
        let take = size.min(total - done).max(1);
        // The call's runs are `done ..= done + take - 1` of the window's grid.
        let last_run = after(window.start, interval * (done + take - 1), tenant)?;
        let from = after(window.start, interval * done, tenant)?;
        let to = after(window.start, interval * (done + take), tenant)?.min(window.end);
        let answer = client
            .preview_rule(
                cx,
                &request.compiled,
                i64::try_from(take).unwrap_or(i64::MAX),
                &utc_ms(last_run),
                Some(PREVIEW_WAIT),
            )
            .await?;
        let elapsed = answer.elapsed;
        let refusal = Refusal::new(
            &client,
            &answer,
            tenant,
            "rule preview",
            &client.preview_url(),
        );
        let preview = read(&answer, tenant, "rule preview").map_err(|error| refusal.of(error))?;
        let found = scan_logs(&preview);
        out.slowest_run = out.slowest_run.max(found.slowest_run);
        if let Some(error) = found.error(tenant, &refusal) {
            return Err(error);
        }
        let Some(id) = preview
            .get("previewId")
            .and_then(Value::as_str)
            .filter(|id| !id.is_empty())
        else {
            return Err(refusal.of(unreadable(tenant, "rule preview")));
        };
        let read = read_alerts(
            &client,
            cx,
            id,
            cap,
            &TimeWindow {
                start: from,
                end: to,
            },
        )
        .await?;
        if done > 0 {
            out.state_resets.push(from);
        }
        out.counted.extend(read.days);
        out.truncated |= read.truncated || found.max_alerts;
        if preview.get("isAborted").and_then(Value::as_bool) == Some(true) {
            out.aborted = true;
            break;
        }
        done += take;
        size = u64::from(invocations_per_call(
            u32::try_from(take).unwrap_or(u32::MAX),
            elapsed,
        ));
    }
    Ok(out)
}

/// Where a chunk began without the suppression state of the one before: its
/// start, for every chunk but the first.
fn state_resets(invocation: Invocation, window: &TimeWindow) -> Vec<Timestamp> {
    if invocation.chunk == 0 {
        Vec::new()
    } else {
        vec![window.start]
    }
}

/// What a preview's `logs` say, all of them. A rule error's text is kept for
/// [`Refusal::log_error`] to quote; nothing else is.
#[derive(Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "four independent findings of one scan, read together"
)]
struct Logs {
    /// An error says the credential cannot write the preview index.
    privilege: bool,
    /// Any other error.
    rule: bool,
    /// The text of those other errors, in the order the logs gave them.
    rule_errors: Vec<String>,
    /// Kibana's "maximum alert limit" warning.
    max_alerts: bool,
    /// Any other warning: an index pattern that matches nothing, a shard
    /// failure, a job that is not started.
    other_warning: bool,
    /// The longest `duration` of a run.
    slowest_run: Option<Duration>,
}

impl Logs {
    /// The failure the logs are, in fixed words: errors first, then a warning
    /// that makes the count a lower bound this type cannot say.
    fn error(&self, tenant: &str, refusal: &Refusal<'_>) -> Option<ConnectorError> {
        if self.privilege {
            return Some(ConnectorError::forbidden(
                PLATFORM,
                tenant,
                format!(
                    "Elastic's rule preview on {tenant} needs `read` on the preview indices \
                     `.preview.alerts-security.alerts-{space}` and \
                     `.internal.preview.alerts-security.alerts-{space}-*`, and `create_index` \
                     and `write` on the first, which the credential lacks",
                    space = refusal.client.space
                ),
            ));
        }
        if self.rule {
            return Some(refusal.log_error(&self.rule_errors));
        }
        self.other_warning.then(|| {
            ConnectorError::inconclusive(
                PLATFORM,
                tenant,
                200,
                format!(
                    "Elastic's rule preview on {tenant} reported warnings, so its count may be \
                     incomplete"
                ),
                None,
            )
        })
    }
}

/// Whether a log error says the credential lacks a privilege on the preview
/// indices. Kibana's log carries no error code, so this reads the text: it
/// must say it is a security failure (`security_exception`, `unauthorized`) or
/// that privileges are missing (Kibana's own `Missing "read" privileges for
/// the ".preview.alerts-security.alerts" or ".internal.preview.alerts-security.alerts"
/// indices`, which it answers with `200` before the preview runs), and name the
/// preview index. A rule error that only mentions the index, or only a
/// privilege, is a rule error.
fn is_privilege_error(text: &str) -> bool {
    let text = text.to_lowercase();
    let security = text.contains("security_exception")
        || text.contains("unauthorized")
        || (text.contains("missing") && text.contains("privilege"));
    security && (text.contains(".preview.alerts") || text.contains("preview-index"))
}

/// Whether a warning is Kibana's "reached the maximum alert limit".
pub(crate) fn is_max_alerts_warning(text: &str) -> bool {
    let text = text.to_lowercase();
    text.contains("maximum alert limit") || text.contains("max_signals")
}

/// Every error and warning of every log of a preview, classed; the text is
/// dropped.
// unproved(pending #5281)
fn scan_logs(preview: &Value) -> Logs {
    let mut found = Logs::default();
    let logs = preview
        .get("logs")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    for log in logs {
        found.slowest_run = found.slowest_run.max(run_time::elastic_preview(log));
        let list = |key: &str| {
            log.get(key)
                .and_then(Value::as_array)
                .map_or(&[][..], Vec::as_slice)
        };
        for error in list("errors") {
            let text = error.as_str().unwrap_or_default();
            if is_privilege_error(text) {
                found.privilege = true;
            } else {
                found.rule = true;
                found.rule_errors.push(text.to_owned());
            }
        }
        for warning in list("warnings") {
            match warning.as_str() {
                Some(text) if text.trim().is_empty() => {}
                Some(text) if is_max_alerts_warning(text) => found.max_alerts = true,
                _ => found.other_warning = true,
            }
        }
    }
    found
}

/// The alerts of a preview, as counted.
struct Read {
    /// Per UTC day, the alerts that are not building blocks.
    days: Vec<DayCount>,
    /// Some run reached the rule's per-run cap.
    truncated: bool,
}

/// The execution a run's alert belongs to, for an alert that names none: they
/// share one, so a false `truncated` at the cap and never a missed one.
const NO_EXECUTION: &str = "(none)";

/// The alerts of preview `id` raised in `span` (`[start, end)`), counted per
/// UTC day by Elasticsearch, from the preview index.
///
/// One search, no documents (`size: 0`): a `date_histogram` on `@timestamp`
/// (`calendar_interval: day`, `time_zone: UTC`) whose `counted` filter leaves
/// building-block alerts out, and a `terms` aggregation of one bucket on the
/// execution id, whose count is the busiest run's: building blocks count
/// toward a run's cap (as Kibana's `max_signals` counts them), so it is not
/// filtered. A count has no document cap, so a noisy preview is counted
/// complete; only a run at the cap is a lower bound.
async fn read_alerts(
    client: &Client,
    cx: TenantContext<'_>,
    id: &str,
    per_run_cap: u64,
    span: &TimeWindow,
) -> Result<Read, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let index = format!(".preview.alerts-security.alerts-{}", client.space);
    let url = client.es(&format!("/{}/_search", seg(&cx.tenant.label, &index)?));
    let body = json(alerts_search(id, span));
    let answer = client
        .call_for(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&body),
            false,
            None,
            false,
        )
        .await?;
    // A preview that raised nothing, on a Kibana that never raised an alert,
    // has no index: no alerts.
    if answer.status == 404 && is_missing_index(&answer) {
        return Ok(Read {
            days: Vec::new(),
            truncated: false,
        });
    }
    let refusal = Refusal::new(client, &answer, tenant, "preview alerts", &url);
    let value = read(&answer, tenant, "preview alerts").map_err(|error| refusal.of(error))?;
    // A search that timed out or lost a shard or a remote cluster counted part
    // of the alerts: not a count at all, and `NativeAlerts` has no `partial`.
    if request_partial(&value) {
        return Err(ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            answer.status,
            format!(
                "Elastic's search of the preview alerts on {tenant} timed out or lost a shard, \
                 so its count is not known"
            ),
            None,
        ));
    }
    count(&value, per_run_cap, tenant).map_err(|error| refusal.of(error))
}

/// The body of the preview alerts' search: see [`read_alerts`].
fn alerts_search(id: &str, span: &TimeWindow) -> Value {
    json!({
        "size": 0,
        "track_total_hits": false,
        "query": {"bool": {"filter": [
            {"term": {"kibana.alert.rule.uuid": id}},
            span_filter(span),
        ]}},
        "aggs": {
            "days": {
                "date_histogram": {
                    "field": "@timestamp",
                    "calendar_interval": "day",
                    "time_zone": "UTC",
                },
                "aggs": {"counted": {"filter": {"bool": {"must_not": [
                    {"exists": {"field": "kibana.alert.building_block_type"}},
                ]}}}},
            },
            "busiest_run": {"terms": {
                "field": "kibana.alert.rule.execution.uuid",
                "size": 1,
                // every shard reports its 1,000 busiest runs, not only its
                // first: the busiest run's count is exact on one shard, and on
                // several while a call has fewer alert-raising runs than that
                "shard_size": 1000,
                "missing": NO_EXECUTION,
            }},
        },
    })
}

/// Whether a `404` is the missing preview index (a `index_not_found_exception`).
fn is_missing_index(answer: &Answer) -> bool {
    serde_json::from_slice::<Value>(&answer.body)
        .ok()
        .and_then(|body| {
            body.pointer("/error/type")
                .and_then(Value::as_str)
                .map(|kind| kind == "index_not_found_exception")
        })
        .unwrap_or(false)
}

/// The days and the busiest run of `answer`: a bucket with no readable day or
/// count is an error, never a dropped day; a day with none is `0`.
fn count(answer: &Value, per_run_cap: u64, tenant: &str) -> Result<Read, ConnectorError> {
    let unreadable = || unreadable(tenant, "preview alerts");
    let buckets = |name: &str| {
        answer
            .pointer(&format!("/aggregations/{name}/buckets"))
            .and_then(Value::as_array)
            .ok_or_else(unreadable)
    };
    let mut days = Vec::new();
    for bucket in buckets("days")? {
        let day = bucket
            .get("key")
            .and_then(Value::as_i64)
            .and_then(|millis| Timestamp::from_millisecond(millis).ok())
            .ok_or_else(unreadable)?;
        let alerts = bucket
            .pointer("/counted/doc_count")
            .and_then(Value::as_u64)
            .ok_or_else(unreadable)?;
        days.push(DayCount { day, alerts });
    }
    // `size: 1`, most documents first: the one bucket is the busiest run's.
    let busiest = buckets("busiest_run")?
        .first()
        .map_or(Some(0), |bucket| {
            bucket.get("doc_count").and_then(Value::as_u64)
        })
        .ok_or_else(unreadable)?;
    Ok(Read {
        days,
        // A run at the cap is complete unless Kibana says it stopped there (its
        // "maximum alert limit" warning, which `native` reads): exactly the cap's
        // worth of matches raise exactly that many alerts and warn of nothing.
        truncated: busiest > per_run_cap,
    })
}

// ---- the replay: what it reads ----

/// What a replay reads, as one comma-separated target: the index patterns the
/// rule's block names (`scope`, as deploy sends them), else the tenant's
/// `index` list, as deploy falls back.
fn indices(
    cx: TenantContext<'_>,
    tenant: &str,
    scope: &[String],
) -> Result<String, ConnectorError> {
    if scope
        .iter()
        .any(|entry| entry.starts_with(DATA_VIEW_SCOPE_PREFIX))
    {
        // A guard, not the path: the executor resolves the marker first
        // (`resolve_scope`), so a request that still carries it was sent
        // without that step, and fails closed.
        return Err(unsupported(
            tenant,
            "the rule reads a data view, whose indices are Kibana's and cannot be read, so it \
             cannot be replayed",
        ));
    }
    if !scope.is_empty() {
        return Ok(scope.join(","));
    }
    let list = cx.tenant.list("index");
    if list.is_empty() {
        return Err(unsupported(
            tenant,
            "the tenant sets no `index`, so a replay has nothing to read",
        ));
    }
    Ok(list.join(","))
}

/// `@timestamp` in `[start, end)`.
fn span_filter(span: &TimeWindow) -> Value {
    json!({"range": {"@timestamp": {
        "gte": utc_z(span.start),
        "lt": utc_z(span.end),
        "format": "strict_date_optional_time",
    }}})
}

/// A search over `indices`.
async fn search(
    client: &Client,
    cx: TenantContext<'_>,
    indices: &str,
    endpoint: &str,
    body: Value,
) -> Result<Answer, ConnectorError> {
    let url = client.es(&format!("/{}/{endpoint}", seg(&cx.tenant.label, indices)?));
    client
        .call_for(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&json(body)),
            false,
            None,
            false,
        )
        .await
}

/// `/_query`, with `filter` on the documents it reads.
async fn esql(
    client: &Client,
    cx: TenantContext<'_>,
    query: &str,
    span: &TimeWindow,
) -> Result<Answer, ConnectorError> {
    client
        .call_for(
            cx,
            crate::transport::Method::POST,
            &client.es("/_query"),
            Some(&json(json!({"query": query, "filter": span_filter(span)}))),
            false,
            None,
            false,
        )
        .await
}

/// The language is one a replay reads, or why not.
fn replayable(tenant: &str, language: LanguageId, eql: bool) -> Result<(), ConnectorError> {
    match language {
        LanguageId::Lucene | LanguageId::Esql => Ok(()),
        LanguageId::Eql if eql => Ok(()),
        LanguageId::Kuery => Err(unsupported(
            tenant,
            "Kibana KQL runs only inside Kibana: only a rule preview measures it",
        )),
        _ => Err(unsupported(
            tenant,
            "this query language has no replay on Elasticsearch",
        )),
    }
}

/// Elastic's rules read `@timestamp`: the event's clock.
fn event_clock(tenant: &str, clock: Clock) -> Result<(), ConnectorError> {
    match clock {
        Clock::Event => Ok(()),
        Clock::Ingest => Err(unsupported(
            tenant,
            "Elastic rules read `@timestamp`, not the ingest time",
        )),
    }
}

// unproved(pending #5281)
async fn rows(cx: TenantContext<'_>, request: &RowsRequest) -> Result<Rows, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    event_clock(tenant, request.clock)?;
    replayable(tenant, request.language, true)?;
    let client = client(cx)?;
    let limit = usize::try_from(MAX_ROWS).unwrap_or(usize::MAX);
    if request.language == LanguageId::Esql {
        let query = crate::elastic::esql_with_limit(&request.text, limit);
        let answer = esql(&client, cx, &query, &request.span).await?;
        return esql_rows(
            &read(&answer, tenant, "ES|QL replay")?,
            request,
            limit,
            tenant,
        );
    }
    let indices = indices(cx, tenant, &request.scope)?;
    let mut source = vec!["@timestamp".to_owned()];
    source.extend(request.columns.iter().cloned());
    if request.language == LanguageId::Eql {
        // `size` may not pass Elasticsearch's `max_result_window` (`limit`
        // itself), and the field list is `fields`: a live cluster answered
        // `400` (`unknown field [fetch_fields]`) to every EQL replay.
        let body = json!({
            "query": request.text,
            "filter": span_filter(&request.span),
            "size": limit,
            "fields": source,
        });
        let answer = search(&client, cx, &indices, "_eql/search", body).await?;
        let value = read(&answer, tenant, "EQL replay")?;
        if value.pointer("/hits/sequences").is_some() {
            return Err(unsupported(
                tenant,
                "an EQL sequence is replayed by a rule preview only",
            ));
        }
        let hits = value
            .pointer("/hits/events")
            .and_then(Value::as_array)
            .ok_or_else(|| unreadable(tenant, "EQL replay"))?;
        // An EQL total is the events it returned, so a full answer is the
        // only sign of a cut one: a count at the cap is a lower bound.
        let mut rows = observations(hits, request, limit, tenant, request_partial(&value))?;
        rows.truncated |= hits.len() >= limit;
        rows.run_time = run_time::elastic(&value);
        return Ok(rows);
    }
    // `size` may not pass Elasticsearch's `max_result_window` (10,000, `limit`
    // itself): one more row to tell a full answer from a cut one is a `400`
    // for every replay. The total, counted up to `limit + 1`, tells it.
    let body = json!({
        "size": limit,
        "track_total_hits": limit + 1,
        "_source": source,
        "query": {"bool": {"filter": [
            span_filter(&request.span),
            {"query_string": {"query": request.text, "analyze_wildcard": true}},
        ]}},
        "sort": [{"@timestamp": "asc"}],
    });
    let answer = search(&client, cx, &indices, "_search", body).await?;
    let value = read(&answer, tenant, "Lucene replay")?;
    let hits = value
        .pointer("/hits/hits")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "Lucene replay"))?;
    let mut rows = observations(hits, request, limit, tenant, request_partial(&value))?;
    rows.run_time = run_time::elastic(&value);
    let total = value.pointer("/hits/total/value").and_then(Value::as_u64);
    rows.truncated |= total.is_some_and(|total| total > u64::try_from(limit).unwrap_or(u64::MAX));
    Ok(rows)
}

/// Whether a search answered with part of its shards or timed out.
fn request_partial(value: &Value) -> bool {
    !crate::completeness::elastic(value).is_complete()
}

/// The rows of `hits`, at most `limit`.
// unproved(pending #5281)
fn observations(
    hits: &[Value],
    request: &RowsRequest,
    limit: usize,
    tenant: &str,
    partial: bool,
) -> Result<Rows, ConnectorError> {
    let mut observations = Vec::new();
    for hit in hits.iter().take(limit) {
        let source = hit
            .get("_source")
            .or_else(|| hit.get("fields"))
            .unwrap_or(&Value::Null);
        let Some(at) = parse_time(field(source, "@timestamp")) else {
            return Err(unreadable(tenant, "replay"));
        };
        let mut row = Observation::new(at).with_group(
            request
                .columns
                .iter()
                .map(|column| text(field(source, column))),
        );
        row.id = hit.get("_id").and_then(Value::as_str).map(str::to_owned);
        observations.push(row);
    }
    Ok(Rows {
        observations,
        truncated: hits.len() > limit,
        partial,
        run_time: None,
    })
}

/// Why an ES|QL query whose `@timestamp` is gone cannot be replayed: its rows
/// have no time, and a count has nothing to bucket.
const NO_ES_QL_TIME: &str = "the ES|QL query does not keep `@timestamp`, so its rows have no time";

/// The rows of an ES|QL answer: `columns` and `values`.
// unproved(pending #5281)
fn esql_rows(
    value: &Value,
    request: &RowsRequest,
    limit: usize,
    tenant: &str,
) -> Result<Rows, ConnectorError> {
    let names: Vec<&str> = value
        .get("columns")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "ES|QL replay"))?
        .iter()
        .map(|column| column.get("name").and_then(Value::as_str).unwrap_or(""))
        .collect();
    let values = value
        .get("values")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "ES|QL replay"))?;
    let position = |name: &str| names.iter().position(|column| *column == name);
    let Some(time) = position("@timestamp") else {
        return Err(unsupported(tenant, NO_ES_QL_TIME));
    };
    let id = position("_id");
    let columns: Vec<Option<usize>> = request.columns.iter().map(|c| position(c)).collect();
    let mut observations = Vec::new();
    for row in values.iter().take(limit) {
        let cells = row
            .as_array()
            .ok_or_else(|| unreadable(tenant, "ES|QL replay"))?;
        let Some(at) = parse_time(cells.get(time)) else {
            return Err(unreadable(tenant, "ES|QL replay"));
        };
        let mut observation = Observation::new(at).with_group(
            columns
                .iter()
                .map(|column| text(column.and_then(|index| cells.get(index)))),
        );
        // Only a query that keeps `_id` (`METADATA _id`) can be deduplicated by
        // document: without it the rows are all different documents.
        observation.id = id
            .and_then(|index| cells.get(index))
            .and_then(Value::as_str)
            .map(str::to_owned);
        observations.push(observation);
    }
    Ok(Rows {
        observations,
        truncated: values.len() > limit,
        partial: request_partial(value),
        run_time: run_time::elastic(value),
    })
}

// ---- bins ----

async fn bins(cx: TenantContext<'_>, request: &BinsRequest) -> Result<Bins, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    event_clock(tenant, request.clock)?;
    replayable(tenant, request.language, false)?;
    let width = request.bin.as_secs();
    if width == 0 || request.bin.subsec_nanos() != 0 {
        return Err(unsupported(tenant, "a bin is a whole number of seconds"));
    }
    // Read off the parse tree before any request: a query that no longer has
    // `@timestamp` (a `KEEP` without it, a `DROP` or `RENAME` of it) would
    // answer 400 to the `BUCKET` below.
    if request.language == LanguageId::Esql
        && opentide_esql::removes_column(&request.text, "@timestamp")
    {
        return Err(unsupported(tenant, NO_ES_QL_TIME));
    }
    let client = client(cx)?;
    let origin = request.span.start.as_second();
    let offset = origin.rem_euclid(i64::try_from(width).unwrap_or(i64::MAX));
    if request.language == LanguageId::Esql {
        // `BUCKET` aligns to the epoch: a span that starts inside a bin would
        // count a different bin.
        if offset != 0 {
            return Err(unsupported(
                tenant,
                "an ES|QL count bins from the epoch: the span must start on a bin",
            ));
        }
        let mut by = format!("bucket = BUCKET(@timestamp, {width} seconds)");
        for column in &request.columns {
            by.push_str(&format!(", {}", quoted(column)));
        }
        let query = format!("{}\n| STATS count = COUNT(*) BY {by}", request.text.trim());
        let answer = esql(&client, cx, &query, &request.span).await?;
        return esql_bins(&read(&answer, tenant, "ES|QL count")?, request, tenant);
    }
    let indices = indices(cx, tenant, &request.scope)?;
    let histogram = json!({"date_histogram": {
        "field": "@timestamp",
        "fixed_interval": format!("{width}s"),
        "offset": format!("{offset}s"),
        "min_doc_count": 1,
    }});
    let mut bins = histogram;
    if !request.columns.is_empty() {
        let terms: Vec<Value> = request
            .columns
            .iter()
            .map(|column| json!({"field": column}))
            .collect();
        bins["aggs"] = json!({"groups": {"multi_terms": {"terms": terms, "size": MAX_BUCKETS}}});
    }
    let body = json!({
        "size": 0,
        "track_total_hits": false,
        "query": {"bool": {"filter": [
            span_filter(&request.span),
            {"query_string": {"query": request.text, "analyze_wildcard": true}},
        ]}},
        "aggs": {"bins": bins},
    });
    let answer = search(&client, cx, &indices, "_search", body).await?;
    let value = read(&answer, tenant, "Lucene count")?;
    lucene_bins(&value, request, tenant)
}

/// An ES|QL identifier, quoted.
fn quoted(name: &str) -> String {
    format!("`{}`", name.replace('`', "``"))
}

// unproved(pending #5281)
fn lucene_bins(value: &Value, request: &BinsRequest, tenant: &str) -> Result<Bins, ConnectorError> {
    let buckets = value
        .pointer("/aggregations/bins/buckets")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "Lucene count"))?;
    let grouped = !request.columns.is_empty();
    let mut out = Vec::new();
    let mut truncated = false;
    for bucket in buckets {
        let start = bucket
            .get("key")
            .and_then(Value::as_i64)
            .and_then(|millis| Timestamp::from_millisecond(millis).ok())
            .ok_or_else(|| unreadable(tenant, "Lucene count"))?;
        if !grouped {
            out.push(Bin {
                start,
                count: bucket.get("doc_count").and_then(Value::as_u64).unwrap_or(0),
                group: Vec::new(),
            });
            continue;
        }
        let groups = bucket
            .pointer("/groups/buckets")
            .and_then(Value::as_array)
            .ok_or_else(|| unreadable(tenant, "Lucene count"))?;
        truncated |= bucket
            .pointer("/groups/sum_other_doc_count")
            .and_then(Value::as_u64)
            .is_some_and(|other| other > 0);
        for group in groups {
            let key = group
                .get("key")
                .and_then(Value::as_array)
                .ok_or_else(|| unreadable(tenant, "Lucene count"))?;
            out.push(Bin {
                start,
                count: group.get("doc_count").and_then(Value::as_u64).unwrap_or(0),
                group: key.iter().map(|part| text(Some(part))).collect(),
            });
        }
    }
    let cap = usize::try_from(MAX_ROWS).unwrap_or(usize::MAX);
    truncated |= out.len() > cap;
    out.truncate(cap);
    Ok(Bins {
        bins: out,
        truncated,
        partial: request_partial(value),
        run_time: run_time::elastic(value),
    })
}

// unproved(pending #5281)
fn esql_bins(value: &Value, request: &BinsRequest, tenant: &str) -> Result<Bins, ConnectorError> {
    let names: Vec<&str> = value
        .get("columns")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "ES|QL count"))?
        .iter()
        .map(|column| column.get("name").and_then(Value::as_str).unwrap_or(""))
        .collect();
    let values = value
        .get("values")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "ES|QL count"))?;
    let position = |name: &str| names.iter().position(|column| *column == name);
    let (Some(count), Some(bucket)) = (position("count"), position("bucket")) else {
        return Err(unreadable(tenant, "ES|QL count"));
    };
    let columns: Vec<Option<usize>> = request.columns.iter().map(|c| position(c)).collect();
    let cap = usize::try_from(MAX_ROWS).unwrap_or(usize::MAX);
    let mut bins = Vec::new();
    for row in values.iter().take(cap) {
        let cells = row
            .as_array()
            .ok_or_else(|| unreadable(tenant, "ES|QL count"))?;
        let (Some(start), Some(count)) = (
            parse_time(cells.get(bucket)),
            cells.get(count).and_then(Value::as_u64),
        ) else {
            return Err(unreadable(tenant, "ES|QL count"));
        };
        bins.push(Bin {
            start,
            count,
            group: columns
                .iter()
                .map(|column| text(column.and_then(|index| cells.get(index))))
                .collect(),
        });
    }
    Ok(Bins {
        bins,
        truncated: values.len() > cap,
        partial: request_partial(value),
        run_time: run_time::elastic(value),
    })
}

// ---- source events ----

/// The events of `target` over the request's span, narrowed by the request's
/// count query when `with_query` (a Lucene query's source filter).
async fn count_indices(
    client: &Client,
    cx: TenantContext<'_>,
    tenant: &str,
    target: &str,
    request: &SourceRequest,
    with_query: bool,
) -> Result<SourceEvents, ConnectorError> {
    let mut filter = vec![span_filter(&request.span)];
    if with_query && !request.filter.count_query.trim().is_empty() {
        filter.push(
            json!({"query_string": {"query": request.filter.count_query, "analyze_wildcard": true}}),
        );
    }
    let answer = search(
        client,
        cx,
        target,
        "_count",
        json!({"query": {"bool": {"filter": filter}}}),
    )
    .await?;
    let value = read(&answer, tenant, "source count")?;
    let events = value
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| unreadable(tenant, "source count"))?;
    Ok(SourceEvents {
        events,
        partial: request_partial(&value),
    })
}

async fn source_events(
    cx: TenantContext<'_>,
    request: &SourceRequest,
) -> Result<SourceEvents, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    // The tenant's default is the tenant's: a request that also names a scope
    // is not one the planner makes.
    if request.origin == SourceOrigin::TenantDefault && !request.scope.is_empty() {
        return Err(unsupported(
            tenant,
            "a count of the tenant's default names no scope of its own",
        ));
    }
    let client = client(cx)?;
    match request.language {
        // ES|QL names its index in its `FROM`, never in the block: a count of a
        // block's scope has no query to run.
        LanguageId::Esql if request.origin != SourceOrigin::Query => Err(unsupported(
            tenant,
            "an ES|QL rule has no scope to count: its FROM names its source",
        )),
        LanguageId::Esql => {
            let query = format!(
                "{}\n| STATS events = COUNT(*)",
                request.filter.count_query.trim()
            );
            let answer = esql(&client, cx, &query, &request.span).await?;
            let value = read(&answer, tenant, "ES|QL source count")?;
            let events = value
                .pointer("/values/0/0")
                .and_then(Value::as_u64)
                .ok_or_else(|| unreadable(tenant, "ES|QL source count"))?;
            Ok(SourceEvents {
                events,
                partial: request_partial(&value),
            })
        }
        LanguageId::Lucene => {
            let target = if !request.scope.is_empty() {
                indices(cx, tenant, &request.scope)?
            } else if request.filter.sources.is_empty() {
                indices(cx, tenant, &[])?
            } else {
                request.filter.sources.join(",")
            };
            count_indices(&client, cx, tenant, &target, request, true).await
        }
        // The rule's own `index` is counted whatever language its query is
        // in: only the span filters it (and a Lucene query's own source
        // filter, above).
        _ if (request.origin == SourceOrigin::Scope && !request.scope.is_empty())
            || (request.origin == SourceOrigin::TenantDefault && request.scope.is_empty()) =>
        {
            // A data view's indices are Kibana's: refused, not counted.
            let target = indices(cx, tenant, &request.scope)?;
            count_indices(&client, cx, tenant, &target, request, false).await
        }
        other => {
            if other != LanguageId::Eql {
                replayable(tenant, other, false)?;
            }
            Err(unsupported(
                tenant,
                "no count of this language's source events",
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eql_replays_only_where_the_caller_says_it_can() {
        assert!(replayable("prod", LanguageId::Eql, true).is_ok());
        let error = replayable("prod", LanguageId::Eql, false).unwrap_err();
        assert!(
            matches!(&error, ConnectorError::Unsupported { .. }),
            "{error:?}"
        );
        for language in [LanguageId::Lucene, LanguageId::Esql] {
            assert!(replayable("prod", language, false).is_ok());
        }
    }

    #[test]
    fn a_refused_native_call_is_named_for_elastic_only() {
        let refused = |platform: &str| {
            ConnectorError::refused(
                platform,
                "prod",
                Some(400),
                "POST /_query was refused (400)",
                Some("verification_exception".to_owned()),
            )
        };
        assert_eq!(
            refused_call(&refused(PLATFORM)),
            Some("POST /_query was refused (400): verification_exception".to_owned())
        );
        // Another platform's refusal says nothing of Elastic's words.
        assert_eq!(refused_call(&refused("splunk")), None);
        // Any other error of Elastic's is not a refusal.
        assert_eq!(
            refused_call(&ConnectorError::unsupported(PLATFORM, "prod", "no")),
            None
        );
    }

    #[test]
    fn a_field_is_read_flat_or_nested_and_flat_wins() {
        let flat = json!({"a.b": 1, "a": {"b": 2}});
        assert_eq!(field(&flat, "a.b"), Some(&json!(1)));
        let nested = json!({"a": {"b": {"c": "x"}}});
        assert_eq!(field(&nested, "a.b.c"), Some(&json!("x")));
        assert_eq!(field(&nested, "a.b.d"), None);
        assert_eq!(field(&nested, "z"), None);
    }

    #[test]
    fn a_value_is_the_text_a_group_key_holds() {
        assert_eq!(text(Some(&json!("web-01"))), "web-01");
        assert_eq!(text(Some(&json!(["first", "second"]))), "first");
        assert_eq!(text(Some(&json!(42))), "42");
        assert_eq!(text(Some(&json!(true))), "true");
        assert_eq!(text(Some(&json!(null))), "");
        assert_eq!(text(Some(&json!([]))), "");
        assert_eq!(text(None), "");
    }

    #[test]
    fn an_es_ql_name_is_quoted_and_a_backtick_in_it_is_doubled() {
        assert_eq!(quoted("host.name"), "`host.name`");
        assert_eq!(quoted("we`ird"), "`we``ird`");
    }

    #[test]
    fn a_search_is_partial_on_a_timeout_or_a_failed_shard_only() {
        assert!(request_partial(&json!({"timed_out": true})));
        assert!(request_partial(&json!({"_shards": {"failed": 2}})));
        assert!(!request_partial(
            &json!({"timed_out": false, "_shards": {"failed": 0}})
        ));
        assert!(!request_partial(&json!({})));
    }

    #[test]
    fn a_per_run_cap_is_a_positive_number_or_kibanas_default() {
        let compiled =
            |cap: Value| serde_json::from_value::<Json>(json!({"max_signals": cap})).unwrap();
        assert_eq!(max_signals(&compiled(json!(7))), 7);
        assert_eq!(max_signals(&compiled(json!(0))), 100);
        assert_eq!(max_signals(&compiled(json!(-3))), 100);
        assert_eq!(max_signals(&compiled(json!("many"))), 100);
        assert_eq!(max_signals(&Json::Null), 100);
    }

    #[test]
    fn a_privilege_error_needs_a_security_word_and_the_preview_index() {
        let index = ".preview.alerts-security.alerts-default";
        assert!(is_privilege_error(&format!(
            "security_exception on {index}"
        )));
        assert!(is_privilege_error(&format!(
            "action is UNAUTHORIZED for {index}"
        )));
        assert!(is_privilege_error(
            "unauthorized: missing the preview-index privilege"
        ));
        assert!(!is_privilege_error(&format!("the query reads {index}")));
        assert!(!is_privilege_error("security_exception on logs-*"));
        assert!(!is_privilege_error(""));
    }

    /// Kibana 9.2's own answer, verbatim, when the credential lacks `read` on
    /// the preview alias or its `.internal` backing indices (#3877).
    const KIBANA_MISSING_PRIVILEGES: &str = "Missing \"read\" privileges for the \
        \".preview.alerts-security.alerts\" or \".internal.preview.alerts-security.alerts\" \
        indices. Without these privileges you cannot use the Rule Preview feature.";

    #[test]
    fn kibanas_missing_privileges_message_is_a_privilege_error() {
        assert!(is_privilege_error(KIBANA_MISSING_PRIVILEGES));
        let preview = json!({"logs": [
            {"errors": [KIBANA_MISSING_PRIVILEGES], "warnings": [], "duration": 0}
        ]});
        assert_eq!(
            scan_logs(&preview),
            Logs {
                privilege: true,
                slowest_run: Some(Duration::ZERO),
                ..Logs::default()
            }
        );
    }

    #[test]
    fn a_privilege_word_without_the_preview_index_or_the_index_without_one_is_a_rule_error() {
        // Missing and privilege words, but no preview index.
        assert!(!is_privilege_error(
            "Missing \"read\" privileges for the \"logs-*\" index"
        ));
        // Only one of the two words.
        assert!(!is_privilege_error(
            "Missing field on .preview.alerts-security.alerts-default"
        ));
        assert!(!is_privilege_error(
            "privilege escalation rule on .preview.alerts-security.alerts-default"
        ));
        // The `.internal` backing index alone names the preview index too.
        assert!(is_privilege_error(
            "Missing \"read\" privileges for \".internal.preview.alerts-security.alerts-soc-000001\""
        ));
    }

    #[test]
    fn the_maximum_alert_warning_is_told_by_its_words() {
        assert!(is_max_alerts_warning(
            "This rule reached the MAXIMUM ALERT LIMIT for the rule execution"
        ));
        assert!(is_max_alerts_warning("max_signals was reached"));
        assert!(!is_max_alerts_warning("no matching indices"));
    }

    #[test]
    fn every_log_is_scanned_and_a_log_without_the_keys_is_nothing() {
        let preview = json!({"logs": [
            {"errors": ["boom"]},
            {"startedAt": "x"},
            {"warnings": ["gone"], "errors": []},
            "not an object",
        ]});
        assert_eq!(
            scan_logs(&preview),
            Logs {
                rule: true,
                rule_errors: vec!["boom".to_owned()],
                other_warning: true,
                ..Logs::default()
            }
        );
        assert_eq!(scan_logs(&json!({})), Logs::default());
        assert_eq!(scan_logs(&json!({"logs": "x"})), Logs::default());
    }

    #[test]
    fn the_previews_wait_is_longer_than_its_budget() {
        assert!(PREVIEW_WAIT > PREVIEW_TIMEOUT);
    }
}
