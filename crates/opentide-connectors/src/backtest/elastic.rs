//! Elastic's backtester (`specs/backtest.md`, Platforms; issue 11b of epic
//! #3632): **native**. Kibana replays the rule itself, carrying the executor's
//! state, so the per-run cap, threshold, new terms, EQL sequences, suppression
//! and document dedup across runs are Elastic's own. opentide sends the
//! compiled rule to the rule preview and counts the alerts the preview raised.
//!
//! # The native path
//!
//! [`Backtester::native`] is one chunk: `POST /api/detection_engine/rules/preview`
//! with the compiled rule, `timeframeEnd` (the chunk's end) and `invocationCount`
//! (the runs the chunk's window holds at the rule's `interval`), then the
//! alerts of that preview read from `.preview.alerts-security.alerts-<space>`
//! by `kibana.alert.rule.uuid = previewId`. The count of an alert is its
//! `@timestamp`.
//!
//! - **`building_block` is not counted** (spec, "What counts as an alert"): a
//!   rule with a `building_block_type` is not previewed at all, and the
//!   building-block alerts of an EQL sequence are left out of the read.
//! - **Aborted** (`isAborted`) is a lower bound, and the chunks already
//!   counted are kept: the call returns what the preview raised.
//! - **Truncated**: an invocation whose alerts reach the rule's own per-run
//!   cap (`max_signals`, `scheduling.max_alerts`, default 100), or a preview
//!   that raised more than [`MAX_PREVIEW_ALERTS`] alerts, which is all this
//!   reads.
//! - **Chunks.** One preview call has [`PREVIEW_TIMEOUT`] for all its
//!   invocations ([`invocations_per_call`] sizes a call from the one before
//!   it), and Kibana carries no suppression state from one call to the next:
//!   each call after the first reports its start in `state_resets`.
//! - **Deduplication.** An alert read twice (one `_id`) is one; an alert with
//!   no `_id` is itself. Kibana writes an ES|QL alert's `_id` from the source
//!   document's, so an ES|QL query that does not keep `_id` raises an alert per
//!   run for the same document, and the preview reproduces it: nothing here
//!   removes it.
//!
//! The preview is the one `POST` that writes, into the preview index; the
//! credential needs the `.preview.alerts-security.alerts-<space>` index
//! privilege, which a read-only credential lacks: its `403`, or the log error
//! Kibana returns for the privilege, is [`ConnectorError::Authentication`], so
//! the executor falls back to the replay below with fidelity `replayed`.
//!
//! # The replay
//!
//! [`Backtester::rows`], [`Backtester::bins`] and [`Backtester::source_events`]
//! read Elasticsearch (`_search`, `_eql/search`, `_query`, `_count`) over the
//! tenant's `index` list: Lucene and ES|QL (and EQL events for rows). Kibana
//! KQL runs only inside Kibana, so it is not replayed.
//!
//! # Read-only
//!
//! `FORBIDDEN` lists what this file must never name. The rule's own endpoint
//! (`/api/detection_engine/rules`) is the prefix of the preview's, so a rule
//! create, replace or delete is denied by the connector's helpers that send
//! them, not by a path; the denylist is by endpoint and never by verb, because
//! every query is a `POST`.
//!
//! A failure's text is the error class and the HTTP status, fixed: the
//! tenant's own words never reach a result (drift's rule).

use std::collections::HashSet;
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::{Alert, Observation};
use opentide_core::LanguageId;
use serde_json::{Value, json};

use super::{
    Backtester, Bin, Bins, BinsRequest, Invocation, Limits, NativeAlerts, NativeRequest, Rows,
    RowsRequest, SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::elastic::{Client, Elastic, MAX_PREVIEW_ALERTS, PLATFORM, client, utc_ms};
use crate::error::{ConnectorError, is_inconclusive};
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
    // Rule import and bulk create.
    "_bulk_create",
    "rules/_import",
    // The actions and alerting APIs: connectors, running or enabling a rule.
    "/api/actions",
    "/api/alerting",
    "_run_soon",
    // Elasticsearch writes.
    "_update_by_query",
    "_delete_by_query",
];

/// How long one preview call may run: Kibana's `PREVIEW_TIMEOUT_SECONDS`, 60,
/// for all the invocations of the call (code-verified, RFC 0023 Appendix A.4).
pub const PREVIEW_TIMEOUT: Duration = Duration::from_secs(60);

/// How long the client waits for a preview call: Kibana's own timeout, which it
/// answers `isAborted` after, and a margin for the answer to arrive.
const PREVIEW_WAIT: Duration = Duration::from_secs(75);

/// The most rows one replay query holds: Elasticsearch's `max_result_window`,
/// the largest `size` one search takes.
pub const MAX_ROWS: u64 = 10_000;

/// Kibana's default `max_signals` (`scheduling.max_alerts`), the per-run cap of
/// a rule that names none.
const DEFAULT_MAX_SIGNALS: u64 = 100;

/// A rule's `interval` when it names none (Kibana's default).
const DEFAULT_INTERVAL_SECONDS: u64 = 300;

/// The most buckets a count asks Elasticsearch for.
const MAX_BUCKETS: u64 = 10_000;

/// Elastic's backtester is [`Elastic`]'s.
impl Backtester for Elastic {
    fn limits(&self) -> Limits {
        Limits {
            max_span: Duration::from_hours(24),
            max_rows: MAX_ROWS,
            native_chunk: Some(PREVIEW_TIMEOUT),
            // Below the cluster's search thread pool, which production shares.
            concurrency: 2,
            per_minute: None,
        }
    }

    /// Elasticsearch keeps data per index lifecycle policy, which this
    /// credential is not asked to read: not known.
    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async { Ok(None) })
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

/// The runs a window holds at the rule's `interval`: at least one.
fn invocation_count(compiled: &Json, window: &TimeWindow) -> i64 {
    let interval = compiled
        .get("interval")
        .and_then(Json::as_str)
        .and_then(|text| opentide_compile::duration::elastic_seconds(text, false).ok())
        .and_then(|seconds| u64::try_from(seconds).ok())
        .filter(|seconds| *seconds > 0)
        .unwrap_or(DEFAULT_INTERVAL_SECONDS);
    let length = u64::try_from(window.seconds()).unwrap_or(1);
    i64::try_from(length.div_ceil(interval).max(1)).unwrap_or(i64::MAX)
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
        401 | 403 => ConnectorError::authentication(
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
            format!("Elastic refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// A refusal of the backtester's own, in fixed words.
fn unsupported(tenant: &str, message: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        format!("{message} (elastic '{tenant}')"),
        None,
    )
}

/// An answer that is not the shape its API has.
fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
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

async fn native(
    cx: TenantContext<'_>,
    request: &NativeRequest,
) -> Result<NativeAlerts, ConnectorError> {
    if is_building_block(&request.compiled) {
        return Ok(NativeAlerts::default());
    }
    let tenant = cx.tenant.label.tenant.as_str();
    let client = client(cx)?;
    let count = invocation_count(&request.compiled, &request.window);
    let answer = client
        .preview_rule(
            cx,
            &request.compiled,
            count,
            &utc_ms(request.window.end),
            Some(PREVIEW_WAIT),
        )
        .await?;
    let preview = read(&answer, tenant, "rule preview")?;
    if let Some(error) = preview_error(&preview) {
        return Err(match error {
            PreviewError::Privilege => ConnectorError::authentication(
                PLATFORM,
                tenant,
                format!(
                    "Elastic's rule preview on {tenant} needs the preview index privilege, \
                     which the credential lacks"
                ),
            ),
            PreviewError::Rule => ConnectorError::refused(
                PLATFORM,
                tenant,
                format!("Elastic reported an error running the rule preview on {tenant}"),
                None,
            ),
        });
    }
    let aborted = preview.get("isAborted").and_then(Value::as_bool) == Some(true);
    let Some(id) = preview
        .get("previewId")
        .and_then(Value::as_str)
        .filter(|id| !id.is_empty())
    else {
        return Err(unreadable(tenant, "rule preview"));
    };
    let read = read_alerts(&client, cx, id, max_signals(&request.compiled)).await?;
    Ok(NativeAlerts {
        alerts: read.alerts,
        aborted,
        truncated: read.truncated,
        state_resets: state_resets(request.invocation, &request.window),
    })
}

/// Where a call began without the suppression state of the one before: its
/// start, for every call but the first.
fn state_resets(invocation: Invocation, window: &TimeWindow) -> Vec<Timestamp> {
    if invocation.chunk == 0 {
        Vec::new()
    } else {
        vec![window.start]
    }
}

/// Why a preview's own log says it failed.
enum PreviewError {
    /// The credential cannot write the preview index.
    Privilege,
    /// Anything else: the rule, a missing ML job.
    Rule,
}

/// The first error in the `logs` of a preview, classed; the text is dropped.
fn preview_error(preview: &Value) -> Option<PreviewError> {
    let logs = preview.get("logs")?.as_array()?;
    let mut found = None;
    for log in logs {
        for error in log.get("errors").and_then(Value::as_array)? {
            let text = error.as_str().unwrap_or_default();
            if text.contains("preview-index") || text.contains("preview.alerts") {
                return Some(PreviewError::Privilege);
            }
            found = Some(PreviewError::Rule);
        }
    }
    found
}

/// The alerts of a preview, as read.
struct Read {
    alerts: Vec<Alert>,
    truncated: bool,
}

/// The alerts of preview `id`, from the preview index.
async fn read_alerts(
    client: &Client,
    cx: TenantContext<'_>,
    id: &str,
    per_run_cap: u64,
) -> Result<Read, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let index = format!(".preview.alerts-security.alerts-{}", client.space);
    let url = client.es(&format!("/{}/_search", seg(&cx.tenant.label, &index)?));
    let wanted = MAX_PREVIEW_ALERTS + 1;
    let body = json(json!({
        "size": wanted,
        "track_total_hits": false,
        "_source": [
            "@timestamp",
            "kibana.alert.rule.execution.uuid",
        ],
        "query": {"bool": {
            "filter": [{"term": {"kibana.alert.rule.uuid": id}}],
            // The building-block alerts of an EQL sequence are not counted.
            "must_not": [{"exists": {"field": "kibana.alert.building_block_type"}}],
        }},
        "sort": [{"@timestamp": "asc"}, {"kibana.alert.uuid": "asc"}],
    }));
    let answer = client
        .call_for(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&body),
            false,
            None,
        )
        .await?;
    // A preview that raised nothing, on a Kibana that never raised an alert,
    // has no index: no alerts.
    if answer.status == 404 && is_missing_index(&answer) {
        return Ok(Read {
            alerts: Vec::new(),
            truncated: false,
        });
    }
    let value = read(&answer, tenant, "preview alerts")?;
    let hits = value
        .pointer("/hits/hits")
        .and_then(Value::as_array)
        .ok_or_else(|| unreadable(tenant, "preview alerts"))?;
    count(hits, wanted, per_run_cap, tenant)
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

/// The alerts of `hits`: one per `_id` (an alert with none is its own), at most
/// `wanted - 1`; truncated when there were more, or when a run reached the cap.
fn count(
    hits: &[Value],
    wanted: usize,
    per_run_cap: u64,
    tenant: &str,
) -> Result<Read, ConnectorError> {
    let mut seen: HashSet<&str> = HashSet::new();
    let mut alerts = Vec::new();
    let mut per_run: Vec<(String, u64)> = Vec::new();
    for hit in hits {
        if let Some(id) = hit.get("_id").and_then(Value::as_str)
            && !seen.insert(id)
        {
            continue;
        }
        let source = hit.get("_source").unwrap_or(&Value::Null);
        let Some(at) = parse_time(field(source, "@timestamp")) else {
            return Err(unreadable(tenant, "preview alerts"));
        };
        let execution = text(field(source, "kibana.alert.rule.execution.uuid"));
        match per_run.iter_mut().find(|(run, _)| *run == execution) {
            Some((_, alerts)) => *alerts += 1,
            None => per_run.push((execution, 1)),
        }
        alerts.push(Alert::new(at));
    }
    let cap = wanted - 1;
    let beyond = alerts.len() > cap;
    alerts.truncate(cap);
    let at_run_cap = per_run.iter().any(|(_, alerts)| *alerts >= per_run_cap);
    Ok(Read {
        alerts,
        truncated: beyond || at_run_cap,
    })
}

// ---- the replay: what it reads ----

/// The tenant's index list, as one comma-separated target.
fn indices(cx: TenantContext<'_>, tenant: &str) -> Result<String, ConnectorError> {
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

async fn rows(cx: TenantContext<'_>, request: &RowsRequest) -> Result<Rows, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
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
    let indices = indices(cx, tenant)?;
    let mut source = vec!["@timestamp".to_owned()];
    source.extend(request.columns.iter().cloned());
    if request.language == LanguageId::Eql {
        let body = json!({
            "query": request.text,
            "filter": span_filter(&request.span),
            "size": limit + 1,
            "fetch_fields": source,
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
        return observations(hits, request, limit, tenant, request_partial(&value));
    }
    let body = json!({
        "size": limit + 1,
        "track_total_hits": false,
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
    observations(hits, request, limit, tenant, request_partial(&value))
}

/// Whether a search answered with part of its shards or timed out.
fn request_partial(value: &Value) -> bool {
    value.get("timed_out").and_then(Value::as_bool) == Some(true)
        || value
            .pointer("/_shards/failed")
            .and_then(Value::as_u64)
            .is_some_and(|failed| failed > 0)
}

/// The rows of `hits`, at most `limit`.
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
    })
}

/// The rows of an ES|QL answer: `columns` and `values`.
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
        return Err(unsupported(
            tenant,
            "the ES|QL query does not keep `@timestamp`, so its rows have no time",
        ));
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
        partial: false,
    })
}

// ---- bins ----

async fn bins(cx: TenantContext<'_>, request: &BinsRequest) -> Result<Bins, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    replayable(tenant, request.language, false)?;
    let width = request.bin.as_secs();
    if width == 0 || request.bin.subsec_nanos() != 0 {
        return Err(unsupported(tenant, "a bin is a whole number of seconds"));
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
    let indices = indices(cx, tenant)?;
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
    })
}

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
        partial: false,
    })
}

// ---- source events ----

async fn source_events(
    cx: TenantContext<'_>,
    request: &SourceRequest,
) -> Result<SourceEvents, ConnectorError> {
    let tenant = cx.tenant.label.tenant.as_str();
    let client = client(cx)?;
    match request.language {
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
                partial: false,
            })
        }
        LanguageId::Lucene => {
            let target = if request.filter.sources.is_empty() {
                indices(cx, tenant)?
            } else {
                request.filter.sources.join(",")
            };
            let mut filter = vec![span_filter(&request.span)];
            if !request.filter.count_query.trim().is_empty() {
                filter.push(
                    json!({"query_string": {"query": request.filter.count_query, "analyze_wildcard": true}}),
                );
            }
            let answer = search(
                &client,
                cx,
                &target,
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
}
