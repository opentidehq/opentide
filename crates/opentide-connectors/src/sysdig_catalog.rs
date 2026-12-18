//! A Sysdig Secure tenant's catalogue, read for `opentide sync sysdig`
//! (#3452, sysdig-1.1 "Tenant snapshot"): its runtime policies, rule names,
//! macros and lists, as [`opentide_workspace::catalogs::sysdig::Snapshot`]
//! holds them.
//!
//! Read only: every request is a `GET`.
//!
//! - `/api/v2/policies`: the policies (a list, or a list wrapped in
//!   `policies` or `data`);
//! - `/api/secure/rules/summaries`: each rule name's ids and source; then
//!   `/api/secure/rules/groups?name=<name>` for a name with more than one
//!   id, to tell its tunings (`details.append: true`) from its base rule. A
//!   name with one id is its own base rule: a tuning shares the name of the
//!   rule it tunes, so it never stands alone;
//! - `/api/secure/falco/macros/summaries` and
//!   `/api/secure/falco/lists/summaries`: the names, then
//!   `.../groups?name=<name>` once per name for its definitions (the
//!   endpoint takes one name per request).
//!
//! Sysdig answers each listing whole: none of them pages (EU3, December
//! 2026: 46 policies, 1,302 rule names, 905 macros and 385 lists, each in
//! one answer).
//!
//! A tenant with Sysdig's catalogue takes about 1,300 requests, more than
//! the 1,000 its rate limit allows in a window. The requests are paced by
//! the tenant's own `X-Ratelimit-Remaining` and `X-Ratelimit-Reset`: once
//! no more than [`RESERVE`] requests remain, the next waits for the reset. A
//! [`Pacer`] ([`PACED_CALLS`] in any [`PACE_WINDOW`]) bounds a tenant that
//! sends no such headers, and [`WORKERS`] requests are in flight at once. A
//! `429`, or a gateway's `502`, `503` or `504`, is waited out
//! ([`RATE_LIMIT`]: the answer's `Retry-After`, else the 5 s Sysdig's `429`
//! asks) and the same `GET` sent again. Any other failure fails the read: a
//! snapshot is all of the tenant or nothing.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use opentide_workspace::catalogs::sysdig::{
    DEFAULT_SOURCE, List, ListEntry, Macro, MacroEntry, Policy, Rule, Snapshot,
};
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::TenantContext;
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::Pacer;
use crate::retry::{Attempt, MAX_BACKOFF, RetryPolicy};
use crate::sysdig::PLATFORM;

/// Requests in any [`PACE_WINDOW`] for a tenant that sends no rate-limit
/// headers: below Sysdig's 1,000.
pub const PACED_CALLS: usize = 900;
/// The window of [`PACED_CALLS`].
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The requests left in the tenant's window (`X-Ratelimit-Remaining`) at or
/// below which the next waits for its reset: one for each worker in flight,
/// and one for whatever else uses the token.
pub const RESERVE: u64 = 7;
/// The wait after a `429` that names no `Retry-After` (Sysdig's answer says
/// "retry in 5 seconds").
pub const DEFAULT_RETRY_AFTER: Duration = Duration::from_secs(5);
/// Rate-limited resends of one request before the read fails.
pub const MAX_RATE_LIMITED: u32 = 30;
/// How a rate-limited or gateway answer is waited out.
pub const RATE_LIMIT: RetryPolicy =
    RetryPolicy::rate_limited(MAX_RATE_LIMITED, DEFAULT_RETRY_AFTER);
/// The requests in flight at once.
pub const WORKERS: usize = 6;
/// The most a sync waits out rate limits in all, across its requests,
/// before it fails: a tenant whose limit some other client keeps spending
/// is not waited on for ever.
pub const MAX_TOTAL_WAIT: Duration = Duration::from_secs(600);
/// The pacer's one key: the limit is the token's.
const PACE_KEY: u64 = 0;

/// The policies.
pub const POLICIES: &str = "/api/v2/policies";
/// The rules' summaries.
pub const RULES: &str = "/api/secure/rules/summaries";
/// One rule name's rules (`?name=`).
pub const RULE_GROUPS: &str = "/api/secure/rules/groups";
/// The macros' summaries.
pub const MACROS: &str = "/api/secure/falco/macros/summaries";
/// The lists' summaries.
pub const LISTS: &str = "/api/secure/falco/lists/summaries";
/// One macro's definitions (`?name=`).
pub const MACRO_GROUPS: &str = "/api/secure/falco/macros/groups";
/// One list's definitions (`?name=`).
pub const LIST_GROUPS: &str = "/api/secure/falco/lists/groups";

/// The connect timeout and the read timeout of each request.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

/// How the tenant is reached for a sync: 30 s, [`WORKERS`] requests in
/// flight at once, and the default's lack of transport retries: the reader waits out a rate limit itself
/// ([`RATE_LIMIT`]), so the two never stack.
pub fn http_settings() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        // Each worker's request in flight at once, not the client's default.
        max_in_flight: WORKERS,
        ..HttpSettings::default()
    }
}

/// The tenant's `url` as a snapshot records it: scheme, host, port and
/// path, without user, password, query or fragment, and without a trailing
/// `/`; empty when it is not a URL. The snapshot's readers apply the same
/// rule ([`opentide_workspace::catalogs::sysdig::shown_url`]).
pub fn shown_url(url: &str) -> String {
    opentide_workspace::catalogs::sysdig::shown_url(url)
}

/// A pacer for one sync ([`PACED_CALLS`] in [`PACE_WINDOW`]).
pub fn pacer() -> Pacer {
    Pacer::new(PACED_CALLS, PACE_WINDOW)
}

/// Where a read is: the part being read, how many of its requests are done
/// and how many it has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Progress<'p> {
    /// `policies`, `rules`, `macros` or `lists`.
    pub part: &'p str,
    /// Requests of the part answered.
    pub done: usize,
    /// Requests the part makes.
    pub total: usize,
}

/// One entry of a summaries listing.
#[derive(Clone, Debug, Default, Deserialize)]
struct Summary {
    #[serde(default)]
    ids: Vec<i64>,
    #[serde(default)]
    name: String,
    #[serde(default)]
    source: Option<String>,
}

/// A policy as `/api/v2/policies` lists it.
#[derive(Clone, Debug, Deserialize)]
struct PolicyIn {
    id: i64,
    #[serde(default)]
    name: String,
    #[serde(default, rename = "type")]
    kind: String,
    #[serde(default)]
    enabled: bool,
    #[serde(default, rename = "templateId")]
    template_id: Option<i64>,
    #[serde(default, rename = "isDefault")]
    is_default: Option<bool>,
}

/// A listing of policies: a list, or one wrapped in `policies` or `data`.
#[derive(Deserialize)]
#[serde(untagged)]
enum Policies {
    List(Vec<PolicyIn>),
    Wrapped {
        #[serde(alias = "data")]
        policies: Vec<PolicyIn>,
        /// A cursor to a next page, under any of its usual names: a paged
        /// listing, which the read refuses rather than take for whole.
        #[serde(default, alias = "nextCursor", alias = "next_cursor", alias = "cursor")]
        next: Option<serde_json::Value>,
        /// How many policies the tenant holds, when it says.
        #[serde(default)]
        total: Option<u64>,
    },
}

impl Policies {
    /// The policies, or why the listing is not all of them.
    fn whole(self) -> Result<Vec<PolicyIn>, String> {
        match self {
            Self::List(policies) => Ok(policies),
            Self::Wrapped {
                policies,
                next,
                total,
            } => {
                if next.as_ref().is_some_and(|next| !next.is_null()) {
                    return Err("the listing is paged, and a sync reads whole listings".to_owned());
                }
                if total.is_some_and(|total| total > policies.len() as u64) {
                    return Err(format!(
                        "the listing holds {} of the tenant's {} policies",
                        policies.len(),
                        total.unwrap_or_default()
                    ));
                }
                Ok(policies)
            }
        }
    }
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ConditionIn {
    #[serde(default)]
    condition: String,
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ItemsIn {
    #[serde(default)]
    items: Vec<String>,
}

#[derive(Clone, Debug, Default, Deserialize)]
struct DetailsIn {
    #[serde(default)]
    append: bool,
}

/// One definition of a rule, a macro or a list, as `groups?name=` answers
/// it: a rule's `append` is in its `details`, a macro's or list's beside its
/// id.
#[derive(Clone, Debug, Deserialize)]
struct Definition {
    id: i64,
    #[serde(default)]
    name: String,
    #[serde(default)]
    append: bool,
    #[serde(default)]
    details: Option<DetailsIn>,
    #[serde(default)]
    condition: Option<ConditionIn>,
    #[serde(default)]
    items: Option<ItemsIn>,
    /// Who wrote it: `Sysdig` for an entry Sysdig manages, `Secure UI` for
    /// one made in the console or through the API (RFC 0029, F10).
    #[serde(default)]
    origin: Option<String>,
}

impl Definition {
    fn appends(&self) -> bool {
        self.append || self.details.as_ref().is_some_and(|details| details.append)
    }

    /// Whether Sysdig manages it: deploy never writes such an entry.
    fn managed(&self) -> bool {
        self.origin.as_deref() == Some(MANAGED_ORIGIN)
    }
}

/// The `origin` of an entry Sysdig manages.
const MANAGED_ORIGIN: &str = "Sysdig";

/// The ids of a name's entries: every one, those that append, and those
/// Sysdig manages, each sorted.
fn entry_ids(definitions: &[Definition]) -> (Vec<i64>, Vec<i64>, Vec<i64>) {
    let sorted = |mut ids: Vec<i64>| {
        ids.sort_unstable();
        ids.dedup();
        ids
    };
    let of = |keep: fn(&Definition) -> bool| {
        sorted(
            definitions
                .iter()
                .filter(|definition| keep(definition))
                .map(|definition| definition.id)
                .collect(),
        )
    };
    (
        of(|_| true),
        of(Definition::appends),
        of(Definition::managed),
    )
}

/// The tenant's window as its last answer gave it.
#[derive(Clone, Copy, Debug, Default)]
struct Window {
    /// `X-Ratelimit-Remaining`, less the requests sent since.
    remaining: Option<u64>,
    /// When the window resets, in seconds since the Unix epoch, as
    /// `X-Ratelimit-Reset` said it when heard (read as Sysdig's own client
    /// reads it: [`crate::sysdig::reset_wait`]).
    reset: Option<u64>,
}

impl Window {
    /// How long to wait before the next request, at `now` (seconds since
    /// the epoch): until the reset, plus a second, when no more than
    /// [`RESERVE`] requests remain; at most [`MAX_BACKOFF`]. One sent
    /// request is counted off.
    fn take(&mut self, now: u64) -> Option<Duration> {
        if let (Some(remaining), Some(reset)) = (self.remaining, self.reset)
            && remaining <= RESERVE
        {
            // Waited for once: the next answer says where the window is.
            *self = Self::default();
            if reset >= now {
                return Some(Duration::from_secs(reset - now + 1).min(MAX_BACKOFF));
            }
            return None;
        }
        self.remaining = self.remaining.map(|remaining| remaining.saturating_sub(1));
        None
    }

    /// The window an answer's headers give at `now`, when it gives both.
    fn heard(&mut self, remaining: Option<&str>, reset: Option<&str>, now: jiff::Timestamp) {
        let remaining = remaining.and_then(|value| value.trim().parse::<u64>().ok());
        let reset = reset.and_then(|value| crate::sysdig::reset_wait(value, now));
        if let (Some(remaining), Some(reset)) = (remaining, reset) {
            self.remaining = Some(remaining);
            self.reset = Some(epoch(now).saturating_add(reset.as_secs()));
        }
    }
}

/// `now` in seconds since the Unix epoch (0 before it).
fn epoch(now: jiff::Timestamp) -> u64 {
    u64::try_from(now.as_second()).unwrap_or(0)
}

/// The `Retry-After` a rate-limited answer is waited out by, in whole
/// seconds: its own, else its `X-RateLimit-Reset`, as Sysdig's own client
/// reads them ([`crate::sysdig::rate_limit_wait`]); `None` when neither
/// reads, so [`RATE_LIMIT`]'s 5 s is waited.
fn rate_limited(
    retry_after: Option<&str>,
    reset: Option<&str>,
    now: jiff::Timestamp,
) -> Option<String> {
    crate::sysdig::rate_limit_wait(retry_after, reset, now)
        .map(|nanos| nanos.div_ceil(1_000_000_000).to_string())
}

/// The reader of one tenant.
struct Reader<'a> {
    cx: TenantContext<'a>,
    base: String,
    pacer: &'a Pacer,
    window: Mutex<Window>,
    /// What the read has waited out of rate limits so far.
    waited: Mutex<Duration>,
}

impl Reader<'_> {
    fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    /// A refusal of the read, *status* the HTTP status the tenant answered
    /// (`None` where the refusal is the client's, with no answer to it).
    fn refused(
        &self,
        status: Option<u16>,
        message: String,
        detail: Option<String>,
    ) -> ConnectorError {
        ConnectorError::Refused {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message,
            detail,
            status,
        }
    }

    /// Counts a rate limit's wait (`wait` seconds, else [`RATE_LIMIT`]'s
    /// 5 s, at most [`MAX_BACKOFF`]) against [`MAX_TOTAL_WAIT`]; the read
    /// fails once that is spent.
    fn budget(&self, status: u16, wait: Option<&str>, action: &str) -> Result<(), ConnectorError> {
        let wait = wait
            .and_then(|seconds| seconds.trim().parse::<u64>().ok())
            .map_or(DEFAULT_RETRY_AFTER, Duration::from_secs)
            .min(MAX_BACKOFF);
        let mut waited = self
            .waited
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        *waited = waited.saturating_add(wait);
        if *waited > MAX_TOTAL_WAIT {
            return Err(self.refused(
                Some(status),
                format!(
                    "{action}: tenant {} still rate limited after {} s of waits in all",
                    self.tenant(),
                    MAX_TOTAL_WAIT.as_secs()
                ),
                None,
            ));
        }
        Ok(())
    }

    /// Waits as the tenant's window and the pacer ask, then counts the
    /// request off.
    async fn paced(&self) -> Result<(), ConnectorError> {
        let wait = self
            .window
            .lock()
            .ok()
            .and_then(|mut window| window.take(epoch(jiff::Timestamp::now())));
        if let Some(wait) = wait {
            self.pacer.clock().sleep(wait, self.cx.cancel).await?;
        }
        self.pacer.wait(PACE_KEY, self.cx.cancel).await
    }

    /// One paced `GET` of `path` with `query`, a rate limit waited out; the
    /// answer's body as `T`.
    async fn get<T: for<'de> Deserialize<'de>>(
        &self,
        path: &str,
        query: &[(&str, &str)],
    ) -> Result<T, ConnectorError> {
        let action = match query.first() {
            Some((key, value)) => format!("GET {path}?{key}={value}"),
            None => format!("GET {path}"),
        };
        let mut url = url::Url::parse(&format!("{}{path}", self.base)).map_err(|error| {
            ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: format!("the tenant's url is not a URL: {error}"),
            }
        })?;
        if !query.is_empty() {
            url.query_pairs_mut().extend_pairs(query);
        }
        // The status of the last answer waited out: what the tenant said when
        // the waits ran out (`0`: none yet).
        let last = std::sync::atomic::AtomicU16::new(0);
        let answered = RATE_LIMIT
            .wait_out(self.pacer.clock(), self.cx.cancel, || async {
                self.paced().await?;
                let (answer, retry_after, reset) = self.fetch(url.as_str()).await?;
                last.store(answer.status, std::sync::atomic::Ordering::Relaxed);
                let wait = match answer.status {
                    429 => rate_limited(
                        retry_after.as_deref(),
                        reset.as_deref(),
                        jiff::Timestamp::now(),
                    ),
                    502..=504 => retry_after,
                    _ => return Ok(Attempt::Done(answer)),
                };
                self.budget(answer.status, wait.as_deref(), &action)?;
                Ok::<_, ConnectorError>(Attempt::RateLimited(wait))
            })
            .await?;
        let Some(answer) = answered else {
            return Err(self.refused(
                Some(last.load(std::sync::atomic::Ordering::Relaxed)).filter(|status| *status != 0),
                format!(
                    "{action}: tenant {} still rate limited after {MAX_RATE_LIMITED} waits",
                    self.tenant()
                ),
                None,
            ));
        };
        if matches!(answer.status, 401 | 403) {
            return Err(self.refused(
                Some(answer.status),
                format!(
                    "Tenant {} refused the API token: HTTP {}",
                    self.tenant(),
                    answer.status
                ),
                Some(answer.text_head(300)),
            ));
        }
        if answer.status >= 300 {
            return Err(self.refused(
                Some(answer.status),
                format!("{action}: HTTP {}", answer.status),
                Some(answer.text_head(300)),
            ));
        }
        serde_json::from_slice(&answer.body).map_err(|error| {
            self.refused(
                Some(answer.status),
                format!("{action}: the answer is not what Sysdig lists: {error}"),
                Some(answer.text_head(300)),
            )
        })
    }

    /// One `GET`: the answer, its `Retry-After` and its
    /// `X-RateLimit-Reset`; the window its rate-limit headers give is kept.
    async fn fetch(
        &self,
        url: &str,
    ) -> Result<(Answer, Option<String>, Option<String>), ConnectorError> {
        let token = self.cx.tenant.secret("api_token")?;
        let request = self
            .cx
            .http
            .request(crate::transport::Method::GET, url)
            .header("Accept", "application/json")
            .secret_header("Authorization", format!("Bearer {}", token.expose()))
            .read_only()
            .build()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.to_owned(),
                tenant: self.tenant().to_owned(),
                message: error.describe(),
            })?;
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = self.cx.http.send(request, self.cx.cancel).await?;
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let reset = header("x-ratelimit-reset");
        if let Ok(mut window) = self.window.lock() {
            window.heard(
                header("x-ratelimit-remaining").as_deref(),
                reset.as_deref(),
                jiff::Timestamp::now(),
            );
        }
        let retry_after = header("retry-after");
        let content_type = header("content-type");
        let status = response.status().as_u16();
        let body = self.cx.http.bytes(response, self.cx.cancel).await?;
        Ok((
            Answer::new(status, content_type, body, started.elapsed(), &credentials),
            retry_after,
            reset,
        ))
    }

    /// Each of `names`' definitions at `path` (only those of the name asked
    /// for), by name in `names`' order, [`WORKERS`] requests at a time; the
    /// first failure stops the others.
    async fn definitions(
        &self,
        path: &str,
        names: &[String],
        part: &str,
        progress: &(dyn Fn(Progress<'_>) + Sync),
    ) -> Result<Vec<(String, Vec<Definition>)>, ConnectorError> {
        let next = AtomicUsize::new(0);
        let done = AtomicUsize::new(0);
        let stop = AtomicBool::new(false);
        let found: Mutex<Vec<(usize, Vec<Definition>)>> = Mutex::new(Vec::new());
        let failed: Mutex<Option<ConnectorError>> = Mutex::new(None);
        let worker = || async {
            while !stop.load(Ordering::SeqCst) {
                let index = next.fetch_add(1, Ordering::SeqCst);
                let Some(name) = names.get(index) else {
                    break;
                };
                match self
                    .get::<Vec<Definition>>(path, &[("name", name.as_str())])
                    .await
                {
                    Ok(definitions) => {
                        // Only the name asked for: the endpoint is not
                        // documented to match it exactly.
                        let kept: Vec<Definition> = definitions
                            .into_iter()
                            .filter(|definition| definition.name == *name)
                            .collect();
                        if let Ok(mut found) = found.lock() {
                            found.push((index, kept));
                        }
                        let count = done.fetch_add(1, Ordering::SeqCst) + 1;
                        progress(Progress {
                            part,
                            done: count,
                            total: names.len(),
                        });
                    }
                    Err(error) => {
                        stop.store(true, Ordering::SeqCst);
                        if let Ok(mut failed) = failed.lock() {
                            failed.get_or_insert(error);
                        }
                    }
                }
            }
        };
        let ((), (), (), (), (), ()) =
            tokio::join!(worker(), worker(), worker(), worker(), worker(), worker());
        if let Some(error) = failed.into_inner().ok().flatten() {
            return Err(error);
        }
        let mut found = found.into_inner().unwrap_or_default();
        found.sort_by_key(|(index, _)| *index);
        Ok(found
            .into_iter()
            .filter_map(|(index, definitions)| {
                names.get(index).map(|name| (name.clone(), definitions))
            })
            .collect())
    }
}

/// The names of a summaries listing, each once, sorted.
fn names(summaries: &[Summary]) -> Vec<String> {
    let mut names: Vec<String> = summaries
        .iter()
        .map(|summary| summary.name.clone())
        .filter(|name| !name.is_empty())
        .collect();
    names.sort();
    names.dedup();
    names
}

/// The rule names of the rules' summaries, each once with every id of the
/// name and one source, whatever order Sysdig lists them in: that of the
/// summary with the lowest id among those that name one (by text, between
/// two with the same id), else [`DEFAULT_SOURCE`].
fn rules(summaries: &[Summary]) -> Vec<Rule> {
    let mut out: Vec<(Rule, Vec<(i64, String)>)> = Vec::new();
    for summary in summaries.iter().filter(|summary| !summary.name.is_empty()) {
        let index = match out.iter().position(|(rule, _)| rule.name == summary.name) {
            Some(index) => index,
            None => {
                let mut rule = Rule::default();
                rule.name.clone_from(&summary.name);
                out.push((rule, Vec::new()));
                out.len() - 1
            }
        };
        let (rule, sources) = &mut out[index];
        rule.ids.extend(&summary.ids);
        if let Some(source) = summary.source.clone().filter(|source| !source.is_empty()) {
            let first = summary.ids.iter().min().copied().unwrap_or(i64::MAX);
            sources.push((first, source));
        }
    }
    out.into_iter()
        .map(|(mut rule, sources)| {
            rule.source = sources
                .into_iter()
                .min()
                .map_or_else(|| DEFAULT_SOURCE.to_owned(), |(_, source)| source);
            rule.ids.sort_unstable();
            rule.ids.dedup();
            rule
        })
        .collect()
}

/// `definitions` in the order Falco reads them: those that define the name
/// first, then those that append to it, each by id.
fn in_order(mut definitions: Vec<Definition>) -> Vec<Definition> {
    definitions.sort_by_key(|definition| (definition.appends(), definition.id));
    definitions
}

/// `definitions` by ascending id: the entries' own texts, as the snapshot's
/// `entries` record them.
fn by_id(definitions: &[Definition]) -> impl Iterator<Item = &Definition> {
    let mut sorted: Vec<&Definition> = definitions.iter().collect();
    sorted.sort_by_key(|definition| definition.id);
    sorted.into_iter()
}

fn policy(read: PolicyIn) -> Policy {
    let mut policy = Policy::default();
    policy.id = read.id;
    policy.name = read.name;
    policy.kind = read.kind;
    policy.enabled = read.enabled;
    policy.managed = read.is_default.unwrap_or(false) || read.template_id.is_some_and(|id| id != 0);
    policy
}

/// A macro of its definitions: their conditions joined as Falco appends
/// them.
fn macro_of(name: String, definitions: Vec<Definition>) -> Macro {
    let mut read = Macro::default();
    (read.ids, read.appends, read.managed) = entry_ids(&definitions);
    read.entries = by_id(&definitions)
        .map(|definition| {
            let mut entry = MacroEntry::default();
            entry.id = definition.id;
            entry.condition = definition
                .condition
                .as_ref()
                .map(|condition| condition.condition.clone())
                .unwrap_or_default();
            entry
        })
        .collect();
    read.condition = in_order(definitions)
        .into_iter()
        .filter_map(|definition| definition.condition.map(|condition| condition.condition))
        .filter(|condition| !condition.trim().is_empty())
        .collect::<Vec<String>>()
        .join(" ");
    read.name = name;
    read
}

/// A list of its definitions: their items, an appending definition's after
/// those it appends to.
fn list_of(name: String, definitions: Vec<Definition>) -> List {
    let mut list = List::default();
    (list.ids, list.appends, list.managed) = entry_ids(&definitions);
    list.entries = by_id(&definitions)
        .map(|definition| {
            let mut entry = ListEntry::default();
            entry.id = definition.id;
            entry.items = definition
                .items
                .as_ref()
                .map(|items| items.items.clone())
                .unwrap_or_default();
            entry
        })
        .collect();
    list.items = in_order(definitions)
        .into_iter()
        .flat_map(|definition| definition.items.unwrap_or_default().items)
        .collect();
    list.name = name;
    list
}

/// The tenant's catalogue, read on `pacer` ([`pacer`] for a run), sorted as
/// the snapshot's files are. `progress` hears of each part's requests as
/// they are answered.
///
/// # Errors
///
/// A tenant that refuses the token, cannot be reached, stays rate limited,
/// or answers a request with a failure or with something that is not
/// Sysdig's listing: nothing is returned of a read that failed part way.
pub async fn read(
    cx: TenantContext<'_>,
    pacer: &Pacer,
    progress: &(dyn Fn(Progress<'_>) + Sync),
) -> Result<Snapshot, ConnectorError> {
    let base = cx
        .tenant
        .secret("url")?
        .expose()
        .trim()
        .trim_end_matches('/')
        .to_owned();
    let reader = Reader {
        cx,
        base,
        pacer,
        window: Mutex::new(Window::default()),
        waited: Mutex::new(Duration::ZERO),
    };
    let one = |part: &str| {
        progress(Progress {
            part,
            done: 1,
            total: 1,
        });
    };
    let policies = reader
        .get::<Policies>(POLICIES, &[])
        .await?
        .whole()
        .map_err(|why| reader.refused(None, format!("GET {POLICIES}: {why}"), None))?;
    one("policies");
    let mut rules = rules(&reader.get::<Vec<Summary>>(RULES, &[]).await?);
    let shared: Vec<String> = rules
        .iter()
        .filter(|rule| rule.ids.len() > 1)
        .map(|rule| rule.name.clone())
        .collect();
    for (name, definitions) in reader
        .definitions(RULE_GROUPS, &shared, "rules", progress)
        .await?
    {
        if let Some(rule) = rules.iter_mut().find(|rule| rule.name == name) {
            rule.tunings = definitions
                .iter()
                .filter(|definition| definition.appends() && rule.ids.contains(&definition.id))
                .map(|definition| definition.id)
                .collect();
        }
    }
    one("rules");
    let macro_names = names(&reader.get::<Vec<Summary>>(MACROS, &[]).await?);
    let list_names = names(&reader.get::<Vec<Summary>>(LISTS, &[]).await?);
    let macros = reader
        .definitions(MACRO_GROUPS, &macro_names, "macros", progress)
        .await?;
    let lists = reader
        .definitions(LIST_GROUPS, &list_names, "lists", progress)
        .await?;
    let mut snapshot = Snapshot::default();
    snapshot.policies = policies.into_iter().map(policy).collect();
    snapshot.rules = rules;
    snapshot.macros = macros
        .into_iter()
        .map(|(name, definitions)| macro_of(name, definitions))
        .collect();
    snapshot.lists = lists
        .into_iter()
        .map(|(name, definitions)| list_of(name, definitions))
        .collect();
    Ok(snapshot.sorted())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn summary(name: &str, ids: &[i64], source: Option<&str>) -> Summary {
        Summary {
            ids: ids.to_vec(),
            name: name.to_owned(),
            source: source.map(str::to_owned),
        }
    }

    fn definition(json: &str) -> Definition {
        serde_json::from_str(json).unwrap()
    }

    #[test]
    fn a_snapshots_url_holds_no_credential() {
        assert_eq!(
            shown_url(" https://admin:hunter2@sysdig.example:8443/base/?token=s3cret#x "),
            "https://sysdig.example:8443/base"
        );
        assert_eq!(
            shown_url("https://app.eu3.sysdig.com"),
            "https://app.eu3.sysdig.com"
        );
        assert_eq!(shown_url("https://user@host/"), "https://host");
        assert_eq!(shown_url("not a url"), "");
    }

    #[test]
    fn a_sync_waits_30_s_and_leaves_its_retries_to_the_rate_limit() {
        let settings = http_settings();
        assert_eq!(settings.timeout, Duration::from_secs(30));
        // No transport retry: a 429 is waited out by RATE_LIMIT alone, so
        // the two never stack.
        assert_eq!(settings.retry, RetryPolicy::none());
        assert_ne!(HttpSettings::default().timeout, settings.timeout);
        // As many requests in flight as workers send.
        assert_eq!(settings.max_in_flight, WORKERS);
        assert_ne!(HttpSettings::default().max_in_flight, WORKERS);
    }

    #[test]
    fn names_are_each_once_sorted_and_never_blank() {
        let listed = [
            summary("b", &[1], None),
            summary("a", &[2], None),
            summary("b", &[3], None),
            summary("", &[4], None),
        ];
        assert_eq!(names(&listed), ["a", "b"]);
    }

    #[test]
    fn a_rule_name_holds_every_id_and_its_source_else_syscall() {
        let found = rules(&[
            summary("r", &[8, 7], Some("k8s_audit")),
            summary("s", &[9], None),
            summary("r", &[7, 10], None),
            summary("t", &[11], Some("")),
            summary("", &[12], Some("okta")),
        ]);
        let shown: Vec<(&str, Vec<i64>, &str)> = found
            .iter()
            .map(|rule| (rule.name.as_str(), rule.ids.clone(), rule.source.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                ("r", vec![7, 8, 10], "k8s_audit"),
                ("s", vec![9], "syscall"),
                ("t", vec![11], "syscall"),
            ]
        );
        assert!(found.iter().all(|rule| rule.tunings.is_empty()));
    }

    #[test]
    fn a_names_source_is_its_lowest_ids_whatever_the_order() {
        let found = rules(&[summary("r", &[1], None), summary("r", &[2], Some("okta"))]);
        assert_eq!(found[0].source, "okta");
        for order in [
            [
                summary("r", &[5], Some("b")),
                summary("r", &[3, 9], Some("a")),
            ],
            [
                summary("r", &[3, 9], Some("a")),
                summary("r", &[5], Some("b")),
            ],
        ] {
            assert_eq!(rules(&order)[0].source, "a");
        }
        // The same lowest id: the source by text.
        for order in [
            [summary("r", &[], Some("y")), summary("r", &[], Some("x"))],
            [summary("r", &[], Some("x")), summary("r", &[], Some("y"))],
        ] {
            assert_eq!(rules(&order)[0].source, "x");
        }
    }

    #[test]
    fn a_wrapped_listing_that_pages_is_refused() {
        let read = |json: &str| serde_json::from_str::<Policies>(json).unwrap().whole();
        assert_eq!(read(r#"[{"id": 1}]"#).unwrap().len(), 1);
        assert_eq!(read(r#"{"policies": [{"id": 1}]}"#).unwrap().len(), 1);
        assert_eq!(
            read(r#"{"data": [{"id": 1}], "next": null, "total": 1}"#)
                .unwrap()
                .len(),
            1
        );
        assert_eq!(
            read(r#"{"data": [{"id": 1}], "nextCursor": "abc"}"#).unwrap_err(),
            "the listing is paged, and a sync reads whole listings"
        );
        assert_eq!(
            read(r#"{"policies": [{"id": 1}], "total": 2}"#).unwrap_err(),
            "the listing holds 1 of the tenant's 2 policies"
        );
    }

    #[test]
    fn a_macros_entries_hold_each_own_condition_by_id() {
        let read = macro_of(
            "m".into(),
            vec![
                definition(
                    r#"{"id": 9, "name": "m", "append": true, "condition": {"condition": "and b"}}"#,
                ),
                definition(r#"{"id": 3, "name": "m", "condition": {"condition": "x"}}"#),
                definition(r#"{"id": 5, "name": "m", "append": true}"#),
            ],
        );
        let own: Vec<(i64, &str)> = read
            .entries
            .iter()
            .map(|entry| (entry.id, entry.condition.as_str()))
            .collect();
        assert_eq!(own, [(3, "x"), (5, ""), (9, "and b")]);
        assert_eq!(read.condition, "x and b");
    }

    #[test]
    fn a_lists_entries_hold_each_own_items_by_id() {
        let list = list_of(
            "l".into(),
            vec![
                definition(r#"{"id": 8, "name": "l", "append": true, "items": {"items": ["c"]}}"#),
                definition(r#"{"id": 2, "name": "l", "items": {"items": ["a", "b"]}}"#),
                definition(r#"{"id": 6, "name": "l", "append": true}"#),
            ],
        );
        let own: Vec<(i64, Vec<&str>)> = list
            .entries
            .iter()
            .map(|entry| (entry.id, entry.items.iter().map(String::as_str).collect()))
            .collect();
        assert_eq!(own, [(2, vec!["a", "b"]), (6, vec![]), (8, vec!["c"])]);
        assert_eq!(list.items, ["a", "b", "c"]);
    }

    #[test]
    fn definitions_join_as_falco_appends_them() {
        let read = macro_of(
            "m".into(),
            vec![
                definition(
                    r#"{"id": 9, "name": "m", "append": true, "condition": {"condition": "and b"}}"#,
                ),
                definition(
                    r#"{"id": 5, "name": "m", "append": true, "condition": {"condition": "and a"}}"#,
                ),
                definition(r#"{"id": 7, "name": "m", "condition": {"condition": "x"}}"#),
                definition(r#"{"id": 8, "name": "m", "condition": {"condition": " "}}"#),
            ],
        );
        assert_eq!(read.condition, "x and a and b");
        assert_eq!(read.name, "m");
        assert_eq!(read.ids, [5, 7, 8, 9]);
        assert_eq!(read.appends, [5, 9]);
        assert!(read.managed.is_empty());
        let list = list_of(
            "l".into(),
            vec![
                definition(r#"{"id": 2, "name": "l", "append": true, "items": {"items": ["c"]}}"#),
                definition(r#"{"id": 1, "name": "l", "items": {"items": ["b", "a"]}}"#),
            ],
        );
        assert_eq!(list.items, ["b", "a", "c"]);
        assert_eq!(list.ids, [1, 2]);
        assert_eq!(list.appends, [2]);
        let empty = list_of("e".into(), vec![definition(r#"{"id": 3, "name": "e"}"#)]);
        assert!(empty.items.is_empty());
    }

    #[test]
    fn an_entry_sysdig_wrote_is_managed() {
        let read = list_of(
            "shells".into(),
            vec![
                definition(
                    r#"{"id": 8, "name": "shells", "origin": "Sysdig", "items": {"items": ["sh"]}}"#,
                ),
                definition(
                    r#"{"id": 12, "name": "shells", "origin": "Secure UI", "append": true,
                       "items": {"items": ["zsh"]}}"#,
                ),
                definition(r#"{"id": 3, "name": "shells", "append": true}"#),
            ],
        );
        assert_eq!(read.ids, [3, 8, 12]);
        assert_eq!(read.appends, [3, 12]);
        assert_eq!(read.managed, [8]);
        assert_eq!(read.items, ["sh", "zsh"]);
    }

    #[test]
    fn a_rule_appends_in_its_details() {
        assert!(definition(r#"{"id": 1, "details": {"append": true}}"#).appends());
        assert!(definition(r#"{"id": 1, "append": true}"#).appends());
        assert!(!definition(r#"{"id": 1, "details": {"append": false}}"#).appends());
        assert!(!definition(r#"{"id": 1}"#).appends());
    }

    #[test]
    fn a_policy_is_managed_by_its_template_or_its_default_flag() {
        let read = |json: &str| policy(serde_json::from_str(json).unwrap());
        assert!(read(r#"{"id": 1, "templateId": 7}"#).managed);
        assert!(read(r#"{"id": 1, "templateId": -1}"#).managed);
        assert!(read(r#"{"id": 1, "templateId": 0, "isDefault": true}"#).managed);
        assert!(!read(r#"{"id": 1, "templateId": 0, "isDefault": false}"#).managed);
        let custom = read(r#"{"id": 1, "name": "p", "type": "falco", "templateId": null}"#);
        assert!(!custom.managed);
        assert!(!custom.enabled);
        assert_eq!((custom.name.as_str(), custom.kind.as_str()), ("p", "falco"));
    }

    /// The epoch second the window tests count from: a Unix time, as
    /// Sysdig sends its reset.
    const NOW: u64 = 1_800_000_000;

    fn at(second: u64) -> jiff::Timestamp {
        jiff::Timestamp::from_second(i64::try_from(second).unwrap()).unwrap()
    }

    #[test]
    fn the_window_waits_for_its_reset_once_the_reserve_is_reached() {
        let mut window = Window::default();
        // No headers yet: no wait.
        assert_eq!(window.take(NOW), None);
        window.heard(Some("9"), Some(&(NOW + 30).to_string()), at(NOW));
        // 9, then 8 remain: above the reserve.
        assert_eq!(window.take(NOW), None);
        assert_eq!(window.take(NOW), None);
        assert_eq!(window.remaining, Some(RESERVE));
        // At the reserve: until the reset, and a second.
        assert_eq!(window.take(NOW), Some(Duration::from_secs(31)));
        // Waited once: nothing more until an answer says where it is.
        assert_eq!(window.take(NOW), None);
        // A reset already past waits for nothing; a far one at most the cap.
        window.heard(Some("0"), Some(&(NOW - 50).to_string()), at(NOW));
        assert_eq!(window.take(NOW), Some(Duration::from_secs(1)));
        window.heard(Some("0"), Some(&(NOW + 100_000).to_string()), at(NOW));
        assert_eq!(window.take(NOW), Some(MAX_BACKOFF));
        // A small reset counts seconds from now, as Sysdig's client reads it.
        window.heard(Some("3"), Some("20"), at(NOW));
        assert_eq!(window.take(NOW), Some(Duration::from_secs(21)));
        // A reset that has passed by the time of the next request.
        window.heard(Some("3"), Some("20"), at(NOW));
        assert_eq!(window.take(NOW + 40), None);
    }

    #[test]
    fn a_window_needs_both_headers_as_numbers() {
        let mut window = Window::default();
        window.heard(Some("3"), None, at(NOW));
        window.heard(None, Some("100"), at(NOW));
        window.heard(Some("x"), Some("100"), at(NOW));
        window.heard(Some("3"), Some("soon"), at(NOW));
        assert!(window.remaining.is_none() && window.reset.is_none());
        window.heard(Some(" 3 "), Some("100"), at(NOW));
        assert_eq!((window.remaining, window.reset), (Some(3), Some(NOW + 100)));
    }

    #[test]
    fn a_rate_limit_waits_its_retry_after_then_its_reset_in_whole_seconds() {
        assert_eq!(
            rate_limited(Some("2"), Some("9"), at(NOW)),
            Some("2".to_owned())
        );
        assert_eq!(
            rate_limited(Some("x"), Some("9"), at(NOW)),
            Some("9".to_owned())
        );
        assert_eq!(
            rate_limited(None, Some(&(NOW + 7).to_string()), at(NOW)),
            Some("7".to_owned())
        );
        // Neither reads: the policy's own 5 s.
        assert_eq!(rate_limited(None, Some("x"), at(NOW)), None);
        assert_eq!(rate_limited(None, None, at(NOW)), None);
    }
}
