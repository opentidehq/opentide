//! A Sysdig Secure tenant's catalogue, read for `opentide sync sysdig`
//! (#3452): its runtime policies, rules, macros and lists, as
//! [`opentide_workspace::catalogs::sysdig::Snapshot`] holds them.
//!
//! Read only: every request is a `GET`.
//!
//! - `/api/v2/policies`: the policies (a list, or a list wrapped in
//!   `policies` or `data`);
//! - `/api/secure/rules/summaries`: each rule's name, ids, source and
//!   publisher; never a condition;
//! - `/api/secure/falco/macros/summaries` and
//!   `/api/secure/falco/lists/summaries`: the names, then
//!   `.../groups?name=<name>` once per name for every definition's
//!   condition or items (the endpoint takes one name per request).
//!
//! Sysdig answers each listing whole: none of them pages (EU3, December
//! 2026: 46 policies, 1,302 rules, 905 macros and 385 lists, each in one
//! answer).
//!
//! A tenant with Sysdig's catalogue takes about 1,300 requests, more than
//! the 1,000 its rate limit allows in a window, so the requests are paced
//! ([`PACED_CALLS`] in any [`PACE_WINDOW`], on the caller's [`Pacer`]) and
//! [`WORKERS`] are in flight at once. A `429`, or a gateway's `502`, `503`
//! or `504`, is waited out ([`RATE_LIMIT`]: the answer's `Retry-After`, else
//! the 5 s Sysdig's `429` asks) and the same `GET` sent again. Any other
//! failure fails the read: a snapshot is all of the tenant or nothing.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use opentide_workspace::catalogs::sysdig::{List, Macro, Policy, Rule, Snapshot};
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::TenantContext;
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::pace::Pacer;
use crate::retry::{Attempt, RetryPolicy};
use crate::sysdig::PLATFORM;

/// Requests in any [`PACE_WINDOW`]: below the tenant's 1,000, leaving room
/// for whatever else uses the token.
pub const PACED_CALLS: usize = 900;
/// The window of [`PACED_CALLS`].
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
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
/// The pacer's one key: the limit is the token's.
const PACE_KEY: u64 = 0;

/// The policies.
pub const POLICIES: &str = "/api/v2/policies";
/// The rules' summaries.
pub const RULES: &str = "/api/secure/rules/summaries";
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

/// How the tenant is reached for a sync: 30 s, and no transport retries:
/// the reader waits out a rate limit itself ([`RATE_LIMIT`]), so the two
/// never stack.
pub fn http_settings() -> HttpSettings {
    HttpSettings {
        timeout: REQUEST_TIMEOUT,
        retry: RetryPolicy::none(),
        ..HttpSettings::default()
    }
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

/// A summary's publisher.
#[derive(Clone, Debug, Default, Deserialize)]
struct Publisher {
    #[serde(default)]
    origin: Option<String>,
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
    #[serde(default, rename = "publishedBys")]
    published_bys: Vec<Publisher>,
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
    #[serde(default)]
    origin: Option<String>,
    #[serde(default, rename = "templateId")]
    template_id: Option<i64>,
    #[serde(default, rename = "ruleNames")]
    rule_names: Vec<String>,
}

/// A listing of policies: a list, or one wrapped in `policies` or `data`.
#[derive(Deserialize)]
#[serde(untagged)]
enum Policies {
    List(Vec<PolicyIn>),
    Wrapped {
        #[serde(alias = "data")]
        policies: Vec<PolicyIn>,
    },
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

/// One definition of a macro or a list, as `groups?name=` answers it.
#[derive(Clone, Debug, Deserialize)]
struct Definition {
    id: i64,
    #[serde(default)]
    name: String,
    #[serde(default)]
    origin: Option<String>,
    #[serde(default, rename = "versionId")]
    version_id: Option<String>,
    #[serde(default)]
    append: bool,
    #[serde(default)]
    condition: Option<ConditionIn>,
    #[serde(default)]
    items: Option<ItemsIn>,
}

/// The reader of one tenant.
struct Reader<'a> {
    cx: TenantContext<'a>,
    base: String,
    pacer: &'a Pacer,
}

impl Reader<'_> {
    fn tenant(&self) -> &str {
        &self.cx.tenant.label.tenant
    }

    fn refused(&self, message: String, detail: Option<String>) -> ConnectorError {
        ConnectorError::Refused {
            platform: PLATFORM.to_owned(),
            tenant: self.tenant().to_owned(),
            message,
            detail,
        }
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
        let answered = RATE_LIMIT
            .wait_out(self.pacer.clock(), self.cx.cancel, || async {
                self.pacer.wait(PACE_KEY, self.cx.cancel).await?;
                let (answer, retry_after) = self.fetch(url.as_str()).await?;
                Ok::<_, ConnectorError>(if matches!(answer.status, 429 | 502 | 503 | 504) {
                    Attempt::RateLimited(retry_after)
                } else {
                    Attempt::Done(answer)
                })
            })
            .await?;
        let Some(answer) = answered else {
            return Err(self.refused(
                format!(
                    "{action}: tenant {} still rate limited after {MAX_RATE_LIMITED} waits",
                    self.tenant()
                ),
                None,
            ));
        };
        if matches!(answer.status, 401 | 403) {
            return Err(self.refused(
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
                format!("{action}: HTTP {}", answer.status),
                Some(answer.text_head(300)),
            ));
        }
        serde_json::from_slice(&answer.body).map_err(|error| {
            self.refused(
                format!("{action}: the answer is not what Sysdig lists: {error}"),
                Some(answer.text_head(300)),
            )
        })
    }

    /// One `GET`: the answer and its `Retry-After`.
    async fn fetch(&self, url: &str) -> Result<(Answer, Option<String>), ConnectorError> {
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
        let header = |name: crate::transport::HeaderName| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let retry_after = header(crate::transport::header::RETRY_AFTER);
        let content_type = header(crate::transport::header::CONTENT_TYPE);
        let status = response.status().as_u16();
        let body = self.cx.http.bytes(response, self.cx.cancel).await?;
        Ok((
            Answer::new(status, content_type, body, started.elapsed(), &credentials),
            retry_after,
        ))
    }

    /// Each of `names`' definitions at `path`, [`WORKERS`] requests at a
    /// time; the first failure stops the others.
    async fn definitions(
        &self,
        path: &str,
        names: &[String],
        part: &str,
        progress: &(dyn Fn(Progress<'_>) + Sync),
    ) -> Result<Vec<Definition>, ConnectorError> {
        let next = AtomicUsize::new(0);
        let done = AtomicUsize::new(0);
        let stop = AtomicBool::new(false);
        let found: Mutex<Vec<Definition>> = Mutex::new(Vec::new());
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
                        let mut kept: Vec<Definition> = definitions
                            .into_iter()
                            .filter(|definition| definition.name == *name)
                            .collect();
                        if let Ok(mut found) = found.lock() {
                            found.append(&mut kept);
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
        Ok(found.into_inner().unwrap_or_default())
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

/// The rules of the rules' summaries: one per id, with the publisher of the
/// same position, else the first.
fn rules(summaries: Vec<Summary>) -> Vec<Rule> {
    let mut out = Vec::new();
    for summary in summaries {
        for (index, id) in summary.ids.iter().enumerate() {
            let origin = summary
                .published_bys
                .get(index)
                .or_else(|| summary.published_bys.first())
                .and_then(|publisher| publisher.origin.clone())
                .unwrap_or_default();
            out.push(Rule {
                id: *id,
                name: summary.name.clone(),
                source: summary.source.clone().unwrap_or_default(),
                origin,
            });
        }
    }
    out
}

fn policy(policy: PolicyIn) -> Policy {
    Policy {
        id: policy.id,
        name: policy.name,
        kind: policy.kind,
        enabled: policy.enabled,
        origin: policy.origin.unwrap_or_default(),
        template_id: policy.template_id.unwrap_or_default(),
        rule_names: policy.rule_names,
    }
}

fn macro_of(definition: Definition) -> Macro {
    Macro {
        id: definition.id,
        name: definition.name,
        condition: definition.condition.unwrap_or_default().condition,
        origin: definition.origin.unwrap_or_default(),
        version: definition.version_id.unwrap_or_default(),
        append: definition.append,
    }
}

fn list_of(definition: Definition) -> List {
    List {
        id: definition.id,
        name: definition.name,
        items: definition.items.unwrap_or_default().items,
        origin: definition.origin.unwrap_or_default(),
        version: definition.version_id.unwrap_or_default(),
        append: definition.append,
    }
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
    let reader = Reader { cx, base, pacer };
    let one = |part: &str| {
        progress(Progress {
            part,
            done: 1,
            total: 1,
        });
    };
    let policies = match reader.get::<Policies>(POLICIES, &[]).await? {
        Policies::List(policies) | Policies::Wrapped { policies } => policies,
    };
    one("policies");
    let rule_summaries: Vec<Summary> = reader.get(RULES, &[]).await?;
    one("rules");
    let macro_names = names(&reader.get::<Vec<Summary>>(MACROS, &[]).await?);
    let list_names = names(&reader.get::<Vec<Summary>>(LISTS, &[]).await?);
    let macros = reader
        .definitions(MACRO_GROUPS, &macro_names, "macros", progress)
        .await?;
    let lists = reader
        .definitions(LIST_GROUPS, &list_names, "lists", progress)
        .await?;
    Ok(Snapshot {
        policies: policies.into_iter().map(policy).collect(),
        macros: macros.into_iter().map(macro_of).collect(),
        lists: lists.into_iter().map(list_of).collect(),
        rules: rules(rule_summaries),
    }
    .sorted())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn summary(name: &str, ids: &[i64], origins: &[&str]) -> Summary {
        Summary {
            ids: ids.to_vec(),
            name: name.to_owned(),
            source: Some("syscall".to_owned()),
            published_bys: origins
                .iter()
                .map(|origin| Publisher {
                    origin: Some((*origin).to_owned()),
                })
                .collect(),
        }
    }

    #[test]
    fn names_are_each_once_sorted_and_never_blank() {
        let listed = [
            summary("b", &[1], &[]),
            summary("a", &[2], &[]),
            summary("b", &[3], &[]),
            summary("", &[4], &[]),
        ];
        assert_eq!(names(&listed), ["a", "b"]);
    }

    #[test]
    fn a_rule_with_several_ids_is_a_rule_per_id_with_its_publisher() {
        let found = rules(vec![
            summary("r", &[7, 8], &["Sysdig", "Secure UI"]),
            summary("s", &[9, 10], &["Sysdig"]),
            summary("t", &[11], &[]),
        ]);
        let shown: Vec<(i64, &str, &str)> = found
            .iter()
            .map(|rule| (rule.id, rule.name.as_str(), rule.origin.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                (7, "r", "Sysdig"),
                (8, "r", "Secure UI"),
                (9, "s", "Sysdig"),
                (10, "s", "Sysdig"),
                (11, "t", ""),
            ]
        );
        assert!(found.iter().all(|rule| rule.source == "syscall"));
    }

    #[test]
    fn a_definition_without_its_body_reads_as_empty() {
        let definition: Definition = serde_json::from_str(r#"{"id": 3, "name": "m"}"#).unwrap();
        let read = macro_of(definition.clone());
        assert_eq!((read.condition.as_str(), read.version.as_str()), ("", ""));
        assert!(!read.append);
        assert!(list_of(definition).items.is_empty());
    }

    #[test]
    fn a_policy_without_a_template_or_an_origin_is_the_tenants() {
        let read: PolicyIn =
            serde_json::from_str(r#"{"id": 1, "name": "p", "type": "falco", "templateId": null}"#)
                .unwrap();
        let read = policy(read);
        assert_eq!(read.template_id, 0);
        assert_eq!(read.origin, "");
        assert!(!read.enabled);
        assert!(!read.managed());
    }
}
