//! `opentide sync sysdig`'s read of a stand-in Sysdig Secure tenant
//! (wiremock, synthetic catalogue): every request a `GET`, a `429` waited
//! out, the snapshot sorted, a failure failing the whole read (#3452).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::pace::{Clock, Pacer};
use opentide_connectors::sysdig_catalog::{self, Progress};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{header, method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// A clock that sleeps by moving its time, and records each sleep.
#[derive(Default)]
struct Recorded {
    now: Mutex<Duration>,
    slept: Mutex<Vec<Duration>>,
}

impl Clock for Recorded {
    fn now(&self) -> Duration {
        *self.now.lock().unwrap()
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        _cancel: &'a CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<(), ConnectorError>> {
        *self.now.lock().unwrap() += duration;
        self.slept.lock().unwrap().push(duration);
        Box::pin(async { Ok(()) })
    }
}

struct Stand {
    server: MockServer,
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
    clock: Arc<Recorded>,
}

impl Stand {
    async fn start() -> Self {
        let server = MockServer::start().await;
        let setup = format!(
            "url = \"{}/\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            server.uri()
        );
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let env = Environment::default().with("SYSDIG_SECURE_API_TOKEN", "stand-in-token");
        let tenant = Tenant::from_setup(
            "sysdig",
            "eu3",
            &setup,
            &env,
            Resolve::Required,
            &sysdig_catalog::http_settings(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            clock: Arc::new(Recorded::default()),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }

    fn pacer(&self, calls: usize) -> Pacer {
        let clock: Arc<dyn Clock> = Arc::clone(&self.clock) as Arc<dyn Clock>;
        Pacer::with_clock(calls, sysdig_catalog::PACE_WINDOW, clock)
    }

    async fn on(&self, route: &str, body: serde_json::Value) {
        Mock::given(method("GET"))
            .and(path(route))
            .and(header("authorization", "Bearer stand-in-token"))
            .respond_with(ResponseTemplate::new(200).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    async fn group(&self, route: &str, name: &str, body: serde_json::Value) {
        Mock::given(method("GET"))
            .and(path(route))
            .and(query_param("name", name))
            .respond_with(ResponseTemplate::new(200).set_body_json(body))
            .mount(&self.server)
            .await;
    }

    /// A synthetic tenant: three policies (a custom one, one from a
    /// template, a default one), two rule names (one a base rule and its
    /// tuning), two macros (one with an appended definition), one list.
    async fn catalogue(&self) {
        self.on(
            sysdig_catalog::POLICIES,
            serde_json::json!([
                {"id": 20, "name": "Custom", "type": "falco", "enabled": true,
                 "origin": "Secure UI", "templateId": 0, "ruleNames": ["b rule", "a rule"],
                 "rules": [], "version": 3},
                {"id": 10, "name": "Managed", "type": "awscloudtrail", "enabled": false,
                 "origin": "Sysdig", "templateId": 7, "ruleNames": []},
                {"id": 15, "name": "Default", "type": "falco", "enabled": true,
                 "origin": "Sysdig", "templateId": 0, "isDefault": true, "ruleNames": []},
            ]),
        )
        .await;
        self.on(
            sysdig_catalog::RULES,
            serde_json::json!([
                {"ids": [3, 2], "name": "b rule", "ruleType": "FALCO",
                 "publishedBys": [{"origin": "Secure UI", "versionId": ""}]},
                {"ids": [1], "name": "a rule", "source": "awscloudtrail",
                 "publishedBys": [{"origin": "Sysdig", "versionId": "1.0.0"}]},
            ]),
        )
        .await;
        self.on(
            sysdig_catalog::MACROS,
            serde_json::json!([
                {"ids": [5, 6], "name": "spawned", "publishedBys": []},
                {"ids": [4], "name": "container", "publishedBys": []},
            ]),
        )
        .await;
        self.on(
            sysdig_catalog::LISTS,
            serde_json::json!([{"ids": [8], "name": "shells", "publishedBys": []}]),
        )
        .await;
        self.group(
            sysdig_catalog::MACRO_GROUPS,
            "spawned",
            serde_json::json!([
                {"id": 6, "name": "spawned", "origin": "Secure UI", "versionId": null,
                 "append": true, "condition": {"condition": "and proc.name != x"}},
                {"id": 5, "name": "spawned", "origin": "Sysdig", "versionId": "1.2.0",
                 "append": false, "condition": {"condition": "evt.type = execve"}},
                {"id": 99, "name": "spawned_other", "origin": "Sysdig",
                 "condition": {"condition": "x"}},
            ]),
        )
        .await;
        self.group(
            sysdig_catalog::MACRO_GROUPS,
            "container",
            serde_json::json!([{"id": 4, "name": "container", "origin": "Sysdig",
                 "versionId": "1.2.0", "condition": {"condition": "container.id != host"}}]),
        )
        .await;
        // The one name with two rules: its base rule and a tuning.
        self.group(
            sysdig_catalog::RULE_GROUPS,
            "b rule",
            serde_json::json!([
                {"id": 2, "name": "b rule", "details": {"append": false, "ruleType": "FALCO"}},
                {"id": 3, "name": "b rule", "details": {"append": true, "ruleType": "FALCO"}},
            ]),
        )
        .await;
        self.group(
            sysdig_catalog::LIST_GROUPS,
            "shells",
            serde_json::json!([{"id": 8, "name": "shells", "origin": "Sysdig",
                 "versionId": "1.2.0", "items": {"items": ["zsh", "bash"]}}]),
        )
        .await;
    }
}

fn quiet(_: Progress<'_>) {}

#[tokio::test(flavor = "multi_thread")]
async fn a_read_gets_every_part_sorted_with_get_requests_only() {
    let stand = Stand::start().await;
    stand.catalogue().await;
    let heard: Mutex<Vec<(String, usize, usize)>> = Mutex::new(Vec::new());
    let progress = |step: Progress<'_>| {
        heard
            .lock()
            .unwrap()
            .push((step.part.to_owned(), step.done, step.total));
    };
    let snapshot = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &progress)
        .await
        .unwrap();

    // By id; managed from a template or the default flag.
    let policies: Vec<(i64, &str, bool, bool)> = snapshot
        .policies
        .iter()
        .map(|policy| {
            (
                policy.id,
                policy.kind.as_str(),
                policy.managed,
                policy.enabled,
            )
        })
        .collect();
    assert_eq!(
        policies,
        [
            (10, "awscloudtrail", true, false),
            (15, "falco", true, true),
            (20, "falco", false, true)
        ]
    );

    // One entry per name: its ids, its tunings, its source (syscall when
    // Sysdig names none).
    let rules: Vec<(&str, Vec<i64>, Vec<i64>, &str)> = snapshot
        .rules
        .iter()
        .map(|rule| {
            (
                rule.name.as_str(),
                rule.ids.clone(),
                rule.tunings.clone(),
                rule.source.as_str(),
            )
        })
        .collect();
    assert_eq!(
        rules,
        [
            ("a rule", vec![1], vec![], "awscloudtrail"),
            ("b rule", vec![2, 3], vec![3], "syscall")
        ]
    );

    // One entry per macro, an appended definition after its base; only the
    // name asked for.
    let macros: Vec<(&str, &str)> = snapshot
        .macros
        .iter()
        .map(|m| (m.name.as_str(), m.condition.as_str()))
        .collect();
    assert_eq!(
        macros,
        [
            ("container", "container.id != host"),
            ("spawned", "evt.type = execve and proc.name != x"),
        ]
    );
    assert_eq!(snapshot.lists.len(), 1);
    assert_eq!(snapshot.lists[0].items, ["zsh", "bash"]);

    let requests = stand.server.received_requests().await.unwrap();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() == "GET")
    );
    // The policies, three summaries, one rule name's group, two macros and
    // one list: no more. A rule name with one id needs no group.
    assert_eq!(requests.len(), 8);
    let groups: Vec<String> = requests
        .iter()
        .filter(|request| request.url.path() == sysdig_catalog::RULE_GROUPS)
        .map(|request| request.url.query().unwrap_or_default().to_owned())
        .collect();
    assert_eq!(groups, ["name=b+rule"]);
    let heard = heard.into_inner().unwrap();
    assert!(heard.contains(&("macros".to_owned(), 2, 2)), "{heard:?}");
    assert!(heard.contains(&("lists".to_owned(), 1, 1)), "{heard:?}");
    assert!(heard.contains(&("rules".to_owned(), 1, 1)), "{heard:?}");
    assert!(heard.contains(&("policies".to_owned(), 1, 1)), "{heard:?}");
    // Nothing was waited for.
    assert!(stand.clock.slept.lock().unwrap().is_empty());
}

/// The tenant's `X-Ratelimit-*` headers pace the read: once no more than
/// the reserve remains in its window, the next request waits for the
/// reset.
#[tokio::test(flavor = "multi_thread")]
async fn the_tenants_rate_limit_headers_pace_the_read() {
    let stand = Stand::start().await;
    let reset = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        + 20;
    Mock::given(method("GET"))
        .and(path(sysdig_catalog::POLICIES))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(serde_json::json!([]))
                .insert_header("X-Ratelimit-Limit", "1000")
                .insert_header("X-Ratelimit-Remaining", "3")
                .insert_header("X-Ratelimit-Reset", reset.to_string().as_str()),
        )
        .mount(&stand.server)
        .await;
    stand.on(sysdig_catalog::RULES, serde_json::json!([])).await;
    stand
        .on(sysdig_catalog::MACROS, serde_json::json!([]))
        .await;
    stand.on(sysdig_catalog::LISTS, serde_json::json!([])).await;
    sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap();
    let slept = stand.clock.slept.lock().unwrap().clone();
    assert_eq!(slept.len(), 1, "{slept:?}");
    // Until the reset and a second (the test's clock may tick once).
    let waited = slept[0].as_secs();
    assert!((20..=21).contains(&waited), "{slept:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn the_same_tenant_reads_the_same_snapshot_and_the_same_files() {
    let stand = Stand::start().await;
    stand.catalogue().await;
    let first = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap();
    let second = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap();
    assert_eq!(first, second);
    assert_eq!(first.files(), second.files());
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rate_limited_request_is_waited_out_and_sent_again() {
    let stand = Stand::start().await;
    // The first listing of the lists is refused for the rate limit, once,
    // with no Retry-After: Sysdig's own 5 s is waited.
    Mock::given(method("GET"))
        .and(path(sysdig_catalog::LISTS))
        .respond_with(
            ResponseTemplate::new(429)
                .set_body_string(r#"{"message":"Too many requests, retry in 5 seconds"}"#),
        )
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    // A gateway's 503 on a group, with a Retry-After of 2 s, is waited too.
    Mock::given(method("GET"))
        .and(path(sysdig_catalog::MACRO_GROUPS))
        .and(query_param("name", "container"))
        .respond_with(ResponseTemplate::new(503).insert_header("Retry-After", "2"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.catalogue().await;
    let snapshot = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap();
    assert_eq!(snapshot.lists.len(), 1);
    assert_eq!(snapshot.macros.len(), 2);
    let mut slept = stand.clock.slept.lock().unwrap().clone();
    slept.sort();
    assert_eq!(slept, [Duration::from_secs(2), Duration::from_secs(5)]);
}

#[tokio::test(flavor = "multi_thread")]
async fn the_requests_are_paced_to_the_window() {
    let stand = Stand::start().await;
    stand.catalogue().await;
    // Four calls a window: the eight requests wait for a second window.
    sysdig_catalog::read(stand.cx(), &stand.pacer(4), &quiet)
        .await
        .unwrap();
    let waited: Duration = stand.clock.slept.lock().unwrap().iter().sum();
    assert!(waited >= sysdig_catalog::PACE_WINDOW, "{waited:?}");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_tenant_still_rate_limited_fails_the_read() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(429))
        .mount(&stand.server)
        .await;
    let error = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("still rate limited after 30 waits"),
        "{error}"
    );
    let requests = stand.server.received_requests().await.unwrap();
    assert_eq!(requests.len(), 31);
}

/// The waits of a read are bounded in all: a tenant that asks 100 s every
/// time fails the read once ten minutes of waits are spent.
#[tokio::test(flavor = "multi_thread")]
async fn a_read_waits_out_rate_limits_for_ten_minutes_at_most_in_all() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(429).insert_header("Retry-After", "100"))
        .mount(&stand.server)
        .await;
    let error = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "GET /api/v2/policies: tenant eu3 still rate limited after 600 s of waits in all"
    );
    // Six waits of 100 s are the budget; the seventh answer ends the read.
    let requests = stand.server.received_requests().await.unwrap();
    assert_eq!(requests.len(), 7);
    let waited: Duration = stand.clock.slept.lock().unwrap().iter().sum();
    assert_eq!(waited, Duration::from_secs(600));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_refused_token_names_the_tenant() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(401).set_body_string("unauthorized"))
        .mount(&stand.server)
        .await;
    let error = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "Tenant eu3 refused the API token: HTTP 401"
    );
    assert!(!format!("{error:?}").contains("stand-in-token"));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_failed_group_fails_the_whole_read() {
    let stand = Stand::start().await;
    Mock::given(method("GET"))
        .and(path(sysdig_catalog::LIST_GROUPS))
        .respond_with(ResponseTemplate::new(500).set_body_string("boom"))
        .with_priority(1)
        .mount(&stand.server)
        .await;
    stand.catalogue().await;
    let error = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "GET /api/secure/falco/lists/groups?name=shells: HTTP 500"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn an_answer_that_is_not_a_listing_fails_the_read() {
    let stand = Stand::start().await;
    stand
        .on(
            sysdig_catalog::POLICIES,
            serde_json::json!({"unexpected": true}),
        )
        .await;
    let error = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap_err();
    assert!(
        error
            .to_string()
            .starts_with("GET /api/v2/policies: the answer is not what Sysdig lists"),
        "{error}"
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn wrapped_policies_are_read_too() {
    let stand = Stand::start().await;
    stand
        .on(
            sysdig_catalog::POLICIES,
            serde_json::json!({"data": [{"id": 1, "name": "p", "type": "falco"}]}),
        )
        .await;
    stand.on(sysdig_catalog::RULES, serde_json::json!([])).await;
    stand
        .on(sysdig_catalog::MACROS, serde_json::json!([]))
        .await;
    stand.on(sysdig_catalog::LISTS, serde_json::json!([])).await;
    let snapshot = sysdig_catalog::read(stand.cx(), &stand.pacer(900), &quiet)
        .await
        .unwrap();
    assert_eq!(snapshot.policies.len(), 1);
    assert_eq!(snapshot.counts().macros, 0);
}
