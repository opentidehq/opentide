//! CrowdStrike's marker listing (`Session::list_marked`, #4233) against a
//! stand-in tenant (wiremock): the rule ids paged 100 at a time, the
//! rules of each page read by id, the marker each description ends with, and
//! the failures.
//! Every answer is synthetic, written from the shapes `crowdstrike.rs` reads.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_compile::marker::{Marked, ids_marked};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::crowdstrike::Session;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const IDS: &str = "/correlation-rules/queries/rules/v1";
const RULES: &str = "/correlation-rules/entities/rules/v1";
const OURS: &str = "00000000-0000-4000-8003-0000000000ab";
const OTHER: &str = "00000000-0000-4000-8003-0000000000ac";

fn tenant() -> (Tenant, HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(
        "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\n\
         client_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
    )
    .unwrap();
    let env = Environment::default().with("CROWDSTRIKE_CLIENT_SECRET", "cs-s3cr3t");
    let settings = HttpSettings::default();
    let tenant = Tenant::from_setup(
        "crowdstrike",
        "soc",
        &setup,
        &env,
        Mode::Required,
        &settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

async fn server() -> MockServer {
    let server = MockServer::start().await;
    Mock::given(method("POST"))
        .and(path("/oauth2/token"))
        .respond_with(ResponseTemplate::new(201).set_body_json(
            serde_json::json!({"access_token": "tok-1", "expires_in": 1799, "token_type": "bearer"}),
        ))
        .mount(&server)
        .await;
    server
}

/// Runs `list_marked` against *server*.
async fn listed(server: &MockServer) -> Result<Vec<Marked>, ConnectorError> {
    let (tenant, http) = tenant();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let base: &'static str = Box::leak(server.uri().into_boxed_str());
    Session::connect_at(cx, base)
        .await
        .unwrap()
        .list_marked()
        .await
}

fn id(n: usize) -> String {
    format!("rule-{n:04}")
}

fn plain(_: &str) -> String {
    "plain".to_owned()
}

fn marked(_: &str) -> String {
    format!("Finds it.\nopentide: {OURS}")
}

/// Answers a read of rules with one rule per `ids` asked, in order: the
/// `rule_id` is the id, the version `id` another, the description *describe*'s.
struct Rules(fn(&str) -> String);

impl Respond for Rules {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let resources: Vec<_> = request
            .url
            .query_pairs()
            .filter(|(key, _)| key == "ids")
            .map(|(_, id)| {
                serde_json::json!({
                    "id": format!("version-{id}"),
                    "rule_id": id,
                    "description": (self.0)(&id),
                })
            })
            .collect();
        ResponseTemplate::new(200).set_body_json(serde_json::json!({"resources": resources}))
    }
}

/// Every read of rules is answered by *describe*.
async fn rules(server: &MockServer, describe: fn(&str) -> String) {
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(Rules(describe))
        .mount(server)
        .await;
}

/// The ids page at *offset*: ids *from..to*, the total the tenant names.
async fn page(server: &MockServer, offset: usize, to: usize, total: Option<usize>) {
    let ids: Vec<String> = (offset..to).map(id).collect();
    let mut body = serde_json::json!({"resources": ids});
    if let Some(total) = total {
        body["meta"] =
            serde_json::json!({"pagination": {"offset": offset, "limit": 100, "total": total}});
    }
    Mock::given(method("GET"))
        .and(path(IDS))
        .and(query_param("limit", "100"))
        .and(query_param("offset", offset.to_string()))
        .respond_with(ResponseTemplate::new(200).set_body_json(body))
        .mount(server)
        .await;
}

/// `(method, path, query)` of every request but the sign-in.
async fn requests(server: &MockServer) -> Vec<(String, String, String)> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .filter(|request| request.url.path() != "/oauth2/token")
        .map(|request| {
            (
                request.method.to_string(),
                request.url.path().to_owned(),
                request.url.query().unwrap_or_default().to_owned(),
            )
        })
        .collect()
}

fn list(offset: usize) -> (String, String, String) {
    (
        "GET".into(),
        IDS.into(),
        format!("limit=100&offset={offset}"),
    )
}

/// The read of the ids *from..to*.
fn read(from: usize, to: usize) -> (String, String, String) {
    let query: Vec<String> = (from..to).map(|n| format!("ids={}", id(n))).collect();
    ("GET".into(), RULES.into(), query.join("&"))
}

fn refusal(error: &ConnectorError, status: Option<u16>) -> bool {
    matches!(error, ConnectorError::Refused { status: got, .. } if *got == status)
}

#[tokio::test]
async fn a_full_page_then_a_short_one_are_read_by_page_at_exact_offsets() {
    let server = server().await;
    page(&server, 0, 100, Some(102)).await;
    page(&server, 100, 102, Some(102)).await;
    rules(&server, |id| {
        if id == "rule-0007" || id == "rule-0101" {
            marked(id)
        } else {
            plain(id)
        }
    })
    .await;
    let listing = listed(&server).await.unwrap();
    assert_eq!(listing.len(), 102);
    assert_eq!(listing[0].id, "rule-0000");
    assert_eq!(listing[101].id, "rule-0101");
    assert_eq!(listing[7].uuids, vec![OURS.to_owned()]);
    assert_eq!(listing[0].uuids, Vec::<String>::new());
    // The recorded id is the `rule_id`, never the version `id`.
    assert_eq!(ids_marked(&listing, OURS), vec!["rule-0007", "rule-0101"]);
    assert_eq!(
        requests(&server).await,
        vec![list(0), read(0, 100), list(100), read(100, 102)]
    );
}

/// A page that names no total, or a negative one, leaves the listing's end
/// unknown (crowdstrike-1.0, Paging: never on a short page alone): it fails,
/// and no rule is read.
#[tokio::test]
async fn a_page_without_a_total_or_with_a_negative_one_fails_the_listing() {
    let server = server().await;
    page(&server, 0, 99, None).await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(200)), "{error:?}");
    assert!(
        error
            .to_string()
            .contains("no readable meta.pagination.total"),
        "{error}"
    );
    assert_eq!(requests(&server).await, vec![list(0)]);
    let server = self::server().await;
    Mock::given(method("GET"))
        .and(path(IDS))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "resources": ["rule-0000"],
            "meta": {"pagination": {"offset": 0, "limit": 100, "total": -1}},
        })))
        .mount(&server)
        .await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(200)), "{error:?}");
    assert_eq!(requests(&server).await, vec![list(0)]);
}

#[tokio::test]
async fn a_full_page_that_reaches_the_total_is_the_last() {
    let server = server().await;
    page(&server, 0, 100, Some(100)).await;
    rules(&server, plain).await;
    assert_eq!(listed(&server).await.unwrap().len(), 100);
    assert_eq!(requests(&server).await, vec![list(0), read(0, 100)]);
}

#[tokio::test]
async fn a_full_page_short_of_the_total_goes_on_and_a_short_one_does_not_end_it() {
    let server = server().await;
    page(&server, 0, 100, Some(150)).await;
    page(&server, 100, 150, Some(150)).await;
    rules(&server, plain).await;
    assert_eq!(listed(&server).await.unwrap().len(), 150);
    assert_eq!(requests(&server).await.len(), 4);
}

#[tokio::test]
async fn a_short_page_before_the_total_fails_the_listing() {
    let server = server().await;
    page(&server, 0, 99, Some(150)).await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(200)), "{error:?}");
    assert_eq!(requests(&server).await, vec![list(0)]);
}

#[tokio::test]
async fn an_empty_page_before_the_total_fails_the_listing() {
    let server = server().await;
    page(&server, 0, 100, Some(250)).await;
    page(&server, 100, 100, Some(250)).await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(200)), "{error:?}");
}

/// A rule deleted between two pages moves the ones after it up by one, so the
/// first of the second page is on no page read, while the ids read still add
/// up to the total that fell with it: the listing is short, not whole.
#[tokio::test]
async fn a_rule_that_slipped_between_two_pages_fails_the_listing() {
    let server = server().await;
    page(&server, 0, 100, Some(200)).await;
    Mock::given(method("GET"))
        .and(path(IDS))
        .and(query_param("offset", "100"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "resources": (101..200).map(id).collect::<Vec<_>>(),
            "meta": {"pagination": {"offset": 100, "limit": 100, "total": 199}},
        })))
        .mount(&server)
        .await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(200)), "{error:?}");
    assert!(error.to_string().contains("199 of 200"), "{error}");
}

/// A rule created between two pages repeats the last id of the page before:
/// it counts once.
#[tokio::test]
async fn an_id_read_twice_does_not_stand_in_for_one_never_read() {
    let server = server().await;
    page(&server, 0, 100, Some(102)).await;
    Mock::given(method("GET"))
        .and(path(IDS))
        .and(query_param("offset", "100"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "resources": [id(99), id(100)],
            "meta": {"pagination": {"offset": 100, "limit": 100, "total": 102}},
        })))
        .mount(&server)
        .await;
    rules(&server, plain).await;
    let error = listed(&server).await.unwrap_err();
    assert!(error.to_string().contains("101 of 102"), "{error}");
}

#[tokio::test]
async fn a_marker_only_on_the_last_page_is_found() {
    let server = server().await;
    page(&server, 0, 100, Some(101)).await;
    page(&server, 100, 101, Some(101)).await;
    rules(&server, |id| {
        if id == "rule-0100" {
            marked(id)
        } else {
            plain(id)
        }
    })
    .await;
    let listing = listed(&server).await.unwrap();
    assert_eq!(ids_marked(&listing, OURS), vec!["rule-0100"]);
}

#[tokio::test]
async fn an_empty_tenant_is_an_empty_listing_after_one_request() {
    for total in [Some(0)] {
        let server = server().await;
        page(&server, 0, 0, total).await;
        assert_eq!(listed(&server).await.unwrap(), vec![]);
        assert_eq!(requests(&server).await, vec![list(0)]);
    }
}

#[tokio::test]
async fn the_hundredth_page_may_reach_the_end_and_hold_the_match() {
    for total in [Some(9_999), Some(10_000)] {
        let server = server().await;
        for n in 0..99 {
            page(&server, n * 100, n * 100 + 100, total).await;
        }
        let end = if total == Some(10_000) { 10_000 } else { 9_999 };
        page(&server, 9_900, end, total).await;
        rules(&server, |id| {
            if id == "rule-9998" {
                marked(id)
            } else {
                plain(id)
            }
        })
        .await;
        let listing = listed(&server).await.unwrap();
        assert_eq!(listing.len(), end, "{total:?}");
        assert_eq!(ids_marked(&listing, OURS), vec!["rule-9998"]);
        assert_eq!(requests(&server).await.len(), 200);
    }
}

#[tokio::test]
async fn a_hundredth_page_not_at_the_end_fails_without_a_101st_request() {
    for total in [Some(10_001)] {
        let server = server().await;
        for n in 0..100 {
            page(&server, n * 100, n * 100 + 100, total).await;
        }
        rules(&server, marked).await;
        let error = listed(&server).await.unwrap_err();
        assert!(refusal(&error, None), "{total:?}: {error:?}");
        let seen = requests(&server).await;
        let lists: Vec<_> = seen.iter().filter(|r| r.1 == IDS).collect();
        assert_eq!(lists.len(), 100);
        assert_eq!(*lists[99], list(9_900));
    }
}

#[tokio::test]
async fn a_refused_request_fails_the_listing() {
    // The ids page.
    let server = server().await;
    Mock::given(method("GET"))
        .and(path(IDS))
        .respond_with(ResponseTemplate::new(500).set_body_string("boom"))
        .mount(&server)
        .await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(500)), "{error:?}");
    // The read of the rules.
    let server = self::server().await;
    page(&server, 0, 3, Some(3)).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(ResponseTemplate::new(403).set_body_string("no"))
        .mount(&server)
        .await;
    let error = listed(&server).await.unwrap_err();
    assert!(refusal(&error, Some(403)), "{error:?}");
}

#[tokio::test]
async fn an_unreadable_ids_answer_fails_the_listing() {
    for body in [
        serde_json::json!({"errors": []}),
        serde_json::json!({"resources": {}}),
        serde_json::json!({"resources": ["a", 7]}),
    ] {
        let server = server().await;
        Mock::given(method("GET"))
            .and(path(IDS))
            .respond_with(ResponseTemplate::new(200).set_body_json(body.clone()))
            .mount(&server)
            .await;
        let error = listed(&server).await.unwrap_err();
        assert!(refusal(&error, Some(200)), "{body}: {error:?}");
    }
}

#[tokio::test]
async fn an_unreadable_or_incomplete_entities_answer_fails_the_listing() {
    for body in [
        serde_json::json!({"meta": {}}),
        serde_json::json!({"resources": {}}),
        serde_json::json!({"resources": [{"id": "version-only"}, {"rule_id": "rule-0001"}, {"rule_id": "rule-0002"}]}),
        serde_json::json!({"resources": [{"rule_id": 7}]}),
        // Missing the id asked for: rule-0002.
        serde_json::json!({"resources": [{"rule_id": "rule-0000"}, {"rule_id": "rule-0001"}]}),
    ] {
        let server = server().await;
        page(&server, 0, 3, Some(3)).await;
        Mock::given(method("GET"))
            .and(path(RULES))
            .respond_with(ResponseTemplate::new(200).set_body_json(body.clone()))
            .mount(&server)
            .await;
        let error = listed(&server).await.unwrap_err();
        assert!(refusal(&error, Some(200)), "{body}: {error:?}");
    }
}

/// A rule asked for is read when an item names it by its `rule_id` or by its
/// `id`, as the read of one rule is: the item is listed under its `rule_id`.
#[tokio::test]
async fn a_rule_asked_for_is_read_by_its_rule_id_or_its_id() {
    let server = server().await;
    page(&server, 0, 2, Some(2)).await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(
            ResponseTemplate::new(200).set_body_json(serde_json::json!({"resources": [
                {"id": "rule-0000", "rule_id": "x", "description": format!("opentide: {OURS}")},
                {"rule_id": "rule-0001"},
            ]})),
        )
        .mount(&server)
        .await;
    let listing = listed(&server).await.unwrap();
    assert_eq!(ids_marked(&listing, OURS), vec!["x"]);
    assert_eq!(listing.len(), 2);
}

/// What the listing finds is only a description whose last line is exactly
/// the rule's marker.
#[tokio::test]
async fn ids_marked_finds_one_two_or_none_and_only_a_whole_lowercase_last_line() {
    let server = server().await;
    let kinds = [
        "one", "two", "words", "longer", "other", "upper", "first", "none",
    ];
    let ids: Vec<&str> = kinds.to_vec();
    Mock::given(method("GET"))
        .and(path(IDS))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "resources": ids,
            "meta": {"pagination": {"offset": 0, "limit": 100, "total": ids.len()}},
        })))
        .mount(&server)
        .await;
    Mock::given(method("GET"))
        .and(path(RULES))
        .respond_with(Rules(|id| match id {
            "one" | "two" => format!("Text\nopentide: {OURS}\n\n"),
            "words" => format!("copied from the rule opentide: {OURS} by hand"),
            "longer" => format!("opentide: {OURS}0"),
            "other" => format!("opentide: {OTHER}"),
            "upper" => format!("opentide: {}", OURS.to_uppercase()),
            "first" => format!("opentide: {OURS}\nand then more text"),
            _ => "no marker".to_owned(),
        }))
        .mount(&server)
        .await;
    let listing = listed(&server).await.unwrap();
    assert_eq!(ids_marked(&listing, OURS), vec!["one", "two"]);
    assert_eq!(ids_marked(&listing, OTHER), vec!["other"]);
    assert_eq!(
        ids_marked(&listing, "00000000-0000-4000-8003-000000000053"),
        Vec::<&str>::new()
    );
    assert_eq!(ids_marked(&listing[..1], OURS), vec!["one"]);
    assert_eq!(ids_marked(&listing[2..], OURS), Vec::<&str>::new());
}
