//! `SentinelOne::list_marked` (#4233): the rules of the tenant's scope with the
//! opentide marker UUIDs their descriptions carry, read page by page from a
//! stand-in console (wiremock). Every answer here is synthetic.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_compile::marker::{Marked, ids_marked};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel_one::{self, RULES_PATH, SentinelOne};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Tenant};
use serde_json::json;
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param, query_param_is_missing};
use wiremock::{Mock, MockServer, Request, ResponseTemplate};

const TOKEN: &str = "s1-token-never-in-a-message";
const OURS: &str = "00000000-0000-4000-8005-0000000004e1";
const OTHER: &str = "00000000-0000-4000-8005-0000000004e2";

fn wait<F: Future>(work: F) -> F::Output {
    block_on(work).unwrap()
}

/// Runs `body` with a tenant whose console is `api`, in the scope `scope`
/// (`site_id = ...`).
fn with_tenant<T>(api: &MockServer, site: &str, body: impl FnOnce(TenantContext<'_>) -> T) -> T {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$S1_TOKEN\"\naccount_id = 4242\nsite_id = {site}\n",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("S1_TOKEN", TOKEN)]);
    let settings = sentinel_one::http_settings();
    let tenant = Tenant::from_setup(
        sentinel_one::PLATFORM,
        "s1",
        &setup,
        &env,
        Mode::Required,
        &settings,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
    let cancel = CancellationToken::new();
    body(TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    })
}

fn list(api: &MockServer, site: &str) -> Result<Vec<Marked>, ConnectorError> {
    with_tenant(api, site, |cx| wait(SentinelOne::default().list_marked(cx)))
}

fn ok(body: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_raw(body.as_bytes().to_vec(), "application/json")
}

fn marked(id: &str, uuids: &[&str]) -> Marked {
    Marked {
        id: id.to_owned(),
        uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
    }
}

/// A console that answers the first page (no `cursor`) with `first` and each
/// `(cursor, page)` of `rest` for that cursor; every other request is a 500.
fn console(first: &str, rest: &[(&str, ResponseTemplate)]) -> MockServer {
    wait(async {
        let api = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path(RULES_PATH))
            .and(query_param("limit", "100"))
            .and(query_param_is_missing("cursor"))
            .respond_with(ok(first))
            .mount(&api)
            .await;
        for (cursor, page) in rest {
            Mock::given(method("GET"))
                .and(path(RULES_PATH))
                .and(query_param("limit", "100"))
                .and(query_param("cursor", *cursor))
                .respond_with(page.clone())
                .mount(&api)
                .await;
        }
        api
    })
}

/// The query strings of the requests the console saw, in order.
fn queries(api: &MockServer) -> Vec<String> {
    wait(async { api.received_requests().await.unwrap() })
        .iter()
        .map(|seen| {
            assert_eq!(seen.method.to_string(), "GET");
            assert_eq!(seen.url.path(), RULES_PATH);
            seen.url.query().unwrap_or_default().to_owned()
        })
        .collect()
}

/// A rule of site 77 (account 4242) as the console lists it.
fn rule(id: &str, description: Option<&str>) -> String {
    json!({"id": id, "siteId": "77", "accountId": "4242", "description": description}).to_string()
}

/// A page of `items` with the cursor `next`.
fn page(items: &[String], next: Option<&str>) -> String {
    format!(
        r#"{{"data":[{}],"errors":[],"pagination":{{"nextCursor":{}}}}}"#,
        items.join(","),
        serde_json::to_string(&next).unwrap()
    )
}

/// Two pages of a site's rules: the filter, the scope, `isLegacy`, `limit=100`
/// and the cursor are the ones asked for, and every rule of both pages is
/// listed, its id as text.
#[test]
fn two_pages_are_listed_with_the_filter_the_scope_the_limit_and_the_cursor() {
    let api = console(
        &page(
            &[
                rule(
                    "1900000000000000001",
                    Some(&format!("A.\nopentide: {OURS}")),
                ),
                r#"{"id":1900000000000000002,"siteId":77,"description":"no marker"}"#.to_owned(),
            ],
            Some("cursor 2"),
        ),
        &[(
            "cursor 2",
            ok(&page(
                &[
                    rule("1900000000000000003", Some(&format!("opentide: {OTHER}"))),
                    rule("1900000000000000004", None),
                ],
                None,
            )),
        )],
    );
    let listed = list(&api, "77").unwrap();
    assert_eq!(
        listed,
        vec![
            marked("1900000000000000001", &[OURS]),
            marked("1900000000000000002", &[]),
            marked("1900000000000000003", &[OTHER]),
            marked("1900000000000000004", &[]),
        ]
    );
    assert_eq!(
        queries(&api),
        vec![
            "siteIds=77&isLegacy=false&limit=100".to_owned(),
            "siteIds=77&isLegacy=false&limit=100&cursor=cursor+2".to_owned(),
        ]
    );
}

/// With no site the scope is the account, as the deploy body's filter is; a
/// site's rule the console lists beside it (`scopeInclusion` all) is not its.
#[test]
fn an_account_tenant_is_listed_by_its_account() {
    let api = console(
        &format!(
            r#"{{"data":[{{"id":"5","accountId":"4242","siteId":null,"description":"opentide: {OURS}"}},
                {},{{"id":"6","accountId":4242}}],"pagination":{{"nextCursor":null}}}}"#,
            rule("7", Some(&format!("opentide: {OURS}")))
        ),
        &[],
    );
    assert_eq!(
        list(&api, "0").unwrap(),
        vec![marked("5", &[OURS]), marked("7", &[]), marked("6", &[])]
    );
    assert_eq!(
        queries(&api),
        vec!["accountIds=4242&isLegacy=false&limit=100".to_owned()]
    );
}

/// A rule of another scope is listed with no marker, whatever it carries: not
/// another site, not the account's own (no site), not one without scope.
#[test]
fn a_rule_of_another_scope_is_listed_without_its_marker() {
    let api = console(
        &page(
            &[
                json!({"id":"1","siteId":"78","accountId":"4242","description":format!("opentide: {OURS}")}).to_string(),
                json!({"id":"2","siteId":null,"accountId":"4242","description":format!("opentide: {OURS}")}).to_string(),
                json!({"id":"3","description":format!("opentide: {OURS}")}).to_string(),
                rule("4", Some(&format!("opentide: {OURS}"))),
            ],
            None,
        ),
        &[],
    );
    let listed = list(&api, "77").unwrap();
    assert_eq!(
        listed,
        vec![
            marked("1", &[]),
            marked("2", &[]),
            marked("3", &[]),
            marked("4", &[OURS])
        ]
    );
    assert_eq!(ids_marked(&listed, OURS), vec!["4"]);
}

/// An empty tenant: no rules, after exactly one request.
#[test]
fn an_empty_tenant_lists_nothing_after_one_request() {
    let api = console(&page(&[], None), &[]);
    assert_eq!(list(&api, "77").unwrap(), Vec::<Marked>::new());
    assert_eq!(
        queries(&api),
        vec!["siteIds=77&isLegacy=false&limit=100".to_owned()]
    );
}

/// A marker only on the last page of several is found.
#[test]
fn a_marker_only_on_the_last_page_is_found() {
    let api = console(
        &page(&[rule("10", Some("plain"))], Some("p2")),
        &[
            ("p2", ok(&page(&[rule("20", None)], Some("p3")))),
            (
                "p3",
                ok(&page(
                    &[rule("30", Some(&format!("x\nopentide: {OURS}")))],
                    None,
                )),
            ),
        ],
    );
    let listed = list(&api, "77").unwrap();
    assert_eq!(ids_marked(&listed, OURS), vec!["30"]);
    assert_eq!(queries(&api).len(), 3);
}

/// A console whose page `n` answers the cursor `n` of the next, ending at
/// page `last` with `end`.
fn paged(last: usize, end: Option<&str>) -> MockServer {
    let end = end.map(str::to_owned);
    wait(async {
        let api = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path(RULES_PATH))
            .respond_with(move |request: &Request| {
                let held = request
                    .url
                    .query_pairs()
                    .find(|(key, _)| key == "cursor")
                    .map_or(1, |(_, value)| value.parse::<usize>().unwrap());
                if held == last {
                    ok(&page(
                        &[rule("99", Some(&format!("opentide: {OURS}")))],
                        end.as_deref(),
                    ))
                } else {
                    ok(&page(&[], Some(&(held + 1).to_string())))
                }
            })
            .mount(&api)
            .await;
        api
    })
}

/// The hundredth page holding the match with a null cursor: found, in 100
/// requests.
#[test]
fn the_hundredth_page_ending_the_listing_is_read() {
    let api = paged(100, None);
    let listed = list(&api, "77").unwrap();
    assert_eq!(ids_marked(&listed, OURS), vec!["99"]);
    assert_eq!(queries(&api).len(), 100);
}

/// The hundredth page still showing a next cursor fails the listing, after
/// 100 requests and no 101st.
#[test]
fn a_next_cursor_after_100_pages_fails_the_listing() {
    let api = paged(100, Some("101"));
    let error = list(&api, "77").unwrap_err();
    let ConnectorError::Refused {
        message, status, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        message,
        "the listing of the STAR rules still had a next cursor after 100 pages on s1"
    );
    assert_eq!(*status, None);
    assert_eq!(queries(&api).len(), 100);
}

/// A second page the console refuses fails the whole listing, with its
/// status and words.
#[test]
fn a_failing_second_page_fails_the_listing() {
    let api = console(
        &page(&[rule("1", None)], Some("p2")),
        &[("p2", ResponseTemplate::new(500).set_body_string("boom"))],
    );
    let error = list(&api, "77").unwrap_err();
    let ConnectorError::Refused {
        platform,
        tenant,
        message,
        detail,
        status,
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(platform, "sentinel_one");
    assert_eq!(tenant, "s1");
    assert_eq!(
        message,
        "SentinelOne refused the listing of the STAR rules on s1 (HTTP 500)"
    );
    assert_eq!(detail.as_deref(), Some("boom"));
    assert_eq!(*status, Some(500));
    assert_eq!(queries(&api).len(), 2);
    assert!(!format!("{error:?}").contains(TOKEN));
}

/// The first page refused with 401 is the credentials'.
#[test]
fn a_refused_token_is_an_authentication_failure() {
    let api = wait(async {
        let api = MockServer::start().await;
        Mock::given(method("GET"))
            .and(path(RULES_PATH))
            .respond_with(ResponseTemplate::new(401))
            .mount(&api)
            .await;
        api
    });
    let error = list(&api, "77").unwrap_err();
    let ConnectorError::Authentication {
        message, status, ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        message,
        "SentinelOne refused the listing of the STAR rules on s1 (HTTP 401)"
    );
    assert_eq!(*status, Some(401));
}

/// A body that is not `{data: [...]}`, one with `errors`, or one with an
/// item without a readable id fails the listing, on any page.
#[test]
fn an_unreadable_body_fails_the_listing() {
    for body in [
        "not json".to_owned(),
        "[]".to_owned(),
        r#"{"data":null}"#.to_owned(),
        r#"{"data":{"id":"1"}}"#.to_owned(),
        r#"{"errors":[{"title":"x"}]}"#.to_owned(),
        r#"{"data":[],"errors":[{"title":"x"}]}"#.to_owned(),
        r#"{"data":[],"pagination":{"nextCursor":5}}"#.to_owned(),
        r#"{"data":[]}"#.to_owned(),
        r#"{"data":[],"pagination":null}"#.to_owned(),
        r#"{"data":[],"pagination":{"nextCursor":""}}"#.to_owned(),
        r#"{"data":[{"siteId":"77","description":"x"}],"pagination":{"nextCursor":null}}"#
            .to_owned(),
        r#"{"data":[{"id":null,"siteId":"77"}],"pagination":{"nextCursor":null}}"#.to_owned(),
        // An item of another scope without an id is unreadable all the same.
        r#"{"data":[{"siteId":"78"}],"pagination":{"nextCursor":null}}"#.to_owned(),
        page(&[rule("1", None), "7".to_owned()], None),
    ] {
        let api = console(&body, &[]);
        let error = list(&api, "77").unwrap_err();
        let ConnectorError::Refused {
            message, status, ..
        } = &error
        else {
            panic!("{body}: {error:?}");
        };
        assert_eq!(
            message,
            "SentinelOne did not answer the listing of the STAR rules on s1 with a data list",
            "{body}"
        );
        assert_eq!(*status, Some(200), "{body}");
    }
    // The second page too.
    let api = console(
        &page(&[rule("1", None)], Some("p2")),
        &[("p2", ok(r#"{"rows":[]}"#))],
    );
    assert!(matches!(
        list(&api, "77"),
        Err(ConnectorError::Refused { .. })
    ));
}

/// A cursor that comes back fails the listing, where it would loop.
#[test]
fn a_repeated_cursor_fails_the_listing() {
    let api = console(
        &page(&[rule("1", None)], Some("p2")),
        &[("p2", ok(&page(&[rule("2", None)], Some("p2"))))],
    );
    let error = list(&api, "77").unwrap_err();
    let ConnectorError::Refused {
        message,
        detail,
        status,
        ..
    } = &error
    else {
        panic!("{error:?}");
    };
    assert_eq!(
        message,
        "SentinelOne repeated the cursor \"p2\" in the listing of the STAR rules on s1"
    );
    assert_eq!(*detail, None);
    assert_eq!(*status, Some(200));
    assert_eq!(queries(&api).len(), 2);
}

/// What `ids_marked` makes of a listing: one rule, two rules, none; a
/// sentence that only mentions the UUID, a UUID that extends ours, a UUID held
/// in upper case and a marker line that does not end the description are no
/// marker.
#[test]
fn the_rules_a_marker_names_are_the_ones_whose_line_is_exactly_ours() {
    let upper = OURS.to_uppercase();
    let items = [
        rule(
            "1900000000000000001",
            Some(&format!("Finds X.\nopentide: {OURS}")),
        ),
        rule(
            "1900000000000000002",
            Some(&format!("see opentide: {OURS} for the rule")),
        ),
        rule("1900000000000000003", Some(&format!("opentide: {OURS}0"))),
        rule("1900000000000000004", Some(&format!("opentide: {OTHER}"))),
        rule(
            "1900000000000000005",
            Some(&format!("We mention {OURS} here")),
        ),
        rule("1900000000000000006", None),
        rule(
            "1900000000000000007",
            Some(&format!("opentide: {OURS}\r\nopentide: {OTHER}\r\n")),
        ),
        rule("1900000000000000008", Some(&format!("opentide: {upper}"))),
        rule(
            "1900000000000000009",
            Some(&format!("Y\n\nopentide: {OURS} \n\n")),
        ),
    ];
    let api = console(&page(&items, None), &[]);
    let listed = list(&api, "77").unwrap();
    // Two: rule 7 holds ours on an earlier line, which is no marker.
    assert_eq!(
        ids_marked(&listed, OURS),
        vec!["1900000000000000001", "1900000000000000009"]
    );
    assert_eq!(
        ids_marked(&listed, OTHER),
        vec!["1900000000000000004", "1900000000000000007"]
    );
    assert!(ids_marked(&listed, "00000000-0000-4000-8005-0000000004e3").is_empty());
    // The upper-case UUID is kept as held: it is not ours (checked above).
    assert_eq!(listed[7], marked("1900000000000000008", &[&upper]));
    assert_eq!(listed[2], marked("1900000000000000003", &[]));
}

/// One marked rule among others is one id.
#[test]
fn one_marked_rule_is_one_id() {
    let api = console(
        &page(
            &[
                rule("1", Some(&format!("D\nopentide: {OURS}"))),
                rule("2", Some("D")),
            ],
            None,
        ),
        &[],
    );
    let listed = list(&api, "77").unwrap();
    assert_eq!(ids_marked(&listed, OURS), vec!["1"]);
}

/// Two pages with `totalItems` on the first alone: a rule of another site,
/// and one id listed on both pages. The total counts the distinct ids read
/// before the scope filter, and the largest total a page gave: three ids
/// against a total of 3 is the whole listing; against 4, it is short.
#[test]
fn the_total_counts_every_distinct_id_read_and_the_largest_total() {
    let other_site =
        json!({"id":"2","siteId":"78","accountId":"4242","description":null}).to_string();
    let pages = |total: u64| {
        let first = format!(
            r#"{{"data":[{},{}],"errors":[],"pagination":{{"nextCursor":"c2","totalItems":{total}}}}}"#,
            rule("1", Some(&format!("opentide: {OURS}"))),
            other_site,
        );
        let second = page(
            &[
                rule("1", Some(&format!("opentide: {OURS}"))),
                rule("3", None),
            ],
            None,
        );
        console(&first, &[("c2", ok(&second))])
    };
    let listed = list(&pages(3), "77").unwrap();
    assert_eq!(ids_marked(&listed, OURS), vec!["1"]);
    let ConnectorError::Refused { message, .. } = list(&pages(4), "77").unwrap_err() else {
        panic!("a short listing is refused");
    };
    assert!(
        message.contains("ended after 3 rules of the 4"),
        "{message}"
    );
}
