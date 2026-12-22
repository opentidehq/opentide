//! Deploy's look-up of a rule by its opentide marker, over a stand-in
//! GravityZone: `list_marked` reads `getCustomRulesList` page by page and
//! `ids_marked` finds the rules whose `opentide:<uuid>` tag is the rule's.
//! Every answer is **synthetic**, as in `bitdefender_drift.rs`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};

use opentide_compile::marker::{Marked, ids_marked};
use opentide_connectors::bitdefender;
use opentide_connectors::connector::{AuditError, AuditFailure, TenantContext};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const A: &str = "00000000-0000-4000-8003-000000000051";
const B: &str = "00000000-0000-4000-8003-000000000052";
/// A UUID with letters, so its upper-case form differs.
const C: &str = "abcdef01-0000-4000-8003-00000000005a";
const C_UPPER: &str = "ABCDEF01-0000-4000-8003-00000000005A";

type Answer = Box<dyn Fn(&Value) -> ResponseTemplate + Send + Sync>;

#[derive(Clone)]
struct Fake {
    answer: Arc<Answer>,
    seen: Arc<Mutex<Vec<Value>>>,
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let body: Value = serde_json::from_slice(&request.body).unwrap();
        self.seen.lock().unwrap().push(body.clone());
        (self.answer)(&body)
    }
}

fn page(items: &[Value], pages: u64) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({
        "jsonrpc": "2.0",
        "id": "x",
        "result": {"page": 1, "pagesCount": pages, "perPage": 100, "total": items.len(), "items": items}
    }))
}

fn rpc_error(code: i64, message: &str) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({
        "jsonrpc": "2.0", "id": "x", "error": {"code": code, "message": message}
    }))
}

fn rule(id: &str, tags: &[&str]) -> Value {
    json!({"id": id, "name": format!("rule {id}"), "tags": tags})
}

fn tag(uuid: &str) -> String {
    format!("opentide:{uuid}")
}

/// The listing a stand-in tenant answering with `answer` gives, and the
/// JSON-RPC bodies the console received.
fn listed(
    answer: impl Fn(&Value) -> ResponseTemplate + Send + Sync + 'static,
) -> (Result<Vec<Marked>, AuditError>, Vec<Value>) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(MockServer::start());
    let fake = Fake {
        answer: Arc::new(Box::new(answer)),
        seen: Arc::default(),
    };
    runtime.block_on(
        Mock::given(wiremock::matchers::method("POST"))
            .respond_with(fake.clone())
            .mount(&server),
    );
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "ssl = false\nurl = \"{}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n",
        server.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("NO_PROXY", "*"), ("GRAVITYZONE_API_KEY", "key")]);
    let tenant = Tenant::from_setup(
        "bitdefender",
        "gravityzone-eu",
        &setup,
        &env,
        Mode::Required,
        &bitdefender::http_defaults(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let result = block_on(async {
        let client = bitdefender::Client::new(cx, bitdefender::pacer());
        bitdefender::list_marked(&client).await
    })
    .unwrap();
    let seen = fake.seen.lock().unwrap().clone();
    (result, seen)
}

fn marked(id: &str, uuids: &[&str]) -> Marked {
    Marked {
        id: id.to_owned(),
        uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
    }
}

fn request_of(page: u64) -> Value {
    json!({"type": 1, "page": page, "perPage": 100})
}

#[test]
fn two_pages_are_read_in_order_and_mapped_exactly() {
    let pages = [
        vec![
            rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(A), "other"]),
            rule("bbbbbbbbbbbbbbbbbbbbbbbb", &[]),
        ],
        vec![rule("cccccccccccccccccccccccc", &[&tag(B), &tag(A)])],
    ];
    let (result, seen) = listed(move |body| {
        let at = usize::try_from(body["params"]["page"].as_u64().unwrap()).unwrap();
        page(&pages[at - 1], 2)
    });
    assert_eq!(
        result.unwrap(),
        vec![
            marked("aaaaaaaaaaaaaaaaaaaaaaaa", &[A]),
            marked("bbbbbbbbbbbbbbbbbbbbbbbb", &[]),
            marked("cccccccccccccccccccccccc", &[B, A]),
        ]
    );
    assert_eq!(seen.len(), 2, "{seen:?}");
    for (at, body) in seen.iter().enumerate() {
        assert_eq!(body["method"], "getCustomRulesList");
        assert_eq!(body["params"], request_of(at as u64 + 1));
    }
}

#[test]
fn a_second_page_that_fails_fails_the_listing() {
    let (result, seen) = listed(|body| {
        if body["params"]["page"] == 1 {
            page(&[rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(A)])], 2)
        } else {
            rpc_error(-32000, "server error")
        }
    });
    let error = result.unwrap_err();
    assert_eq!(error.class, AuditFailure::Refused);
    assert_eq!(error.status, None);
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert_eq!(seen[1]["params"], request_of(2));
}

#[test]
fn a_marker_only_on_the_last_page_is_found() {
    let (result, seen) = listed(|body| match body["params"]["page"].as_u64().unwrap() {
        1 | 2 => page(&[rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(B)])], 3),
        _ => page(&[rule("dddddddddddddddddddddddd", &[&tag(A)])], 3),
    });
    let listing = result.unwrap();
    assert_eq!(seen.len(), 3, "{seen:?}");
    assert_eq!(seen[2]["params"], request_of(3));
    assert_eq!(ids_marked(&listing, A), vec!["dddddddddddddddddddddddd"]);
    assert_eq!(ids_marked(&listing, B), vec!["aaaaaaaaaaaaaaaaaaaaaaaa"]);
}

#[test]
fn an_empty_tenant_is_an_empty_listing_after_one_request() {
    for pages in [0, 1] {
        let (result, seen) = listed(move |_| page(&[], pages));
        assert_eq!(result.unwrap(), Vec::<Marked>::new(), "pagesCount {pages}");
        assert_eq!(seen.len(), 1, "pagesCount {pages}: {seen:?}");
        assert_eq!(seen[0]["params"], request_of(1));
    }
}

#[test]
fn one_match_two_matches_and_no_match() {
    let items = vec![
        rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(A)]),
        rule("bbbbbbbbbbbbbbbbbbbbbbbb", &[&tag(B)]),
        rule("cccccccccccccccccccccccc", &[&tag(B)]),
        rule("eeeeeeeeeeeeeeeeeeeeeeee", &[&tag(C_UPPER)]),
        rule("dddddddddddddddddddddddd", &[]),
    ];
    let (result, _) = listed(move |_| page(&items, 1));
    let listing = result.unwrap();
    assert_eq!(ids_marked(&listing, A), vec!["aaaaaaaaaaaaaaaaaaaaaaaa"]);
    assert_eq!(
        ids_marked(&listing, B),
        vec!["bbbbbbbbbbbbbbbbbbbbbbbb", "cccccccccccccccccccccccc"]
    );
    assert!(ids_marked(&listing, "00000000-0000-4000-8003-000000000053").is_empty());
    // Matching is exact: the UUID held in upper case is not the lower-case one
    // deploy writes, and is found only as held.
    assert!(ids_marked(&listing, C).is_empty());
    assert_eq!(
        ids_marked(&listing, C_UPPER),
        vec!["eeeeeeeeeeeeeeeeeeeeeeee"]
    );
}

#[test]
fn an_item_that_cannot_be_read_fails_the_listing() {
    for item in [
        json!({"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "name": "no tags"}),
        json!({"id": "aaaaaaaaaaaaaaaaaaaaaaaa", "tags": "opentide"}),
        json!({"tags": []}),
        json!({"id": 12, "tags": []}),
    ] {
        let items = vec![rule("bbbbbbbbbbbbbbbbbbbbbbbb", &[&tag(A)]), item.clone()];
        let (result, seen) = listed(move |_| page(&items, 1));
        let error = result.unwrap_err();
        assert_eq!(error.class, AuditFailure::Unreadable, "{item}");
        assert_eq!(error.status, None, "{item}");
        assert_eq!(seen.len(), 1);
    }
}

/// A stand-in answering every page up to `pages`, the marker `A` on the last.
fn many_pages(pages: u64) -> (Result<Vec<Marked>, AuditError>, Vec<Value>) {
    listed(move |body| {
        let at = body["params"]["page"].as_u64().unwrap();
        if at == pages {
            page(&[rule("ffffffffffffffffffffffff", &[&tag(A)])], pages)
        } else {
            page(&[], pages)
        }
    })
}

#[test]
fn the_listing_reads_500_pages_and_the_marker_on_the_500th_is_found() {
    let (result, seen) = many_pages(500);
    let listing = result.unwrap();
    assert_eq!(seen.len(), 500);
    assert_eq!(seen[499]["params"], request_of(500));
    assert_eq!(ids_marked(&listing, A), vec!["ffffffffffffffffffffffff"]);
}

#[test]
fn a_listing_of_501_pages_is_unreadable_after_500_requests() {
    let (result, seen) = many_pages(501);
    let error = result.unwrap_err();
    assert_eq!(error.class, AuditFailure::Unreadable);
    assert_eq!(error.status, None);
    assert_eq!(seen.len(), 500);
}

#[test]
fn a_look_alike_tag_or_a_description_is_no_match() {
    let longer = format!("{A}0");
    let items = vec![
        rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(&longer)]),
        json!({"id": "bbbbbbbbbbbbbbbbbbbbbbbb", "tags": [],
               "description": format!("opentide: {A}\nsee opentide:{A}")}),
        rule(
            "cccccccccccccccccccccccc",
            &["opentide", &format!("x{}", tag(A))],
        ),
        rule("dddddddddddddddddddddddd", &[&tag(B)]),
    ];
    let (result, _) = listed(move |_| page(&items, 1));
    let listing = result.unwrap();
    assert!(ids_marked(&listing, A).is_empty(), "{listing:?}");
    assert_eq!(ids_marked(&listing, B), vec!["dddddddddddddddddddddddd"]);
    assert_eq!(listing[0], marked("aaaaaaaaaaaaaaaaaaaaaaaa", &[]));
}

#[test]
fn a_short_page_does_not_end_the_listing_only_pages_count_does() {
    // Page 1 holds one rule (far below perPage) of 3 pages; the marker is on page 3.
    let (result, seen) = listed(|body| match body["params"]["page"].as_u64().unwrap() {
        1 => page(&[rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[])], 3),
        2 => page(&[], 3),
        _ => page(&[rule("dddddddddddddddddddddddd", &[&tag(A)])], 3),
    });
    assert_eq!(seen.len(), 3, "{seen:?}");
    assert_eq!(
        ids_marked(&result.unwrap(), A),
        vec!["dddddddddddddddddddddddd"]
    );
}

/// One page `{items, pagesCount: 1, total}`.
fn totalled(items: &[Value], total: u64) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(json!({
        "jsonrpc": "2.0",
        "id": "x",
        "result": {"page": 1, "pagesCount": 1, "perPage": 100, "total": total, "items": items}
    }))
}

/// A listing that ends with fewer rules than the `total` the console
/// reports is not complete, so the lookup fails rather than finding no
/// marker (deployment-state, "Page caps and the end of a listing"); the
/// same rule twice counts once. One that reaches the total is whole.
#[test]
fn a_listing_short_of_its_total_is_unreadable() {
    let (result, _) = listed(|_| totalled(&[], 120));
    assert_eq!(result.unwrap_err().class, AuditFailure::Unreadable);
    let twice = [
        rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[]),
        rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[]),
    ];
    let (result, _) = listed(move |_| totalled(&twice, 2));
    assert_eq!(result.unwrap_err().class, AuditFailure::Unreadable);
    let whole = [
        rule("aaaaaaaaaaaaaaaaaaaaaaaa", &[&tag(A)]),
        rule("bbbbbbbbbbbbbbbbbbbbbbbb", &[]),
    ];
    let (result, _) = listed(move |_| totalled(&whole, 2));
    assert_eq!(
        result.unwrap(),
        vec![
            marked("aaaaaaaaaaaaaaaaaaaaaaaa", &[A]),
            marked("bbbbbbbbbbbbbbbbbbbbbbbb", &[]),
        ]
    );
}

#[test]
fn a_padded_marker_tag_matches_as_held() {
    let items = vec![rule(
        "aaaaaaaaaaaaaaaaaaaaaaaa",
        &[&format!(" {} \n", tag(A))],
    )];
    let (result, _) = listed(move |_| page(&items, 1));
    assert_eq!(
        ids_marked(&result.unwrap(), A),
        vec!["aaaaaaaaaaaaaaaaaaaaaaaa"]
    );
}
