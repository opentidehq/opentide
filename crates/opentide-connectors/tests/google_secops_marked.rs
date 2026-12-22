//! The Google SecOps rule listing deploy reads to find a rule by its opentide
//! marker (#4233): `GET rules?view=FULL&pageSize=1000`, every page, each rule
//! as its id and the `opentide_uuid` entries of its text's `meta:`. The
//! Chronicle API and the token endpoint are a wiremock server.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_compile::marker::{Marked, ids_marked};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode;
use opentide_connectors::google_secops::GoogleSecops;
use opentide_connectors::google_secops::client::{Client, Failure};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{method, path, query_param, query_param_is_missing};
use wiremock::{Mock, MockBuilder, MockServer, ResponseTemplate, Times};

const RESOURCE: &str = "projects/acme/locations/eu/instances/i-1";
const TOKEN: &str = "ya29.never-in-a-message";
const US: &str = "00000000-0000-4000-8003-000000000051";
const OTHER: &str = "00000000-0000-4000-8003-000000000052";

fn on(verb: &str, suffix: &str) -> MockBuilder {
    Mock::given(method(verb)).and(path(format!("/v1/{RESOURCE}{suffix}")))
}

async fn serve(
    api: &MockServer,
    mock: MockBuilder,
    reply: ResponseTemplate,
    times: impl Into<Times>,
) {
    mock.respond_with(reply).expect(times).mount(api).await;
}

fn answer(status: u16, body: Value) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(body)
}

async fn server() -> MockServer {
    let api = MockServer::start().await;
    let token = answer(200, json!({"access_token": TOKEN, "expires_in": 3600}));
    let mock = Mock::given(method("POST")).and(path("/token"));
    serve(&api, mock, token, ..).await;
    api
}

/// Runs `body` with the tenant at `api` (its `setup` extended by `extra`,
/// reached with `settings`) and the connector.
async fn with_tenant<T>(
    api: &MockServer,
    extra: &str,
    settings: &HttpSettings,
    body: impl AsyncFnOnce(TenantContext<'_>, &GoogleSecops) -> T,
) -> T {
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let document = json!({"type": "authorized_user", "client_id": "c", "client_secret": "adc-secret",
        "refresh_token": "adc-refresh", "token_uri": format!("{}/token", api.uri())});
    std::fs::write(&adc, document.to_string()).unwrap();
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"{}\"\n{extra}",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap())]);
    let tenant = Tenant::from_setup(
        "google_secops",
        "secops-eu",
        &setup,
        &env,
        Mode::Required,
        settings,
    );
    let tenant = tenant.unwrap();
    let http = HttpClient::new(&tenant.label, settings, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let connector = GoogleSecops::new(env);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    body(cx, &connector).await
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Runtime::new().unwrap()
}

/// A rule text whose `meta:` holds `meta`.
fn text(meta: &str) -> String {
    format!("rule r {{\n  meta:\n{meta}\n  events:\n    $e.x = \"1\"\n  condition:\n    $e\n}}\n")
}

fn marker(uuid: &str) -> String {
    text(&format!("    opentide_uuid = \"{uuid}\""))
}

/// The `ru_<uuid>` id a short *tag* stands for (FNV-1a of it as the UUID's
/// last group): Google's rule ids, which the listing checks.
fn rid(tag: &str) -> &'static str {
    let hash = tag.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    Box::leak(
        format!(
            "ru_00000000-0000-4000-8000-{:012x}",
            hash & 0xffff_ffff_ffff
        )
        .into_boxed_str(),
    )
}

fn named(id: &str, text: &str) -> Value {
    json!({"name": format!("{RESOURCE}/rules/{id}"), "text": text})
}

fn page(rules: &[Value], next: Option<&str>) -> ResponseTemplate {
    let mut page = json!({"rules": rules});
    if let Some(next) = next {
        page["nextPageToken"] = next.into();
    }
    answer(200, page)
}

/// `GET rules` with the view and size, no page token.
fn first() -> MockBuilder {
    on("GET", "/rules")
        .and(query_param("view", "FULL"))
        .and(query_param("pageSize", "1000"))
        .and(query_param_is_missing("pageToken"))
}

/// `GET rules` with the view and size and the token *token*.
fn then(token: &str) -> MockBuilder {
    on("GET", "/rules")
        .and(query_param("view", "FULL"))
        .and(query_param("pageSize", "1000"))
        .and(query_param("pageToken", token))
}

async fn list_marked(api: &MockServer) -> Result<Vec<Marked>, Failure> {
    with_tenant(api, "", &HttpSettings::default(), async |cx, connector| {
        let authorizer = connector.authorizer(cx.tenant).unwrap();
        Client::new(cx, &authorizer, &api.uri(), RESOURCE)
            .list_marked()
            .await
    })
    .await
}

fn refused(failure: Failure) -> (u16, String, String) {
    match failure {
        Failure::Api(error) => (error.http_status, error.status, error.message),
        Failure::Tenant(error) => panic!("a tenant failure: {error:?}"),
    }
}

fn marked(id: &str, uuids: &[&str]) -> Marked {
    Marked {
        id: id.to_owned(),
        uuids: uuids.iter().map(|u| (*u).to_owned()).collect(),
    }
}

#[test]
fn two_pages_are_listed_in_full_view_with_their_markers() {
    runtime().block_on(async {
        let api = server().await;
        let one = marked_rules_page_one();
        serve(&api, first(), page(&one, Some("t2")), 1).await;
        let two = [named(rid("3"), &marker(OTHER))];
        serve(&api, then("t2"), page(&two, None), 1).await;
        let listing = list_marked(&api).await.unwrap();
        assert_eq!(
            listing,
            vec![
                marked(rid("1"), &[US]),
                marked(rid("2"), &[]),
                marked(rid("3"), &[OTHER]),
            ]
        );
        let requests = api.received_requests().await.unwrap();
        assert_eq!(
            requests
                .iter()
                .filter(|r| r.url.path().ends_with("/rules"))
                .count(),
            2
        );
    });
}

fn marked_rules_page_one() -> Vec<Value> {
    vec![
        named(rid("1"), &marker(US)),
        named(rid("2"), &text("    severity = \"High\"")),
    ]
}

#[test]
fn a_marker_only_on_the_last_page_is_found() {
    runtime().block_on(async {
        let api = server().await;
        let plain = text("    severity = \"High\"");
        serve(
            &api,
            first(),
            page(&[named(rid("1"), &plain)], Some("a")),
            1,
        )
        .await;
        serve(
            &api,
            then("a"),
            page(&[named(rid("2"), &plain)], Some("b")),
            1,
        )
        .await;
        serve(
            &api,
            then("b"),
            page(&[named(rid("9"), &marker(US))], None),
            1,
        )
        .await;
        let listing = list_marked(&api).await.unwrap();
        assert_eq!(ids_marked(&listing, US), vec![rid("9")]);
        assert_eq!(listing.len(), 3);
    });
}

#[test]
fn an_empty_instance_is_an_empty_listing_after_one_request() {
    runtime().block_on(async {
        for body in [json!({}), json!({"rules": []})] {
            let api = server().await;
            serve(&api, first(), answer(200, body), 1).await;
            assert_eq!(list_marked(&api).await.unwrap(), Vec::<Marked>::new());
            let requests = api.received_requests().await.unwrap();
            let lists = requests.iter().filter(|r| r.url.path().ends_with("/rules"));
            assert_eq!(lists.count(), 1);
        }
    });
}

#[test]
fn a_failing_page_fails_the_listing() {
    runtime().block_on(async {
        let api = server().await;
        let ru = [named(rid("1"), &marker(US))];
        serve(&api, first(), page(&ru, Some("t2")), 1).await;
        let denied = answer(
            404,
            json!({"error": {"status": "NOT_FOUND", "message": "no"}}),
        );
        serve(&api, then("t2"), denied, 1).await;
        let (status, code, message) = refused(list_marked(&api).await.unwrap_err());
        assert_eq!((status, code.as_str()), (404, "NOT_FOUND"));
        assert_eq!(message, "no");
    });
}

#[test]
fn a_page_that_is_not_a_list_fails_the_listing() {
    runtime().block_on(async {
        for (body, why) in [
            (json!({"rules": {}}), "`rules` is not a list"),
            (json!([]), "a page is not a JSON object"),
        ] {
            let api = server().await;
            serve(&api, first(), answer(200, body), 1).await;
            let (status, code, message) = refused(list_marked(&api).await.unwrap_err());
            assert_eq!((status, code.as_str()), (200, ""));
            assert_eq!(message, format!("the rule list cannot be read: {why}"));
        }
    });
}

#[test]
fn a_repeated_page_token_fails_the_listing() {
    runtime().block_on(async {
        let api = server().await;
        let ru = [named(rid("1"), &marker(US))];
        serve(&api, first(), page(&ru, Some("t2")), 1).await;
        serve(&api, then("t2"), page(&ru, Some("t2")), 1).await;
        let (status, code, message) = refused(list_marked(&api).await.unwrap_err());
        assert_eq!((status, code.as_str()), (200, ""));
        assert_eq!(
            message,
            "the rule list cannot be read: the next page token repeats"
        );
    });
}

#[test]
fn the_marker_match_counts_only_a_rule_that_carries_it_in_its_meta() {
    runtime().block_on(async {
        let mention = text(&format!("    description = \"copy of {US}\""));
        let longer = marker(&format!("{US}0"));
        let in_events = format!(
            "rule r {{\n  meta:\n    a = \"b\"\n  events:\n    opentide_uuid = \"{US}\"\n  condition:\n    $e\n}}\n"
        );
        let rules = [
            named(rid("mention"), &mention),
            named(rid("longer"), &longer),
            named(rid("events"), &in_events),
            named(rid("other"), &marker(OTHER)),
        ];
        let api = server().await;
        serve(&api, first(), page(&rules, None), 1).await;
        let none = list_marked(&api).await.unwrap();
        assert_eq!(ids_marked(&none, US), Vec::<&str>::new());
        assert_eq!(ids_marked(&none, OTHER), vec![rid("other")]);

        // One match, then two (case ignored in the asked UUID).
        let mut rules = rules.to_vec();
        rules.push(named(rid("ours"), &marker(US)));
        let api = server().await;
        serve(&api, first(), page(&rules, None), 1).await;
        let one = list_marked(&api).await.unwrap();
        assert_eq!(ids_marked(&one, US), vec![rid("ours")]);
        assert_eq!(ids_marked(&one, &US.to_ascii_uppercase()), vec![rid("ours")]);

        rules.push(named(rid("twin"), &marker(US)));
        let api = server().await;
        serve(&api, first(), page(&rules, None), 1).await;
        let two = list_marked(&api).await.unwrap();
        assert_eq!(ids_marked(&two, US), vec![rid("ours"), rid("twin")]);
    });
}

#[test]
fn an_upper_case_marker_is_not_a_match() {
    runtime().block_on(async {
        let lower = "abcdef01-0000-4000-8003-00000000000b";
        let upper = lower.to_ascii_uppercase();
        assert_ne!(lower, upper);
        let api = server().await;
        serve(
            &api,
            first(),
            page(&[named(rid("up"), &marker(&upper))], None),
            1,
        )
        .await;
        let listing = list_marked(&api).await.unwrap();
        assert_eq!(listing, vec![marked(rid("up"), &[&upper])]);
        assert_eq!(ids_marked(&listing, lower), Vec::<&str>::new());
        assert_eq!(ids_marked(&listing, &upper), vec![rid("up")]);
    });
}

/// A rule with no text `name`, a malformed `ru_` id, or no `text` fails the
/// listing; so does a page whose `nextPageToken` is not text.
#[test]
fn a_rule_without_a_name_a_good_ru_id_or_a_text_fails_the_listing() {
    const NO_NAME: &str = "a rule has no `name`";
    const MALFORMED: &str = "a rule's `name` ends with a malformed ru_ id";
    runtime().block_on(async {
        let ok = named(rid("1"), &marker(US));
        for (item, why) in [
            (json!({"text": marker(US)}), NO_NAME),
            (json!({"name": 5, "text": marker(US)}), NO_NAME),
            (json!("ru-3-not-an-object"), NO_NAME),
            // Not the ru_<uuid> id deploy records.
            (
                json!({"name": format!("{RESOURCE}/rules/ru_2"), "text": marker(US)}),
                MALFORMED,
            ),
            (
                json!({"name": format!("{RESOURCE}/rules/{}x", rid("2")), "text": marker(US)}),
                MALFORMED,
            ),
            (
                json!({"name": format!("{RESOURCE}/rules/{}", rid("2"))}),
                "a rule has no `text`",
            ),
            (
                json!({"name": format!("{RESOURCE}/rules/{}", rid("2")), "text": null}),
                "a rule has no `text`",
            ),
        ] {
            let api = server().await;
            serve(&api, first(), page(&[ok.clone(), item], None), 1).await;
            let (status, code, message) = refused(list_marked(&api).await.unwrap_err());
            assert_eq!((status, code.as_str()), (200, ""));
            assert_eq!(message, format!("the rule list cannot be read: {why}"));
        }
        for token in [json!(5), json!(true), json!(["p2"])] {
            let api = server().await;
            let body = json!({"rules": [ok.clone()], "nextPageToken": token});
            serve(&api, first(), answer(200, body), 1).await;
            let (_, _, message) = refused(list_marked(&api).await.unwrap_err());
            assert_eq!(
                message, "the rule list cannot be read: `nextPageToken` is not text",
                "{token}"
            );
        }
    });
}

/// A rule whose id is not a `ru_` one (a curated rule, an empty or another
/// id) is never one deploy records: the listing leaves it out
/// (google-secops-1.0, Scope) and reads on, even when its text carries the
/// marker.
#[test]
fn a_rule_without_a_ru_id_is_left_out_of_the_listing() {
    runtime().block_on(async {
        let ok = named(rid("1"), &marker(US));
        let api = server().await;
        let others = [
            json!({"name": "", "text": marker(US)}),
            json!({"name": format!("{RESOURCE}/rules/curated_7"), "text": marker(US)}),
            json!({"name": format!("{RESOURCE}/rules/")}),
        ];
        let mut rules = vec![ok];
        rules.extend(others);
        serve(&api, first(), page(&rules, None), 1).await;
        let listed = list_marked(&api).await.unwrap();
        assert_eq!(
            listed,
            [Marked {
                id: rid("1").to_owned(),
                uuids: vec![US.to_owned()]
            }]
        );
    });
}

/// Answers page *n* (`pN`, the first has no token) with the token of page
/// *n + 1* while *n* is below `last`, or while `tail` holds on the last one.
struct Chain {
    last: usize,
    tail: bool,
}

impl wiremock::Respond for Chain {
    fn respond(&self, request: &wiremock::Request) -> ResponseTemplate {
        let n = request
            .url
            .query_pairs()
            .find(|(key, _)| key == "pageToken")
            .map_or(1, |(_, token)| {
                token.trim_start_matches('p').parse::<usize>().unwrap()
            });
        let more = n < self.last || self.tail;
        let rule = named(rid(&n.to_string()), &marker(US));
        page(&[rule], more.then(|| format!("p{}", n + 1)).as_deref())
    }
}

async fn chain(last: usize, tail: bool) -> (MockServer, Result<Vec<Marked>, Failure>) {
    let api = server().await;
    on("GET", "/rules")
        .and(query_param("view", "FULL"))
        .and(query_param("pageSize", "1000"))
        .respond_with(Chain { last, tail })
        .mount(&api)
        .await;
    let result = list_marked(&api).await;
    (api, result)
}

fn list_calls(requests: &[wiremock::Request]) -> Vec<Vec<String>> {
    requests
        .iter()
        .filter(|r| r.url.path().ends_with("/rules"))
        .map(|r| r.url.query_pairs().map(|(k, _)| k.into_owned()).collect())
        .collect()
}

#[test]
fn the_thousandth_page_is_read_and_a_thousand_and_first_is_not() {
    runtime().block_on(async {
        // A thousand pages, the last without a token: read in full.
        let (api, result) = chain(1000, false).await;
        let listing = result.unwrap();
        assert_eq!(listing.len(), 1000);
        assert_eq!(listing[999], marked(rid("1000"), &[US]));
        let calls = list_calls(&api.received_requests().await.unwrap());
        assert_eq!(calls.len(), 1000);
        // Never a filter, nor any parameter but the view, the size and the token.
        assert_eq!(calls[0], ["view", "pageSize"]);
        assert!(
            calls[1..]
                .iter()
                .all(|keys| keys == &["view", "pageSize", "pageToken"])
        );

        // A token on the thousandth page: more than 1000 pages, no 1001st read.
        let (api, result) = chain(1000, true).await;
        let (status, code, message) = refused(result.unwrap_err());
        assert_eq!((status, code.as_str()), (200, ""));
        assert_eq!(
            message,
            "the rule list cannot be read: it holds more than 1000 pages"
        );
        assert_eq!(
            list_calls(&api.received_requests().await.unwrap()).len(),
            1000
        );
    });
}
