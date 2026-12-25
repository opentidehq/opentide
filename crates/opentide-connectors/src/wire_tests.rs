//! What the proofs trust of a [`Wire`] and no proof holds: the request that
//! reaches the network is the call, whole, and the answer is what came back.

use wiremock::matchers::any;
use wiremock::{Mock, MockServer, ResponseTemplate};

use super::{Call, Header, Line, Verb, Wire, is_json, succeeded};
use crate::connector::TenantContext;
use crate::credentials::Mode;
use crate::runtime::block_on;
use crate::{Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;

/// Every call sent on one line to a server that answers *status* and *body*,
/// and what it answered to the last.
fn sent(calls: Vec<Call>, status: u16, body: &str) -> (Vec<wiremock::Request>, u16, Vec<u8>) {
    block_on(async {
        let api = MockServer::start().await;
        Mock::given(any())
            .respond_with(ResponseTemplate::new(status).set_body_string(body))
            .mount(&api)
            .await;
        let setup = toml::from_str("url = \"x\"\n").unwrap();
        let env = Environment::from_pairs([("NONE", "")]);
        let settings = HttpSettings::default();
        let tenant =
            Tenant::from_setup("sentinel_one", "t", &setup, &env, Mode::Required, &settings)
                .unwrap();
        let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let headers = [
            Header::credential("Authorization", "ApiToken a-long-credential".to_owned()),
            Header::plain("Content-Type", "application/json".to_owned()),
        ];
        let mut wire = Wire::open(Line::new(cx, &headers));
        let mut last = None;
        for mut call in calls {
            call.url = format!("{}{}", api.uri(), call.url);
            last = Some(wire.send(call).await.unwrap());
        }
        let last = last.unwrap();
        let requests = api.received_requests().await.unwrap();
        (requests, last.status, last.body)
    })
    .unwrap()
}

/// The method, the address with its query, the headers and every byte of the
/// body are the call's, whatever the bytes; one call is one request.
#[test]
fn the_request_on_the_network_is_the_call() {
    let bodies: [Option<Vec<u8>>; 4] = [
        None,
        Some(Vec::new()),
        Some(b"{ \"a\" :1.0, \"a\":\"\\u00e9\" }\n".to_vec()),
        Some((0..=255).collect()),
    ];
    let verbs = [
        (Verb::Get, "GET"),
        (Verb::Post, "POST"),
        (Verb::Put, "PUT"),
        (Verb::Delete, "DELETE"),
    ];
    for (verb, name) in verbs {
        for body in &bodies {
            let call = Call {
                verb,
                url: "/rules/7?ids=1&cursor=a+b%2Bc".to_owned(),
                body: body.clone(),
            };
            let (requests, ..) = sent(vec![call], 200, "");
            let [request] = requests.as_slice() else {
                panic!("{name}: {} requests", requests.len());
            };
            assert_eq!(request.method.as_str(), name);
            assert_eq!(request.url.path(), "/rules/7");
            assert_eq!(request.url.query(), Some("ids=1&cursor=a+b%2Bc"));
            assert_eq!(&request.body, body.as_deref().unwrap_or_default(), "{name}");
            assert_eq!(
                request.headers["Authorization"],
                "ApiToken a-long-credential"
            );
            assert_eq!(request.headers["Content-Type"], "application/json");
        }
    }
}

/// The answer is the console's, whatever its status: a refusal is an answer,
/// not a failure.
#[test]
fn the_answer_is_what_came_back() {
    for status in [200, 201, 400, 404] {
        let get = || Call {
            verb: Verb::Get,
            url: "/x".to_owned(),
            body: None,
        };
        let (requests, answered, body) = sent(vec![get(), get()], status, "{\"a\": 1}");
        assert_eq!(requests.len(), 2);
        assert_eq!((answered, body.as_slice()), (status, &b"{\"a\": 1}"[..]));
    }
}

/// [`is_json`] and [`Answer::json`](crate::Answer::json), which the proofs take
/// to read the same body the same way, do.
#[test]
fn a_body_is_json_whoever_asks() {
    for text in [
        "{}",
        "[1]",
        "null",
        "\"x\"",
        " {\"a\":1} ",
        "",
        "{",
        "{}x",
        "nul",
        "{\"a\":1,\"a\":2}",
        "18446744073709551616",
        "1e400",
        "\u{feff}{}",
    ] {
        let answer = crate::answer::answer_to_bearer(text);
        assert_eq!(
            is_json(text.as_bytes()),
            answer.json().is_some(),
            "{text:?}"
        );
    }
}

#[test]
fn a_success_is_a_2xx() {
    for (status, success) in [(199, false), (200, true), (299, true), (300, false)] {
        assert_eq!(succeeded(status), success);
    }
}
