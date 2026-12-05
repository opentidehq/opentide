//! #2832: a client's `Debug` prints no proxy credentials.

use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};

const PASSWORD: &str = "s3cr3t-Tok3n-ZZ91";
const USER: &str = "svc-proxy-user";

fn assert_clean(text: &str) {
    for leak in [PASSWORD, USER] {
        assert!(!text.contains(leak), "printed {leak}: {text}");
    }
}

#[test]
fn a_client_given_a_proxy_prints_no_credentials() {
    let label = TenantLabel::new("splunk", "prod");
    let explicit = format!("http://{USER}:{PASSWORD}@proxy.corp:3128");
    let client = HttpClient::new(
        &label,
        &HttpSettings::default(),
        &Environment::default(),
        Some(&explicit),
    )
    .expect("client");
    let text = format!("{client:?} {client:#?}");
    assert_clean(&text);
    assert!(text.contains("http://proxy.corp:3128"), "{text}");
}

#[test]
fn a_client_given_a_proxy_by_the_environment_prints_no_credentials() {
    let label = TenantLabel::new("splunk", "prod");
    let env = Environment::from_pairs([(
        "HTTPS_PROXY".to_owned(),
        format!("{USER}:{PASSWORD}@proxy.corp:3128"),
    )]);
    let client = HttpClient::new(&label, &HttpSettings::default(), &env, None).expect("client");
    assert_clean(&format!("{client:?}"));
}

// #2847: a transport's `Request`, `Response` and a listing's links print no
// query, header value or body byte.
mod transport {
    use std::time::Duration;

    use opentide_connectors::paging::NextLinks;
    use opentide_connectors::transport::{
        HeaderMap, HeaderValue, Method, Request, Response, StatusCode, TransportFailure,
    };

    const TOKEN: &str = "tok-Zq81xV-planted";

    fn assert_clean(text: &str) {
        assert!(!text.contains(TOKEN), "printed the planted token: {text}");
    }

    fn both(value: &impl std::fmt::Debug) -> String {
        format!("{value:?}\n{value:#?}")
    }

    fn planted_headers() -> HeaderMap {
        let mut headers = HeaderMap::new();
        for name in ["authorization", "set-cookie", "x-api-key", "x-session-id"] {
            headers.insert(name, HeaderValue::from_static("v tok-Zq81xV-planted"));
        }
        headers
    }

    fn planted_url() -> Result<url::Url, url::ParseError> {
        url::Url::parse(&format!(
            "https://user:{TOKEN}@api.example.com/v1/rules?api_key={TOKEN}#frag-{TOKEN}"
        ))
    }

    #[test]
    fn a_response_prints_no_query_header_value_or_body() {
        let body = format!(r#"{{"access_token":"{TOKEN}"}}"#).into_bytes();
        let length = body.len();
        let response = Response::new(
            StatusCode::OK,
            planted_headers(),
            planted_url().expect("url"),
            (Duration::from_millis(5), Duration::from_millis(1)),
            Ok(body),
        );
        let text = both(&response);
        assert_clean(&text);
        assert!(text.contains("https://api.example.com/v1/rules"), "{text}");
        assert!(text.contains("set-cookie"), "{text}");
        assert!(text.contains(&length.to_string()), "{text}");
    }

    #[test]
    fn a_response_whose_body_failed_prints_the_kind_not_the_reason() {
        let response = Response::new(
            StatusCode::BAD_GATEWAY,
            planted_headers(),
            planted_url().expect("url"),
            (Duration::ZERO, Duration::ZERO),
            Err(TransportFailure::Answer {
                reason: format!("bad body {TOKEN}"),
            }),
        );
        let text = both(&response);
        assert_clean(&text);
        assert!(text.contains("answer"), "{text}");
    }

    #[test]
    fn a_request_prints_no_query_header_value_or_body() {
        let mut request = Request::new(Method::POST, planted_url().expect("url"));
        *request.headers_mut() = planted_headers();
        let text = both(&request);
        assert_clean(&text);
        assert!(text.contains("https://api.example.com/v1/rules"), "{text}");
        assert!(text.contains("x-session-id"), "{text}");
    }

    #[test]
    fn a_listing_prints_no_link_query() {
        let links = NextLinks::new(&format!("https://api.example.com/v1/rules?key={TOKEN}"))
            .expect("links");
        let text = both(&links);
        assert_clean(&text);
        assert!(text.contains("https://api.example.com/v1/rules"), "{text}");
    }
}
