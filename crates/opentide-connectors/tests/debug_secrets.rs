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
