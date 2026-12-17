//! The status a read-back reports is the one the tenant answered to that
//! read: `with_status` forgets the one an earlier read left on the client.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_connectors::connector::{AuditError, AuditFailure, with_status};
use opentide_connectors::runtime::block_on;
use opentide_connectors::transport::Method;
use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::method;
use wiremock::{Mock, MockServer, ResponseTemplate};

#[test]
fn a_read_that_the_tenant_never_answered_carries_no_status_of_an_earlier_one() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let tenant = runtime.block_on(async {
        let tenant = MockServer::start().await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(200))
            .mount(&tenant)
            .await;
        tenant
    });
    let label = TenantLabel::new("carbon_black_cloud", "lab");
    let client = HttpClient::new(
        &label,
        &HttpSettings::default(),
        &Environment::default(),
        None,
    )
    .unwrap();
    let cancel = CancellationToken::new();
    // The first read is answered `200`, and then is unreadable.
    let answered = block_on(with_status(&client, async {
        let request = client
            .request(Method::GET, &format!("{}/rule", tenant.uri()))
            .build()
            .unwrap();
        client.send(request, &cancel).await.unwrap();
        Err::<(), _>(AuditError::new(AuditFailure::Unreadable))
    }))
    .unwrap()
    .unwrap_err();
    assert_eq!(answered.status, Some(200));
    assert_eq!(client.last_status(), Some(200));
    // The second sends nothing: it is unreadable and answered nothing.
    let silent = block_on(with_status(&client, async {
        Err::<(), _>(AuditError::new(AuditFailure::Unreadable))
    }))
    .unwrap()
    .unwrap_err();
    assert_eq!(silent.status, None);
    assert_eq!(client.last_status(), None);
}
