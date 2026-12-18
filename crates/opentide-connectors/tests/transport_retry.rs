//! A connection the peer closes before it answers (#4025): a proxy that closes
//! an idle keep-alive connection as the client reuses it makes hyper report
//! "connection closed before message completed", after the request was
//! written. A request that is safe to send twice is sent once more; any other
//! is not, whatever the cause.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use opentide_connectors::credentials::Mode;
use opentide_connectors::transport::Method;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpListener;
use tokio_util::sync::CancellationToken;

/// A server whose first `closing` connections read the request and close
/// without answering, and whose later ones answer `200 ok`. The count of
/// connections it accepted is `.0`.
async fn server(closing: usize) -> (String, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = listener.local_addr().unwrap();
    let accepted = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&accepted);
    tokio::spawn(async move {
        loop {
            let (mut stream, _) = listener.accept().await.unwrap();
            let nth = count.fetch_add(1, Ordering::SeqCst);
            tokio::spawn(async move {
                let mut head = vec![0_u8; 4096];
                let _ = stream.read(&mut head).await;
                if nth >= closing {
                    stream
                        .write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok",
                        )
                        .await
                        .unwrap();
                }
                // Dropped: the connection closes.
            });
        }
    });
    (format!("http://{address}/rules"), accepted)
}

async fn send(url: &str, method: Method, idempotent: bool) -> Result<u16, ConnectorError> {
    let setup = opentide_core::json::Object::new();
    let env = Environment::from_pairs([("NO_PROXY", "*")]);
    let tenant = Tenant::from_setup(
        "stand",
        "lab",
        &setup,
        &env,
        Mode::Required,
        &HttpSettings::default(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let mut builder = http.request(method, url);
    if idempotent {
        builder = builder.idempotent();
    }
    let response = http
        .send(builder.build().unwrap(), &CancellationToken::new())
        .await?;
    Ok(response.status().as_u16())
}

#[tokio::test]
async fn a_get_the_peer_closed_is_sent_once_more() {
    let (url, accepted) = server(1).await;
    assert_eq!(send(&url, Method::GET, false).await.unwrap(), 200);
    assert_eq!(accepted.load(Ordering::SeqCst), 2);
}

#[tokio::test]
async fn a_post_marked_idempotent_is_sent_once_more() {
    let (url, accepted) = server(1).await;
    assert_eq!(send(&url, Method::POST, true).await.unwrap(), 200);
    assert_eq!(accepted.load(Ordering::SeqCst), 2);
}

#[tokio::test]
async fn a_post_is_sent_once_and_fails() {
    let (url, accepted) = server(1).await;
    let failed = send(&url, Method::POST, false).await.unwrap_err();
    assert!(
        failed
            .to_string()
            .contains("connection closed before message completed"),
        "{failed}"
    );
    assert_eq!(
        accepted.load(Ordering::SeqCst),
        1,
        "a write is never sent twice"
    );
}

#[tokio::test]
async fn a_peer_that_keeps_closing_is_tried_twice_and_no_more() {
    let (url, accepted) = server(usize::MAX).await;
    let failed = send(&url, Method::GET, false).await.unwrap_err();
    assert!(
        failed
            .to_string()
            .contains("connection closed before message completed"),
        "{failed}"
    );
    assert_eq!(accepted.load(Ordering::SeqCst), 2);
}
