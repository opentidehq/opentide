//! What the tests that serve a tenant with wiremock share: a clock that never
//! waits, instants and windows from text, the requests a server took and the
//! synthetic answers of `tests/fixtures/backtest/`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]
#![allow(dead_code, reason = "each test crate uses its own part of the stand")]

use std::path::Path;
use std::sync::Mutex;
use std::time::Duration;

use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{BoxFuture, TimeWindow};
use opentide_connectors::pace::Clock;
use tokio_util::sync::CancellationToken;
use wiremock::MockServer;

/// A clock that sleeps by moving its time, and records each sleep.
#[derive(Default)]
pub struct Recorded {
    /// The time it says it is.
    pub now: Mutex<Duration>,
    /// Every sleep, in order.
    pub slept: Mutex<Vec<Duration>>,
}

impl Clock for Recorded {
    fn now(&self) -> Duration {
        *self.now.lock().unwrap()
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<(), ConnectorError>> {
        *self.now.lock().unwrap() += duration;
        self.slept.lock().unwrap().push(duration);
        Box::pin(async { Ok(()) })
    }
}

/// The instant `text` writes in RFC 3339.
pub fn at(text: &str) -> jiff::Timestamp {
    text.parse().unwrap()
}

/// The window from `start` to `end`, in RFC 3339.
pub fn window(start: &str, end: &str) -> TimeWindow {
    TimeWindow {
        start: at(start),
        end: at(end),
    }
}

/// Every request the server took, as `METHOD path`.
pub async fn received(server: &MockServer) -> Vec<String> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

/// The fixture `backtest/<platform>/<name>.json`, which must say that it is
/// synthetic: `true`, or in words.
pub fn synthetic(platform: &str, name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/backtest")
        .join(platform)
        .join(format!("{name}.json"));
    let whole: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let said = match &whole["synthetic"] {
        serde_json::Value::Bool(said) => *said,
        serde_json::Value::String(why) => !why.is_empty(),
        _ => false,
    };
    assert!(said, "{platform}/{name} must say it is synthetic");
    whole
}

/// The `answer` of a synthetic fixture.
pub fn answer(platform: &str, name: &str) -> serde_json::Value {
    synthetic(platform, name)["answer"].clone()
}

/// The `status` and the `body` of a synthetic fixture.
pub fn reply(platform: &str, name: &str) -> (u16, serde_json::Value) {
    let whole = synthetic(platform, name);
    (
        u16::try_from(whole["status"].as_u64().unwrap()).unwrap(),
        whole["body"].clone(),
    )
}
