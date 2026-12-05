//! What the connector logs during a run (`tracing` events), as one text: a
//! credential must not reach a log line either.

use std::fmt::Write as _;
use std::sync::{Arc, Mutex, PoisonError};

use tracing::field::{Field, Visit};
use tracing::{Event, Subscriber};
use tracing_subscriber::Layer;
use tracing_subscriber::layer::{Context, SubscriberExt as _};

/// The lines logged so far, shared by the layer and its reader.
#[derive(Clone, Debug, Default)]
pub struct Capture {
    lines: Arc<Mutex<String>>,
}

impl Capture {
    /// Everything logged since the capture was made.
    pub fn text(&self) -> String {
        self.lines
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// Runs *run* with every event of this thread (a `current_thread` runtime
    /// runs on it) captured at any level.
    pub fn during<T>(&self, run: impl FnOnce() -> T) -> T {
        let subscriber = tracing_subscriber::registry().with(self.clone());
        tracing::subscriber::with_default(subscriber, run)
    }
}

struct Fields<'a>(&'a mut String);

impl Visit for Fields<'_> {
    fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
        let _ = write!(self.0, " {}={value:?}", field.name());
    }
}

impl<S: Subscriber> Layer<S> for Capture {
    fn on_event(&self, event: &Event<'_>, _context: Context<'_, S>) {
        let mut line = format!("{} {}", event.metadata().level(), event.metadata().target());
        event.record(&mut Fields(&mut line));
        line.push('\n');
        self.lines
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push_str(&line);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn events_of_every_level_and_their_fields_are_captured() {
        let capture = Capture::default();
        capture.during(|| {
            tracing::trace!(secret = "s3cr3t-value", "a trace");
            tracing::warn!(status = 429, "a warning");
        });
        let text = capture.text();
        assert!(
            text.contains("s3cr3t-value") && text.contains("429"),
            "{text}"
        );
        assert!(
            text.contains("a trace") && text.contains("a warning"),
            "{text}"
        );
    }
}
