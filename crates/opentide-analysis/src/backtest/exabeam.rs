//! the Exabeam Query Language: the shape of a query, whether its time functions need rebasing,
//! how to rebase them, and its source filter. Issue 06b fills it.

use jiff::Timestamp;

use super::{NotRebasable, QueryShape, Rebase, SourceFilter};

/// Whether `text` is row-wise, aggregating or not told.
///
/// Not modelled yet: issue 06b fills it; until then [`QueryShape::Unknown`].
pub(super) fn classify(text: &str) -> QueryShape {
    let _ = text;
    QueryShape::Unknown
}

/// Whether `text` reads the clock. Not modelled yet: `false`.
pub(super) fn time_relative(text: &str) -> bool {
    let _ = text;
    false
}

/// `text` with its time functions moved to `now`. Not modelled yet:
/// [`NotRebasable::Unsupported`].
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = (text, now);
    Err(NotRebasable::Unsupported)
}

/// The sources `text` reads. Not modelled yet: `None`.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let _ = text;
    None
}
