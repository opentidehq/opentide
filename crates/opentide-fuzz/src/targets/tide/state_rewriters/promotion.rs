//! `promotion` (#2776): the status promotion of `opentide-compile`
//! (`crates/opentide-compile/src/promotion.rs`).
//!
//! The input is `<mode byte><rest>`; the mode (the byte modulo 3) says what
//! the rest is:
//!
//! | mode | the rest | what runs |
//! |------|----------|-----------|
//! | 0 | `target \0 status,status \0 rule text` | `promote_block_statuses` |
//! | 1 | bytes a generator turns into a rule file and a promotion | the same, on a file that has blocks |
//! | 2 | bytes a generator turns into a text, spans and an insertion | `splice_spans` |
//!
//! What each checks is stated apart from the code that answers:
//! `splice_spans` is `Some` exactly for spans in order within the text and
//! then writes every byte outside them as it was and the insertion in each;
//! a promotion that writes a file writes one that reads back, whose values
//! are the file's with each promoted status the target and nothing else
//! changed, and one that writes nothing has nothing to move.

use arbitrary::Unstructured;
use opentide_compile::promotion::{promote_block_statuses, splice_spans};
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node;
use serde_json::Value;

use crate::input::rest;

/// The most a rule file of an input may be: more only slows a run.
const MAX_TEXT: usize = 8 * 1024;

pub(super) fn promotion(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.arbitrary::<u8>()? % 3 {
        0 => {
            let bytes = rest(u);
            let mut parts = bytes.splitn(3, |b| *b == 0);
            let (Some(target), Some(statuses), Some(text)) =
                (parts.next(), parts.next(), parts.next())
            else {
                return Ok(());
            };
            let (Ok(target), Ok(statuses), Ok(text)) = (
                std::str::from_utf8(target),
                std::str::from_utf8(statuses),
                std::str::from_utf8(text),
            ) else {
                return Ok(());
            };
            let statuses: Vec<String> = statuses.split(',').map(str::to_owned).collect();
            promote(target, &statuses, text);
        }
        1 => {
            let (target, statuses, text) = generated(u)?;
            promote(&target, &statuses, &text);
        }
        _ => splice(u)?,
    }
    Ok(())
}

// ---- splice_spans ----

/// A text, an insertion and spans of the text, mostly in order.
fn splice(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let text: Vec<u8> = u.arbitrary()?;
    let text = &text[..text.len().min(512)];
    let insert: Vec<u8> = u.arbitrary()?;
    let insert = &insert[..insert.len().min(16)];
    let len = text.len();
    let count = u.int_in_range(0..=6)?;
    let mut cuts: Vec<usize> = (0..count * 2)
        .map(|_| u.int_in_range(0..=len))
        .collect::<arbitrary::Result<_>>()?;
    cuts.sort_unstable();
    let mut spans: Vec<(usize, usize)> = cuts.chunks(2).map(|c| (c[0], c[1])).collect();
    // A few are not in order, or beyond the text.
    if u.ratio(1, 6)? && !spans.is_empty() {
        let at = u.int_in_range(0..=spans.len() - 1)?;
        spans[at] = (u.int_in_range(0..=len + 2)?, u.int_in_range(0..=len + 2)?);
    }
    if u.ratio(1, 12)? {
        spans.reverse();
    }
    splices(text, &spans, insert);
    Ok(())
}

/// `text` with each of `spans` replaced by `insert`, written as the
/// statement says it; `None` when the spans are not in order within it.
fn spliced(text: &[u8], spans: &[(usize, usize)], insert: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut from = 0;
    for &(start, end) in spans {
        if !(from <= start && start <= end && end <= text.len()) {
            return None;
        }
        out.extend_from_slice(text.get(from..start)?);
        out.extend_from_slice(insert);
        from = end;
    }
    out.extend_from_slice(text.get(from..)?);
    Some(out)
}

fn splices(text: &[u8], spans: &[(usize, usize)], insert: &[u8]) {
    let got = splice_spans(text, spans, insert);
    let want = spliced(text, spans, insert);
    assert_eq!(
        got, want,
        "splice_spans({text:?}, {spans:?}, {insert:?}) is not what splicing says"
    );
    if let Some(out) = got {
        let taken: usize = spans.iter().map(|(start, end)| end - start).sum();
        assert_eq!(
            out.len(),
            text.len() - taken + spans.len() * insert.len(),
            "the length of the splice"
        );
    }
}

// ---- promote_block_statuses ----

/// The values of `text`, each `configurations.<platform>.status` that is one
/// of `statuses` made `target`: what a promotion changes and no more.
/// `None` when no status is one, or one already is `target`.
fn promoted_values(
    document: &node::Document,
    statuses: &[String],
    target: &str,
) -> (Value, bool, bool) {
    let mut values = document.root_node().map_or(Value::Null, to_json);
    let (mut moves, mut keeps) = (false, false);
    if let Some(Value::Object(blocks)) = values.get_mut("configurations") {
        for block in blocks.values_mut() {
            let Some(status) = block.get_mut("status").filter(|status| {
                status
                    .as_str()
                    .is_some_and(|s| statuses.iter().any(|t| t == s))
            }) else {
                continue;
            };
            if status.as_str() == Some(target) {
                keeps = true;
            } else {
                moves = true;
            }
            *status = Value::String(target.to_owned());
        }
    }
    (values, moves, keeps)
}

/// Promotes `statuses` to `target` in `text` and checks what came out.
fn promote(target: &str, statuses: &[String], text: &str) {
    // A byte order mark is the host's to strip (`document.source()` is the
    // text without it), so a text that starts with one is not a source.
    if text.len() > MAX_TEXT || text.starts_with('\u{feff}') {
        return;
    }
    let Ok(document) = node::load(text) else {
        return;
    };
    let result = promote_block_statuses(&document, statuses, target);
    let (expected, moves, _) = promoted_values(&document, statuses, target);
    match result {
        Ok(Some(promoted)) => {
            assert_ne!(promoted, text, "a promotion that writes the text it read");
            // Every line that is not a status line is as it was, with its
            // comment and its line ending: the promotion cuts the status
            // values and nothing else (a block scalar status takes its lines
            // with it, and the check stops there).
            let (before, now): (Vec<&str>, Vec<&str>) = (
                text.split_inclusive('\n').collect(),
                promoted.split_inclusive('\n').collect(),
            );
            let block_status = text.lines().any(|line| {
                line.contains("status") && line.trim_end().ends_with(['|', '>', '-', '+'])
            });
            if before.len() == now.len() && !block_status {
                for (was, is) in before.iter().zip(&now) {
                    assert!(
                        was == is || was.contains("status"),
                        "a line that is no status line changed: {was:?} became {is:?}"
                    );
                }
            }
            let after = node::load(&promoted).unwrap_or_else(|error| {
                panic!("the promoted text does not read: {error}\n{promoted:?}")
            });
            let actual = after.root_node().map_or(Value::Null, to_json);
            assert_eq!(
                actual, expected,
                "the promotion changed more than the statuses:\n{text:?}\n{promoted:?}"
            );
            // Promoting what is promoted moves nothing, unless the target is
            // itself one of the statuses (it is then written as it is).
            if !statuses.iter().any(|status| status == target) {
                let again = promote_block_statuses(&after, statuses, target);
                assert_eq!(again, Ok(None), "a second promotion moved more");
            }
        }
        Ok(None) => assert!(!moves, "a status to promote was left as it was:\n{text:?}"),
        Err(_) => {}
    }
}

/// What a generated rule file's pieces are drawn from.
const TARGETS: &[&str] = &[
    "Production",
    "Preview",
    "yes",
    "'quoted'",
    "a: b",
    "- x",
    "",
    "line\nbreak",
    "é",
    "#hash",
    "null",
    "0x1F",
];
const STATUSES: &[&str] = &["Draft", "Testing", "Preview", "yes", "Production", "é"];
const STATUS_FORMS: &[&str] = &[
    "{s}",
    "'{s}'",
    "\"{s}\"",
    "{s} # comment",
    "&anchor {s}",
    "*anchor",
    "!!str {s}",
    "|\n      {s}\n",
    ">-\n      {s}\n",
];

/// One of `pool`, or a short string from the bytes.
fn pick(u: &mut Unstructured<'_>, pool: &[&str]) -> arbitrary::Result<String> {
    Ok(if u.ratio(15, 16)? {
        (*u.choose(pool)?).to_owned()
    } else {
        let text: String = u.arbitrary()?;
        text.chars().take(10).collect()
    })
}

/// A target, statuses and a rule file with platform blocks whose statuses are
/// written in many styles.
fn generated(u: &mut Unstructured<'_>) -> arbitrary::Result<(String, Vec<String>, String)> {
    let target = pick(u, TARGETS)?;
    let mut statuses = Vec::new();
    for _ in 0..u.int_in_range(1..=3)? {
        statuses.push(pick(u, STATUSES)?);
    }
    let eol = if u.ratio(1, 8)? { "\r\n" } else { "\n" };
    let mut out = format!("name: Rule{eol}");
    if u.ratio(1, 4)? {
        out.push_str(&format!("base: &base{eol}  status: Draft{eol}"));
    }
    out.push_str("configurations:");
    out.push_str(eol);
    for _ in 0..u.int_in_range(0..=4)? {
        let platform = pick(
            u,
            &["sentinel", "splunk", "'yes'", "yes", "1", "\"x y\"", "<<"],
        )?;
        let status = pick(u, STATUSES)?;
        let form = (*u.choose(STATUS_FORMS)?).replace("{s}", &status);
        match u.int_in_range(0..=5)? {
            0 => out.push_str(&format!("  {platform}: {{status: {status}}}{eol}")),
            1 => out.push_str(&format!("  {platform}:{eol}    <<: *base{eol}")),
            2 => out.push_str(&format!(
                "  {platform}:{eol}    # note{eol}    query: q{eol}    status: {form}{eol}"
            )),
            _ => out.push_str(&format!("  {platform}:{eol}    status: {form}{eol}")),
        }
    }
    Ok((target, statuses, out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_status_is_promoted_and_read_back() {
        promote(
            "Production",
            &["Preview".to_owned()],
            "name: R\nconfigurations:\n  sentinel:\n    status: Preview # keep\n",
        );
    }

    #[test]
    fn the_splice_is_what_the_statement_says() {
        splices(b"abcdef", &[(1, 2), (4, 4)], b"XY");
        splices(b"abc", &[(2, 1)], b"X");
        splices(b"abc", &[(0, 9)], b"X");
        assert_eq!(
            spliced(b"abcdef", &[(1, 2), (4, 4)], b"XY"),
            Some(b"aXYcdXYef".to_vec())
        );
    }
}
