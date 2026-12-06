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
use opentide_compile::promotion::{Error, promote_block_statuses, replacement, splice_spans};
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node;
use serde_json::Value;

use crate::input::rest;
use crate::known;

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
            let block_status = block_scalar_status(text);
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
        // A promotion that fails says why, and only these are the file's: a
        // target that is no YAML, an anchor, an alias or a merge key, a platform
        // key that is not a plain string. Anything else is a refusal of a file
        // the promotion could have written.
        Err(error) => {
            // A refusal the file explains is no fault, whatever the target.
            if !error_is_expected(&error, &document, target, text)
                && let Some(class) = known_class(&error, target, text)
            {
                known::fail(
                    class,
                    &format!("{class}: {target:?} is written unquoted: {error:?}"),
                );
                return;
            }
            assert!(
                error_is_expected(&error, &document, target, text),
                "an unexpected {error:?} promoting {statuses:?} to {target:?} in {text:?}"
            );
        }
    }
}

/// The filed fault that explains a failure the file does not: the target is
/// written plain where plain is not its text, and the read-back check fails.
///
/// - `promotion_anchor_target` (#2875): a target that starts with `&`, which
///   reads back as null, refused.
/// - `promotion_flow_target` (#2877): a target with `, [ ] { }` in a file that
///   has a `status` inside a flow mapping, refused or unreadable.
fn known_class(error: &Error, target: &str, text: &str) -> Option<&'static str> {
    let plain = replacement(target).is_ok_and(|written| written == target);
    if !plain {
        return None;
    }
    if matches!(error, Error::Refused(_)) && target.starts_with('&') {
        return Some("promotion_anchor_target");
    }
    (matches!(error, Error::Refused(_) | Error::Unreadable(_))
        && target.contains([',', '[', ']', '{', '}'])
        && flow_status(text))
    .then_some("promotion_flow_target")
}

/// Whether `error` is one a file like this may give.
///
/// A refusal is read by the reason the product gives: a merge key, or a
/// status that is an anchor or an alias (what the file has, not what its
/// text happens to contain: a `*` or `&` in a comment or a description is
/// neither). The read-back check's own refusal ("more than the platform
/// statuses") is the file's only for a block scalar status.
fn error_is_expected(error: &Error, document: &node::Document, target: &str, text: &str) -> bool {
    match error {
        // The target, or the text promoted from it, does not read.
        // (or a block scalar status, which the read-back may find is no YAML).
        Error::Unreadable(_) => node::load(target).is_err() || block_scalar_status(text),
        Error::Refused(reason) => {
            reason.contains("merge key")
                || reason.contains("an anchor or an alias")
                || block_scalar_status(text)
        }
        Error::NonStringKey(_) => platform_key_is_no_plain_string(document),
    }
}

/// The file has a block scalar status: a `status` key whose value starts
/// with `|` or `>` (a header such as `|-` or `>2+`). The promotion
/// replaces the text inside it and keeps its header, so a quoted target is
/// text there, and a literal block's trailing line break is part of the
/// value: the read-back check finds a different value and refuses (or finds
/// no YAML), which is the check doing its work, so such a file may be refused.
/// A comment line, or a word that only holds "status", is not one.
fn block_scalar_status(text: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim_start();
        let line = line.strip_prefix("- ").unwrap_or(line).trim_start();
        let Some(rest) = ["status:", "\"status\":", "'status':"]
            .iter()
            .find_map(|key| line.strip_prefix(key))
        else {
            return false;
        };
        rest.trim_start().starts_with(['|', '>'])
    })
}

/// The file has a `status` key inside a flow mapping (`{status: A, ...}`),
/// possibly across lines: braces and brackets are counted outside quotes and
/// comments, and a `status:` at a depth above zero counts.
fn flow_status(text: &str) -> bool {
    let mut depth = 0usize;
    let mut quote: Option<char> = None;
    let mut chars = text.char_indices().peekable();
    let mut previous = '\n';
    while let Some((at, c)) = chars.next() {
        match quote {
            Some(open) => {
                if c == open {
                    quote = None;
                }
            }
            None => match c {
                '"' | '\'' => quote = Some(c),
                '#' if previous.is_whitespace() => {
                    for (_, rest) in chars.by_ref() {
                        if rest == '\n' {
                            break;
                        }
                    }
                }
                '{' | '[' => depth += 1,
                '}' | ']' => depth = depth.saturating_sub(1),
                's' if depth > 0
                    && !previous.is_alphanumeric()
                    && text.get(at..).is_some_and(|rest| {
                        rest.strip_prefix("status")
                            .is_some_and(|after| after.trim_start().starts_with(':'))
                    }) =>
                {
                    return true;
                }
                _ => {}
            },
        }
        previous = c;
    }
    false
}

/// A key of `configurations` that YAML 1.1 reads as something else than a
/// string, or that is not a scalar at all: a number, a boolean, null, a
/// timestamp, a collection. Conservative: any key that is not a word of
/// letters, digits, `_`, `-` or `.`, or is one of the words that are values.
fn platform_key_is_no_plain_string(document: &node::Document) -> bool {
    use opentide_schema::tree::Value as Yaml;
    let Some(Yaml::Map(entries)) = document.root_node().map(|root| root.value()) else {
        return false;
    };
    entries
        .iter()
        .filter(|entry| entry.key.as_str() == Some("configurations"))
        .any(|entry| {
            let Yaml::Map(platforms) = entry.value.value() else {
                return false;
            };
            platforms.iter().any(|platform| {
                let Some(key) = platform.key.as_str() else {
                    return true;
                };
                let word = !key.is_empty()
                    && key
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
                    && key.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
                let value = matches!(
                    key.to_ascii_lowercase().as_str(),
                    "y" | "n" | "yes" | "no" | "on" | "off" | "true" | "false" | "null"
                );
                !word || value
            })
        })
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

    #[test]
    fn a_class_needs_its_cause_in_the_file() {
        let spurious = || Error::Refused("planted".to_owned());
        let block = "# {\nconfigurations:\n  s:\n    status: A\n";
        let flow = "configurations:\n  s: {status: A}\n";
        // A comma target refused in a block-style file with a `{` in a comment.
        assert_eq!(known_class(&spurious(), "a, b", block), None);
        assert_eq!(
            known_class(&spurious(), "a, b", flow),
            Some("promotion_flow_target")
        );
        // A target that is written quoted has no fault to blame.
        assert_eq!(
            known_class(&spurious(), "&x", block),
            Some("promotion_anchor_target")
        );
        assert_eq!(known_class(&spurious(), "x y", flow), None);
    }

    #[test]
    fn a_flow_status_is_a_status_inside_braces() {
        assert!(flow_status("s: {status: A, query: x}\n"));
        assert!(flow_status("s: {\n  query: x,\n  status: A\n}\n"));
        // A brace elsewhere, in a comment or a string, is no flow mapping.
        assert!(!flow_status("# {\nconfigurations:\n  s:\n    status: A\n"));
        assert!(!flow_status("name: '{'\ns:\n  status: A\n"));
        assert!(!flow_status("s: {query: x}\nstatus: A\n"));
    }

    #[test]
    fn a_block_scalar_status_is_a_status_key_with_a_header() {
        assert!(block_scalar_status("s:\n  status: |-\n    A\n"));
        assert!(block_scalar_status("- status: >2+\n"));
        // A comment, or a word that only holds status and ends in `-`.
        assert!(!block_scalar_status("# status: |\ns:\n  status: A\n"));
        assert!(!block_scalar_status("description: the status is -\n"));
        assert!(!block_scalar_status("s:\n  status: A-\n"));
    }

    #[test]
    fn a_refusal_is_the_files_by_its_reason_not_by_a_character_in_the_text() {
        let text = "name: R&D *\n# &x *y <<\nconfigurations:\n  s:\n    status: A\n";
        let document = node::load(text).unwrap();
        let spurious =
            Error::Refused("promotion would change more than the platform statuses".to_owned());
        assert!(!error_is_expected(&spurious, &document, "B", text));
        for reason in [
            "configurations.s uses a merge key (<<)",
            "configurations.s.status is an anchor or an alias",
        ] {
            assert!(error_is_expected(
                &Error::Refused(reason.into()),
                &document,
                "B",
                text
            ));
        }
        let block = "configurations:\n  s:\n    status: |\n      A\n";
        let document = node::load(block).unwrap();
        assert!(error_is_expected(&spurious, &document, "B", block));
    }
}
