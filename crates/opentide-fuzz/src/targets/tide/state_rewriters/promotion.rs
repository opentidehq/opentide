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
use opentide_compile::promotion::{Error, promote_block_statuses, splice_spans};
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

/// Promotes `statuses` to `target` in `text` and checks what came out. Returns whether it
/// took the text: `false` for one over [`MAX_TEXT`] or one that starts with a byte order mark.
fn promote(target: &str, statuses: &[String], text: &str) -> bool {
    // A byte order mark is the host's to strip (`document.source()` is the
    // text without it), so a text that starts with one is not a source.
    if text.len() > MAX_TEXT || text.starts_with('\u{feff}') {
        return false;
    }
    let Ok(document) = node::load(text) else {
        return true;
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
            let (before, now): (Vec<&str>, Vec<&str>) =
                (yaml_lines(text).collect(), yaml_lines(&promoted).collect());
            let block_status = block_scalar_status(text);
            if before.len() == now.len() && !block_status {
                for (at, (was, is)) in before.iter().zip(&now).enumerate() {
                    assert!(
                        was == is || was.contains("status") || continues_status(&before, at),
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
            assert!(
                error_is_expected(&error, &document, target, text),
                "an unexpected {error:?} promoting {statuses:?} to {target:?} in {text:?}"
            );
        }
    }
    true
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
    yaml_lines(text).any(|line| {
        let line = line.trim_start();
        let line = line.strip_prefix("- ").unwrap_or(line).trim_start();
        let Some(rest) = ["status", "\"status\"", "'status'"]
            .iter()
            .find_map(|key| line.strip_prefix(key))
        else {
            return false;
        };
        // YAML allows blanks between a key and its colon (`status : |`).
        let Some(rest) = rest.trim_start().strip_prefix(':') else {
            return false;
        };
        rest.trim_start().starts_with(['|', '>'])
    })
}

/// The lines of `text` as YAML breaks them, each with its line break: `\n`,
/// `\r` and `\r\n` all end one (`str::lines` knows `\n` and `\r\n` only, and
/// would read `a:\r b:` as one line).
fn yaml_lines(text: &str) -> impl Iterator<Item = &str> {
    let bytes = text.as_bytes();
    let mut start = 0;
    std::iter::from_fn(move || {
        if start >= text.len() {
            return None;
        }
        let mut end = start;
        while end < bytes.len() && bytes[end] != b'\n' && bytes[end] != b'\r' {
            end += 1;
        }
        if bytes.get(end) == Some(&b'\r') && bytes.get(end + 1) == Some(&b'\n') {
            end += 1;
        }
        end = (end + 1).min(bytes.len());
        let line = text.get(start..end)?;
        start = end;
        Some(line)
    })
}

/// Whether line `at` continues the value of a status key above it: the
/// nearest line before it that holds `status`, and every line since that one
/// blank or indented deeper (`status:` with its value on the next line, or a
/// plain scalar that runs over several lines), so the promotion rewrote it as
/// the value it is.
fn continues_status(lines: &[&str], at: usize) -> bool {
    let indent = |line: &str| line.len() - line.trim_start().len();
    let Some(key) = (0..at).rev().find(|&at| lines[at].contains("status")) else {
        return false;
    };
    lines[key + 1..=at]
        .iter()
        .all(|line| line.trim().is_empty() || indent(line) > indent(lines[key]))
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

    /// #3013: `status:` with its value on the next, deeper line is a status;
    /// the promotion rewrites that line, and it is no line to hold unchanged.
    #[test]
    fn a_status_value_on_a_line_of_its_own_is_the_statuss_to_change() {
        promote(
            "",
            &["Draft".to_owned()],
            "configurations:\r s:\r  status:\n   Draft",
        );
        promote(
            "Production",
            &["Preview".to_owned()],
            "configurations:\n  sentinel:\n    status:\n      Preview\n    other: 1\n",
        );
    }

    /// #3014: a bare `\r` ends a YAML line, so this status is a block scalar
    /// the read-back check may refuse (`str::lines` read one line).
    #[test]
    fn a_block_scalar_status_after_a_bare_carriage_return_is_one() {
        let text = "configurations:\r s:\r  status: >\n   \"raft";
        assert!(block_scalar_status(text));
        promote("", &["\"raft".to_owned()], text);
    }

    /// #3015: YAML allows blanks between a key and its colon.
    #[test]
    fn a_block_scalar_status_key_may_have_a_blank_before_its_colon() {
        let text = "configurations:\n c:\n  status : |\n \t";
        assert!(block_scalar_status(text));
        assert!(block_scalar_status("s:\n  \"status\" : >-\n    A\n"));
        promote("", &vec![String::new(); 6], text);
    }

    #[test]
    fn yaml_lines_end_at_every_line_break() {
        let lines: Vec<&str> = yaml_lines("a\rb\r\nc\nd").collect();
        assert_eq!(lines, ["a\r", "b\r\n", "c\n", "d"]);
        assert_eq!(yaml_lines("").count(), 0);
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

    #[test]
    fn a_text_over_the_limit_or_with_a_byte_order_mark_is_not_taken() {
        let statuses = ["Draft".to_owned()];
        assert!(promote("Production", &statuses, "name: R\n"));
        assert!(promote("Production", &statuses, &" ".repeat(MAX_TEXT)));
        assert!(!promote("Production", &statuses, &" ".repeat(MAX_TEXT + 1)));
        assert!(!promote("Production", &statuses, "\u{feff}name: R\n"));
        // Not YAML at all: taken, and nothing to check.
        assert!(promote("Production", &statuses, "a: [\n"));
    }

    #[test]
    fn the_modes_take_the_rest_or_draw_a_rule() {
        let left = |data: &[u8]| {
            let mut u = Unstructured::new(data);
            promotion(&mut u).expect("a long input is read");
            u.len()
        };
        let long = |mode: u8, fill: u8| {
            let mut data = vec![fill; 4000];
            data[0] = mode;
            data
        };
        // 0 reads the rest, and 2 draws splice spans from what it has.
        assert_eq!(left(&long(0, b'a')), 0);
        assert_eq!(left(&long(3, b'a')), 0);
        // 1 draws a target, statuses and a rule from the bytes, and leaves the rest.
        assert!(left(&long(1, 0x41)) > 0);
        assert!(left(&long(4, 0x41)) > 0);
        assert_eq!(left(&long(255, b'a')), left(&long(0, b'a')));
    }

    #[test]
    fn a_generated_rule_has_a_target_statuses_and_platform_blocks() {
        let mut seen_blocks = false;
        for seed in 0..40u32 {
            let data: Vec<u8> = (0..300u32)
                .map(|at| u8::try_from((at * 37 + seed * 101) % 256).unwrap_or(0))
                .collect();
            let Ok((target, statuses, text)) = generated(&mut Unstructured::new(&data)) else {
                continue;
            };
            assert!((1..=3).contains(&statuses.len()), "{statuses:?}");
            assert!(text.starts_with("name: Rule"), "{text:?}");
            assert!(text.contains("configurations:"), "{text:?}");
            assert!(!target.chars().all(char::is_whitespace) || target.is_empty());
            seen_blocks |= text.contains("status");
        }
        assert!(seen_blocks);
        // Every status is of the pool, or drawn from the bytes.
        let data = [0u8; 64];
        let (target, statuses, _) = generated(&mut Unstructured::new(&data)).unwrap();
        assert_eq!(target, TARGETS[0]);
        assert_eq!(statuses, [STATUSES[0]]);
    }
}
