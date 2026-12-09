//! Edits to `visibility.toml` that declare a dataset a query reads (#114):
//! the quick fix for `kql_table_not_declared`, `kql_unknown_table` (where it
//! names the declaration), `spl_dataset_not_declared` and
//! `elastic_dataset_not_declared`. The host reads and writes the file; this
//! module only computes the text edit.

use opentide_core::datasets::DeclaredDatasets;
use opentide_core::text::newline_of;
use opentide_core::{Position, Range, utf16_len};

/// Workspace-relative path of the visibility configuration.
pub const VISIBILITY_CONFIGURATION: &str = ".opentide/configurations/visibility.toml";

/// One text edit to `visibility.toml`, and what it does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatasetEdit {
    /// A code action title (`Add a [[logsources]] entry declaring 'X' to visibility.toml`).
    pub title: String,
    /// Where to put `new_text`; an empty range inserts.
    pub range: Range,
    pub new_text: String,
}

/// What declaring a dataset comes to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatasetDeclaration {
    /// The edit that declares it.
    Edit(DatasetEdit),
    /// `visibility.toml` declares it already: nothing to add (a second entry
    /// would be a duplicate).
    AlreadyDeclared,
    /// The file cannot be edited safely; the reason is for the author (the
    /// code action's `disabled.reason`). Writing anyway could leave a file
    /// that does not parse, which stops every declaration applying.
    Refused(String),
}

/// The edit that declares `name` (a table, sourcetype or index pattern) for
/// `platform` in `visibility.toml`, whose text is `toml` (`None` when the
/// file does not exist yet).
///
/// A log source's `name` is its dataset (`visibility::1.0`), so the edit adds
/// a log source with that `name`, an empty `description` to fill in, and the
/// `system`; it never edits an existing entry. The file is read with
/// `toml_edit`, so the edit fits its shape and the result always parses and
/// declares the name (#2795):
///
/// - no `logsources`, or `[[logsources]]` tables: a new `[[logsources]]` table
///   at the end of the file;
/// - a static array (`logsources = []`, `logsources = [{ ... }]`, one line or
///   many, comments and a trailing comma kept): an inline table added to it;
/// - the name already declared for the platform: [`DatasetDeclaration::AlreadyDeclared`];
/// - `logsources` not an array of tables, or a file that does not parse:
///   [`DatasetDeclaration::Refused`].
///
/// The file's line ending (CRLF) is kept, and an absent or empty file gets
/// the table alone.
pub fn declare_dataset(toml: Option<&str>, platform: &str, name: &str) -> DatasetDeclaration {
    let text = toml.unwrap_or("");
    // `\n` alone is right in this module: TOML has no lone `\r` and the parse below refuses one.
    // Editors do not count a byte-order mark as a character of the first line.
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let document = match toml_edit::Document::parse(text) {
        Ok(document) => document,
        Err(error) => {
            return DatasetDeclaration::Refused(format!(
                "visibility.toml is not valid TOML ({}); fix it first",
                error.message()
            ));
        }
    };
    match DeclaredDatasets::from_visibility(text) {
        // `from_visibility` trims a name; so does this comparison.
        Ok(declared) if declared.names(platform).iter().any(|n| n == name.trim()) => {
            return DatasetDeclaration::AlreadyDeclared;
        }
        Ok(_) => {}
        Err(error) => {
            return DatasetDeclaration::Refused(format!(
                "visibility.toml is not a valid visibility file ({error}); fix it first"
            ));
        }
    }
    let eol = newline_of(text);
    let mut title = format!("Add a [[logsources]] entry declaring '{name}' to visibility.toml");
    let edit = match document.get("logsources") {
        None | Some(toml_edit::Item::None | toml_edit::Item::ArrayOfTables(_)) => {
            Ok(append_table(text, eol, platform, name))
        }
        Some(toml_edit::Item::Value(toml_edit::Value::Array(array))) => {
            let entry = format!(
                "{{ name = {}, description = \"\", system = {} }}",
                quote(name),
                quote(platform),
            );
            // An inline table of the array, not a `[[logsources]]` table.
            title = format!("Add '{name}' to logsources in visibility.toml");
            insert_into_array(text, array, &entry, eol)
        }
        Some(other) => Err(format!(
            "`logsources` in visibility.toml is {}, not an array of tables",
            other.type_name()
        )),
    };
    match edit {
        Ok((range, new_text)) => DatasetDeclaration::Edit(DatasetEdit {
            title,
            range,
            new_text,
        }),
        Err(reason) => DatasetDeclaration::Refused(reason),
    }
}

/// A new `[[logsources]]` table after the last line of `text`.
fn append_table(text: &str, eol: &str, platform: &str, name: &str) -> (Range, String) {
    let blank = format!("{eol}{eol}");
    let lead = if text.is_empty() || text.ends_with(&blank) {
        String::new()
    } else if text.ends_with('\n') {
        eol.to_owned()
    } else {
        blank
    };
    let at = position(text, text.len());
    (
        Range { start: at, end: at },
        format!(
            "{lead}[[logsources]]{eol}name = {}{eol}description = \"\"{eol}system = {}{eol}",
            quote(name),
            quote(platform),
        ),
    )
}

/// `entry` (an inline table) added as the last element of `array`, a value of
/// `text`: after the last element (and its trailing comma, if it has one), on
/// a line of its own where the elements are one per line, so the array's
/// comments and layout stay. A refusal when the array holds something other
/// than tables, which `visibility.toml` does not take.
fn insert_into_array(
    text: &str,
    array: &toml_edit::Array,
    entry: &str,
    eol: &str,
) -> Result<(Range, String), String> {
    let not_tables =
        || "`logsources` in visibility.toml holds entries that are not tables".to_owned();
    if !array.iter().all(toml_edit::Value::is_inline_table) {
        return Err(not_tables());
    }
    let span = array
        .span()
        .filter(|s| text.as_bytes().get(s.end.wrapping_sub(1)) == Some(&b']'))
        .ok_or_else(|| "`logsources` in visibility.toml could not be located".to_owned())?;
    let open = span.start + 1;
    let close = span.end - 1;
    let line_start = |at: usize| slice(text, 0, at).rfind('\n').map_or(0, |i| i + 1);
    let indent_of = |at: usize| {
        let line = slice(text, line_start(at), at);
        line.chars()
            .take_while(|c| *c == ' ' || *c == '\t')
            .collect::<String>()
    };
    // The end of the line `from` is on, before its `\r\n`, or `close`.
    let line_end = |from: usize| {
        let end = slice(text, from, close)
            .find('\n')
            .map_or(close, |i| from + i);
        // `end > from` and `end < close` do not change the result where they look
        // like they could: `end >= from` only adds `end == from`, and `from` is one
        // past a `,` or an element's last byte, never a `\r`; `end <= close` only adds
        // `end == close`, which needs a bare `\r` right before the `]`, and TOML has
        // none (`a_bare_carriage_return_before_the_closing_bracket_is_refused`).
        if end > from && text.as_bytes()[end - 1] == b'\r' && end < close {
            end - 1
        } else {
            end
        }
    };
    let Some(last) = array.iter().last().and_then(toml_edit::Value::span) else {
        // `[]`, `[ ]`: the table is the whole content. With a line break or
        // a comment inside, a line of its own before `]`.
        let inner = slice(text, open, close);
        if !inner.contains(['\n', '#']) {
            return Ok((range(text, open, close), format!(" {entry} ")));
        }
        let at = line_start(close);
        let close_indent = indent_of(close);
        return Ok((
            range(text, at, at),
            format!("{close_indent}  {entry},{eol}"),
        ));
    };
    // The comma after the last element, past whitespace and comments.
    let mut cursor = last.end;
    let comma = loop {
        match text.as_bytes().get(cursor) {
            Some(b',') => break Some(cursor),
            Some(b'#') => {
                cursor = slice(text, cursor, close)
                    .find('\n')
                    .map_or(close, |i| cursor + i);
            }
            Some(b' ' | b'\t' | b'\r' | b'\n') => cursor += 1,
            _ => break None,
        }
    };
    let one_per_line = slice(text, span.start, last.start).contains('\n');
    let (at_start, at_end, new_text) = match (one_per_line, comma) {
        (true, Some(comma)) => {
            let at = line_end(comma + 1);
            (at, at, format!("{eol}{}{entry},", indent_of(last.start)))
        }
        (true, None) => {
            let at = line_end(last.end);
            let rest = slice(text, last.end, at);
            // Whitespace alone before the line break is not kept: no trailing space.
            let rest = if rest.trim().is_empty() { "" } else { rest };
            (
                last.end,
                at,
                format!(",{rest}{eol}{}{entry}", indent_of(last.start)),
            )
        }
        (false, Some(comma)) => (comma + 1, comma + 1, format!(" {entry},")),
        (false, None) => (last.end, last.end, format!(", {entry}")),
    };
    Ok((range(text, at_start, at_end), new_text))
}

/// The LSP position of byte `at` of `text`: its line, and the UTF-16 length
/// of what precedes it on the line.
#[expect(
    clippy::cast_possible_truncation,
    reason = "LSP positions are u32 (lines, UTF-16 units); a document past 4 GiB is out of scope (#843)"
)]
fn position(text: &str, at: usize) -> Position {
    let before = slice(text, 0, at);
    let line = before.matches('\n').count();
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    Position::new(line as u32, utf16_len(slice(before, start, before.len())))
}

/// `text[start..end]`, empty where the bounds are not on characters.
fn slice(text: &str, start: usize, end: usize) -> &str {
    text.get(start..end).unwrap_or_default()
}

fn range(text: &str, start: usize, end: usize) -> Range {
    Range {
        start: position(text, start),
        end: position(text, end),
    }
}

/// `text` as a TOML string, in the style `toml_edit` picks: a basic string; a
/// literal one (`'A"B'`) where that spares escaping a `"` or `\`; or a
/// multi-line basic string (`"""`) when it holds a newline, or both `'` and
/// `"`. A newline stays a line break there; every other control character is
/// escaped (#1929).
fn quote(text: &str) -> String {
    toml_edit::Value::from(text).to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The one edit `declare_dataset` makes, or a panic naming what it did.
    fn edit_of(text: Option<&str>, platform: &str, name: &str) -> DatasetEdit {
        match declare_dataset(text, platform, name) {
            DatasetDeclaration::Edit(edit) => edit,
            other => panic!("expected an edit for {text:?}, got {other:?}"),
        }
    }

    /// Byte offset of an LSP position in `text` (UTF-16 columns).
    fn offset(text: &str, at: Position) -> usize {
        let mut start = 0;
        for _ in 0..at.line {
            start += slice(text, start, text.len()).find('\n').unwrap() + 1;
        }
        let mut units = 0;
        for (i, c) in slice(text, start, text.len()).char_indices() {
            if units >= at.character {
                return start + i;
            }
            units += u32::try_from(c.len_utf16()).unwrap();
        }
        text.len()
    }

    fn apply(text: &str, edit: &DatasetEdit) -> String {
        let text = text.strip_prefix('\u{feff}').unwrap_or(text);
        let (start, end) = (offset(text, edit.range.start), offset(text, edit.range.end));
        format!(
            "{}{}{}",
            slice(text, 0, start),
            edit.new_text,
            slice(text, end, text.len())
        )
    }

    /// `text` with `name` declared for `platform`, and a check that the
    /// result parses and `DeclaredDatasets` sees the name.
    fn declared(text: &str, platform: &str, name: &str) -> String {
        let applied = apply(text, &edit_of(Some(text), platform, name));
        let d = DeclaredDatasets::from_visibility(&applied)
            .unwrap_or_else(|e| panic!("{e}\n{applied}"));
        assert!(d.names(platform).iter().any(|n| n == name), "{applied}");
        // The names the file declared before are still declared.
        if let Ok(before) = DeclaredDatasets::from_visibility(text) {
            for kept in before.names(platform) {
                assert!(d.names(platform).contains(kept), "{applied}");
            }
        }
        applied
    }

    /// Control characters in a dataset name stay escaped, so the file still
    /// parses (#1929).
    #[test]
    fn names_with_control_characters_write_valid_toml() {
        let name = "a\rb\u{7f}c\u{1}d\ne\t\"f\" \\ é😀";
        let edit = edit_of(None, "sentinel", name);
        let parsed: toml::Table =
            toml::from_str(&edit.new_text).unwrap_or_else(|e| panic!("{}: {e}", edit.new_text));
        let entry = &parsed["logsources"][0];
        assert_eq!(entry["name"].as_str(), Some(name));
        assert_eq!(entry["system"].as_str(), Some("sentinel"));
        // The same name in a static array.
        declared("logsources = []\n", "sentinel", name);
    }

    /// A name with trailing space is the already-declared name: the declared
    /// set holds it trimmed (the property test found `"C "` against `"C"`).
    #[test]
    fn a_name_with_trailing_space_is_already_declared_trimmed() {
        let text = "logsources = [{ name = \"C\", system = \"sentinel\" }]";
        assert_eq!(
            declare_dataset(Some(text), "sentinel", "C "),
            DatasetDeclaration::AlreadyDeclared
        );
    }

    const VISIBILITY: &str = r#"[[logsources]]
name = "WinEventLog:Security"
description = "Security events."
system = "splunk"

[[logsources]]
name = "NTANetAnalytics"
description = "Traffic analytics."
system = "sentinel"
tenants = ["Production"]

[logsources.columns]
FlowType_s = { type = "string" }
"#;

    #[test]
    fn appends_a_new_log_source_and_never_edits_one() {
        let edit = edit_of(Some(VISIBILITY), "sentinel", "NTAIpDetails");
        assert_eq!(
            edit.title,
            "Add a [[logsources]] entry declaring 'NTAIpDetails' to visibility.toml"
        );
        let applied = apply(VISIBILITY, &edit);
        assert!(applied.starts_with(VISIBILITY), "{applied}");
        assert_eq!(
            applied.strip_prefix(VISIBILITY),
            Some(
                "\n[[logsources]]\nname = \"NTAIpDetails\"\ndescription = \"\"\nsystem = \"sentinel\"\n"
            )
        );
        // The result still parses, with both tables declared, and the new
        // entry does not join the previous one's columns.
        let d = DeclaredDatasets::from_visibility(&applied).unwrap();
        assert_eq!(d.names("sentinel"), ["NTANetAnalytics", "NTAIpDetails"]);
        assert!(d.sources("sentinel").nth(1).unwrap().columns.is_empty());

        for (platform, name) in [
            ("splunk", "syslog"),
            ("elastic", "logs-*"),
            ("microsoft_defender", "DeviceInfo"),
        ] {
            let applied = declared(VISIBILITY, platform, name);
            assert!(
                applied.ends_with(&format!(
                    "\n\n[[logsources]]\nname = \"{name}\"\ndescription = \"\"\nsystem = \"{platform}\"\n"
                )),
                "{applied}"
            );
        }
    }

    #[test]
    fn a_missing_file_a_byte_order_mark_and_quotes() {
        let edit = edit_of(None, "sentinel", "Custom_CL");
        assert_eq!(
            edit.new_text,
            "[[logsources]]\nname = \"Custom_CL\"\ndescription = \"\"\nsystem = \"sentinel\"\n"
        );
        assert_eq!(
            edit.range,
            Range::new(Position::new(0, 0), Position::new(0, 0))
        );
        // An empty file and one of blank lines take the table alone.
        assert_eq!(
            edit_of(Some(""), "sentinel", "Custom_CL").new_text,
            edit.new_text
        );
        declared("\n\n", "sentinel", "Custom_CL");

        let text = "\u{feff}[[logsources]]\nname = \"main\"\nsystem = \"splunk\"";
        let edit = edit_of(Some(text), "sentinel", "A\"B");
        assert_eq!(edit.range.start, Position::new(2, 17));
        assert!(
            edit.new_text
                .starts_with("\n\n[[logsources]]\nname = 'A\"B'\n")
        );
        declared(text, "sentinel", "A\"B");
    }

    /// #2795: `logsources = []` made the appended `[[logsources]]` a second
    /// definition of the key, so the file no longer parsed.
    #[test]
    fn an_empty_static_array_gets_the_entry_inside_it() {
        let text = "logsources = []\n";
        let applied = declared(text, "sentinel", "SecurityEvent");
        assert_eq!(
            applied,
            "logsources = [ { name = \"SecurityEvent\", description = \"\", system = \"sentinel\" } ]\n"
        );
        // Spaces inside, a comment after, other keys and tables around it.
        let text = "# visibility\nlogsources = [ ]  # none yet\nother = 1\n\n[extra]\nk = 2\n";
        let applied = declared(text, "sentinel", "SecurityEvent");
        assert!(
            applied.contains("# none yet\nother = 1\n\n[extra]\nk = 2\n"),
            "{applied}"
        );
    }

    #[test]
    fn a_non_empty_inline_array_gets_the_entry_after_the_last() {
        let one = "logsources = [{ name = \"A_CL\", system = \"sentinel\" }]\n";
        let applied = declared(one, "sentinel", "B_CL");
        assert!(
            applied.starts_with(
                "logsources = [{ name = \"A_CL\", system = \"sentinel\" }, { name = \"B_CL\""
            ),
            "{applied}"
        );
        // A trailing comma stays a trailing comma.
        let comma = "logsources = [{ name = \"A_CL\", system = \"sentinel\" },]\n";
        let applied = declared(comma, "sentinel", "B_CL");
        assert!(
            applied.contains("\"sentinel\" }, { name = \"B_CL\""),
            "{applied}"
        );
        assert!(applied.ends_with("\" },]\n"), "{applied}");
        declared(
            "logsources = [{ name = \"A_CL\", system = \"sentinel\" }]\n\n[extra]\nk = 1",
            "sentinel",
            "B_CL",
        );
    }

    #[test]
    fn a_multi_line_array_with_comments_keeps_them_and_its_layout() {
        let text = "logsources = [\n  # the first\n  { name = \"A_CL\", system = \"sentinel\" }, # custom\n  { name = \"B_CL\", system = \"sentinel\" }, # last\n  # trailing note\n]\nafter = 1\n";
        let applied = declared(text, "sentinel", "C_CL");
        assert_eq!(
            applied,
            "logsources = [\n  # the first\n  { name = \"A_CL\", system = \"sentinel\" }, # custom\n  { name = \"B_CL\", system = \"sentinel\" }, # last\n  { name = \"C_CL\", description = \"\", system = \"sentinel\" },\n  # trailing note\n]\nafter = 1\n"
        );
        // No trailing comma, a comment after the last element.
        let text = "logsources = [\n\t{ name = \"A_CL\", system = \"sentinel\" } # only\n]\n";
        let applied = declared(text, "sentinel", "B_CL");
        assert_eq!(
            applied,
            "logsources = [\n\t{ name = \"A_CL\", system = \"sentinel\" }, # only\n\t{ name = \"B_CL\", description = \"\", system = \"sentinel\" }\n]\n"
        );
        // Spaces before the line break are not kept, so no line ends in one.
        let text = "logsources = [\n  { name = \"A_CL\", system = \"sentinel\" }  \n]\n";
        let applied = declared(text, "sentinel", "B_CL");
        assert!(applied.lines().all(|l| l == l.trim_end()), "{applied:?}");
        // An inline table of an array is not called a `[[logsources]]` entry.
        let edit = edit_of(Some("logsources = []\n"), "sentinel", "B_CL");
        assert_eq!(edit.title, "Add 'B_CL' to logsources in visibility.toml");
        // An empty array spread over lines, with a comment.
        let text = "logsources = [\n  # fill in\n]\n";
        let applied = declared(text, "sentinel", "A_CL");
        assert_eq!(
            applied,
            "logsources = [\n  # fill in\n  { name = \"A_CL\", description = \"\", system = \"sentinel\" },\n]\n"
        );
    }

    #[test]
    fn a_logsources_that_is_not_an_array_of_tables_is_refused_with_a_reason() {
        for text in [
            "logsources = \"none\"\n",
            "logsources = 3\n",
            "[logsources]\nname = \"A\"\n",
            "logsources.name = \"A\"\n",
            "logsources = [\"A_CL\"]\n",
            "logsources = [1, { name = \"A_CL\", system = \"sentinel\" }]\n",
        ] {
            match declare_dataset(Some(text), "sentinel", "B_CL") {
                DatasetDeclaration::Refused(reason) => {
                    assert!(reason.contains("logsources"), "{text:?}: {reason}");
                }
                other => panic!("{text:?}: {other:?}"),
            }
        }
        // A file that is not TOML is not written to either.
        let DatasetDeclaration::Refused(reason) =
            declare_dataset(Some("logsources = [\n"), "sentinel", "B_CL")
        else {
            panic!("a broken file was edited");
        };
        assert!(reason.contains("not valid TOML"), "{reason}");
    }

    #[test]
    fn a_name_declared_already_is_not_declared_twice() {
        for text in [
            "logsources = [{ name = \"A_CL\", system = \"sentinel\" }]\n",
            "[[logsources]]\nname = \"A_CL\"\nsystem = \"sentinel\"\n",
        ] {
            assert_eq!(
                declare_dataset(Some(text), "sentinel", "A_CL"),
                DatasetDeclaration::AlreadyDeclared,
                "{text}"
            );
            // The same name for another platform is a different dataset.
            declared(text, "splunk", "A_CL");
        }
    }

    #[test]
    fn crlf_files_stay_crlf_and_a_missing_final_newline_is_handled() {
        for text in [
            "",
            "logsources = []\r\n",
            "logsources = []",
            "logsources = [\r\n  { name = \"A_CL\", system = \"sentinel\" }, # c\r\n]\r\n",
            "logsources = [\r\n  { name = \"A_CL\", system = \"sentinel\" }\r\n]",
            "[[logsources]]\r\nname = \"A_CL\"\r\nsystem = \"sentinel\"\r\n",
            "[[logsources]]\r\nname = \"A_CL\"\r\nsystem = \"sentinel\"",
            "# c",
        ] {
            let applied = declared(text, "sentinel", "B_CL");
            if text.contains("\r\n") {
                assert!(!applied.replace("\r\n", "").contains('\n'), "{applied:?}");
            }
            assert!(!applied.contains("\n\n\n"), "{applied:?}");
        }
        let applied = declared(
            "[[logsources]]\nname = \"A_CL\"\nsystem = \"sentinel\"",
            "sentinel",
            "B_CL",
        );
        assert!(
            applied.contains("\"sentinel\"\n\n[[logsources]]\nname = \"B_CL\""),
            "{applied:?}"
        );
    }

    #[test]
    fn a_crlf_array_gets_the_entry_on_a_line_of_its_own_before_the_line_break() {
        let a = "{ name = \"A_CL\", system = \"sentinel\" }";
        let b = "{ name = \"B_CL\", description = \"\", system = \"sentinel\" }";
        // A comma after the last element.
        let text = format!("logsources = [\r\n  {a},\r\n]\r\n");
        assert_eq!(
            declared(&text, "sentinel", "B_CL"),
            format!("logsources = [\r\n  {a},\r\n  {b},\r\n]\r\n")
        );
        // No comma, a comment after the last element.
        let text = format!("logsources = [\r\n  {a} # c\r\n]\r\n");
        assert_eq!(
            declared(&text, "sentinel", "B_CL"),
            format!("logsources = [\r\n  {a}, # c\r\n  {b}\r\n]\r\n")
        );
    }

    #[test]
    fn the_comma_after_a_comment_after_the_last_element_is_found() {
        let a = "{ name = \"A_CL\", system = \"sentinel\" }";
        let b = "{ name = \"B_CL\", description = \"\", system = \"sentinel\" }";
        let text = format!("logsources = [\n  {a} # note\n  ,\n]\n");
        assert_eq!(
            declared(&text, "sentinel", "B_CL"),
            format!("logsources = [\n  {a} # note\n  ,\n  {b},\n]\n")
        );
        // A comma at the start of its line: the entry goes after it, not before.
        let text = format!("logsources = [\n  {a} # note\n,\n]\n");
        assert_eq!(
            declared(&text, "sentinel", "B_CL"),
            format!("logsources = [\n  {a} # note\n,\n  {b},\n]\n")
        );
        // The element after the comment is not mistaken for the comma.
        let text = format!("logsources = [\n  {a} # note\n]\n");
        assert_eq!(
            declared(&text, "sentinel", "B_CL"),
            format!("logsources = [\n  {a}, # note\n  {b}\n]\n")
        );
    }

    /// `insert_into_array` only sees text `declare_dataset` has parsed, and TOML
    /// has no bare carriage return: one before the closing `]` is refused.
    /// #3359: a lone `\r` is no line break of TOML's: the file is refused
    /// wherever it is, so `\n` alone gives every position this module makes.
    #[test]
    fn a_lone_carriage_return_is_refused_wherever_it_is() {
        for text in [
            "# c\r[[logsources]]\rname = \"A\"\r",
            "logsources = [\r{ name = \"A\", system = \"sentinel\" }]\n",
            "logsources = [] # c\rx\n",
            "a = \"\"\"x\ry\"\"\"\n",
        ] {
            assert!(
                matches!(
                    declare_dataset(Some(text), "sentinel", "T"),
                    DatasetDeclaration::Refused(_)
                ),
                "{text:?}"
            );
        }
    }

    #[test]
    fn a_bare_carriage_return_before_the_closing_bracket_is_refused() {
        for text in [
            "logsources = [\n  { name = \"A_CL\", system = \"sentinel\" }\r]\n",
            "logsources = [\n  { name = \"A_CL\", system = \"sentinel\" } # c\r]\n",
        ] {
            assert!(
                matches!(
                    declare_dataset(Some(text), "sentinel", "B_CL"),
                    DatasetDeclaration::Refused(_)
                ),
                "{text:?}"
            );
        }
    }

    mod property {
        use super::*;
        use proptest::prelude::*;

        /// A valid `visibility.toml` of a random shape: how `logsources` is
        /// written (absent, `[[...]]` tables, a static array in one or many
        /// lines, comments, trailing comma), the line ending, whether it ends
        /// in a newline, and what surrounds it.
        fn visibility() -> impl Strategy<Value = String> {
            let names = proptest::collection::vec("[A-Za-z][A-Za-z0-9_]{0,6}", 0..4);
            (
                names,
                0..5u8,
                any::<bool>(),
                any::<bool>(),
                any::<bool>(),
                any::<bool>(),
                prop_oneof![Just("\n"), Just("\r\n")],
                prop_oneof![Just("  "), Just("\t"), Just("")],
            )
                .prop_map(|(names, shape, comma, comments, tail, extra, eol, indent)| {
                    let entry = |n: &String| format!("{{ name = \"{n}\", system = \"sentinel\" }}");
                    let note = if comments { " # note" } else { "" };
                    let mut out = String::new();
                    if comments {
                        out.push_str(&format!("# visibility{eol}"));
                    }
                    match shape {
                        0 => {}
                        1 => {
                            let items: Vec<_> = names.iter().map(entry).collect();
                            out.push_str(&format!(
                                "logsources = [{}{}]{note}",
                                items.join(", "),
                                if comma && !items.is_empty() { "," } else { "" }
                            ));
                        }
                        2 => {
                            out.push_str(&format!("logsources = [{note}{eol}"));
                            for n in &names {
                                out.push_str(&format!("{indent}{},{note}{eol}", entry(n)));
                            }
                            out.push(']');
                        }
                        3 => {
                            // One per line, no trailing comma, `]` alone.
                            out.push_str(&format!("logsources = [{eol}"));
                            let items: Vec<_> =
                                names.iter().map(|n| format!("{indent}{}", entry(n))).collect();
                            out.push_str(&items.join(&format!(",{note}{eol}")));
                            if !items.is_empty() {
                                out.push_str(note);
                                out.push_str(eol);
                            }
                            out.push(']');
                        }
                        _ => {
                            for n in &names {
                                out.push_str(&format!(
                                    "[[logsources]]{eol}name = \"{n}\"{eol}system = \"sentinel\"{eol}{eol}"
                                ));
                            }
                        }
                    }
                    if extra && shape != 4 {
                        out.push_str(&format!("{eol}{eol}[extra]{eol}k = 1"));
                    }
                    if tail {
                        out.push_str(eol);
                    }
                    out
                })
        }

        proptest! {
            /// The result of declaring a name in any valid file parses, and
            /// the declared datasets include it (#2795).
            #[test]
            fn the_edited_file_parses_and_declares_the_name(
                text in visibility(),
                // `from_visibility` trims a name and skips a blank one; a name from a query has no
                // surrounding space, so it starts non-blank and is compared trimmed.
                name in "[A-Za-z0-9_é😀][A-Za-z0-9_é😀 \"'\\\\-]{0,5}",
            ) {
                match declare_dataset(Some(&text), "sentinel", &name) {
                    DatasetDeclaration::Edit(edit) => {
                        let applied = apply(&text, &edit);
                        let d = DeclaredDatasets::from_visibility(&applied)
                            .map_err(|e| TestCaseError::fail(format!("{e}\n{applied:?}")))?;
                        prop_assert!(d.names("sentinel").iter().any(|n| n == name.trim()), "{:?}", applied);
                    }
                    DatasetDeclaration::AlreadyDeclared => {
                        let d = DeclaredDatasets::from_visibility(&text).unwrap();
                        prop_assert!(d.names("sentinel").iter().any(|n| n == name.trim()));
                    }
                    DatasetDeclaration::Refused(reason) => {
                        prop_assert!(false, "{reason}: {:?}", text);
                    }
                }
            }
        }
    }
}
