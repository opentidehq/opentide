//! Edits to the user's JSON with comments (VS Code's and the MCP hosts'
//! configuration), made on jsonc-parser's concrete syntax tree: only the
//! members setup merges change, and every other byte stays as it was:
//! comments, layout, trailing commas, CRLF line endings and a byte-order
//! mark (#743). Nothing is parsed and serialised back whole, which would
//! drop all of that.

use jsonc_parser::ParseOptions;
use jsonc_parser::cst::{CstInputValue, CstObject, CstRootNode};

use crate::json::{Json, Object};

const BOM: &str = "\u{feff}";

/// How setup reads these files: comments and trailing commas, as VS Code
/// does, but no unquoted keys and none of JSON5's extensions, which
/// jsonc-parser allows by default.
fn options() -> ParseOptions {
    ParseOptions {
        allow_comments: true,
        allow_loose_object_property_names: false,
        allow_trailing_commas: true,
        allow_missing_commas: false,
        allow_single_quoted_strings: false,
        allow_hexadecimal_numbers: false,
        allow_unary_plus_numbers: false,
        allow_bare_decimal_point_numbers: false,
        allow_non_finite_numbers: false,
        allow_extended_string_escapes: false,
    }
}

/// A position in the text, counted in characters from 1 as the parser's own
/// are: `\n`, `\r\n` and a bare `\r` each end one line.
struct Cursor {
    line: usize,
    column: usize,
    /// The last character was a `\r`, so a `\n` after it is the same line break.
    after_cr: bool,
}

impl Cursor {
    fn new() -> Self {
        Self {
            line: 1,
            column: 1,
            after_cr: false,
        }
    }

    /// Advances the position over `ch`.
    fn step(&mut self, ch: char) {
        match ch {
            '\r' => {
                self.line += 1;
                self.column = 1;
            }
            '\n' if self.after_cr => {}
            '\n' => {
                self.line += 1;
                self.column = 1;
            }
            _ => self.column += 1,
        }
        self.after_cr = ch == '\r';
    }
}

/// Moves past the rest of a string whose opening quote is read: a raw
/// control character in it is an error at its position.
fn scan_string(
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    cursor: &mut Cursor,
) -> Result<(), String> {
    let fail = |line: usize, column: usize| {
        Err(format!(
            "A control character in a string must be escaped on line {line} column {column}"
        ))
    };
    let mut escaped = false;
    for next in chars.by_ref() {
        if next < '\u{20}' {
            return fail(cursor.line, cursor.column);
        }
        cursor.step(next);
        if escaped {
            escaped = false;
        } else if next == '\\' {
            escaped = true;
        } else if next == '"' {
            break;
        }
    }
    Ok(())
}

/// Whether `token` is a number as JSON writes it: an optional `-`, `0` or a
/// digit run without a leading zero, an optional fraction with a digit, and
/// an optional exponent with a digit. `01`, `.5`, `1.`, `+1` and `1e` are not.
fn is_json_number(token: &str) -> bool {
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
    let rest = token.strip_prefix('-').unwrap_or(token);
    let (mantissa, exponent) = match rest.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => (mantissa, Some(exponent)),
        None => (rest, None),
    };
    let (integer, fraction) = match mantissa.split_once('.') {
        Some((integer, fraction)) => (integer, Some(fraction)),
        None => (mantissa, None),
    };
    digits(integer)
        && (integer == "0" || !integer.starts_with('0'))
        && fraction.is_none_or(digits)
        && exponent.is_none_or(|e| digits(e.strip_prefix(['+', '-']).unwrap_or(e)))
}

/// A number token the parser would not read as a number: not JSON's shape,
/// or no finite `f64` (the parser reads `5E2222` as a string, silently:
/// #3001, #3009).
fn check_number(token: &str, line: usize, column: usize) -> Result<(), String> {
    if !is_json_number(token) {
        return Err(format!(
            "`{token}` is not a valid number on line {line} column {column}"
        ));
    }
    if !token.parse::<f64>().is_ok_and(f64::is_finite) {
        return Err(format!(
            "`{token}` is out of range for a number on line {line} column {column}"
        ));
    }
    Ok(())
}

/// What the parser behind [`options`] reads that JSON with comments does
/// not, found before it reads the text: a single-quoted string, a raw
/// control character (a line break included) in a string, and a missing
/// comma between two values (#2869, #2855, #2841). The error names the
/// line and column, counted in characters from 1 as the parser's own do.
fn check_strict(body: &str) -> Result<(), String> {
    /// What the last token was.
    #[derive(PartialEq)]
    enum Last {
        /// Nothing, or a `,`, `:` or an opening bracket.
        Open,
        /// A string, a number, a keyword or a closing bracket.
        Value,
    }
    let fail = |what: &str, line: usize, column: usize| {
        Err(format!("{what} on line {line} column {column}"))
    };
    let mut chars = body.chars().peekable();
    let mut cursor = Cursor::new();
    let mut last = Last::Open;
    while let Some(ch) = chars.next() {
        let (at_line, at_column) = (cursor.line, cursor.column);
        cursor.step(ch);
        match ch {
            ' ' | '\t' | '\n' | '\r' => {}
            // JSON's whitespace is these four: a vertical tab, a form feed
            // or a no-break space is a stray byte, not a gap between tokens.
            c if c.is_whitespace() => {
                return fail(
                    &format!("Unexpected whitespace character U+{:04X}", u32::from(c)),
                    at_line,
                    at_column,
                );
            }
            '/' if chars.peek() == Some(&'/') => {
                // A line comment ends at `\n` or a bare `\r`, as the parser's does.
                for next in chars.by_ref() {
                    cursor.step(next);
                    if next == '\n' || next == '\r' {
                        break;
                    }
                }
            }
            '/' if chars.peek() == Some(&'*') => {
                cursor.step('*');
                chars.next();
                let mut previous = '\0';
                for next in chars.by_ref() {
                    cursor.step(next);
                    if previous == '*' && next == '/' {
                        break;
                    }
                    previous = next;
                }
            }
            '\'' => return fail("Single-quoted strings are not allowed", at_line, at_column),
            '"' => {
                if last == Last::Value {
                    return fail("Expected a comma", at_line, at_column);
                }
                scan_string(&mut chars, &mut cursor)?;
                last = Last::Value;
            }
            ',' | ':' => last = Last::Open,
            '{' | '[' => {
                if last == Last::Value {
                    return fail("Expected a comma", at_line, at_column);
                }
                last = Last::Open;
            }
            '}' | ']' => last = Last::Value,
            _ => {
                // A number, a keyword or a bare word: the parser judges it.
                if last == Last::Value {
                    return fail("Expected a comma", at_line, at_column);
                }
                // A number ends at a `-` or `+` that is not an exponent's
                // sign, so `1-2` and `-0.25-2` are two values (#2967).
                let numeric = matches!(ch, '-' | '+' | '.') || ch.is_ascii_digit();
                let mut token = String::from(ch);
                while let Some(&next) = chars.peek() {
                    if next.is_whitespace() || ",:{}[]\"'/".contains(next) {
                        break;
                    }
                    if numeric && matches!(next, '-' | '+') && !token.ends_with(['e', 'E']) {
                        break;
                    }
                    token.push(next);
                    cursor.step(next);
                    chars.next();
                }
                if numeric {
                    check_number(&token, at_line, at_column)?;
                }
                last = Last::Value;
            }
        }
    }
    Ok(())
}

/// `text` (a file's, a byte-order mark allowed) as a value, comments and
/// trailing commas allowed.
///
/// # Errors
///
/// The text is not JSON with comments: the message names the line and column.
pub fn parse(text: &str) -> Result<serde_json::Value, String> {
    let body = text.strip_prefix(BOM).unwrap_or(text);
    check_strict(body)?;
    // The serde reader refuses a number no double holds, at its position. The
    // value is read again from the tree, with each number's digits: the serde
    // reader takes `-0` as the integer 0, and a `null` document as no value.
    if let Err(error) = jsonc_parser::parse_to_serde_value::<serde_json::Value>(body, &options()) {
        return Err(error.to_string());
    }
    match jsonc_parser::parse_to_value(body, &options()) {
        Ok(Some(value)) => Ok(to_serde(value)),
        Ok(None) => Err("the file is empty".to_owned()),
        Err(error) => Err(error.to_string()),
    }
}

/// `value` with each number as JSON reads it (serde_json): `-0` is -0.0.
fn to_serde(value: jsonc_parser::JsonValue<'_>) -> serde_json::Value {
    use jsonc_parser::JsonValue;
    match value {
        JsonValue::Null => serde_json::Value::Null,
        JsonValue::Boolean(value) => serde_json::Value::Bool(value),
        JsonValue::String(value) => serde_json::Value::String(value.into_owned()),
        // The serde reader above took every number as finite.
        JsonValue::Number(digits) => {
            serde_json::from_str(digits).unwrap_or(serde_json::Value::Null)
        }
        JsonValue::Array(items) => {
            serde_json::Value::Array(items.into_iter().map(to_serde).collect())
        }
        JsonValue::Object(members) => serde_json::Value::Object(
            members
                .into_iter()
                .map(|(key, value)| (key.into_owned(), to_serde(value)))
                .collect(),
        ),
    }
}

/// `value` as the tree's input.
pub fn input(value: &Json) -> CstInputValue {
    match value {
        Json::Null => CstInputValue::Null,
        Json::Bool(value) => CstInputValue::Bool(*value),
        Json::Int(value) => CstInputValue::Number(value.to_string()),
        Json::UInt(value) => CstInputValue::Number(value.to_string()),
        Json::Float(value) => CstInputValue::Number(value.to_string()),
        Json::Str(value) => CstInputValue::String(value.clone()),
        Json::Array(items) => CstInputValue::Array(items.iter().map(input).collect()),
        Json::Object(members) => CstInputValue::Object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), input(value)))
                .collect(),
        ),
    }
}

/// Why a file could not be merged; the file is left as it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MergeError {
    /// It is not JSON with comments.
    Invalid(String),
    /// Its document is not an object.
    NotAnObject,
    /// A member the template merges into is not an object.
    MemberNotAnObject(String),
}

impl std::fmt::Display for MergeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MergeError::Invalid(problem) => write!(f, "is not valid JSON ({problem})"),
            MergeError::NotAnObject => f.write_str("is not a JSON object"),
            MergeError::MemberNotAnObject(key) => write!(
                f,
                "has a {} that is not a JSON object",
                opentide_schema::configuration::repr::quote(key)
            ),
        }
    }
}

/// `root`'s value as an object: [`MergeError::NotAnObject`] when it is none or not one.
fn root_object(root: &CstRootNode) -> Result<CstObject, MergeError> {
    match root.value() {
        Some(value) => value.as_object().ok_or(MergeError::NotAnObject),
        None => Err(MergeError::NotAnObject),
    }
}

/// `text` with `template`'s members merged in, one level deep: a member
/// the file lacks, or has as `null`, is added; an object member gains (or replaces) each of
/// the template's entries, the file's others kept; a scalar the file
/// already has stays the file's. Everything else in `text` is kept byte
/// for byte.
///
/// # Errors
///
/// The text is not JSON with comments, its document is not an object, or
/// a member to merge into is not an object.
pub fn merge(text: &str, template: &Json) -> Result<String, MergeError> {
    merge_with(text, template, false).map(|(merged, _)| merged)
}

/// [`merge`] for an MCP host's configuration: an entry the file already has
/// under a server map (its own `opentide` server) is the user's. It gains
/// the template's fields it lacks, and an object field (`env`) the entries
/// it lacks; a field it has keeps its value. The second value lists the
/// fields kept with a value other than the template's (`command`, `args`,
/// `env.OPENTIDE_REPO_ROOT`), for a warning.
///
/// # Errors
///
/// As [`merge`].
pub fn merge_keeping_entries(
    text: &str,
    template: &Json,
) -> Result<(String, Vec<String>), MergeError> {
    merge_with(text, template, true)
}

fn merge_with(
    text: &str,
    template: &Json,
    keep_entries: bool,
) -> Result<(String, Vec<String>), MergeError> {
    let (bom, body) = match text.strip_prefix(BOM) {
        Some(body) => (BOM, body),
        None => ("", text),
    };
    check_strict(body).map_err(MergeError::Invalid)?;
    let root = CstRootNode::parse(body, &options())
        .map_err(|error| MergeError::Invalid(error.to_string()))?;
    let object = root_object(&root)?;
    let Json::Object(members) = template else {
        return Ok((text.to_owned(), Vec::new()));
    };
    let mut kept = Vec::new();
    for (key, value) in members {
        let Some(current) = object.get(key) else {
            object.append(key, input(value));
            continue;
        };
        // `null` is no value: the template's takes its place, as for a
        // member the file lacks.
        if current
            .value()
            .is_some_and(|value| value.as_null_keyword().is_some())
        {
            current.set_value(input(value));
            continue;
        }
        let Json::Object(entries) = value else {
            continue;
        };
        let Some(existing) = current.object_value() else {
            return Err(MergeError::MemberNotAnObject(key.clone()));
        };
        for (name, entry) in entries {
            match existing.get(name) {
                Some(prop) if keep_entries => {
                    match (prop.object_value(), entry) {
                        (Some(own), Json::Object(fields)) => {
                            keep_fields(&own, fields, "", &mut kept);
                        }
                        // Not an object (`null`, a string): not an entry
                        // anyone could have customised; opentide's replaces it.
                        _ => set_unless_same(&prop, entry),
                    }
                }
                Some(prop) => set_unless_same(&prop, entry),
                None => {
                    existing.append(name, input(entry));
                }
            }
        }
    }
    let merged = format!("{bom}{root}");
    // The edit must read back as a document: never write one that does not.
    parse(&merged).map_err(MergeError::Invalid)?;
    Ok((merged, kept))
}

/// Sets `prop` to `value`, unless it holds `value` already: the user's
/// layout and comments inside an entry that is right stay (#743).
fn set_unless_same(prop: &jsonc_parser::cst::CstObjectProp, value: &Json) {
    let same = prop
        .value()
        .and_then(|node| node_json(&node))
        .is_some_and(|current| &current == value);
    if !same {
        prop.set_value(input(value));
    }
}

/// Adds to `own` each of `fields` it lacks, one object level down too; a
/// field `own` has stays, and is listed in `kept` (as `prefix` + its name)
/// when its value is not the template's.
fn keep_fields(
    own: &CstObject,
    fields: &crate::json::Object,
    prefix: &str,
    kept: &mut Vec<String>,
) {
    for (name, value) in fields {
        let Some(prop) = own.get(name) else {
            own.append(name, input(value));
            continue;
        };
        // `null` is no value, as at the top level: the template's fills it.
        if prop
            .value()
            .is_some_and(|node| node.as_null_keyword().is_some())
        {
            prop.set_value(input(value));
            continue;
        }
        if prefix.is_empty()
            && let (Some(inner), Json::Object(inner_fields)) = (prop.object_value(), value)
        {
            keep_fields(&inner, inner_fields, &format!("{name}."), kept);
            continue;
        }
        let same = prop
            .value()
            .and_then(|node| node_json(&node))
            .is_some_and(|current| &current == value);
        if !same {
            kept.push(format!("{prefix}{name}"));
        }
    }
}

/// `text` with `edit` applied to its root object on the concrete syntax
/// tree: the byte-order mark and every byte the edit does not touch kept.
///
/// # Errors
///
/// The text is not JSON with comments, its document is not an object, the
/// edit refuses, or the result does not read back as a document.
pub fn edit(
    text: &str,
    edit: impl FnOnce(&CstObject) -> Result<(), MergeError>,
) -> Result<String, MergeError> {
    let (bom, body) = match text.strip_prefix(BOM) {
        Some(body) => (BOM, body),
        None => ("", text),
    };
    check_strict(body).map_err(MergeError::Invalid)?;
    let root = CstRootNode::parse(body, &options())
        .map_err(|error| MergeError::Invalid(error.to_string()))?;
    let object = root_object(&root)?;
    edit(&object)?;
    let edited = format!("{bom}{root}");
    parse(&edited).map_err(MergeError::Invalid)?;
    Ok(edited)
}

/// `text` (a byte-order mark allowed) as an order-keeping value, comments
/// and trailing commas allowed; `None` when it is not JSON with comments.
pub fn ordered(text: &str) -> Option<Json> {
    let body = text.strip_prefix(BOM).unwrap_or(text);
    check_strict(body).ok()?;
    let root = CstRootNode::parse(body, &options()).ok()?;
    node_json(&root.value()?)
}

/// One node of the tree as a value.
fn node_json(node: &jsonc_parser::cst::CstNode) -> Option<Json> {
    if let Some(object) = node.as_object() {
        let mut members = Object::new();
        for prop in object.properties() {
            let name = prop.name()?.decoded_value().ok()?;
            members.insert(name, node_json(&prop.value()?)?);
        }
        return Some(Json::Object(members));
    }
    if let Some(array) = node.as_array() {
        return array
            .elements()
            .iter()
            .map(node_json)
            .collect::<Option<Vec<_>>>()
            .map(Json::Array);
    }
    if let Some(text) = node.as_string_lit() {
        return text.decoded_value().ok().map(Json::Str);
    }
    if let Some(value) = node.as_boolean_lit() {
        return Some(Json::Bool(value.value()));
    }
    if node.as_null_keyword().is_some() {
        return Some(Json::Null);
    }
    if node.as_number_lit().is_some() {
        return Json::parse(&node.to_string()).ok();
    }
    None
}

/// Whether `text` has a comment outside its strings.
pub fn has_comments(text: &str) -> bool {
    let mut chars = text.chars().peekable();
    let mut in_string = false;
    while let Some(ch) = chars.next() {
        if in_string {
            match ch {
                '\\' => {
                    chars.next();
                }
                '"' => in_string = false,
                _ => {}
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '/' if matches!(chars.peek(), Some('/' | '*')) => return true,
            _ => {}
        }
    }
    false
}

/// The line ending a file uses: CRLF when it has one, else LF.
pub use opentide_core::text::newline_of as newline;

/// `value` as a file: indented by two spaces, UTF-8, every line ending
/// `newline`, with one after the document.
pub fn dumps(value: &Json, newline: &str) -> String {
    let text = crate::json::document_text(value, true);
    if newline == "\n" {
        text
    } else {
        text.replace('\n', newline)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_comment_ends_at_a_bare_cr_a_lf_or_a_crlf_and_at_the_end_of_the_text() {
        // #3540: the member after a `// c\r` comment is read, as the parser reads it.
        let text =
            " { \"a b\":false // c1\r,\"// not a comment\": // c6\r\n\"quote\\\"\" // c7\r\n}\r\n";
        assert_eq!(
            parse(text).unwrap(),
            serde_json::json!({"a b": false, "// not a comment": "quote\""})
        );
        for end in ["\r", "\n", "\r\n"] {
            // Hidden in the comment, the comma is missing before the string on the next line.
            let text = format!("[1 // c{end}, // d\n\"a\"]");
            assert_eq!(
                parse(&text).unwrap(),
                serde_json::json!([1, "a"]),
                "{text:?}"
            );
        }
        // A comment at the end of the text has no line end to wait for.
        assert_eq!(parse("[1] // c").unwrap(), serde_json::json!([1]));
        assert_eq!(parse("[1] //").unwrap(), serde_json::json!([1]));
        // The comment hides everything up to its line end, quotes and a `\r` in a block comment included.
        assert_eq!(parse("[1 // 'x\r, 2]").unwrap(), serde_json::json!([1, 2]));
        assert_eq!(
            parse("[1 /* a\r// b\r */, 2 // 'x\n]").unwrap(),
            serde_json::json!([1, 2])
        );
        // The comment ends at the first line end only: what follows is read again.
        assert_eq!(
            check_strict("[1 // c\r'x']"),
            Err("Single-quoted strings are not allowed on line 2 column 1".to_owned())
        );
        // A `\r` inside a string is a control character, refused where it stands.
        assert_eq!(
            check_strict("[\"a\rb\"]"),
            Err("A control character in a string must be escaped on line 1 column 4".to_owned())
        );
    }

    #[test]
    fn a_file_with_bare_cr_line_endings_merges_and_keeps_every_byte() {
        // #3540: the comment ends at the `\r`, the file is read, and nothing but the merge changes.
        let text = "{ // c1\r\"a\": 1, // c2\r\"b\": 2 // c3\r}\r";
        assert_eq!(merge(text, &Json::Object(Object::new())).unwrap(), text);
        let merged = merge(text, &Json::parse("{\"c\":3}").unwrap()).unwrap();
        // The new member is written with the file's own line ending, a bare `\r`.
        assert_eq!(
            merged,
            "{ // c1\r\"a\": 1, // c2\r\"b\": 2, // c3\r  \"c\": 3\r}\r"
        );
        assert!(!merged.contains('\n'), "{merged:?}");
        assert_eq!(
            parse(&merged).unwrap(),
            serde_json::json!({"a": 1, "b": 2, "c": 3})
        );
    }

    #[test]
    fn a_bare_cr_ends_a_line_in_an_error_position_and_a_crlf_ends_one() {
        // jsonc-parser counts `\n`, `\r\n` and a bare `\r` as one line break each.
        for (text, position) in [
            ("[1\n 2]", "line 2 column 2"),
            ("[1\r\n 2]", "line 2 column 2"),
            ("[1\r 2]", "line 2 column 2"),
            ("[1\r\r 2]", "line 3 column 2"),
            ("[1\r\n\r\n 2]", "line 3 column 2"),
            ("[1\n\r 2]", "line 3 column 2"),
            ("[1 // c\r 2]", "line 2 column 2"),
        ] {
            let error = parse(text).expect_err(text);
            assert_eq!(error, format!("Expected a comma on {position}"), "{text:?}");
        }
    }

    #[test]
    fn a_slash_that_starts_no_comment_is_a_token_and_what_follows_is_still_checked() {
        // A lone `/` opens no block comment: the single quote after it is read, and refused.
        assert_eq!(
            check_strict("[ / 'x' ]"),
            Err("Single-quoted strings are not allowed on line 1 column 5".to_owned())
        );
        // A `/*` does open one, and the quote inside it is not read.
        assert_eq!(check_strict("[ /* 'x' */ 1 ]"), Ok(()));
        // A comment ends at `*/`, not at a `*` or a `/` of its own: the quote stays inside it.
        assert_eq!(check_strict("[ /* a/b 'x' */ 1 ]"), Ok(()));
        assert_eq!(check_strict("[ /* a*b 'x' */ 1 ]"), Ok(()));
    }

    #[test]
    fn a_number_no_double_holds_is_refused_not_read_as_a_string() {
        // jsonc-parser keeps the digits as a string when they overflow an f64.
        for text in [
            "3E56789",
            "[5E2222]",
            "[ -225E+222222222222 ,]",
            "{\"a\": 1e400}",
            "[1e309]",
            "[-1e309]",
        ] {
            let error = parse(text).expect_err(text);
            assert!(error.contains("out of range"), "{text}: {error}");
            assert!(merge(text, &Json::Object(Object::new())).is_err(), "{text}");
        }
        let error = parse("[0,\n  1e999]").expect_err("position");
        assert!(error.contains("line 2 column 3"), "{error}");
        // The largest and the underflowing ones are numbers, as serde_json reads them.
        assert_eq!(
            parse("1.7976931348623157e308").unwrap(),
            serde_json::json!(1.797_693_134_862_315_7e308)
        );
        assert_eq!(parse("[1e-400]").unwrap(), serde_json::json!([0.0]));
        assert_eq!(
            parse("[-225E-222222222222222]").unwrap(),
            serde_json::json!([-0.0])
        );
    }

    #[test]
    fn a_vertical_tab_or_form_feed_is_not_whitespace() {
        // The reader behind `options` takes them as the gaps between tokens;
        // JSON has four (#3002 to #3008), and the fuzz reference refuses the rest.
        for text in [
            "\u{b}1",
            "5E2\u{c}",
            "{\"\":\u{c}null}",
            "{}\u{c}",
            "[1,\u{a0}2]",
            "\u{feff}{}\u{c}\r\u{c}\r",
            "//\n{\u{b}\"\":1}",
        ] {
            let error = parse(text).expect_err(text);
            assert!(error.contains("Unexpected whitespace"), "{text:?}: {error}");
            assert!(
                merge(text, &Json::Object(Object::new())).is_err(),
                "{text:?}"
            );
        }
        // Inside a string or a comment they are text, and the four stay.
        assert!(
            parse("[\"a\u{c}b\"] // \u{b}\n").is_err(),
            "a raw control in a string"
        );
        assert!(parse("[1,\t2,\r\n3] /* \u{b} */").is_ok());
        let error = parse("[1,\n \u{c}2]").expect_err("position");
        assert!(error.contains("line 2 column 2"), "{error}");
    }

    #[test]
    fn a_malformed_number_is_refused_with_its_position() {
        for text in [
            "[01]",
            "[-025E-2]",
            "[.5]",
            "[1.]",
            "[+1]",
            "[1e]",
            "[1e+]",
            "[-]",
            "[00]",
        ] {
            let error = parse(text).expect_err(text);
            assert!(error.contains("is not a valid number"), "{text}: {error}");
            assert!(error.contains("line 1 column 2"), "{text}: {error}");
        }
        let error = parse("[0,\n  01]").expect_err("second line");
        assert!(error.contains("line 2 column 3"), "{error}");
    }

    #[test]
    fn a_null_document_is_null_and_a_comment_alone_is_empty() {
        assert_eq!(parse("null"), Ok(serde_json::Value::Null));
        assert_eq!(parse(" // note\n null "), Ok(serde_json::Value::Null));
        assert_eq!(parse("// note\n"), Err("the file is empty".to_owned()));
        assert_eq!(parse(""), Err("the file is empty".to_owned()));
        assert_eq!(parse("[-0]"), Ok(serde_json::json!([-0.0])));
    }

    #[test]
    fn json5_extensions_are_refused() {
        // jsonc-parser reads each of these by default; VS Code's JSON does not.
        for text in [
            "{'a': 1}",
            "[0x1F]",
            "[+1]",
            "[Infinity]",
            "[NaN]",
            "[\"\\x41\"]",
            "[1 2]",
            "{\"a\": 1 \"b\": 2}",
        ] {
            assert!(parse(text).is_err(), "{text:?} was accepted");
        }
    }

    #[test]
    fn well_formed_numbers_are_accepted() {
        let value = parse("[0, -0, 0.5, -0.0e1, 1E+3, 10, 1e-2]").unwrap();
        assert_eq!(
            value,
            serde_json::json!([0, -0.0, 0.5, -0.0, 1000.0, 10, 0.01])
        );
    }

    #[test]
    fn a_missing_comma_after_a_number_is_refused_with_its_position() {
        for (text, position) in [
            ("[1-2]", "line 1 column 3"),
            ("[-0.25-2]", "line 1 column 7"),
            ("[1 -2]", "line 1 column 4"),
            ("[\n  1\n  -2]", "line 3 column 3"),
        ] {
            let error = parse(text).expect_err(text);
            assert!(error.contains("Expected a comma"), "{text}: {error}");
            assert!(error.contains(position), "{text}: {error}");
        }
    }

    #[test]
    fn exponent_signs_and_negative_numbers_are_accepted() {
        let value = parse("[1e-2, -0.5, 2E+3]").unwrap();
        assert_eq!(value, serde_json::json!([0.01, -0.5, 2000.0]));
    }

    #[test]
    fn dumps_writes_utf8_with_the_files_newline() {
        let value = Json::parse("{\"name\": \"caf\u{e9}\", \"n\": [1]}").unwrap();
        assert_eq!(
            dumps(&value, "\r\n"),
            "{\r\n  \"name\": \"caf\u{e9}\",\r\n  \"n\": [\r\n    1\r\n  ]\r\n}\r\n"
        );
    }

    fn template() -> Json {
        Json::parse(
            r#"{"servers": {"opentide": {"command": "opentide", "args": ["mcp", "start"]}}}"#,
        )
        .unwrap()
    }

    /// Every byte of `before` outside the merged member is in `after`, in
    /// order: removing the inserted text from `after` gives `before` back.
    fn only_inserted(before: &str, after: &str) -> String {
        let common_start = before
            .bytes()
            .zip(after.bytes())
            .take_while(|(a, b)| a == b)
            .count();
        let (before, after) = (before.as_bytes(), after.as_bytes());
        let common_end = before[common_start..]
            .iter()
            .rev()
            .zip(after[common_start..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        assert_eq!(
            common_start + common_end,
            before.len(),
            "bytes of the original changed:\n{}\n---\n{}",
            String::from_utf8_lossy(before),
            String::from_utf8_lossy(after)
        );
        String::from_utf8(after[common_start..after.len() - common_end].to_vec())
            .expect("the inserted text is whole characters")
    }

    #[test]
    fn a_new_server_keeps_comments_crlf_and_the_bom() {
        let before = "\u{feff}{\r\n  // the team's servers\r\n  \"servers\": {\r\n    /* keep */ \"other\": {\"command\": \"x\"},\r\n  },\r\n}\r\n";
        let after = merge(before, &template()).unwrap();
        let inserted = only_inserted(before, &after);
        assert!(inserted.contains("\"opentide\""), "{inserted:?}");
        // Every line the merge wrote ends as the file's lines do.
        assert!(
            after
                .match_indices('\n')
                .all(|(at, _)| at > 0 && after.as_bytes()[at - 1] == b'\r'),
            "a bare LF in {after:?}"
        );
        assert!(after.starts_with('\u{feff}'));
        let value = parse(&after).unwrap();
        assert_eq!(value["servers"]["other"]["command"], "x");
        assert_eq!(value["servers"]["opentide"]["args"][1], "start");
    }

    #[test]
    fn an_existing_server_is_replaced_in_place() {
        let before = "{\n  \"servers\": {\n    \"opentide\": {\"command\": \"old\"}, // ours\n    \"b\": {}\n  }\n}\n";
        let after = merge(before, &template()).unwrap();
        assert!(after.contains("// ours"), "{after}");
        assert!(after.find("opentide").unwrap() < after.find("\"b\"").unwrap());
        let value = parse(&after).unwrap();
        assert_eq!(value["servers"]["opentide"]["command"], "opentide");
        assert_eq!(after.lines().last(), Some("}"));
    }

    #[test]
    fn a_kept_entry_keeps_its_fields_and_gains_the_missing_ones() {
        let before = "\u{feff}{\r\n  \"servers\": {\r\n    // mine\r\n    \"opentide\": {\"command\": \"/x/opentide\", \"env\": {\"A\": \"1\", \"OPENTIDE_REPO_ROOT\": null}, \"args\": null}\r\n  }\r\n}\r\n";
        let (after, kept) = merge_keeping_entries(before, &template()).unwrap();
        assert!(
            after.starts_with("\u{feff}{\r\n  \"servers\": {\r\n    // mine\r\n"),
            "{after:?}"
        );
        let value = parse(&after).unwrap();
        let server = &value["servers"]["opentide"];
        assert_eq!(server["command"], "/x/opentide");
        assert_eq!(server["env"]["A"], "1");
        // `null` is filled from the template, as a missing field is.
        assert_eq!(server["args"], serde_json::json!(["mcp", "start"]));
        assert_eq!(kept, ["command"]);
        // An entry that is not an object is no one's: the template's.
        for entry in ["null", "\"x\"", "[1]"] {
            let before = format!("{{\"servers\": {{\"opentide\": {entry}}}}}");
            let (after, kept) = merge_keeping_entries(&before, &template()).unwrap();
            assert_eq!(
                parse(&after).unwrap()["servers"]["opentide"]["command"],
                "opentide"
            );
            assert!(kept.is_empty());
        }
        // `merge` still replaces the entry (other callers' behaviour).
        let after = merge(before, &template()).unwrap();
        assert_eq!(
            parse(&after).unwrap()["servers"]["opentide"]["command"],
            "opentide"
        );
    }

    #[test]
    fn a_missing_member_is_added_and_the_rest_kept() {
        let before = "{\n  // nothing yet\n  \"inputs\": []\n}\n";
        let after = merge(before, &template()).unwrap();
        only_inserted(before, &after);
        assert_eq!(parse(&after).unwrap()["inputs"], serde_json::json!([]));
    }

    #[test]
    fn a_scalar_the_file_has_stays_the_files() {
        let template = Json::parse(r#"{"$schema": "theirs", "mcpServers": {}}"#).unwrap();
        let before = "{\"$schema\": \"mine\", \"mcpServers\": {}}";
        let after = merge(before, &template).unwrap();
        assert_eq!(after, before);
    }

    #[test]
    fn a_null_member_is_replaced_by_the_templates() {
        let before = "{\n  // ours\n  \"servers\": null,\n  \"$schema\": null\n}\n";
        let template =
            Json::parse(r#"{"servers": {"opentide": {"command": "opentide"}}, "$schema": "s"}"#)
                .unwrap();
        let after = merge(before, &template).unwrap();
        assert!(
            after.starts_with("{\n  // ours\n  \"servers\": "),
            "{after}"
        );
        let value = parse(&after).unwrap();
        assert_eq!(value["servers"]["opentide"]["command"], "opentide");
        assert_eq!(value["$schema"], "s");
    }

    #[test]
    fn what_cannot_be_merged_is_refused() {
        assert_eq!(merge("[1]", &template()), Err(MergeError::NotAnObject));
        assert_eq!(
            merge("{\"servers\": []}", &template()),
            Err(MergeError::MemberNotAnObject("servers".into()))
        );
        assert!(matches!(
            merge("{", &template()),
            Err(MergeError::Invalid(_))
        ));
        assert_eq!(
            MergeError::MemberNotAnObject("servers".into()).to_string(),
            "has a \"servers\" that is not a JSON object"
        );
    }

    #[test]
    fn parse_reads_comments_trailing_commas_and_a_bom() {
        let value = parse("\u{feff}{/* a */ \"a\": [1, 2,], // b\n}").unwrap();
        assert_eq!(value, serde_json::json!({"a": [1, 2]}));
        assert!(parse("{a: 1}").is_err());
    }

    #[test]
    fn a_missing_comma_is_refused_with_its_position() {
        for (text, at) in [
            ("[1 2]", "line 1 column 4"),
            ("[1\n2]", "line 2 column 1"),
            ("{\"a\":1 \"b\":2}", "line 1 column 8"),
            ("{\"a\":1\n\"b\":2}", "line 2 column 1"),
            ("[[1] [2]]", "line 1 column 6"),
            ("[\"a\" {}]", "line 1 column 6"),
            ("[/* c */null/* c */,false \n-1,]", "line 2 column 1"),
        ] {
            let error = parse(text).unwrap_err();
            assert!(
                error.contains("comma") && error.ends_with(at),
                "{text:?}: {error}"
            );
            assert!(
                matches!(merge(text, &template()), Err(MergeError::Invalid(_))),
                "{text:?}"
            );
        }
    }

    #[test]
    fn a_single_quoted_string_is_refused_with_its_position() {
        for (text, at) in [
            ("'abc'", "line 1 column 1"),
            ("{'a': 1}", "line 1 column 2"),
            ("{\"a\": 'b'}", "line 1 column 7"),
            ("[\"x\",\n 'y']", "line 2 column 2"),
        ] {
            let error = parse(text).unwrap_err();
            assert!(
                error.contains("Single-quoted") && error.ends_with(at),
                "{text:?}: {error}"
            );
            assert!(
                matches!(merge(text, &template()), Err(MergeError::Invalid(_))),
                "{text:?}"
            );
        }
    }

    #[test]
    fn a_raw_control_character_in_a_string_is_refused_with_its_position() {
        for (text, at) in [
            ("\"a\nb\"", "line 1 column 3"),
            ("\"a\rb\"", "line 1 column 3"),
            ("\"a\u{1}b\"", "line 1 column 3"),
            ("\"a\tb\"", "line 1 column 3"),
            ("{\"k\": \"a\nb\"}", "line 1 column 9"),
            ("[1,\n\"a\tb\"]", "line 2 column 3"),
            ("\"a\\\nb\"", "line 1 column 4"),
        ] {
            let error = parse(text).unwrap_err();
            assert!(
                error.contains("control character") && error.ends_with(at),
                "{text:?}: {error}"
            );
            assert!(
                matches!(merge(text, &template()), Err(MergeError::Invalid(_))),
                "{text:?}"
            );
        }
    }

    #[test]
    fn valid_text_the_strict_check_must_not_refuse_still_parses() {
        let text = "\u{feff}{\n  // it's a 'comment', with a \"quote\n  \"a\": [1 /* 'x' */, 2.5e3, 7, true, null,],\n  /* two\n lines */ \"b\": \"tab\\t nl\\n nul\\u0000 q\\\" bs\\\\ it's // not a comment\",\r\n  \"c\": {\"d\": []},\n}\n";
        let value = parse(text).unwrap();
        assert_eq!(value["a"], serde_json::json!([1, 2500.0, 7, true, null]));
        assert_eq!(
            value["b"],
            "tab\t nl\n nul\u{0} q\" bs\\ it's // not a comment"
        );
        assert_eq!(value["c"], serde_json::json!({"d": []}));
        assert!(ordered(text).is_some());
        assert!(ordered("[1 2]").is_none());
        // Non-ASCII text, and a comma on the next line, are no fault.
        assert_eq!(
            parse("[\"caf\u{e9}\"\n, 1]").unwrap(),
            serde_json::json!(["caf\u{e9}", 1])
        );
    }

    #[test]
    fn a_merge_writes_every_kind_of_value_as_json() {
        let template = Json::Object(crate::json::Object::from([
            ("none".to_owned(), Json::Null),
            ("big".to_owned(), Json::UInt(u64::MAX)),
            ("half".to_owned(), Json::Float(0.5)),
        ]));
        let merged = merge("{}", &template).unwrap();
        assert_eq!(
            parse(&merged).unwrap(),
            serde_json::json!({"none": null, "big": u64::MAX, "half": 0.5})
        );
        // A template that is no object has no member to add.
        assert_eq!(
            merge("{ \"a\": 1 }", &Json::Array(Vec::new())).unwrap(),
            "{ \"a\": 1 }"
        );
    }

    /// An escaped quote does not end the string it is in.
    #[test]
    fn slashes_inside_a_string_with_escapes_are_no_comment() {
        assert!(!has_comments(r#"{"a": "x\"// y"}"#));
        assert!(has_comments(r#"{"a": "x\\"} // y"#));
    }
}
