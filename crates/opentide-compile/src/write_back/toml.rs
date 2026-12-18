//! Format-preserving edits of a TOML configuration file, on `toml_edit`:
//! the comments, the order of keys and tables, the quoting and the layout
//! around each value stay, and only the values an [`Op`] names change.
//!
//! A value keeps the layout (the blanks and comments) around it, and the
//! quoting of a string it replaces where the new text allows (a literal
//! `'...'` stays literal, a multi-line string stays multi-line). A list of
//! strings keeps the items that stay, with their comments, in their places.

use toml_edit::{Array, Decor, DocumentMut, Item, Value};

/// One step of a path into a document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seg {
    /// A table's key.
    Key(String),
    /// An array's index: of a `[[table]]` array, or of an inline array.
    Index(usize),
}

impl Seg {
    /// A key.
    pub fn key(name: &str) -> Self {
        Self::Key(name.to_owned())
    }
}

/// The text of a path, `macros[0].condition`.
pub fn dotted(path: &[Seg]) -> String {
    let mut out = String::new();
    for seg in path {
        match seg {
            Seg::Key(name) => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
            }
            Seg::Index(index) => out.push_str(&format!("[{index}]")),
        }
    }
    out
}

/// What a value becomes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum New {
    /// A string.
    Text(String),
    /// An array of strings.
    Texts(Vec<String>),
    /// A boolean.
    Bool(bool),
}

/// An edit: replace the value at `path`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Op {
    /// Where.
    pub path: Vec<Seg>,
    /// To what.
    pub value: New,
    /// Whether the key is added to its table when the table does not set
    /// it: a key whose absence means its default (a Splunk macro's
    /// `description`). Without it a path that names nothing is an error.
    pub add: bool,
}

impl Op {
    /// Replaces the value at *path* with *value*; a key the file does not
    /// set is an error.
    pub fn set(path: Vec<Seg>, value: New) -> Self {
        Self {
            path,
            value,
            add: false,
        }
    }

    /// Writes *value* at *path*, adding the key to its table when the
    /// table does not set it.
    pub fn set_or_add(path: Vec<Seg>, value: New) -> Self {
        Self {
            path,
            value,
            add: true,
        }
    }
}

/// Why an edit was not made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The file does not read as TOML.
    Unreadable(String),
    /// The path names nothing in the file.
    NotFound(String),
    /// The value at the path is not the kind the op writes.
    Kind(String),
    /// Reading the result back found more changed than the ops name.
    Changed,
    /// The file mixes `\r\n` and `\n` line breaks, which an edit would unify.
    MixedLineEndings,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unreadable(why) => write!(f, "the file does not read as TOML: {why}"),
            Self::NotFound(path) => write!(f, "{path} is not in the file"),
            Self::Kind(path) => write!(f, "{path} is not a value of the kind the edit writes"),
            Self::Changed => f.write_str("the edit would change more than the named values"),
            Self::MixedLineEndings => f.write_str("the file mixes \\r\\n and \\n line breaks"),
        }
    }
}

impl std::error::Error for Error {}

/// Applies `ops` to `source`.
///
/// # Errors
///
/// An [`Error`]; nothing is returned in part.
pub fn apply(source: &str, ops: &[Op]) -> Result<String, Error> {
    // `toml_edit` reads a break as a line feed; a file of `\r\n` breaks gets
    // them back on the way out.
    let crlf = source.contains("\r\n");
    if crlf && source.replace("\r\n", "").contains('\n') {
        return Err(Error::MixedLineEndings);
    }
    let text = if crlf {
        source.replace("\r\n", "\n")
    } else {
        source.to_owned()
    };
    let mut document: DocumentMut = text
        .parse()
        .map_err(|error: toml_edit::TomlError| Error::Unreadable(error.message().to_owned()))?;
    for op in ops {
        let path = dotted(&op.path);
        if op.add && locate(&mut document, &op.path).is_none() {
            add(&mut document, &op.path, &op.value).ok_or_else(|| Error::NotFound(path.clone()))?;
            continue;
        }
        let value = locate(&mut document, &op.path).ok_or_else(|| Error::NotFound(path.clone()))?;
        match (&op.value, &*value) {
            (New::Text(text), Value::String(_)) => {
                *value = string_like(value, text);
            }
            (New::Texts(texts), Value::Array(old)) => {
                let new = strings_like(old, texts).ok_or(Error::Kind(path))?;
                *value = Value::Array(new);
            }
            (New::Bool(flag), Value::Boolean(_)) => {
                let mut new = Value::from(*flag);
                *new.decor_mut() = value.decor().clone();
                *value = new;
            }
            _ => return Err(Error::Kind(path)),
        }
    }
    let out = document.to_string();
    let out = if crlf { out.replace('\n', "\r\n") } else { out };
    // The bytes that will be written are what is read back.
    verify(source, &out, ops)?;
    Ok(out)
}

/// The result must read back as the original with the ops applied: both read
/// straight into a [`crate::Json`], the original with each op's value put in
/// place as the op states it, so layout never counts and a value that the
/// file's line breaks would change (a multi-line string in a CRLF file) does.
fn verify(source: &str, after: &str, ops: &[Op]) -> Result<(), Error> {
    let read = |text: &str| -> Result<crate::Json, Error> {
        ::toml::from_str(text).map_err(|error| Error::Unreadable(error.message().to_owned()))
    };
    let mut expected = read(source)?;
    for op in ops {
        let new = json_of(&op.value);
        if op.add
            && let Some((Seg::Key(key), parent)) = op.path.split_last()
            && let Some(crate::Json::Object(table)) = json_at(&mut expected, parent)
            && !table.contains_key(key.as_str())
        {
            table.insert(key.clone(), new);
            continue;
        }
        let slot = json_at(&mut expected, &op.path).ok_or(Error::Changed)?;
        *slot = new;
    }
    if read(after)? == expected {
        Ok(())
    } else {
        Err(Error::Changed)
    }
}

/// What an op's value reads back as.
fn json_of(value: &New) -> crate::Json {
    match value {
        New::Text(text) => crate::Json::Str(text.clone()),
        New::Texts(texts) => crate::Json::Array(
            texts
                .iter()
                .map(|text| crate::Json::Str(text.clone()))
                .collect(),
        ),
        New::Bool(flag) => crate::Json::Bool(*flag),
    }
}

/// An op's value as a new TOML value, laid out as `toml_edit` writes one.
fn value_of(value: &New) -> Value {
    match value {
        New::Text(text) => Value::from(text.as_str()),
        New::Texts(texts) => Value::Array(texts.iter().map(String::as_str).collect()),
        New::Bool(flag) => Value::from(*flag),
    }
}

/// Adds the last key of *path*, which its table does not set, with *value*:
/// at the end of the table. `None` when the path's parent is no table.
fn add(document: &mut DocumentMut, path: &[Seg], value: &New) -> Option<()> {
    let (Seg::Key(key), parent) = path.split_last()? else {
        return None;
    };
    let mut at: Cursor<'_> = Cursor::Item(document.as_item_mut());
    for seg in parent {
        at = at.step(seg)?;
    }
    let new = value_of(value);
    match at {
        Cursor::Item(Item::Table(table)) | Cursor::Table(table) => {
            table.insert(key, Item::Value(new));
        }
        Cursor::Item(Item::Value(Value::InlineTable(table)))
        | Cursor::Value(Value::InlineTable(table)) => {
            table.insert(key, new);
        }
        _ => return None,
    }
    Some(())
}

fn json_at<'a>(mut json: &'a mut crate::Json, path: &[Seg]) -> Option<&'a mut crate::Json> {
    for seg in path {
        json = match (json, seg) {
            (crate::Json::Object(map), Seg::Key(key)) => map.get_mut(key)?,
            (crate::Json::Array(items), Seg::Index(index)) => items.get_mut(*index)?,
            _ => return None,
        };
    }
    Some(json)
}

/// The value at `path`, through tables, arrays of tables, inline tables and
/// arrays.
fn locate<'d>(document: &'d mut DocumentMut, path: &[Seg]) -> Option<&'d mut Value> {
    let mut at: Cursor<'d> = Cursor::Item(document.as_item_mut());
    for seg in path {
        at = at.step(seg)?;
    }
    match at {
        Cursor::Item(Item::Value(value)) | Cursor::Value(value) => Some(value),
        Cursor::Item(_) | Cursor::Table(_) => None,
    }
}

/// Where a walk is: on an item, on a table of an array of tables, or inside
/// an inline value (an inline table's or an array's member).
enum Cursor<'d> {
    Item(&'d mut Item),
    Table(&'d mut toml_edit::Table),
    Value(&'d mut Value),
}

impl<'d> Cursor<'d> {
    fn step(self, seg: &Seg) -> Option<Cursor<'d>> {
        match (self, seg) {
            (Self::Item(Item::Table(table)) | Self::Table(table), Seg::Key(key)) => {
                table.get_mut(key).map(Cursor::Item)
            }
            (Self::Item(Item::ArrayOfTables(tables)), Seg::Index(index)) => {
                tables.get_mut(*index).map(Cursor::Table)
            }
            (Self::Item(Item::Value(value)) | Self::Value(value), seg) => match (value, seg) {
                (Value::InlineTable(table), Seg::Key(key)) => table.get_mut(key).map(Cursor::Value),
                (Value::Array(array), Seg::Index(index)) => {
                    array.get_mut(*index).map(Cursor::Value)
                }
                _ => None,
            },
            _ => None,
        }
    }
}

/// Whether `text` can sit inside a TOML literal string (`'...'`): no quote,
/// no control character other than a tab (a line break only in a
/// multi-line one).
fn literal_safe(text: &str, multiline: bool) -> bool {
    !text.contains('\'')
        && !text.contains('\r')
        && text
            .chars()
            .all(|c| c == '\t' || (multiline && c == '\n') || !c.is_control())
}

/// `text` as a string, in the style of `old`'s quoting where `text` allows.
fn string_like(old: &Value, text: &str) -> Value {
    let raw = old
        .as_str()
        .and(match old {
            Value::String(formatted) => formatted.as_repr(),
            _ => None,
        })
        .and_then(|repr| repr.as_raw().as_str())
        .unwrap_or_default();
    let literal = if raw.starts_with("'''") && literal_safe(text, true) {
        Some(if text.contains('\n') {
            format!("'''\n{text}'''")
        } else {
            format!("'''{text}'''")
        })
    } else if raw.starts_with('\'') && literal_safe(text, false) {
        Some(format!("'{text}'"))
    } else {
        None
    };
    let mut value = match literal {
        // The quoting is kept by parsing the new value as the text it is
        // written as; a form that does not read back as `text` is dropped.
        Some(raw) => raw
            .parse::<Value>()
            .ok()
            .filter(|parsed| parsed.as_str() == Some(text))
            .unwrap_or_else(|| Value::from(text)),
        None => Value::from(text),
    };
    *value.decor_mut() = old.decor().clone();
    value
}

/// Whether a comment sits anywhere in the array's layout.
fn commented(old: &Array) -> bool {
    let has = |raw: Option<&toml_edit::RawString>| {
        raw.and_then(toml_edit::RawString::as_str)
            .is_some_and(|text| text.contains('#'))
    };
    old.iter().any(|item| {
        let decor = item.decor();
        has(decor.prefix()) || has(decor.suffix())
    }) || old
        .trailing()
        .as_str()
        .is_some_and(|text| text.contains('#'))
        || has(old.decor().prefix())
        || has(old.decor().suffix())
}

/// How the items after the first lay out: as the second does; with only one
/// item to go by, as the first, but set off by a space as a list is.
fn rest_layout(old: &Array, first: Option<&Decor>) -> Option<Decor> {
    old.get(1).map(|item| item.decor().clone()).or_else(|| {
        first.cloned().map(|mut decor| {
            if decor
                .prefix()
                .is_none_or(|prefix| prefix.as_str() == Some(""))
            {
                decor.set_prefix(" ");
            }
            decor
        })
    })
}

/// `texts` as an array, in the layout of `old`. Without comments in the
/// array, the items that stay keep their place and a new item takes the layout
/// of its neighbours. With comments, a comment belongs to the place it is
/// written at, so the items are replaced place by place and extra ones are
/// appended after the last (whose own comment must not precede the comma);
/// fewer items than the array holds cannot keep every comment, and `None` is
/// returned, as it is when `old` holds an item that is not a string.
fn strings_like(old: &Array, texts: &[String]) -> Option<Array> {
    let mut held: Vec<(&str, &Value)> = Vec::new();
    for item in old {
        held.push((item.as_str()?, item));
    }
    let first = old.get(0).map(|item| item.decor().clone());
    let rest = rest_layout(old, first.as_ref());
    let layout = |place: usize| {
        if place == 0 {
            first.clone()
        } else {
            rest.clone()
        }
    };
    let mut array = Array::new();
    if commented(old) {
        if texts.len() < held.len() {
            return None;
        }
        let last_comment = old.iter().last().is_some_and(|item| {
            item.decor()
                .suffix()
                .and_then(toml_edit::RawString::as_str)
                .is_some_and(|text| text.contains('#'))
        });
        if texts.len() > held.len() && last_comment {
            return None;
        }
        // The break before `]` belongs to the last item; it moves to the new
        // last one.
        let tail = old
            .iter()
            .last()
            .and_then(|item| item.decor().suffix().cloned());
        for (place, text) in texts.iter().enumerate() {
            let value = match held.get(place) {
                Some((_, old_item)) => string_like(old_item, text),
                None => {
                    let mut value = Value::from(text.as_str());
                    if let Some(layout) = layout(place) {
                        // The layout of an item, without the comment that
                        // follows the comma before it.
                        let prefix = layout
                            .prefix()
                            .and_then(toml_edit::RawString::as_str)
                            .unwrap_or_default();
                        let prefix = prefix.rfind('\n').map_or_else(
                            || prefix.to_owned(),
                            |at| format!("\n{}", prefix.get(at + 1..).unwrap_or_default()),
                        );
                        value.decor_mut().set_prefix(prefix);
                    }
                    value
                }
            };
            array.push_formatted(value);
        }
        if texts.len() > held.len() {
            if let Some(item) = held
                .len()
                .checked_sub(1)
                .and_then(|last| array.get_mut(last))
            {
                item.decor_mut().set_suffix("");
            }
            if let (Some(tail), Some(last)) = (tail, array.get_mut(texts.len() - 1)) {
                last.decor_mut().set_suffix(tail);
            }
        }
    } else {
        let mut used = vec![false; held.len()];
        for (place, text) in texts.iter().enumerate() {
            let kept = held
                .iter()
                .enumerate()
                .find(|(at, (held, _))| !used[*at] && *held == text.as_str());
            if let Some((at, (_, value))) = kept {
                used[at] = true;
                let mut value = (*value).clone();
                if let Some(layout) = layout(place) {
                    *value.decor_mut() = layout;
                }
                array.push_formatted(value);
            } else {
                let mut value = Value::from(text.as_str());
                if let Some(layout) = layout(place) {
                    *value.decor_mut() = layout;
                }
                array.push_formatted(value);
            }
        }
    }
    array.set_trailing(old.trailing().clone());
    array.set_trailing_comma(old.trailing_comma());
    *array.decor_mut() = old.decor().clone();
    Some(array)
}
#[cfg(test)]
mod tests {
    use super::*;

    fn text(path: &[Seg], value: &str) -> Op {
        Op::set(path.to_vec(), New::Text(value.to_owned()))
    }

    fn texts(path: &[Seg], values: &[&str]) -> Op {
        Op::set(
            path.to_vec(),
            New::Texts(values.iter().map(|text| (*text).to_owned()).collect()),
        )
    }

    fn at(table: &str, index: usize, key: &str) -> Vec<Seg> {
        vec![Seg::key(table), Seg::Index(index), Seg::key(key)]
    }

    #[test]
    fn a_value_is_replaced_and_the_rest_of_the_file_is_not_touched() {
        let before = "# sysdig\n[[tenants]]\nname = \"eu\"   # the tenant\n\n[[macros]]\nname   = \"m\"\ncondition = \"a and b\"  # why\ntenants = [\"eu\"]\n\n[[macros]]\nname = \"n\"\ncondition = \"c\"\n";
        let after = before.replace(
            "condition = \"a and b\"  # why",
            "condition = \"a and c\"  # why",
        );
        assert_eq!(
            apply(before, &[text(&at("macros", 0, "condition"), "a and c")]).unwrap(),
            after
        );
    }

    #[test]
    fn items_added_to_a_one_item_list_are_set_off_by_a_space() {
        let before = "[[lists]]\nname = \"l\"\nitems = [\"a\"]\n";
        assert_eq!(
            apply(before, &[texts(&at("lists", 0, "items"), &["a", "b", "c"])]).unwrap(),
            "[[lists]]\nname = \"l\"\nitems = [\"a\", \"b\", \"c\"]\n"
        );
    }

    #[test]
    fn a_literal_string_stays_literal() {
        let before =
            "[[macros]]\ncondition = 'a and \"b\"'\n[[macros]]\ncondition = '''\nx\ny'''\n";
        let after =
            "[[macros]]\ncondition = 'proc.name = \"c\"'\n[[macros]]\ncondition = '''\nx\nz'''\n";
        let got = apply(
            before,
            &[
                text(&at("macros", 0, "condition"), "proc.name = \"c\""),
                text(&at("macros", 1, "condition"), "x\nz"),
            ],
        )
        .unwrap();
        assert_eq!(got, after);
    }

    #[test]
    fn a_text_a_literal_cannot_hold_is_written_basic() {
        let before = "condition = 'x'\n";
        let got = apply(before, &[text(&[Seg::key("condition")], "it's")]).unwrap();
        let reread: DocumentMut = got.parse().unwrap();
        assert_eq!(reread["condition"].as_str(), Some("it's"));
        assert!(got.starts_with("condition = \""), "{got}");
    }

    #[test]
    fn a_commented_list_is_replaced_place_by_place_and_keeps_its_comments() {
        let before = "[[lists]]\nname = \"l\"\nitems = [\n  \"a\", # first\n  \"b\",\n  \"c\"\n]\n";
        let after = "[[lists]]\nname = \"l\"\nitems = [\n  \"a\", # first\n  \"x\",\n  \"c\",\n  \"d\"\n]\n";
        let got = apply(
            before,
            &[texts(&at("lists", 0, "items"), &["a", "x", "c", "d"])],
        )
        .unwrap();
        assert_eq!(got, after);
        // Fewer items cannot keep each comment where it was written.
        assert!(matches!(
            apply(before, &[texts(&at("lists", 0, "items"), &["a", "c"])]),
            Err(Error::Kind(_))
        ));
    }

    #[test]
    fn a_comment_after_the_closing_bracket_makes_the_list_one_that_cannot_shrink() {
        // The comment is in the layout of the array itself (after `]`), not of
        // an item: it still counts, and a list cannot lose an item and keep it.
        let before = "items = [\"a\", \"b\"] # the list\n";
        assert!(matches!(
            apply(before, &[texts(&[Seg::key("items")], &["a"])]),
            Err(Error::Kind(_))
        ));
        assert_eq!(
            apply(before, &[texts(&[Seg::key("items")], &["x", "y", "z"])]).unwrap(),
            "items = [\"x\", \"y\", \"z\"] # the list\n"
        );
        // Without the comment the same list shrinks.
        assert_eq!(
            apply(
                "items = [\"a\", \"b\"]\n",
                &[texts(&[Seg::key("items")], &["a"])]
            )
            .unwrap(),
            "items = [\"a\"]\n"
        );
    }

    #[test]
    fn a_list_without_comments_keeps_the_items_that_stay() {
        let before = "[[lists]]\nitems = [\n  \"a\",\n  \"b\",\n  \"c\",\n]\n";
        let got = apply(before, &[texts(&at("lists", 0, "items"), &["a", "c", "d"])]).unwrap();
        assert_eq!(
            got,
            "[[lists]]\nitems = [\n  \"a\",\n  \"c\",\n  \"d\",\n]\n"
        );
    }

    #[test]
    fn a_one_line_list_stays_on_one_line() {
        let before = "[[lists]]\nitems = [\"a\", \"b\"]\n";
        let got = apply(before, &[texts(&at("lists", 0, "items"), &["a", "x", "y"])]).unwrap();
        assert_eq!(got, "[[lists]]\nitems = [\"a\", \"x\", \"y\"]\n");
    }

    #[test]
    fn a_policy_name_is_reached_through_tables_and_inline_tables() {
        let path = [
            Seg::key("tenants"),
            Seg::Index(0),
            Seg::key("setup"),
            Seg::key("policies"),
            Seg::Index(1),
            Seg::key("name"),
        ];
        let tables = "[[tenants]]\nname = \"t\"\n[[tenants.setup.policies]]\nid = 1\nname = \"a\"\n\n[[tenants.setup.policies]]\nid = 2\nname = \"b\" # label\n";
        let got = apply(tables, &[text(&path, "renamed")]).unwrap();
        assert_eq!(
            got,
            tables.replace("name = \"b\" # label", "name = \"renamed\" # label")
        );
        let inline = "[[tenants]]\nname = \"t\"\n[tenants.setup]\npolicies = [{ id = 1, name = \"a\" }, { id = 2, name = \"b\" }]\n";
        let got = apply(inline, &[text(&path, "renamed")]).unwrap();
        assert_eq!(
            got,
            inline.replace("name = \"b\" }", "name = \"renamed\" }")
        );
    }

    #[test]
    fn what_is_not_there_or_not_a_string_is_refused() {
        let before = "[[macros]]\ncondition = \"a\"\nn = 1\n";
        assert!(matches!(
            apply(before, &[text(&at("macros", 3, "condition"), "x")]),
            Err(Error::NotFound(_))
        ));
        assert!(matches!(
            apply(before, &[text(&at("macros", 0, "n"), "x")]),
            Err(Error::Kind(_))
        ));
        assert!(matches!(
            apply(before, &[texts(&at("macros", 0, "condition"), &["x"])]),
            Err(Error::Kind(_))
        ));
        assert!(matches!(apply("a = = 1", &[]), Err(Error::Unreadable(_))));
    }

    #[test]
    fn a_path_is_written_with_dots_and_indexes() {
        assert_eq!(
            dotted(&[Seg::key("a"), Seg::Index(1), Seg::key("b")]),
            "a[1].b"
        );
        assert_eq!(dotted(&[]), "");
        assert_eq!(dotted(&[Seg::key("a"), Seg::key("b")]), "a.b");
    }

    #[test]
    fn each_error_says_what_it_is() {
        assert!(
            Error::Unreadable("x".into())
                .to_string()
                .contains("does not read as TOML")
        );
        assert_eq!(
            Error::NotFound("a".into()).to_string(),
            "a is not in the file"
        );
        assert!(
            Error::Kind("a".into())
                .to_string()
                .starts_with("a is not a value")
        );
        assert!(
            Error::Changed
                .to_string()
                .contains("more than the named values")
        );
    }

    #[test]
    fn a_literal_holds_only_what_a_literal_can() {
        assert!(literal_safe("abc \t", false));
        assert!(!literal_safe("it's", false));
        assert!(!literal_safe("a\nb", false));
        assert!(literal_safe("a\nb", true));
        assert!(!literal_safe("a\r\nb", true));
        assert!(!literal_safe("a\u{7}b", true));
        assert!(!literal_safe("a\u{7}b", false));
    }

    #[test]
    fn a_multi_line_literal_keeps_its_form_for_one_line_and_for_more() {
        let before = "c = \'\'\'\nx\ny\'\'\'\n";
        assert_eq!(
            apply(before, &[text(&[Seg::key("c")], "just one")]).unwrap(),
            "c = \'\'\'just one\'\'\'\n"
        );
        let before = "c = 'x'\n";
        assert_eq!(
            apply(before, &[text(&[Seg::key("c")], "has\nbreak")])
                .unwrap()
                .parse::<DocumentMut>()
                .unwrap()["c"]
                .as_str(),
            Some("has\nbreak")
        );
    }

    #[test]
    fn an_array_with_a_comment_before_its_close_takes_new_items_after_the_last() {
        let before = "items = [\n  \"a\",\n  \"b\" # last\n]\n";
        // A comment on the last item cannot sit before a comma: no append.
        assert!(matches!(
            apply(before, &[texts(&[Seg::key("items")], &["a", "b", "c"])]),
            Err(Error::Kind(_))
        ));
        // Fewer items than the array holds cannot keep each comment.
        assert!(matches!(
            apply(before, &[texts(&[Seg::key("items")], &["a"])]),
            Err(Error::Kind(_))
        ));
        let same = apply(before, &[texts(&[Seg::key("items")], &["x", "y"])]).unwrap();
        assert_eq!(same, "items = [\n  \"x\",\n  \"y\" # last\n]\n");
    }

    #[test]
    fn an_array_with_an_item_that_is_not_a_string_is_not_rewritten() {
        assert!(matches!(
            apply("items = [1, 2]\n", &[texts(&[Seg::key("items")], &["a"])]),
            Err(Error::Kind(_))
        ));
    }

    #[test]
    fn an_empty_array_takes_its_first_items() {
        assert_eq!(
            apply("items = []\n", &[texts(&[Seg::key("items")], &["a", "b"])]).unwrap(),
            "items = [\"a\", \"b\"]\n"
        );
    }

    #[test]
    fn an_array_that_shrinks_without_comments_keeps_its_layout() {
        let before = "items = [\n  \"a\",\n  \"b\",\n]\n";
        assert_eq!(
            apply(before, &[texts(&[Seg::key("items")], &["b"])]).unwrap(),
            "items = [\n  \"b\",\n]\n"
        );
    }

    #[test]
    fn a_crlf_file_stays_crlf_and_only_the_edited_value_changes() {
        let before = "# sysdig\r\n[[macros]]\r\nname = \"m\"\r\ncondition = \"a\"  # why\r\ntenants = [\"eu\"]\r\n\r\n[[lists]]\r\nitems = [\r\n  \"x\", # c\r\n  \"y\"\r\n]\r\n";
        assert_eq!(apply(before, &[]).unwrap(), before);
        let after = apply(
            before,
            &[
                text(&at("macros", 0, "condition"), "b"),
                texts(&at("lists", 0, "items"), &["x", "z"]),
            ],
        )
        .unwrap();
        assert_eq!(
            after,
            before
                .replace("condition = \"a\"", "condition = \"b\"")
                .replace("\"y\"", "\"z\"")
        );
        assert!(!after.replace("\r\n", "").contains('\n'));
    }

    #[test]
    fn a_file_that_mixes_line_breaks_is_refused() {
        assert_eq!(
            apply("a = \"x\"\r\nb = 1\n", &[text(&[Seg::key("a")], "y")]),
            Err(Error::MixedLineEndings)
        );
        assert!(Error::MixedLineEndings.to_string().contains("mixes"));
    }

    #[test]
    fn an_empty_commented_array_takes_its_first_items_without_panicking() {
        let before = "items = [ # none yet\n]\n";
        let got = apply(before, &[texts(&[Seg::key("items")], &["a", "b"])]).unwrap();
        let reread: DocumentMut = got.parse().unwrap();
        let items: Vec<&str> = reread["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|item| item.as_str())
            .collect();
        assert_eq!(items, ["a", "b"]);
        assert!(got.contains("# none yet"), "{got}");
    }

    #[test]
    fn a_multi_line_string_in_a_crlf_file_is_written_only_as_the_value_it_is() {
        for before in [
            "[[macros]]\r\ncondition = \'\'\'\r\nx\r\ny\'\'\'\r\n",
            "[[macros]]\r\ncondition = \"\"\"\r\nx\r\ny\"\"\"\r\n",
        ] {
            let got = apply(before, &[text(&at("macros", 0, "condition"), "m\nn")]);
            // Either the bytes read back as "m\nn" (and are written), or the
            // edit is refused: never a value with other breaks than asked.
            match got {
                Ok(out) => {
                    let value: crate::Json = ::toml::from_str(&out).unwrap();
                    let held = value.get("macros").and_then(crate::Json::as_array).unwrap()[0]
                        .get("condition")
                        .and_then(crate::Json::as_str)
                        .unwrap()
                        .to_owned();
                    assert_eq!(held, "m\nn", "{out:?}");
                    assert!(!out.replace("\r\n", "").contains('\n'), "{out:?}");
                }
                Err(error) => assert_eq!(error, Error::Changed),
            }
            // A one-line value is fine; an unchanged file is the same bytes.
            let one = apply(before, &[text(&at("macros", 0, "condition"), "m n")]).unwrap();
            assert!(
                one.contains("m n") && !one.replace("\r\n", "").contains('\n'),
                "{one:?}"
            );
            assert_eq!(apply(before, &[]).unwrap(), before);
        }
    }

    #[test]
    fn an_empty_commented_array_given_no_items_stays_as_it_is() {
        let before = "items = [ # none yet\n]\n";
        assert_eq!(
            apply(before, &[texts(&[Seg::key("items")], &[])]).unwrap(),
            before
        );
    }

    #[test]
    fn a_comment_after_the_last_item_makes_the_array_one_that_cannot_shrink() {
        // The comment sits only after the last comma, before `]`.
        let before = "items = [\n  \"a\",\n  \"b\",\n  # the rest\n]\n";
        assert!(matches!(
            apply(before, &[texts(&[Seg::key("items")], &["a"])]),
            Err(Error::Kind(_))
        ));
        // Items are replaced place by place and the comment stays.
        assert_eq!(
            apply(before, &[texts(&[Seg::key("items")], &["x", "y"])]).unwrap(),
            "items = [\n  \"x\",\n  \"y\",\n  # the rest\n]\n"
        );
    }

    #[test]
    fn a_list_item_that_stays_keeps_its_quoting_and_a_repeated_one_is_kept_once_each() {
        let before = "items = ['a', 'b', 'a']\n";
        assert_eq!(
            apply(before, &[texts(&[Seg::key("items")], &["a", "c", "a"])]).unwrap(),
            "items = ['a', \"c\", 'a']\n"
        );
        // One held `a` serves one `a` only: the second is a new item.
        assert_eq!(
            apply(
                "items = ['a']\n",
                &[texts(&[Seg::key("items")], &["a", "a"])]
            )
            .unwrap(),
            "items = ['a', \"a\"]\n"
        );
    }

    #[test]
    fn a_boolean_is_replaced_in_place_and_keeps_its_comment() {
        let before = "[[macros]]\nname = \"m\"\niseval = false # why\n";
        let op = Op::set(at("macros", 0, "iseval"), New::Bool(true));
        assert_eq!(
            apply(before, &[op]).unwrap(),
            "[[macros]]\nname = \"m\"\niseval = true # why\n"
        );
        // A boolean does not replace a string, nor a string a boolean.
        let op = Op::set(at("macros", 0, "name"), New::Bool(true));
        assert!(matches!(apply(before, &[op]), Err(Error::Kind(_))));
        assert!(matches!(
            apply(before, &[text(&at("macros", 0, "iseval"), "x")]),
            Err(Error::Kind(_))
        ));
    }

    #[test]
    fn a_key_the_table_does_not_set_is_added_only_when_the_op_says_so() {
        let before = "[[macros]]\nname = \"m\"  # first\n\n[[macros]]\nname = \"n\"\n";
        let added = |key: &str, value: New| Op::set_or_add(at("macros", 0, key), value);
        assert_eq!(
            apply(before, &[added("description", New::Text("d".into()))]).unwrap(),
            "[[macros]]\nname = \"m\"  # first\ndescription = \"d\"\n\n[[macros]]\nname = \"n\"\n"
        );
        assert_eq!(
            apply(
                before,
                &[
                    added("args", New::Texts(vec!["a".into(), "b".into()])),
                    added("iseval", New::Bool(true)),
                ]
            )
            .unwrap(),
            "[[macros]]\nname = \"m\"  # first\nargs = [\"a\", \"b\"]\niseval = true\n\n[[macros]]\nname = \"n\"\n"
        );
        // A key the table sets is replaced as by `set`.
        assert_eq!(
            apply(before, &[added("name", New::Text("o".into()))]).unwrap(),
            "[[macros]]\nname = \"o\"  # first\n\n[[macros]]\nname = \"n\"\n"
        );
        // Without `add`, the absent key is an error.
        let set = Op::set(at("macros", 0, "description"), New::Text("d".into()));
        assert!(matches!(apply(before, &[set]), Err(Error::NotFound(_))));
        // A parent that is not there, or is no table, is an error either way.
        let nowhere = Op::set_or_add(at("macros", 5, "description"), New::Bool(true));
        assert!(matches!(apply(before, &[nowhere]), Err(Error::NotFound(_))));
        let under_value = Op::set_or_add(
            vec![
                Seg::key("macros"),
                Seg::Index(0),
                Seg::key("name"),
                Seg::key("x"),
            ],
            New::Bool(true),
        );
        assert!(matches!(
            apply(before, &[under_value]),
            Err(Error::NotFound(_))
        ));
        // An inline table takes the key too.
        assert_eq!(
            apply(
                "t = { a = 1 }\n",
                &[Op::set_or_add(
                    vec![Seg::key("t"), Seg::key("b")],
                    New::Text("x".into())
                )]
            )
            .unwrap(),
            "t = { a = 1 , b = \"x\" }\n"
        );
    }
}
