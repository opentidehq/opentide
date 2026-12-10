//! A configuration file read into the node tree ([`crate::tree`]).
//!
//! The text is parsed by the `toml_edit` crate (TOML 1.0), whose items keep
//! their byte spans; this module
//! only turns its tables into [`Value::Map`], its arrays into [`Value::Seq`]
//! and its scalars into the matching [`Value`] (a date or time into
//! [`Value::Datetime`]), each node at its position, through a
//! [`crate::tree::Builder`] in document order.
//!
//! [`Value`]: crate::tree::Value
//! [`Value::Map`]: crate::tree::Value::Map
//! [`Value::Seq`]: crate::tree::Value::Seq
//! [`Value::Datetime`]: crate::tree::Value::Datetime

use toml_edit::{Document, Item, Table};

use crate::node::{MAX_DEPTH, Mark};
use crate::tree::{Builder, NodeRef, Scalar};

/// Why a text is not a configuration document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    /// What is wrong, as `toml_edit` says it (one line).
    pub message: String,
    /// Where, when the parser says so: line and column from 1, columns in
    /// code points.
    pub line: Option<usize>,
    /// The column of that place, from 1, in code points.
    pub column: Option<usize>,
    /// The tables nest deeper than [`MAX_DEPTH`]: `config_parse`, "The
    /// document is nested too deeply."
    pub too_deep: bool,
}

/// Line starts of a text, to turn byte offsets into [`Mark`]s: each line's
/// first byte and the number of characters before it, so that a mark counts
/// only the characters of its own line ([`opentide_core::CharLines`]).
struct Positions<'t> {
    text: &'t str,
    /// Built from `text` by [`Positions::new`], the only constructor: the
    /// table's proofs require that it is `text`'s.
    lines: opentide_core::CharLines,
    /// How many bytes [`Self::mark`] has counted characters over.
    #[cfg(test)]
    scanned: std::cell::Cell<usize>,
}

impl<'t> Positions<'t> {
    fn new(text: &'t str) -> Self {
        Self {
            text,
            lines: opentide_core::CharLines::new(text),
            #[cfg(test)]
            scanned: std::cell::Cell::new(text.len()),
        }
    }

    /// The mark of `byte`, floored to a char boundary: its char index, line
    /// and code-point column (proved with Verus, #2604).
    fn mark(&self, byte: usize) -> Mark {
        let (index, line, column) = self.lines.mark(self.text, byte);
        #[cfg(test)]
        self.scanned.set(
            self.scanned.get() + self.text.floor_char_boundary(byte)
                - self.lines.line_start_byte(line),
        );
        Mark::new(index, line + 1, column + 1)
    }
}

/// Parses `text` into a [`crate::tree::Value::Map`] node.
///
/// # Errors
///
/// A [`ParseError`] when `toml_edit` refuses the text, or when it nests
/// deeper than [`MAX_DEPTH`].
pub fn parse(text: &str) -> Result<NodeRef, ParseError> {
    let document = Document::parse(text).map_err(|error| {
        let positions = Positions::new(text);
        let mark = error.span().map(|span| positions.mark(span.start));
        ParseError {
            message: message(text, &error),
            line: mark.map(|mark| mark.line()),
            column: mark.map(|mark| mark.column()),
            too_deep: false,
        }
    })?;
    let positions = Positions::new(text);
    let start = positions.mark(0);
    let end = positions.mark(text.len());
    let mut builder = Builder::new();
    builder.at(start).map();
    table_entries(&mut builder, document.as_table(), &positions, start, 0)?;
    builder.at(end).end();
    builder.finish().map_err(|error| ParseError {
        message: error.to_string(),
        line: None,
        column: None,
        too_deep: false,
    })
}

/// The first line of `error`'s message. toml_edit 0.25 names no key in a
/// duplicate key's message: the key, as its span shows it, is added.
fn message(text: &str, error: &toml_edit::TomlError) -> String {
    let message = error.message().trim().lines().next().unwrap_or("");
    let key = error
        .span()
        .and_then(|span| text.get(span))
        .map(str::trim)
        .filter(|key| !key.is_empty() && !key.contains(['\n', '`']));
    match key {
        Some(key) if message == "duplicate key" => format!("duplicate key `{key}`"),
        _ => message.to_owned(),
    }
}

fn too_deep() -> ParseError {
    ParseError {
        message: "The document is nested too deeply.".to_owned(),
        line: None,
        column: None,
        too_deep: true,
    }
}

fn span_marks(
    span: Option<std::ops::Range<usize>>,
    positions: &Positions<'_>,
    fallback: Mark,
) -> (Mark, Mark) {
    span.map_or((fallback, fallback), |span| {
        (positions.mark(span.start), positions.mark(span.end))
    })
}

/// The entries of `table`, into the mapping the builder has open.
fn table_entries(
    builder: &mut Builder,
    table: &Table,
    positions: &Positions<'_>,
    at: Mark,
    depth: usize,
) -> Result<(), ParseError> {
    for (key, item) in table {
        let key_span = table.key(key).and_then(toml_edit::Key::span);
        let (key_start, key_end) = span_marks(key_span, positions, at);
        builder.scalar_between(Scalar::Str(key), key_start, key_end, None);
        item_node(builder, item, positions, key_start, depth + 1)?;
    }
    Ok(())
}

fn item_node(
    builder: &mut Builder,
    item: &Item,
    positions: &Positions<'_>,
    at: Mark,
    depth: usize,
) -> Result<(), ParseError> {
    if depth > MAX_DEPTH {
        return Err(too_deep());
    }
    let (start, end) = span_marks(item.span(), positions, at);
    match item {
        Item::None => {
            builder.scalar_between(Scalar::Null, start, end, None);
        }
        Item::Value(value) => return value_node(builder, value, positions, at, depth),
        Item::Table(table) => {
            builder.at(start).map();
            table_entries(builder, table, positions, start, depth)?;
            builder.at(end).end();
        }
        Item::ArrayOfTables(tables) => {
            builder.at(start).seq();
            for table in tables {
                let (table_start, table_end) = span_marks(table.span(), positions, start);
                builder.at(table_start).map();
                table_entries(builder, table, positions, table_start, depth + 1)?;
                builder.at(table_end).end();
            }
            builder.at(end).end();
        }
    }
    Ok(())
}

fn value_node(
    builder: &mut Builder,
    value: &toml_edit::Value,
    positions: &Positions<'_>,
    at: Mark,
    depth: usize,
) -> Result<(), ParseError> {
    if depth > MAX_DEPTH {
        return Err(too_deep());
    }
    let (start, end) = span_marks(value.span(), positions, at);
    let scalar = match value {
        toml_edit::Value::String(text) => Scalar::Str(text.value()),
        toml_edit::Value::Integer(integer) => Scalar::Int(*integer.value()),
        toml_edit::Value::Float(float) => Scalar::Float(*float.value()),
        toml_edit::Value::Boolean(flag) => Scalar::Bool(*flag.value()),
        toml_edit::Value::Datetime(datetime) => {
            let written = datetime.to_string();
            builder.scalar_between(Scalar::Datetime(&written), start, end, None);
            return Ok(());
        }
        toml_edit::Value::Array(array) => {
            builder.at(start).seq();
            for item in array {
                value_node(builder, item, positions, start, depth + 1)?;
            }
            builder.at(end).end();
            return Ok(());
        }
        toml_edit::Value::InlineTable(table) => {
            builder.at(start).map();
            for (key, item) in table {
                let key_span = table.key(key).and_then(toml_edit::Key::span);
                let (key_start, key_end) = span_marks(key_span, positions, start);
                builder.scalar_between(Scalar::Str(key), key_start, key_end, None);
                value_node(builder, item, positions, key_start, depth + 1)?;
            }
            builder.at(end).end();
            return Ok(());
        }
    };
    builder.scalar_between(scalar, start, end, None);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::Value;

    #[test]
    fn tables_arrays_and_scalars_keep_their_type_and_position() {
        let tree =
            parse("a = 1\n[b]\nc = \"x\"\nd = 1979-05-27\n[[e]]\nf = [true, 1.5]\n").unwrap();
        let node = tree.node();
        let b = node.get("b").unwrap();
        let c = b.get("c").unwrap();
        assert_eq!(c.value(), Value::Str("x"));
        assert_eq!((c.start().line(), c.start().column()), (3, 5));
        assert_eq!(b.get("d").unwrap().value(), Value::Datetime("1979-05-27"));
        let Value::Seq(e) = node.get("e").unwrap().value() else {
            panic!("e");
        };
        let f = e.get(0).unwrap().get("f").unwrap();
        let Value::Seq(items) = f.value() else {
            panic!("f");
        };
        assert_eq!(items.get(0).unwrap().value(), Value::Bool(true));
        assert_eq!(items.get(1).unwrap().value(), Value::Float(1.5));
        assert_eq!(node.get("a").unwrap().value(), Value::Int(1));
    }

    #[test]
    fn a_duplicate_key_is_named_unless_its_text_would_break_the_message() {
        let plain = parse("a = 1\na = 2\n").unwrap_err();
        assert_eq!(plain.message, "duplicate key `a`");
        let quoted = parse("\"a b\" = 1\n\"a b\" = 2\n").unwrap_err();
        assert_eq!(quoted.message, "duplicate key `\"a b\"`");
        // A backtick in the key would close the message's own quoting.
        let tick = parse("\"a`b\" = 1\n\"a`b\" = 2\n").unwrap_err();
        assert_eq!(tick.message, "duplicate key");
    }

    #[test]
    fn a_syntax_error_has_a_message_and_a_position() {
        let error = parse("x = = 1\n").unwrap_err();
        assert!(!error.message.is_empty());
        assert_eq!(error.line, Some(1));
        assert!(!error.too_deep);
    }

    #[test]
    fn nesting_past_the_parsers_limit_is_refused() {
        // toml_edit refuses more than 80 segments in one dotted key, and more
        // than 80 nested inline tables or arrays, itself; nesting the one in
        // the other goes deeper, to MAX_DEPTH, this module's own bound
        // (`depth_past_max_depth_is_too_deep`).
        let header = vec!["a"; 100].join(".");
        let error = parse(&format!("[{header}]\nx = 1\n")).unwrap_err();
        assert!(!error.too_deep, "{error:?}");
        let value = format!("x = {}1{}\n", "[".repeat(100), "]".repeat(100));
        assert!(parse(&value).is_err());
        let header = vec!["a"; 60].join(".");
        assert!(parse(&format!("[{header}]\nx = 1\n")).is_ok());
    }

    #[test]
    fn an_error_after_a_multibyte_character_counts_code_points() {
        // `x` is the 9th code point after two two-byte characters (byte 11),
        // and the 8th after one four-byte character (byte 11).
        let accent = parse("a = \"éé\" x\n").unwrap_err();
        assert_eq!((accent.line, accent.column), (Some(1), Some(10)));
        let astral = parse("a = \"😀\" x\n").unwrap_err();
        assert_eq!((astral.line, astral.column), (Some(1), Some(9)));
        let second_line = parse("\"é\" = 1\na = \"😀é\" x\n").unwrap_err();
        assert_eq!((second_line.line, second_line.column), (Some(2), Some(10)));
    }

    #[test]
    fn a_mark_counts_only_the_characters_of_its_line() {
        // Every mark used to count the characters from the start of the
        // text, so parsing was quadratic in its length.
        let mut text = String::new();
        for n in 0..2_000 {
            text.push_str(&format!("k{n} = \"é\"\n"));
        }
        let positions = Positions::new(&text);
        let mut marks = Vec::new();
        for (at, _) in text.match_indices('=') {
            marks.push(positions.mark(at));
        }
        assert!(
            positions.scanned.get() <= 2 * text.len(),
            "{} bytes scanned for a text of {}",
            positions.scanned.get(),
            text.len()
        );
        let last = marks.last().unwrap();
        assert_eq!((last.line(), last.column()), (2_000, 7));
        let expected = text.rsplit_once('=').unwrap().0.chars().count();
        assert_eq!(last.index(), expected);
        let node = parse(&text).unwrap();
        let value = node.node().get("k1999").unwrap();
        assert_eq!((value.start().line(), value.start().column()), (2_000, 9));
        assert_eq!(value.start().index(), expected + 2);
    }

    #[test]
    fn a_position_after_a_multibyte_character_counts_code_points() {
        let node = parse("a = \"é\"\nb = 1\n").unwrap();
        let b = node.node().get("b").unwrap();
        assert_eq!(
            (b.start().line(), b.start().column(), b.start().index()),
            (2, 5, 12)
        );
    }

    #[test]
    fn marks_count_characters_on_multi_byte_lines() {
        // #1946: line starts and columns are char counts, never a byte slice.
        let text = "\"é\" = 1\n\"😀\" = 2\n";
        let positions = Positions::new(text);
        let at = text.rfind('=').unwrap();
        let mark = positions.mark(at);
        assert_eq!((mark.line(), mark.column(), mark.index()), (2, 5, 12));
        // A byte inside the emoji floors to its first byte.
        let inside = positions.mark(text.find('😀').unwrap() + 1);
        assert_eq!((inside.line(), inside.column()), (2, 2));
        let node = parse(text).unwrap();
        assert_eq!(node.node().get("😀").unwrap().start().column(), 7);
    }

    #[test]
    fn arrays_and_inline_tables_nest_in_values() {
        // #1614: values three levels down, through arrays, inline tables and
        // arrays of tables.
        let tree = parse(
            "x = [[1, [2]]]\ny = {a = {b = {c = 1}}}\nz = [{a = [{b = 2}]}]\n\
             [[t]]\n[[t.u]]\nv = [[3]]\n",
        )
        .unwrap();
        assert_eq!(
            crate::configuration::merge::to_json(tree.node()),
            serde_json::json!({
                "x": [[1, [2]]],
                "y": {"a": {"b": {"c": 1}}},
                "z": [{"a": [{"b": 2}]}],
                "t": [{"u": [{"v": [[3]]}]}],
            })
        );
    }

    /// `[[t]]`, then a dotted key of `segments` parts (70 to a key, the rest
    /// in inline tables keyed by more dotted keys), holding `arrays` nested
    /// arrays around `1`: the `1` sits at depth 2 + `segments` + `arrays` of
    /// the walk, past toml_edit's own limits of 80 a key and 80 a value.
    fn deep(segments: usize, arrays: usize) -> String {
        let mut keys: Vec<String> = Vec::new();
        let mut left = segments;
        while left > 0 {
            let count = left.min(70);
            keys.push(vec!["k"; count].join("."));
            left -= count;
        }
        let mut value = format!("{}1{}", "[".repeat(arrays), "]".repeat(arrays));
        for key in keys[1..].iter().rev() {
            value = format!("{{ {key} = {value} }}");
        }
        format!("[[t]]\n{} = {value}\n", keys[0])
    }

    #[test]
    fn depth_past_max_depth_is_too_deep() {
        // #1614: a value at depth 512 (MAX_DEPTH) reads, one at 513 is too
        // deep, through an array of tables, dotted keys, inline tables and
        // arrays, each level counted once.
        assert_eq!(MAX_DEPTH, 512);
        let tree = parse(&deep(500, 10)).unwrap();
        let mut node = tree.node().get("t").unwrap();
        let Value::Seq(tables) = node.value() else {
            panic!("an array of tables");
        };
        node = tables.iter().next().unwrap();
        for _ in 0..500 {
            node = node.get("k").unwrap();
        }
        for _ in 0..10 {
            let Value::Seq(items) = node.value() else {
                panic!("an array");
            };
            node = items.iter().next().unwrap();
        }
        assert_eq!(node.value(), Value::Int(1));
        for (segments, arrays) in [(501, 10), (500, 11), (490, 21)] {
            let error = parse(&deep(segments, arrays)).unwrap_err();
            assert!(error.too_deep, "{segments} {arrays}: {error:?}");
            assert_eq!(error.message, "The document is nested too deeply.");
        }
        assert!(parse(&deep(490, 20)).is_ok());
    }
}
