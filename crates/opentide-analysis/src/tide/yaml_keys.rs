//! Every key of a Tide object and where its value is written, from the tree the loader built
//! (#4720).
//!
//! `opentide validate` checks the text deploy sends, so the text comes from the loaded document
//! and only its place in the file comes from reading the source again. A file that loads is
//! never read line by line: a tab after the colon, a space before it, an anchor, `? key`, an
//! alias or a flow mapping are the same key to the loader, and so they are here. An alias has
//! its anchor's value, at its anchor's place.
//!
//! The value read in place must be the loaded one ([`YamlKey::read`]). When it is not, the
//! loaded text is kept and stands on its key: a value is never left out because its place is
//! not known. Such a value is a decoder's bug, so it is counted
//! ([`note_repair`]), and the fuzz targets fail on it.
//!
//! A file the loader refuses (`validate` reports it, and nothing of it is deployed) has no tree:
//! its keys are the line reader's ([`line_keys`]), for the editor while it is typed.
//!
//! Verus: out of scope (rule 4): a walk over the loader's tree; a value's text and map are made
//! by opentide-core's `node::scalar`, proved

use crate::tide::repair::note_repair;
use crate::tide::yaml;
use crate::tide::yaml_scalar::{Scalar, decode_loaded, line_keys, scalar_at};
use crate::tide::{ScalarPlace, ScalarStyle};
use opentide_core::ByteSpan;
use opentide_core::node::{CharOffsets, Mark, scalar_end, value_start};
use opentide_core::tree::{Node, NodeRef, Value};

/// How many steps a key's path holds at most. The deepest field opentide models is about half as
/// deep; the bound keeps the paths of nested aliases, which the loader lets expand to 100,000
/// nodes, from filling the memory.
const MAX_PATH: usize = 24;

/// A mapping key, or an item of a sequence, its path from the document root, and where its
/// scalar value starts.
#[derive(Debug, Clone)]
pub(crate) struct YamlKey {
    /// Key names from the document root. A list item is its index:
    /// `["response", "procedure", "searches", "0", "query"]`.
    pub path: Vec<String>,
    /// Byte offset of the key token (its opening quote, when quoted), past its anchor and tag.
    /// For an item, of its value.
    pub key_start: usize,
    /// Column of the key: the indentation of the mapping that holds it.
    pub column: usize,
    /// Byte offset of the value's first character, after any tag or anchor, when the value is a
    /// scalar that is written: an alias's is its anchor's. `None` for a collection or no value.
    pub scalar: Option<usize>,
    /// Whether this is an item of a sequence, not a key. Only a file that loads has them, and
    /// only the scalar ones.
    pub item: bool,
    /// The value the loader read; `None` in a file it refuses.
    pub(super) loaded: Option<Loaded>,
}

/// The value of a key in a file that loads.
#[derive(Debug, Clone)]
pub(super) struct Loaded {
    node: NodeRef,
    /// Where the key's token ends.
    key_end: usize,
    /// Where the value ends, as the parser marks it.
    end: usize,
    /// Whether the value is an alias, so written elsewhere.
    alias: bool,
    /// Whether the value may be inside a flow collection, where `,` and brackets end a plain
    /// scalar. An alias's anchor counts as one.
    flow: bool,
}

impl YamlKey {
    pub(crate) fn path_is(&self, expected: &[&str]) -> bool {
        self.path.len() == expected.len() && self.path.iter().zip(expected).all(|(a, b)| a == b)
    }

    /// Whether this is an item of the sequence at `path`.
    pub(crate) fn item_of(&self, path: &[&str]) -> bool {
        self.item
            && self.path.len() == path.len() + 1
            && self.path.iter().zip(path).all(|(a, b)| a == b)
    }

    /// `source`, the text the key was read from, from the key's token on.
    /// Empty if `source` is another text, in which `key_start` is no char
    /// boundary.
    pub(crate) fn tail<'s>(&self, source: &'s str) -> &'s str {
        debug_assert!(source.is_char_boundary(self.key_start), "{self:?}");
        source.get(self.key_start..).unwrap_or_default()
    }

    /// Where a finding on the key stands: its name, inside any quotes, or the whole token when
    /// the name is written another way (`"qu\x65ry"`). For an item, its value, on its first line.
    pub(crate) fn token(&self, source: &str) -> ByteSpan {
        let (start, tail) = (self.key_start, self.tail(source));
        let name = self.path.last().map_or("", String::as_str);
        if !self.item {
            let quote = usize::from(tail.starts_with(['"', '\'']));
            if tail.get(quote..).is_some_and(|rest| rest.starts_with(name)) {
                return ByteSpan::new(start + quote, start + quote + name.len());
            }
        }
        let end = self
            .loaded
            .as_ref()
            .map_or(start + name.len(), |loaded| loaded.key_end);
        let written = source.get(start..end).unwrap_or(tail);
        let line = written.lines().next().unwrap_or_default().trim_end();
        ByteSpan::new(start, start + line.len())
    }

    /// The value, when it is a scalar: the loaded text (without the line breaks that end a block
    /// scalar), each byte on the source byte it comes from. A loaded text that does not read back
    /// in place stands on the key ([`Scalar::is_placed`] is false). `None` for a collection, no
    /// value, or a value no scalar can be read from in a file that does not load.
    pub(crate) fn read(&self, source: &str) -> Option<Scalar> {
        let at = self.scalar?;
        let Some(loaded) = &self.loaded else {
            return scalar_at(source, at, self.column);
        };
        let text = loaded.text();
        let form = loaded.node.node().form();
        decode_loaded(source, (at, loaded.end), form, text).or_else(|| {
            note_repair();
            let key = source.get(self.key_start..loaded.key_end)?;
            Some(Scalar::on_key(self.key_start, key, text?))
        })
    }

    /// The text [`Self::read`] gives, when the loader has it and the value is a scalar.
    pub(super) fn loaded_text(&self, source: &str) -> Option<&str> {
        self.scalar?;
        let text = self.loaded.as_ref()?.text()?;
        Some(if self.style(source)? == ScalarStyle::Block {
            text.trim_end_matches('\n')
        } else {
            text
        })
    }

    /// The value as deploy has it, with the line breaks that end a block scalar, and the source
    /// byte of each of its bytes.
    pub(crate) fn deployed(&self, source: &str) -> Option<(String, Vec<usize>)> {
        self.read(source).map(Scalar::into_deployed)
    }

    /// Where `scalar`, this key's value ([`Self::read`]), is written; `None` when that is not
    /// known, so that no quick fix is written there.
    pub(crate) fn place(&self, scalar: &Scalar) -> Option<ScalarPlace> {
        scalar.is_placed().then_some(ScalarPlace {
            start: self.scalar?,
            end: scalar.end(),
            indent: scalar.indent().unwrap_or(self.column),
            // A block scalar, which alone has an indentation, is in no flow collection.
            flow: scalar.indent().is_none()
                && self.loaded.as_ref().is_some_and(|loaded| loaded.flow),
        })
    }

    /// The style of the value as it is written.
    pub(crate) fn style(&self, source: &str) -> Option<ScalarStyle> {
        let first = source.get(self.scalar?..)?.chars().next()?;
        Some(ScalarStyle::of(first))
    }

    /// Whether the value is an alias.
    pub(crate) fn is_alias(&self) -> bool {
        self.loaded.as_ref().is_some_and(|loaded| loaded.alias)
    }
}

impl Loaded {
    /// The value's text: the string, or a number, boolean or `null` as written. `None` for a
    /// quoted one of these (`!!int "12"`), whose spelling the tree does not keep.
    fn text(&self) -> Option<&str> {
        let node = self.node.node();
        node.as_str().or_else(|| node.text())
    }
}

/// Every key of `source`, in document order: the loaded document's, or, when it does not load,
/// the line reader's.
pub(crate) fn mapping_keys(source: &str) -> Vec<YamlKey> {
    let root = yaml::parse(source);
    keys_of(source, root.as_ref().map(NodeRef::node))
}

/// [`mapping_keys`] for a caller that has loaded `source`: `root` is its document's, `None` when
/// it does not load.
pub(crate) fn keys_of(source: &str, root: Option<Node<'_>>) -> Vec<YamlKey> {
    match root {
        Some(root) => keys_under(source, &[], root),
        None => line_keys(source),
    }
}

/// The keys of `node`, the collection at `path` in the document `source` loads as.
pub(crate) fn keys_under(source: &str, path: &[&str], node: Node<'_>) -> Vec<YamlKey> {
    let text = opentide_core::strip_bom(source);
    let mut walk = Walk {
        source,
        offsets: Offsets {
            table: (!text.is_ascii()).then(|| CharOffsets::new(text)),
            shift: source.len() - text.len(),
            len: text.len(),
        },
        path: path.iter().map(ToString::to_string).collect(),
        out: Vec::new(),
    };
    walk.collection(node, false);
    walk.out
}

/// The byte offsets of a document's marks in its source.
struct Offsets {
    /// `None` when every character is one byte.
    table: Option<CharOffsets>,
    /// The source's byte-order mark, which marks do not count.
    shift: usize,
    len: usize,
}

impl Offsets {
    fn byte(&self, mark: Mark) -> usize {
        let at = match &self.table {
            Some(table) => table.byte(mark.index()),
            None => mark.index().min(self.len),
        };
        self.shift + at
    }
}

/// A walk over a loaded document, in document order.
struct Walk<'s> {
    source: &'s str,
    offsets: Offsets,
    path: Vec<String>,
    out: Vec<YamlKey>,
}

impl Walk<'_> {
    /// Where the value of `node` starts, past its properties, and where it ends.
    fn span(&self, node: Node<'_>) -> (usize, usize) {
        let end = self.offsets.byte(node.end());
        let start = value_start(self.source, self.offsets.byte(node.start()), end);
        (start, end)
    }

    /// The keys, or the scalar items, of `node`; `flow` when it is inside a flow collection.
    fn collection(&mut self, node: Node<'_>, flow: bool) {
        if self.path.len() >= MAX_PATH {
            return;
        }
        let opens = || {
            let at = self.span(node).0;
            matches!(self.source.as_bytes().get(at), Some(b'[' | b'{'))
        };
        let flow = flow || opens();
        match node.value() {
            Value::Map(entries) => {
                for entry in entries {
                    let name = entry.key.as_str().or_else(|| entry.key.text());
                    let (start, end) = self.span(entry.key);
                    let key = Token {
                        start,
                        end: scalar_end(self.source, start, end),
                        column: column(entry.key),
                        item: false,
                    };
                    // An alias's node is its anchor's, which is written before the key ends.
                    let alias = entry.value.start().index() < entry.key.end().index();
                    self.path.push(name.unwrap_or_default().to_owned());
                    self.value(&key, entry.value, (alias, flow));
                    self.path.pop();
                }
            }
            Value::Seq(items) => {
                let mut written = node.start().index();
                for (index, item) in items.iter().enumerate() {
                    let alias = item.start().index() < written;
                    if !alias {
                        written = item.end().index();
                    }
                    let (start, end) = self.span(item);
                    let token = Token {
                        start,
                        end: scalar_end(self.source, start, end),
                        column: column(node),
                        item: true,
                    };
                    self.path.push(index.to_string());
                    self.value(&token, item, (alias, flow));
                    self.path.pop();
                }
            }
            _ => {}
        }
    }

    /// The entry of `value`, held by `key`, at the walk's path, then what is inside it.
    fn value(&mut self, key: &Token, value: Node<'_>, (alias, flow): (bool, bool)) {
        let collection = matches!(value.value(), Value::Map(_) | Value::Seq(_));
        if !(collection && key.item) {
            let (start, end) = self.span(value);
            self.out.push(YamlKey {
                path: self.path.clone(),
                key_start: key.start,
                column: key.column,
                scalar: (!collection && start < end).then_some(start),
                item: key.item,
                loaded: Some(Loaded {
                    node: value.to_ref(),
                    key_end: key.end,
                    end,
                    alias,
                    flow: flow || alias,
                }),
            });
        }
        if collection {
            // What an alias names is where its anchor is, not inside the collection around it.
            self.collection(value, flow && !alias);
        }
    }
}

/// A key's token, or an item.
struct Token {
    start: usize,
    end: usize,
    column: usize,
    item: bool,
}

/// The column `node` starts at, from 0.
fn column(node: Node<'_>) -> usize {
    node.start().column().saturating_sub(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tide::repair::thread_repairs;
    use crate::tide::yaml_scalar::DECODED_BYTES;

    fn key(source: &str, path: &str) -> YamlKey {
        mapping_keys(source)
            .into_iter()
            .find(|key| key.path.join(".") == path)
            .unwrap_or_else(|| panic!("{path}: {source}"))
    }

    /// The text taken from the loader alone is the one read in place.
    #[test]
    fn a_text_is_the_same_read_in_place_or_not() {
        let source = "a: |\n  x\n\n\nb: \"y\\n\"\nc: 012\nd: >-\n  p\n  q\ne: 'é'\nf: [|\n  t]\n";
        for (path, text) in [
            ("a", "x"),
            ("b", "y\n"),
            ("c", "012"),
            ("d", "p q"),
            ("e", "é"),
            ("f.0", "| t"),
        ] {
            let key = key(source, path);
            assert_eq!(key.loaded_text(source), Some(text), "{path}");
            assert_eq!(key.read(source).unwrap().text(), text, "{path}");
        }
        assert_eq!(key(source, "f").loaded_text(source), None);
    }

    /// A finding on a key or an item is on what is written there, not on the next place that
    /// holds the same characters: an item's name is its index.
    #[test]
    fn a_finding_stands_on_the_key_or_the_item_itself() {
        let source = "a:\n  - x y # c\n  - 'é 1'   # é\n'b': 01\n\"\\x63\": c\n";
        for (path, token) in [
            ("a", "a"),
            ("a.0", "x y"),
            ("a.1", "'é 1'"),
            ("b", "b"),
            ("c", "\"\\x63\""),
        ] {
            let span = key(source, path).token(source);
            assert_eq!(source.get(span.start..span.end), Some(token), "{path}");
        }
        assert_eq!(
            key(source, "b").token(source).start,
            source.find("b'").unwrap()
        );
    }

    /// Reading where every value is written takes one pass over the file, however often its
    /// aliases name one, or a list in brackets holds a bare `|`, which opens no block there.
    #[test]
    fn the_places_of_a_file_are_read_in_one_pass() {
        let aliases = format!("a: &a {}\nb: [{}]\n", "z".repeat(5000), "*a, ".repeat(500));
        let bars = format!("b: [{}]\n", "|\n , ".repeat(500));
        for source in [aliases, bars] {
            let before = DECODED_BYTES.with(std::cell::Cell::get);
            let _ = crate::tide::ShownStyles::new(&source).shown(1, "x");
            let read = DECODED_BYTES.with(std::cell::Cell::get) - before;
            assert!(
                read > 0 && read <= source.len(),
                "{read} of {}",
                source.len()
            );
        }
    }

    /// An empty block scalar held by a key further right than its alias's: the comment under it is
    /// not its text, and nothing is counted as a decoder's bug.
    #[test]
    fn an_empty_anchored_block_scalar_reads_as_empty() {
        for source in [
            "x:\n          -  y: &q |\n           # c\nz: *q\n",
            "é:\n   a: &q >2+ # c\n   ? h\n   : ~ # c\nz: *q\n",
        ] {
            let before = thread_repairs();
            let scalar = key(source, "z").read(source).unwrap();
            assert_eq!(scalar.text(), "");
            assert!(scalar.is_placed());
            assert_eq!(thread_repairs(), before);
        }
    }

    /// Every value of a file that loads reads back in place, whole: the loader read it with the
    /// same reader, from the same bytes (#4757). So the fallback on the key is for no such file.
    #[test]
    fn every_value_of_a_file_that_loads_reads_back() {
        let values = [
            "|+\n ",
            "|+\n\n",
            "|+\n    a\n  ",
            "|\t\n      \t",
            ">\n    a\n      ",
            ">\n    a\n\n      b\n    c",
            "|\n    a",
            "|1\n    a",
            "&v |1-\n     a\n    b",
            "'a\n\n    b'",
            "\"a\\\n    b\"",
            "\"\\x41\\L\"",
            "[ ? ,]",
            "[ ? , |a, 'x\n    y']",
            "{a: , \"b\":'c' , ? d}",
            "",
            "!!str",
            "&v",
            "a # b",
            "a\n    b#c",
        ];
        let holders = [
            "q: {V}",
            "q: {V}\nz: 1",
            "? {V}",
            "? k\n: {V}",
            "s:\n- {V}\n- z",
            "s:\n- a\n-  k: {V}",
            "s: !!seq\n- {V}",
            "s:\n- - a\n  - {V}",
            "s:\n  - &m\n   k: {V}",
            "- &x {V}\n- *x\n-  - *x",
            "--- {V}",
        ];
        let mut read = 0;
        for (value, holder) in values
            .iter()
            .flat_map(|value| holders.map(|holder| (value, holder)))
        {
            for end in ["", "\n", "\n\n"] {
                let source = format!("{}{end}", holder.replace("{V}", value));
                for source in [
                    source.replace('\n', "\r\n"),
                    source.replace('\n', "\r"),
                    source,
                ] {
                    let before = thread_repairs();
                    for key in mapping_keys(&source) {
                        let Some(text) = key.loaded.as_ref().and_then(Loaded::text) else {
                            continue;
                        };
                        let Some(scalar) = key.read(&source) else {
                            continue;
                        };
                        assert!(scalar.is_placed(), "{source:?} {:?}", key.path);
                        assert_eq!(scalar.into_deployed().0, text, "{source:?}");
                        read += 1;
                    }
                    assert_eq!(thread_repairs(), before, "{source:?}");
                }
            }
        }
        assert!(read > 1_000, "{read}");
    }

    /// A loaded value that does not read back in place keeps its text, on its key, and is
    /// counted: it is never dropped.
    #[test]
    fn a_value_that_does_not_read_back_stands_on_its_key() {
        let source = "a: 1\n\"q\" : 'é x'\n";
        let mut key = key(source, "q");
        assert!(key.read(source).unwrap().is_placed());
        // As if a decoder read another place.
        key.scalar = Some(0);
        let before = thread_repairs();
        let scalar = key.read(source).unwrap();
        assert!(thread_repairs() > before);
        assert_eq!(scalar.text(), "é x");
        assert_eq!(scalar.map().len(), scalar.text().len());
        assert!(!scalar.is_placed());
        assert_eq!(key.place(&scalar), None);
        let at = source.find('"').unwrap();
        assert_eq!(scalar.map()[0], at);
        assert!(
            scalar
                .map()
                .iter()
                .all(|&host| (at..at + 3).contains(&host))
        );
        assert_eq!(scalar.end(), at + 3);
        assert_eq!(key.deployed(source).unwrap().0, "é x");
    }

    #[test]
    fn keys_are_the_loaded_documents() {
        let source = "\u{feff}é: 1\n&k b :\n  - x\n  - {c: [y], ? d : *k }\ne:\n";
        let keys: Vec<(String, Option<&str>, bool)> = mapping_keys(source)
            .iter()
            .map(|key| {
                let value = key.scalar.and_then(|at| source.get(at..at + 1));
                (key.path.join("."), value, key.item)
            })
            .collect();
        let row = |path: &str, value, item| (path.to_owned(), value, item);
        assert_eq!(
            keys,
            [
                row("é", Some("1"), false),
                row("b", None, false),
                row("b.0", Some("x"), true),
                row("b.1.c", None, false),
                row("b.1.c.0", Some("y"), true),
                row("b.1.d", Some("b"), false),
                row("e", None, false),
            ]
        );
        assert!(key(source, "b.1.d").is_alias());
        assert!(!key(source, "b.0").is_alias());
        assert!(key(source, "b.0").tail(source).starts_with("x\n"));
        assert!(key(source, "b").tail(source).starts_with("b :"));
    }

    /// Nested aliases expand to many keys, whose paths stay short.
    #[test]
    fn a_paths_length_is_bounded() {
        let source = format!("a: {}x{}\n", "[".repeat(100), "]".repeat(100));
        assert!(
            mapping_keys(&source)
                .iter()
                .all(|key| key.path.len() <= MAX_PATH)
        );
        let source = format!("a: {}{{k: x}}{}\n", "[".repeat(22), "]".repeat(22));
        assert_eq!(mapping_keys(&source).last().unwrap().path.len(), MAX_PATH);
    }

    /// Chomping is the loader's, whatever holds the block scalar.
    #[test]
    fn the_deployed_text_keeps_the_final_breaks() {
        for (value, text) in [
            ("|\n  a\n\n", "a\n"),
            ("|-\n  a\n\n", "a"),
            ("|+\n  a\n\n", "a\n\n"),
            ("|\n  a", "a"),
            ("a", "a"),
        ] {
            let source = format!("q: {value}");
            let (deployed, map) = key(&source, "q").deployed(&source).unwrap();
            assert_eq!(deployed, text, "{source:?}");
            assert_eq!(map.len(), deployed.len(), "{source:?}");
        }
    }
}
