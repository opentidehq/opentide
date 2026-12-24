//! #4757: what a YAML scalar says is read once, by `node::scalar`, proved equal to its reference.
//!
//! The proof holds the reader to the reference. These tests hold the reference to the world: to
//! saphyr's own reading of the same scalars, over a generated corpus, and to the examples of
//! YAML 1.2.2 where the two differ.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::node::scalar::{Form, read, read_text};
use opentide_core::node::{self, CharOffsets};
use opentide_core::tree::{Node, Value};
use saphyr_parser::{Event, Parser};

/// The text of each scalar of `node`, in the order they are written.
fn texts(node: Node<'_>, into: &mut Vec<String>) {
    match node.value() {
        Value::Seq(items) => items.iter().for_each(|item| texts(item, into)),
        Value::Map(entries) => {
            for entry in entries.iter() {
                texts(entry.key, into);
                texts(entry.value, into);
            }
        }
        _ => into.push(node.as_str().or(node.text()).unwrap_or_default().to_owned()),
    }
}

/// The texts the loader reads from `source`; `None` when it refuses it.
fn loaded(source: &str) -> Option<Vec<String>> {
    let document = node::load(source).ok()?;
    let mut into = Vec::new();
    document
        .root_node()
        .into_iter()
        .for_each(|root| texts(root, &mut into));
    Some(into)
}

/// The texts saphyr-parser reads from it.
fn scanned(source: &str) -> Vec<String> {
    Parser::new_from_str(source)
        .filter_map(|event| match event.unwrap().0 {
            Event::Scalar(text, ..) => Some(text.into_owned()),
            _ => None,
        })
        .collect()
}

/// The value of `q` in `source`.
fn q(source: &str) -> String {
    let document = node::load(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    let q = document.root_node().unwrap().get("q").unwrap();
    q.as_str().or(q.text()).unwrap_or_default().to_owned()
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).unwrap() % n
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }

    fn run(&mut self, most: usize, from: &[&str]) -> String {
        (0..=self.below(most)).map(|_| self.pick(from)).collect()
    }
}

/// Where the scalar is written, and the indentation its lines need.
const CONTEXTS: &[(&str, &str, &str)] = &[
    ("q: ", "", ""),
    ("p:\n  q: ", "  ", ""),
    ("s:\n- q: ", "  ", ""),
    ("s:\n  - q: ", "    ", ""),
    ("s:\n- ", "", ""),
    ("s:\n  - ", "  ", ""),
    ("- - ", "  ", ""),
    ("s:\n- a\n- - ", "  ", ""),
    ("s:\n- - a\n- ", "", ""),
    ("s:\n- # é\n  a\n- ", "", ""),
    ("&k q: ", "", ""),
    ("- &x\n  q: ", "  ", ""),
    ("a: !!seq\n - ", " ", ""),
    ("a: !!map\n  k: ", "  ", ""),
    ("? a\n: - ", "  ", ""),
    ("? ", "", ""),
    ("--- ", "", ""),
    ("q: [", "  ", "]"),
    ("q: {a: ", "  ", "}"),
];

const HEADERS: &[&str] = &[
    "|",
    "|-",
    "|+",
    ">",
    ">-",
    ">+",
    "|1",
    "|2-",
    "|+2",
    ">2",
    ">1+",
    "&a |2",
    "!!str |+1",
    "|1 # c",
    "|3",
];

const LINES: &[&str] = &[
    "", " ", "  a", "   b", "  \tc", "\t", "    ", "  é", "  # x", " # y", "  k: v", "a", "  - i",
];

const PLAIN: &[&str] = &[
    "a", "é", " ", "\t", "#", ":", "\n", "\n  ", "\n\n ", "\n\t", "-", "?", "'", "\"", ",", "{",
    "\\", "|", "\u{85}", "\u{2028}", "...", "😀", "=",
];

const QUOTED: &[&str] = &[
    "a",
    "é",
    " ",
    "\t",
    "#",
    ": ",
    "\n",
    "\n  ",
    "\n\n ",
    "\n\t",
    "''",
    "\\n",
    "\\x41",
    "\\u00e9",
    "\\U0001F600",
    "\\\n",
    "\\\n  ",
    "\\\"",
    "\\ ",
    "\\\t",
    "\\N",
    "\\_",
    "\\L",
    "\\/",
    "\\\\",
    "\u{a0}",
    "---",
    "\\0",
    "😀",
];

/// The reader says what saphyr says of every scalar in the corpus but one: the last one of a file
/// whose last line has no line break. saphyr adds the break; the specification's chomping
/// (8.1.1.2, `b-chomped-last`) and empty lines (6.4) keep only a break that is written.
#[test]
fn the_reader_is_saphyrs_but_for_an_open_last_line() {
    let mut rng = Lcg(4757);
    let (mut files, mut same, mut open) = (0usize, 0usize, 0usize);
    for round in 0..120_000 {
        let (head, pad, close) = CONTEXTS[round % CONTEXTS.len()];
        let text = match rng.below(5) {
            0 | 1 if close.is_empty() => {
                let lines: Vec<&str> = (0..rng.below(5)).map(|_| rng.pick(LINES)).collect();
                format!("{}\n{}", rng.pick(HEADERS), lines.join("\n"))
            }
            2 => format!("'{}'", rng.run(6, QUOTED)),
            3 => format!("\"{}\"", rng.run(6, QUOTED)),
            _ => rng.run(6, PLAIN),
        };
        let tail = rng.pick(&["", "\n", "\n", "\nz: 1\n", " # c\n"]);
        let source = format!(
            "{head}{}{close}{tail}",
            text.replace('\n', &format!("\n{pad}"))
        );
        let source = match rng.below(6) {
            0 => source.replace('\n', "\r\n"),
            1 => source.replace('\n', "\r"),
            _ => source,
        };
        let Some(ours) = loaded(&source) else {
            continue;
        };
        files += 1;
        let theirs = scanned(&source);
        assert_eq!(ours.len(), theirs.len(), "{source:?}");
        let count = theirs.len();
        for (at, (ours, theirs)) in ours.iter().zip(&theirs).enumerate() {
            if ours == theirs {
                same += 1;
                continue;
            }
            // The last scalar; as a key (`? |`), the value it lacks is after it.
            assert!(at + 2 >= count, "{source:?} {at} {ours:?} {theirs:?}");
            assert!(!source.ends_with(['\n', '\r']), "{source:?}");
            assert_eq!(&format!("{ours}\n"), theirs, "{source:?}");
            open += 1;
        }
    }
    assert!(
        files > 40_000 && same > 80_000 && open > 1_000,
        "{files} {same} {open}"
    );
}

/// The files whose value changed when the loader took it from the reader (#4757).
#[test]
fn a_last_line_of_blanks_adds_no_line_break() {
    for (source, value) in [
        // 6.4, 8.1.1.2: blanks with no line break after them are no empty line, so `+` keeps none.
        ("q: |+\n ", ""),
        ("q: >+\n ", ""),
        ("q: |+\n  a\n  ", "a\n"),
        ("q: >+\n  a\n\n  ", "a\n\n"),
        ("q: |+\r\n  a\r\n  ", "a\n"),
        // 8.1.1.2: blanks past the indentation are text, and no line break ends them.
        ("q: |\t\n    \t", "\t"),
        ("q: |\n  a\n    ", "a\n  "),
        ("q: >\n  a\n    ", "a\n  "),
        // With the line break, they have it.
        ("q: |+\n \n", "\n"),
        ("q: |+\n  a\n  \n", "a\n\n"),
        ("q: |\n  a\n    \n", "a\n  \n"),
        // As before (#1659): text with no line break after it has none.
        ("q: |\n  a", "a"),
        ("q: |+\n  a", "a"),
        ("q: >\n  a\n  b", "a b"),
        ("q: |\n  a\n ", "a\n"),
    ] {
        assert_eq!(q(source), value, "{source:?}");
    }
}

/// 6.6, 7.3.3: a comment ends a plain scalar, so more text after it is an error. saphyr says so
/// unless a tab starts the comment's line, which it read as an empty line.
#[test]
fn a_comment_inside_a_plain_scalar_is_refused_after_a_tab_too() {
    for source in [
        "q: a\n\t#x\n  b\n",
        "q: a\n\t #x\n  b\n",
        "q: a\r\n\t#x\r\n  b\r\n",
    ] {
        let error = node::load(source).unwrap_err();
        assert_eq!(
            error.problem, "a comment cannot stand between the lines of a plain scalar",
            "{source:?}"
        );
        assert_eq!(error.mark.unwrap().line(), 1, "{source:?}");
    }
    assert!(node::load("q: a\n  # x\n  b\n").is_err());
    // A comment after the scalar, or a `#` no blank stands before, is none of it.
    assert_eq!(q("q: a\n\t#x\n"), "a");
    assert_eq!(q("q: a\n  b#x\n"), "a b#x");
}

/// A value nothing is written for ends where it starts, not at the token after it.
#[test]
fn an_absent_value_takes_no_text() {
    for source in ["q: [ ? ,]\n", "q: {a: , b: 1}\n", "q:\n", "q: {a, b: 1}\n"] {
        let document = node::load(source).unwrap();
        let mut nodes = vec![document.root_node().unwrap()];
        let mut absent = 0;
        while let Some(node) = nodes.pop() {
            match node.value() {
                Value::Seq(items) => nodes.extend(items.iter()),
                Value::Map(entries) => {
                    nodes.extend(entries.iter().flat_map(|entry| [entry.key, entry.value]));
                }
                Value::Null => {
                    assert_eq!(node.start().index(), node.end().index(), "{source:?}");
                    absent += 1;
                }
                _ => {}
            }
        }
        assert!(absent > 0, "{source:?}");
    }
}

/// 8.1.1.1: an indentation indicator counts from the collection that holds the scalar, also in a
/// sequence written at its key's own column, and for an alias from its anchor's.
#[test]
fn an_indentation_indicator_counts_from_the_holder() {
    let first = |source: &str| loaded(source).unwrap().pop().unwrap();
    for (source, value) in [
        ("q: |1\n  a\n", " a\n"),
        ("p:\n  q: |1\n    a\n", " a\n"),
        ("s:\n- |1\n  a\n", " a\n"),
        ("s:\n- q: |1\n    a\n", " a\n"),
        ("s:\n  - |1\n    a\n", " a\n"),
        ("s:\n- - |1\n    a\n", " a\n"),
        ("s:\n  &x\n  q: |1\n    a\n", " a\n"),
        ("s: !!seq\n- |1\n  a\n", " a\n"),
        ("--- |1\n  a\n", " a\n"),
    ] {
        assert_eq!(first(source), value, "{source:?}");
    }
    let source = "x:\n    y: &a |1\n       a\nq: *a\n";
    let document = node::load(source).unwrap();
    let alias = document.root_node().unwrap().get("q").unwrap();
    assert_eq!(alias.form(), Form::Block(Some(4)));
    assert_eq!(alias.as_str(), Some("  a\n"));
}

/// What a scalar says does not depend on how it is asked for: `read` with its map, or
/// `read_text`; and neither takes a range that is not one.
#[test]
fn both_ways_to_ask_say_the_same() {
    let flow = |source: &str| {
        let whole = read(source, 0, source.len(), Form::Flow).map(|text| text.into_text());
        assert_eq!(
            whole,
            read_text(source, 0, source.len(), Form::Flow),
            "{source:?}"
        );
        whole
    };
    for (source, value) in [
        ("", Some("")),
        ("a b", Some("a b")),
        ("a#b", Some("a#b")),
        ("a\n\n b", Some("a\nb")),
        ("a\r\r\n b", Some("a\nb")),
        ("'it''s'", Some("it's")),
        ("''", Some("")),
        ("'a\r b'", Some("a b")),
        ("\"a \\\n  b\"", Some("a b")),
        ("\"\\u00e9\\t\"", Some("é\t")),
        // Not scalars.
        ("a #b", None),
        ("'a", None),
        ("\"a", None),
        ("\"\\q\"", None),
        ("\"\\x4\"", None),
        ("\"\\x+1\"", None),
        ("\"\\ud83d\"", None),
        ("\"\\U00110000\"", None),
    ] {
        assert_eq!(flow(source).as_deref(), value, "{source:?}");
    }
    assert!(read("é", 1, 2, Form::Flow).is_none());
    assert!(read_text("é", 1, 2, Form::Flow).is_none());
    assert!(read_text("ab", 1, 3, Form::Flow).is_none());
    assert!(read_text("ab", 2, 1, Form::Flow).is_none());
    let block = |source: &str| read_text(source, 0, source.len(), Form::Block(None));
    // 8.1.1: each indicator once, in either order, and a comment only after a blank.
    assert_eq!(block("|2-\n   a\n").as_deref(), Some(" a"));
    assert_eq!(block(">-2 # c\n  a\n  b\n").as_deref(), Some("a b"));
    for header in [
        "|0\n a\n",
        "|--\n a\n",
        "|12\n a\n",
        "|#c\n a\n",
        "| a\n a\n",
    ] {
        assert_eq!(block(header), None, "{header:?}");
    }
}

/// Every scalar of a file that loads reads back from its marks and its form.
#[test]
fn a_node_says_how_it_reads_back() {
    let source = "é:\n- >1\n   a\n   b\n- 'x\n  y'\n- [\"\\t\", |a, z]\nk: &a |+\n  t\n\n";
    let document = node::load(source).unwrap();
    let offsets = CharOffsets::new(source);
    let mut nodes = vec![document.root_node().unwrap()];
    let mut read_back = 0;
    while let Some(node) = nodes.pop() {
        match node.value() {
            Value::Seq(items) => nodes.extend(items.iter()),
            Value::Map(entries) => {
                nodes.extend(entries.iter().flat_map(|entry| [entry.key, entry.value]));
            }
            Value::Str(text) => {
                let end = offsets.byte(node.end().index());
                let at = node::value_start(source, offsets.byte(node.start().index()), end);
                assert_eq!(
                    read_text(source, at, end, node.form()).as_deref(),
                    Some(text)
                );
                read_back += 1;
            }
            _ => {}
        }
    }
    assert_eq!(read_back, 8);
}
