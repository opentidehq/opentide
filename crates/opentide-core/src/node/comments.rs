//! The comments of a YAML document, and the lines each one is about.
//!
//! A tree holds no comments: the parser drops them. They are read here from the text between the
//! scalars, so a `#` in a quoted or a block scalar is text, as the parser reads it.

use vstd::prelude::*;

use super::offsets::{CharOffsets, block_text, scalar_end, value_start};
#[cfg(verus_keep_ghost)]
use super::offsets::{is_line_break, is_space};
use super::{Document, Form};
use crate::tree::{Node, Value};

/// A comment of a document.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct Comment<'a> {
    /// Its text, from its `#` to the end of its line.
    pub text: &'a str,
    /// Its line, from 1.
    pub line: usize,
    /// The column of its `#`, from 1, in characters.
    pub column: usize,
    /// Whether nothing else is on its line.
    pub alone: bool,
    /// The first line it is about: its own, or for a comment alone on its line the next one that
    /// is neither blank nor a comment.
    pub first: usize,
    /// The last line it is about: `first`, or the last line of the block scalar whose key or
    /// header (`|`, `>-`) is on that line.
    pub last: usize,
}

/// Where the scalars of a document are, in bytes.
struct Scalars {
    /// The text of each, in order, none empty.
    spans: Vec<(usize, usize)>,
    /// Each block scalar.
    blocks: Vec<Block>,
    /// The spans that are no block's.
    flow: Vec<(usize, usize)>,
}

/// Where a block scalar is, in bytes.
struct Block {
    /// The key that holds it, or its header in a list.
    from: usize,
    /// Its header.
    header: usize,
    /// The end of its text.
    to: usize,
}

/// The comments of `bytes`, whose scalars are at `scalars`: each from its `#` to the end of its
/// line.
///
/// Proved: every one starts with a `#` that is in no scalar and follows a blank, a line break or
/// nothing, and ends at the first line break after it; and every such `#` is in one.
#[verus_spec(r =>
    requires
        forall|k: int| 0 <= k < scalars@.len() ==> (#[trigger] scalars@[k]).0 < scalars@[k].1,
        forall|k: int| 0 <= k < scalars@.len() ==> (#[trigger] scalars@[k]).1 <= bytes@.len(),
        forall|j: int, k: int| 0 <= j < k < scalars@.len()
            ==> (#[trigger] scalars@[j]).1 <= (#[trigger] scalars@[k]).0,
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_comment(bytes@, scalars@, #[trigger] r@[i]),
        forall|p: int| opens(bytes@, scalars@, p) ==> #[trigger] held(r@, p),
)]
fn between(bytes: &[u8], scalars: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut found: Vec<(usize, usize)> = Vec::new();
    let mut at: usize = 0;
    let mut next: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes@.len(),
            next <= scalars@.len(),
            forall|k: int| 0 <= k < scalars@.len() ==> (#[trigger] scalars@[k]).0 < scalars@[k].1,
            forall|k: int| 0 <= k < scalars@.len() ==> (#[trigger] scalars@[k]).1 <= bytes@.len(),
            forall|j: int, k: int| 0 <= j < k < scalars@.len()
                ==> (#[trigger] scalars@[j]).1 <= (#[trigger] scalars@[k]).0,
            forall|k: int| 0 <= k < next ==> (#[trigger] scalars@[k]).1 <= at,
            forall|i: int| 0 <= i < found@.len()
                ==> is_comment(bytes@, scalars@, #[trigger] found@[i]),
            forall|p: int| p < at && opens(bytes@, scalars@, p) ==> #[trigger] held(found@, p),
        decreases bytes@.len() - at, scalars@.len() - next,
    ))]
    while at < bytes.len() {
        if next < scalars.len() && scalars[next].0 <= at {
            let end = scalars[next].1;
            proof! {
                assert forall|p: int| p < end && opens(bytes@, scalars@, p)
                    implies #[trigger] held(found@, p) by {
                    if at <= p { assert(inside(scalars@[next as int], p)); }
                }
            }
            if end > at {
                at = end;
            }
            next += 1;
            continue;
        }
        let opening =
            bytes[at] == b'#' && (at == 0 || matches!(bytes[at - 1], b' ' | b'\t' | b'\r' | b'\n'));
        if !opening {
            proof! {
                assert(!opens(bytes@, scalars@, at as int));
            }
            at += 1;
            continue;
        }
        let from = at;
        at += 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from < at <= bytes@.len(),
                bytes@[from as int] == b'#',
                forall|k: int| from <= k < at ==> !is_line_break(#[trigger] bytes@[k]),
            decreases bytes@.len() - at,
        ))]
        while at < bytes.len() && !matches!(bytes[at], b'\r' | b'\n') {
            at += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < scalars@.len()
                implies !inside(#[trigger] scalars@[k], from as int) by {
                if next < k { assert(scalars@[next as int].1 <= scalars@[k].0); }
            }
            assert(is_comment(bytes@, scalars@, (from, at)));
        }
        proof_decl! { let ghost before = found@; }
        found.push((from, at));
        proof! {
            assert forall|p: int| p < at && opens(bytes@, scalars@, p)
                implies #[trigger] held(found@, p) by {
                if p < from {
                    assert(held(before, p));
                    let i = choose|i: int| 0 <= i < before.len() && inside(#[trigger] before[i], p);
                    assert(found@[i] == before[i]);
                } else {
                    assert(inside(found@[before.len() as int], p));
                }
            }
        }
    }
    found
}

// The contract of `between`. Ghost only, erased from a normal build.
verus! {

/// Whether byte `p` is in `span`.
spec fn inside(span: (usize, usize), p: int) -> bool {
    span.0 <= p < span.1
}

/// Whether a comment starts at byte `p`, unless `p` is in one already.
spec fn opens(b: Seq<u8>, scalars: Seq<(usize, usize)>, p: int) -> bool {
    &&& 0 <= p < b.len()
    &&& b[p] == b'#'
    &&& p == 0 || is_space(b[p - 1])
    &&& forall|k: int| 0 <= k < scalars.len() ==> !inside(#[trigger] scalars[k], p)
}

/// Whether `c` is a comment, whole.
spec fn is_comment(b: Seq<u8>, scalars: Seq<(usize, usize)>, c: (usize, usize)) -> bool {
    &&& c.0 < c.1 <= b.len()
    &&& opens(b, scalars, c.0 as int)
    &&& forall|k: int| c.0 <= k < c.1 ==> !is_line_break(#[trigger] b[k])
    &&& c.1 == b.len() || is_line_break(b[c.1 as int])
}

/// Whether byte `p` is in one of `comments`.
spec fn held(comments: Seq<(usize, usize)>, p: int) -> bool {
    exists|i: int| 0 <= i < comments.len() && inside(#[trigger] comments[i], p)
}

} // verus!

impl Document {
    /// The document's comments, in order.
    // unproved(pending #5427)
    #[must_use]
    pub fn comments(&self) -> Vec<Comment<'_>> {
        let source = self.source();
        let lines = &self.tree.lines;
        let scalars = self.scalars();
        between(source.as_bytes(), &scalars.spans)
            .into_iter()
            .filter_map(|(from, to)| {
                let at = self.line_at(from);
                let (start, _) = *lines.get(at)?;
                let before = source.get(start..from)?;
                let alone = is_blank(before);
                let about = |&line: &usize| {
                    let text = self.line_text(line).trim_start_matches([' ', '\t']);
                    !text.is_empty() && !text.starts_with('#')
                };
                let first = if alone {
                    (at + 1..lines.len()).find(about).unwrap_or(at)
                } else {
                    at
                };
                let last = scalars
                    .blocks
                    .iter()
                    .find(|block| {
                        self.line_at(block.from) <= first && first <= self.line_at(block.header)
                    })
                    .map_or(first, |block| self.line_at(block.to.saturating_sub(1)));
                Some(Comment {
                    text: source.get(from..to)?,
                    line: at + 1,
                    column: before.chars().count() + 1,
                    alone,
                    first: first + 1,
                    last: last + 1,
                })
            })
            .collect()
    }

    /// The line (from 1) at whose end a comment about `line` can stand: `line` itself, or the
    /// line of the header of the block scalar that `line` is text of. `None` where YAML takes no
    /// comment, before the last line of a quoted or a plain scalar, and for a blank line, where it
    /// could be read as the last text of a block scalar above.
    // unproved(pending #5427)
    #[must_use]
    pub fn comment_line(&self, line: usize) -> Option<usize> {
        let at = line.checked_sub(1)?;
        let (_, end) = *self.tree.lines.get(at)?;
        let scalars = self.scalars();
        if let Some(block) = scalars.blocks.iter().find(|block| {
            self.line_at(block.header) < at && at <= self.line_at(block.to.saturating_sub(1))
        }) {
            return Some(self.line_at(block.header) + 1);
        }
        let open = scalars
            .flow
            .iter()
            .any(|(from, to)| *from < end && end < *to);
        (!open && !is_blank(self.line_text(at))).then_some(line)
    }

    /// Line `at`, from 0, without its break.
    // unproved(no-decision): one look-up in the line table
    fn line_text(&self, at: usize) -> &str {
        let range = self.tree.lines.get(at).map(|(from, to)| *from..*to);
        range
            .and_then(|range| self.source().get(range))
            .unwrap_or_default()
            .trim_end_matches(['\r', '\n'])
    }

    /// The line, from 0, that byte `at` is on.
    // unproved(no-decision): one look-up in the line table, whose order `split_lines` proves
    fn line_at(&self, at: usize) -> usize {
        let after = self.tree.lines.partition_point(|(from, _)| *from <= at);
        after.saturating_sub(1)
    }

    // unproved(library): the marks are saphyr-parser's, each read by a proved function
    // (`value_start`, `scalar_end`, `block_text`)
    fn scalars(&self) -> Scalars {
        let source = self.source();
        let offsets = CharOffsets::new(source);
        let mut found = Scalars {
            spans: Vec::new(),
            blocks: Vec::new(),
            flow: Vec::new(),
        };
        let mut seen = std::collections::HashSet::new();
        // Each node, with the key that holds it.
        let mut open: Vec<_> = self
            .root_node()
            .map(|root| (root, None))
            .into_iter()
            .collect();
        while let Some((node, key)) = open.pop() {
            // An alias is its anchor's node, met again.
            if !seen.insert(node.id()) {
                continue;
            }
            match node.value() {
                Value::Seq(items) => open.extend(items.iter().map(|item| (item, None))),
                Value::Map(entries) => {
                    open.extend(
                        entries
                            .iter()
                            .flat_map(|entry| [(entry.key, None), (entry.value, Some(entry.key))]),
                    );
                }
                _ => {
                    let end = offsets.byte(node.end().index());
                    let start = value_start(source, offsets.byte(node.start().index()), end);
                    if node.form() == Form::Flow {
                        let end = scalar_end(source, start, end);
                        if start < end {
                            found.flow.push((start, end));
                        }
                    } else if let Some((from, to)) = block_text(source, start, end) {
                        found.blocks.push(Block {
                            from: key
                                .map_or(start, |key: Node<'_>| offsets.byte(key.start().index())),
                            header: start,
                            to,
                        });
                        found.spans.push((from, to));
                    }
                }
            }
        }
        found.spans.extend(&found.flow);
        found.spans.sort_unstable();
        found
    }
}

/// Whether `text` has nothing but blanks.
fn is_blank(text: &str) -> bool {
    text.trim_start_matches([' ', '\t']).is_empty()
}

#[cfg(test)]
mod tests {
    use super::super::load;

    /// Each comment: its text, line, column, whether it is alone, and the lines it is about.
    fn read(text: &str) -> Vec<(String, usize, usize, bool, usize, usize)> {
        load(text)
            .unwrap()
            .comments()
            .into_iter()
            .map(|c| {
                (
                    c.text.to_owned(),
                    c.line,
                    c.column,
                    c.alone,
                    c.first,
                    c.last,
                )
            })
            .collect()
    }

    fn texts(text: &str) -> Vec<String> {
        read(text).into_iter().map(|c| c.0).collect()
    }

    #[test]
    fn a_comment_is_about_its_line_or_the_next() {
        let found = read(
            "# top\n\n# again\nname: é😀 # end \n\t# last\r\nlist:   # items\r\n  - a#b\t# one\r\n\r\n# nothing\n",
        );
        let own = |text: &str, line, column| (text.to_owned(), line, column, false, line, line);
        assert_eq!(
            found,
            [
                ("# top".to_owned(), 1, 1, true, 4, 4),
                ("# again".to_owned(), 3, 1, true, 4, 4),
                own("# end ", 4, 10),
                ("# last".to_owned(), 5, 2, true, 6, 6),
                own("# items", 6, 9),
                own("# one", 7, 9),
                ("# nothing".to_owned(), 9, 1, true, 9, 9),
            ]
        );
    }

    #[test]
    fn a_comment_on_a_blocks_header_is_about_the_whole_text() {
        for header in ["|", ">-", "|2", "&x |", "!!str >"] {
            let text = format!(
                "a: 1 # a\nquery: {header} # why\n  one # text\n\n  # text\n  two\n\n# after\nb: 2\n"
            );
            let found = read(&text);
            let lines: Vec<(&str, usize, usize)> =
                found.iter().map(|c| (c.0.as_str(), c.4, c.5)).collect();
            assert_eq!(
                lines,
                [("# a", 1, 1), ("# why", 2, 6), ("# after", 9, 9)],
                "{header}"
            );
        }
        // On the key with the header below it, which YAML takes, and between the two.
        let found = read("a: 1\nq: # key\n  # between\n  !!str |\n  one\n  two\nb: 2 # b\n");
        let lines: Vec<(usize, usize)> = found.iter().map(|c| (c.4, c.5)).collect();
        assert_eq!(lines, [(2, 6), (4, 6), (7, 7)]);
        // Above the key, in a list, and on a block without text.
        let found = read("# why\nq: |\n  one\n  two\nl:\n  - | # item\n    x\nz: | # none\n");
        let lines: Vec<(usize, usize)> = found.iter().map(|c| (c.4, c.5)).collect();
        assert_eq!(lines, [(2, 4), (6, 7), (8, 8)]);
    }

    #[test]
    fn a_sign_in_a_scalar_is_text() {
        assert_eq!(texts("a: \"x # y\" # z\n"), ["# z"]);
        assert_eq!(texts("a: 'x # y\n  # w' # z\n"), ["# z"]);
        assert_eq!(texts("\"k # j\": 'it''s # y'\n"), Vec::<String>::new());
        assert_eq!(texts("a: x#y\nb: &n#m c # z\n"), ["# z"]);
        assert_eq!(texts("a: &s |\n  x # y\nb: *s # z\nc: *s\n"), ["# z"]);
        assert_eq!(
            texts("a: [x, # one\n  y] # two\nb: # three\n"),
            ["# one", "# two", "# three"]
        );
        assert_eq!(
            texts("a: !!str # one\n  # two\n  x\nb: '' # three\n"),
            ["# one", "# two", "# three"]
        );
        assert_eq!(texts("# only\n"), ["# only"]);
        assert_eq!(texts(""), Vec::<String>::new());
    }

    #[test]
    fn a_comment_about_a_line_stands_at_its_end_or_on_the_blocks_header() {
        let text = "a: 1\nq: |\n  one\n\n  two\n\nb: 'x\n  y\n  z'\nc: p\n  q\n";
        let document = load(text).unwrap();
        let places: Vec<Option<usize>> = (0..=13).map(|line| document.comment_line(line)).collect();
        assert_eq!(
            places,
            [
                None,
                Some(1),
                Some(2),
                Some(2),
                Some(2),
                Some(2),
                None,
                None,
                None,
                Some(9),
                None,
                Some(11),
                None,
                None,
            ]
        );
    }
}
