//! Values quoted in messages: a string as [`quote`] quotes it (double
//! quotes, Rust's escapes), any other value as YAML and JSON write it
//! (`null`, `true`, `1.5`), lists and tables bracketed.

use crate::from_node::Visits;
use crate::tree::{Node, Value};

pub use crate::vocab::quote;

/// A node as a message shows the value it holds: a string quoted, a scalar
/// as YAML writes it, a list `[a, b]` and a table `{k: v}`.
///
/// The walk enters each node through [`Visits`], with the tree's
/// [`Node::expansion_bound`] as its budget (#2625): at least every node it
/// meets, so nothing a loader made is cut short; a tree past it is written up
/// to the budget, with `...` where the walk stopped.
pub fn node(node: Node<'_>) -> String {
    within(node, &mut Visits::for_node(node))
}

/// [`node`], entering at most `visits`' limit of nodes.
fn within(node: Node<'_>, visits: &mut Visits) -> String {
    let mut out = String::new();
    write(node, visits, &mut out);
    out
}

/// Writes `node` into `out`; `false` once the budget is spent (`...` is
/// written where the walk stopped), so the caller enters no further sibling.
fn write(node: Node<'_>, visits: &mut Visits, out: &mut String) -> bool {
    if !visits.enter() {
        out.push_str("...");
        return false;
    }
    match node.value() {
        Value::Str(text) | Value::Datetime(text) => out.push_str(&quote(text)),
        Value::Seq(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                if !write(item, visits, out) {
                    out.push(']');
                    return false;
                }
            }
            out.push(']');
        }
        Value::Map(entries) => {
            out.push('{');
            for (index, entry) in entries.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                let whole = write(entry.key, visits, out) && {
                    out.push_str(": ");
                    write(entry.value, visits, out)
                };
                if !whole {
                    out.push('}');
                    return false;
                }
            }
            out.push('}');
        }
        _ => out.push_str(&node.to_string()),
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;

    #[test]
    fn strings_are_quoted_with_rusts_escapes() {
        assert_eq!(quote("abc"), "\"abc\"");
        assert_eq!(quote("it's"), "\"it's\"");
        assert_eq!(quote("a\\b\nc\u{1}"), "\"a\\\\b\\nc\\u{1}\"");
        assert_eq!(quote("é\u{200b}"), "\"é\\u{200b}\"");
    }

    #[test]
    fn values_are_written_as_yaml_writes_them() {
        let doc = parse("a = [1, 1.5, true, \"x\", {k = false}]\nb = 2.0\n").unwrap();
        assert_eq!(
            node(doc.node().get("a").unwrap()),
            "[1, 1.5, true, \"x\", {\"k\": false}]"
        );
        assert_eq!(node(doc.node().get("b").unwrap()), "2.0");
    }

    #[test]
    fn a_walk_past_its_budget_stops_at_the_budget() {
        let doc = parse("a = [[1, 2], [3, 4], 5]\n").unwrap();
        let a = doc.node().get("a").unwrap();
        let mut visits = Visits::new(4);
        assert_eq!(within(a, &mut visits), "[[1, 2], ...]");
        assert_eq!(visits.entered_count(), 4);
        // An alias tree written in a few lines that expands past the budget
        // enters the budget's nodes and no more.
        let bomb = crate::node::load(
            "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
             b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
             c: [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]\n",
        )
        .unwrap();
        let c = bomb.root_node().unwrap().get("c").unwrap();
        let mut visits = Visits::new(50);
        let shown = within(c, &mut visits);
        assert_eq!(visits.entered_count(), 50);
        // `c`, one `b` and five `a`s, then the 43 strings they reach first.
        assert_eq!(shown.matches('x').count(), 50 - 7);
        assert!(shown.ends_with("...]]]"), "{shown}");
        // Within the tree's own bound, the whole tree is written.
        assert_eq!(node(c).matches('x').count(), 1000);
    }
}
