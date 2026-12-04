//! The merge of configuration layers ([`merge_layers`]): a table
//! merges into a table key by key, and every other value (a scalar, an array,
//! an array of tables) replaces what was there. A key new to the table is
//! added after the others, a replaced key keeps its place.

use serde_json::{Map, Value as Json};

use crate::from_node::Visits;
use crate::tree::{Builder, Node, NodeRef, Value};

/// An empty table.
#[must_use]
pub fn empty() -> NodeRef {
    let mut builder = Builder::new();
    builder.map().end();
    finish(builder)
}

/// The tree a merge built. The merge drives the builder as a tree, so it does
/// not fail; were it to, the result is an empty table, never a panic.
fn finish(builder: Builder) -> NodeRef {
    builder.finish().unwrap_or_else(|_| {
        let mut builder = Builder::new();
        builder.map().end();
        builder
            .finish()
            .unwrap_or_else(|_| NodeRef::null_at(crate::node::Mark::default()))
    })
}

/// Merges `layers` in order onto an empty table, in one pass: a key that
/// several layers hold is merged recursively, a key one layer holds is that
/// layer's subtree, shared. When a layer is not a table, it replaces what
/// the layers before it gave, and the tables after it merge onto it.
///
/// The result keeps the positions a merge in place would: a table that
/// merges others sits where the first of them does (the empty table at
/// [`crate::node::Mark::default`] at the top), a key keeps the node of the
/// first layer that holds it, and everything else is the layer's own node.
pub fn merge_layers<'a>(layers: impl IntoIterator<Item = Node<'a>>) -> NodeRef {
    let layers: Vec<Node<'a>> = layers.into_iter().collect();
    let mut builder = Builder::new();
    let Some(run) = run_of_tables(&layers) else {
        if let Some(last) = layers.last() {
            builder.graft(*last);
        }
        return finish(builder);
    };
    let start = run.first().copied();
    match start {
        // A layer that is not a table came before the run: the run's first
        // table is the base, every key of it kept.
        Some(first) if run.len() < layers.len() => merge_tables(&mut builder, first, &run[1..]),
        // The empty table is the base.
        _ => {
            builder.at(crate::node::Mark::default()).map();
            merge_entries(&mut builder, None, run);
            builder.at(crate::node::Mark::default()).end();
        }
    }
    finish(builder)
}

/// The tables after the last value that is not one, or `None` when the last
/// value is not a table.
fn run_of_tables<'a, 'n>(values: &'a [Node<'n>]) -> Option<&'a [Node<'n>]> {
    if values.last().is_some_and(|last| !is_table(*last)) {
        return None;
    }
    let first = values
        .iter()
        .rposition(|value| !is_table(*value))
        .map_or(0, |index| index + 1);
    values.get(first..)
}

fn is_table(node: Node<'_>) -> bool {
    matches!(node.value(), Value::Map(_))
}

/// Merges the values one key holds in several layers, in order.
fn merge_values(builder: &mut Builder, values: &[Node<'_>]) {
    match run_of_tables(values) {
        Some([first, rest @ ..]) if !rest.is_empty() => merge_tables(builder, *first, rest),
        _ => {
            if let Some(last) = values.last() {
                builder.graft(*last);
            }
        }
    }
}

/// `base`, a table, with `rest` merged onto it: at `base`'s positions.
fn merge_tables(builder: &mut Builder, base: Node<'_>, rest: &[Node<'_>]) {
    builder.at(base.start()).map();
    merge_entries(builder, Some(base), rest);
    builder.at(base.end()).end();
}

/// The entries of `base` (every one of them), then the string-keyed entries
/// of `rest`, merged key by key.
fn merge_entries<'n>(builder: &mut Builder, base: Option<Node<'n>>, rest: &[Node<'n>]) {
    // The keys in order of first appearance: the key's node, the name a later
    // layer matches it by, and every value it holds.
    let mut keys: Vec<(Node<'n>, Option<&'n str>, Vec<Node<'n>>)> = Vec::new();
    if let Some(entries) = base.and_then(Node::entries) {
        for entry in entries {
            keys.push((entry.key, entry.key.as_str(), vec![entry.value]));
        }
    }
    for entries in rest.iter().filter_map(|layer| layer.entries()) {
        for entry in entries {
            let Some(name) = entry.key.as_str() else {
                continue;
            };
            match keys.iter_mut().find(|(_, seen, _)| *seen == Some(name)) {
                Some((_, _, values)) => values.push(entry.value),
                None => keys.push((entry.key, Some(name), vec![entry.value])),
            }
        }
    }
    for (key, _, values) in keys {
        builder.graft(key);
        merge_values(builder, &values);
    }
}

/// The value of `key` in a table node, if it is one.
pub fn get<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    node.get(key)
}

/// The tree as JSON: tables as objects, arrays as arrays, a date or time as
/// its TOML text, and a float that JSON cannot hold (`inf`, `-inf`, `nan`) as
/// that word.
///
/// The walk enters each node through [`Visits`], with the tree's
/// [`Node::expansion_bound`] as its budget (#2625): at least every node it
/// meets, so nothing a loader made is cut short; a tree past it is written up
/// to the budget, `null` where the walk stopped and its collections ended
/// there.
pub fn to_json(node: Node<'_>) -> Json {
    within(node, &mut Visits::for_node(node)).0
}

/// [`to_json`], entering at most `visits`' limit of nodes; `false` with the
/// JSON once the budget is spent, so the caller enters no further sibling.
fn within(node: Node<'_>, visits: &mut Visits) -> (Json, bool) {
    if !visits.enter() {
        return (Json::Null, false);
    }
    let json = match node.value() {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(flag),
        Value::Int(integer) => Json::from(integer),
        Value::Float(float) => serde_json::Number::from_f64(float).map_or_else(
            || {
                Json::String(
                    if float.is_nan() {
                        "nan"
                    } else if float > 0.0 {
                        "inf"
                    } else {
                        "-inf"
                    }
                    .to_owned(),
                )
            },
            Json::Number,
        ),
        Value::Str(text) | Value::Datetime(text) => Json::String(text.to_owned()),
        Value::Seq(items) => {
            let mut array = Vec::with_capacity(items.len());
            for item in items {
                let (json, whole) = within(item, visits);
                array.push(json);
                if !whole {
                    return (Json::Array(array), false);
                }
            }
            Json::Array(array)
        }
        Value::Map(entries) => {
            let mut map = Map::new();
            for entry in entries {
                // The key is written as its text, not walked: it is entered as one node.
                if !visits.enter() {
                    return (Json::Object(map), false);
                }
                let (json, whole) = within(entry.value, visits);
                map.insert(entry.key.to_string(), json);
                if !whole {
                    return (Json::Object(map), false);
                }
            }
            Json::Object(map)
        }
    };
    (json, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;
    use crate::node::Mark;

    #[test]
    fn a_walk_past_its_budget_stops_at_the_budget() {
        let bomb = crate::node::load(
            "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
             b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
             c: {k: [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]}\n",
        )
        .unwrap();
        let c = bomb.root_node().unwrap().get("c").unwrap();
        let mut visits = Visits::new(50);
        let (json, whole) = within(c, &mut visits);
        assert!(!whole);
        assert_eq!(visits.entered_count(), 50);
        // `c`, its key, the list, one `b` and five `a`s, then the 41 strings
        // they reach first, and `null` where the walk stopped.
        let text = json.to_string();
        assert_eq!(text.matches('x').count(), 50 - 9);
        assert!(text.ends_with("\"x\",null]]]}"), "{text}");
        // Within the tree's own bound, the whole tree is written.
        assert_eq!(to_json(c).to_string().matches('x').count(), 1000);
    }

    #[test]
    fn tables_merge_and_everything_else_replaces() {
        let base = parse("a = 1\nlist = [1, 2]\n[t]\nx = 1\ny = 2\n").unwrap();
        let over = parse("list = [3]\nb = 2\n[t]\ny = 3\nz = 4\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]);
        assert_eq!(
            to_json(merged.node()),
            serde_json::json!({"a": 1, "list": [3], "b": 2, "t": {"x": 1, "y": 3, "z": 4}})
        );
        let Value::Map(entries) = merged.node().value() else {
            panic!("a table");
        };
        let keys: Vec<_> = entries.iter().map(|e| e.key.to_string()).collect();
        assert_eq!(keys, ["a", "list", "t", "b"]);
    }

    #[test]
    fn a_table_replaces_a_scalar_and_a_scalar_replaces_a_table() {
        let base = parse("a = 1\n[b]\nx = 1\n").unwrap();
        let over = parse("b = 2\n[a]\ny = 1\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]);
        assert_eq!(
            to_json(merged.node()),
            serde_json::json!({"a": {"y": 1}, "b": 2})
        );
    }

    /// The positions are those of a merge in place: the top table at the
    /// default mark, a merged table where its first layer has it, a key of
    /// its first layer, and a replaced value at its own layer's place. A
    /// node is equal to its layer's, positions included (a graft copies it).
    #[test]
    fn the_merge_keeps_the_first_layers_positions() {
        let base = parse("a = 1\n[t]\nx = 1\n").unwrap();
        let over = parse("\n\na = 2\n[t]\ny = 2\n[u]\nz = 3\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]);
        let root = merged.node();
        assert_eq!(
            (root.start(), root.end()),
            (Mark::default(), Mark::default())
        );
        let (base, over) = (base.node(), over.node());
        fn entry<'n>(node: Node<'n>, key: &str) -> crate::tree::Entry<'n> {
            node.entry(key).unwrap()
        }
        assert_eq!(entry(root, "a").key, entry(base, "a").key);
        assert_eq!(entry(root, "a").value, entry(over, "a").value);
        let t = entry(root, "t").value;
        assert_eq!(
            (t.start(), t.end()),
            (base.get("t").unwrap().start(), base.get("t").unwrap().end())
        );
        assert!(!t.is_same(base.get("t").unwrap()));
        assert_eq!(entry(root, "u").value, entry(over, "u").value);
        assert_eq!(
            entry(t, "y").value,
            over.get("t").unwrap().get("y").unwrap()
        );
    }

    /// A layer that is not a table replaces the layers before it, and the
    /// tables after it merge onto it from its own first table.
    #[test]
    fn a_layer_that_is_not_a_table_starts_again() {
        let one = parse("a = 1\n").unwrap();
        let two = parse("b = 2\n").unwrap();
        let three = parse("c = 3\n").unwrap();
        let scalar = two.node().get("b").unwrap();
        let merged = merge_layers([one.node(), scalar]);
        assert_eq!(merged.node(), scalar);
        let merged = merge_layers([one.node(), scalar, two.node(), three.node()]);
        assert_eq!(to_json(merged.node()), serde_json::json!({"b": 2, "c": 3}));
        assert_eq!(merged.node().start(), two.node().start());
        assert_eq!(to_json(merge_layers([]).node()), serde_json::json!({}));
        assert_eq!(to_json(empty().node()), serde_json::json!({}));
    }

    #[test]
    fn floats_json_cannot_hold_are_words() {
        let node = parse("a = inf\nb = -inf\nc = nan\nd = 1979-05-27T07:32:00Z\n").unwrap();
        assert_eq!(
            to_json(node.node()),
            serde_json::json!({"a": "inf", "b": "-inf", "c": "nan", "d": "1979-05-27T07:32:00Z"})
        );
    }

    #[test]
    fn get_reads_a_key_of_a_table() {
        // #1614
        let document = parse("a = 1\n[t]\nx = \"y\"\n").unwrap();
        let table = get(document.node(), "t").unwrap();
        assert_eq!(to_json(table), serde_json::json!({"x": "y"}));
        assert_eq!(get(table, "x").and_then(|node| node.as_str()), Some("y"));
        assert!(get(document.node(), "b").is_none());
        assert!(get(get(document.node(), "a").unwrap(), "a").is_none());
    }
}
