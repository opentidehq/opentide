//! The merge of configuration layers ([`merge_layers`]): a table
//! merges into a table key by key, and every other value (a scalar, an array,
//! an array of tables) replaces what was there. A key new to the table is
//! added after the others, a replaced key keeps its place.

use serde_json::{Map, Value as Json};

use vstd::prelude::*;

use crate::from_node::Visits;
use crate::tree::{Builder, Entries, Entry, Node, NodeRef, Value};
verus! {

/// Whether `a` and `b` are the same bytes.
fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// The group of an entry that no group holds: it is left out.
pub const SKIP: usize = usize::MAX;

/// The name of entry `i`, as bytes: `None` for a key that is not a string.
pub open spec fn name_at(names: Seq<Option<&[u8]>>, i: int) -> Option<Seq<u8>> {
    match names[i] {
        Some(name) => Some(name@),
        None => None,
    }
}

/// The first of the `count` groups whose name is `name`: `SKIP` when none is.
/// `lead[g]` is the entry that opens group `g`.
fn find_group(names: &[Option<&[u8]>], lead: &[usize], count: usize, name: &[u8]) -> (r: usize)
    requires
        count <= lead@.len(),
        forall|h: int| 0 <= h < count ==> lead@[h] < names@.len(),
    ensures
        r == SKIP ==> forall|h: int|
            0 <= h < count ==> name_at(names@, lead@[h] as int) != Some(name@),
        r != SKIP ==> r < count && name_at(names@, lead@[r as int] as int) == Some(name@),
        r != SKIP ==> forall|h: int|
            0 <= h < r ==> name_at(names@, lead@[h] as int) != Some(name@),
{
    let mut g = 0;
    while g < count
        invariant
            g <= count,
            count <= lead@.len(),
            forall|h: int| 0 <= h < count ==> lead@[h] < names@.len(),
            forall|h: int| 0 <= h < g ==> name_at(names@, lead@[h] as int) != Some(name@),
        decreases count - g,
    {
        let same = match names[lead[g]] {
            Some(other) => bytes_eq(name, other),
            None => false,
        };
        if same {
            return g;
        }
        g += 1;
    }
    SKIP
}

/// Which key each entry belongs to: the first `base_len` entries are the base
/// table's, every one a key of its own (a duplicate or a key that is not a
/// string too), then the entries of the layers merged onto it; one of those
/// joins the first key with its name, or is a new key, and is left out
/// ([`SKIP`]) when its key is not a string.
///
/// Writes each entry's group into `group_of`, and, for each group in order,
/// the entry that opened it into `lead`; returns the number of groups. Both
/// slices have a place for every entry (the caller's: on the stack for a small
/// table, so that a merge allocates nothing for it).
///
/// Proved (the documented order of a merge: "a key new to the table is added
/// after the others, a replaced key keeps its place"):
///
/// - the groups are in first-appearance order: `lead` is strictly increasing,
///   and an entry's group is opened by it or an entry before it;
/// - every entry of the base opens a group of its own;
/// - an entry after the base without a name is left out, and one with a name
///   joins the first group whose name it is, so its key keeps that group's
///   place; it opens a new group only when no group has its name.
#[verifier::rlimit(200)]
pub fn group_keys(
    names: &[Option<&[u8]>],
    base_len: usize,
    group_of: &mut [usize],
    lead: &mut [usize],
) -> (count: usize)
    requires
        old(group_of)@.len() == names@.len(),
        old(lead)@.len() == names@.len(),
    ensures
        final(group_of)@.len() == names@.len(),
        final(lead)@.len() == names@.len(),
        count <= names@.len(),
        forall|g: int| 0 <= g < count ==> final(lead)@[g] < names@.len(),
        forall|g: int, h: int| 0 <= g < h < count ==> final(lead)@[g] < final(lead)@[h],
        forall|g: int| 0 <= g < count ==> final(group_of)@[final(lead)@[g] as int] == g,
        forall|j: int|
            0 <= j < names@.len() ==> final(group_of)@[j] == SKIP || (final(group_of)@[j] < count
                && final(lead)@[final(group_of)@[j] as int] <= j),
        forall|j: int|
            0 <= j < names@.len() && j < base_len ==> final(group_of)@[j] == j && final(lead)@[j]
                == j,
        forall|j: int|
            base_len <= j < names@.len() && name_at(names@, j) is None ==> final(group_of)@[j]
                == SKIP,
        forall|j: int|
            base_len <= j < names@.len() && name_at(names@, j) is Some ==> final(group_of)@[j]
                != SKIP && name_at(names@, final(lead)@[final(group_of)@[j] as int] as int)
                == name_at(names@, j) && forall|g: int|
                0 <= g < final(group_of)@[j] ==> name_at(names@, final(lead)@[g] as int)
                    != name_at(names@, j),
{
    let n = names.len();
    let mut count: usize = 0;
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == names@.len(),
            group_of@.len() == n,
            lead@.len() == n,
            count <= i,
            i <= base_len ==> count == i,
            forall|g: int| 0 <= g < count ==> lead@[g] < i,
            forall|g: int, h: int| 0 <= g < h < count ==> lead@[g] < lead@[h],
            forall|g: int| 0 <= g < count ==> group_of@[lead@[g] as int] == g,
            forall|j: int|
                0 <= j < i ==> group_of@[j] == SKIP || (group_of@[j] < count && lead@[group_of@[j] as int]
                    <= j),
            forall|j: int| 0 <= j < i && j < base_len ==> group_of@[j] == j && lead@[j] == j,
            forall|j: int|
                base_len <= j < i && name_at(names@, j) is None ==> group_of@[j] == SKIP,
            forall|j: int|
                base_len <= j < i && name_at(names@, j) is Some ==> group_of@[j] != SKIP
                    && group_of@[j] < count && name_at(names@, lead@[group_of@[j] as int] as int)
                    == name_at(names@, j) && forall|g: int|
                    0 <= g < group_of@[j] ==> name_at(names@, lead@[g] as int) != name_at(
                        names@,
                        j,
                    ),
        decreases n - i,
    {
        if i < base_len {
            // a base entry: a key of its own
            lead[count] = i;
            group_of[i] = count;
            count += 1;
        } else {
            match names[i] {
                None => group_of[i] = SKIP,
                Some(name) => {
                    let found = find_group(names, lead, count, name);
                    if found == SKIP {
                        // a name no group has: a new key
                        lead[count] = i;
                        group_of[i] = count;
                        count += 1;
                    } else {
                        group_of[i] = found;
                    }
                },
            }
        }
        i += 1;
    }
    count
}

/// Where the run of tables that ends `table` starts: the layers after the
/// last one that is not a table, or `None` when the last one is not.
/// `table[i]` says whether layer `i` is a table.
///
/// Proved: `None` exactly when the last layer is not a table; `Some(start)` is
/// a run: every layer from `start` is a table, and the one before it is not
/// (none, when it starts at the first layer). A layer that is not a table
/// replaces what the layers before it gave, so this is where a merge starts
/// again, and a table after it merges onto it.
pub fn run_start(table: &[bool]) -> (r: Option<usize>)
    ensures
        (table@.len() > 0 && !table@[table@.len() - 1]) == (r is None),
        r matches Some(start) ==> {
            &&& start <= table@.len()
            &&& forall|i: int| start <= i < table@.len() ==> #[trigger] table@[i]
            &&& start == 0 || !table@[start - 1]
        },
{
    let n = table.len();
    if n > 0 && !table[n - 1] {
        return None;
    }
    let mut start = n;
    while start > 0 && table[start - 1]
        invariant
            start <= n,
            n == table@.len(),
            forall|i: int| start <= i < n ==> #[trigger] table@[i],
        decreases start,
    {
        start -= 1;
    }
    Some(start)
}

} // verus!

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

/// How many entries or layers a merge keeps on the stack: a configuration's
/// tables are small, so a merge of them allocates nothing for its bookkeeping.
const STACK: usize = 24;

/// The tables after the last value that is not one, or `None` when the last
/// value is not a table ([`run_start`], proved).
fn run_of_tables<'a, 'n>(values: &'a [Node<'n>]) -> Option<&'a [Node<'n>]> {
    let count = values.len();
    let mut small = [false; STACK];
    let start = if count <= STACK {
        for (flag, value) in small.iter_mut().zip(values) {
            *flag = is_table(*value);
        }
        run_start(&small[..count])?
    } else {
        let tables: Vec<bool> = values.iter().map(|value| is_table(*value)).collect();
        run_start(&tables)?
    };
    values.get(start..)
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

/// The places a merge of one table keeps its entries, their names and their
/// groups in: arrays on the stack for a small table, vectors for a large one.
struct Places<'a, 'n> {
    entries: &'a mut [Option<Entry<'n>>],
    names: &'a mut [Option<&'n [u8]>],
    group_of: &'a mut [usize],
    lead: &'a mut [usize],
}

/// The entries of `base` (every one of them), then the string-keyed entries
/// of `rest`, merged key by key: the keys in order of first appearance, a
/// replaced key at the place of its first holder ([`group_keys`], proved).
fn merge_entries<'n>(builder: &mut Builder, base: Option<Node<'n>>, rest: &[Node<'n>]) {
    let base_entries = base.and_then(Node::entries);
    let base_len = base_entries.map_or(0, Entries::len);
    let layers = rest.iter().filter_map(|layer| layer.entries());
    let total = base_len + layers.clone().map(Entries::len).sum::<usize>();
    let all = base_entries.into_iter().chain(layers).flatten();
    if total <= STACK {
        let (mut entries, mut names) = ([None; STACK], [None; STACK]);
        let (mut group_of, mut lead) = ([0; STACK], [0; STACK]);
        for (slot, entry) in entries.iter_mut().zip(all) {
            *slot = Some(entry);
        }
        let places = Places {
            entries: &mut entries[..total],
            names: &mut names[..total],
            group_of: &mut group_of[..total],
            lead: &mut lead[..total],
        };
        merge_grouped(builder, places, base_len, rest.len() + 1);
    } else {
        let mut entries: Vec<Option<Entry<'n>>> = all.map(Some).collect();
        let (mut names, mut group_of, mut lead) =
            (vec![None; total], vec![0; total], vec![0; total]);
        let places = Places {
            entries: &mut entries,
            names: &mut names,
            group_of: &mut group_of,
            lead: &mut lead,
        };
        merge_grouped(builder, places, base_len, rest.len() + 1);
    }
}

/// Groups the entries by key and merges each key's values, in the order the
/// keys first appear.
fn merge_grouped<'n>(
    builder: &mut Builder,
    places: Places<'_, 'n>,
    base_len: usize,
    layers: usize,
) {
    let Places {
        entries,
        names,
        group_of,
        lead,
    } = places;
    for (name, entry) in names.iter_mut().zip(entries.iter()) {
        *name = entry.and_then(|entry| entry.key.as_str().map(str::as_bytes));
    }
    let groups = group_keys(names, base_len, group_of, lead);
    // Each key's values, in layer order, collected in one vector.
    let mut values: Vec<Node<'n>> = Vec::with_capacity(layers);
    for (group, first) in lead.iter().take(groups).enumerate() {
        values.clear();
        for (entry, of) in entries.iter().zip(group_of.iter()) {
            if let (Some(entry), true) = (entry, *of == group) {
                values.push(entry.value);
            }
        }
        if let Some(Some(entry)) = entries.get(*first) {
            builder.graft(entry.key);
            merge_values(builder, &values);
        }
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

    /// A table as the documented pairwise merge reads it, and a value that
    /// replaces what was there.
    #[derive(Clone, Debug, PartialEq)]
    enum Doc {
        Table(Vec<(String, Doc)>),
        Leaf(String),
    }

    fn doc_of(node: Node<'_>) -> Doc {
        match node.value() {
            Value::Map(entries) => Doc::Table(
                entries
                    .into_iter()
                    .map(|entry| (entry.key.to_string(), doc_of(entry.value)))
                    .collect(),
            ),
            _ => Doc::Leaf(to_json(node).to_string()),
        }
    }

    /// The documented semantics, pairwise: a table merges into a table key by
    /// key (new keys after the others, a replaced key keeps its place);
    /// anything else replaces what was there.
    fn merge(a: Doc, b: Doc) -> Doc {
        match (a, b) {
            (Doc::Table(mut x), Doc::Table(y)) => {
                for (key, value) in y {
                    match x.iter().position(|(seen, _)| *seen == key) {
                        Some(at) => {
                            let old = std::mem::replace(&mut x[at].1, Doc::Leaf(String::new()));
                            x[at].1 = merge(old, value);
                        }
                        None => x.push((key, value)),
                    }
                }
                Doc::Table(x)
            }
            (_, b) => b,
        }
    }

    /// The layers folded left from the empty table (`merge_all`).
    fn merge_all(layers: &[Doc]) -> Doc {
        layers.iter().cloned().fold(Doc::Table(Vec::new()), merge)
    }

    /// A small configuration: scalars, arrays and tables of them, in a random
    /// order from a few names, so that layers overlap.
    fn document(dice: &mut u64) -> String {
        let mut next = |below: u64| {
            *dice ^= *dice << 13;
            *dice ^= *dice >> 7;
            *dice ^= *dice << 17;
            *dice % below
        };
        let mut names = ["a", "b", "c", "d"];
        for i in (1..names.len()).rev() {
            names.swap(i, usize::try_from(next(i as u64 + 1)).unwrap());
        }
        let keep = usize::try_from(next(5)).unwrap();
        let value = |n: u64| match n % 3 {
            0 => format!("{n}"),
            1 => format!("[{n}, 1]"),
            _ => format!("\"s{n}\""),
        };
        let mut scalars = String::new();
        let mut tables = String::new();
        for name in &names[..keep] {
            if next(2) == 0 {
                scalars.push_str(&format!("{name} = {}\n", value(next(9))));
                continue;
            }
            tables.push_str(&format!("[{name}]\n"));
            let mut subs = String::new();
            for sub in ["x", "y", "z"]
                .iter()
                .take(usize::try_from(next(4)).unwrap())
            {
                if next(2) == 0 {
                    tables.push_str(&format!("{sub} = {}\n", value(next(9))));
                } else {
                    subs.push_str(&format!("[{name}.{sub}]\np = {}\nq = 1\n", value(next(9))));
                }
            }
            tables.push_str(&subs);
        }
        scalars + &tables
    }

    /// The one-pass merge is the documented pairwise merge folded left over
    /// the layers, key order included (#2626: `group_keys` and `run_start`,
    /// proved, are its decisions; this holds the whole against the spec).
    #[test]
    fn the_one_pass_merge_is_the_pairwise_merge_folded_left() {
        let mut dice = 0x2545_f491_4f6c_dd1d_u64;
        for round in 0..400 {
            let texts: Vec<String> = (0..=round % 4).map(|_| document(&mut dice)).collect();
            let parsed: Vec<_> = texts.iter().map(|text| parse(text).unwrap()).collect();
            let merged = merge_layers(parsed.iter().map(NodeRef::node));
            let layers: Vec<Doc> = parsed.iter().map(|tree| doc_of(tree.node())).collect();
            assert_eq!(doc_of(merged.node()), merge_all(&layers), "{texts:#?}");
        }
        // A layer that is not a table starts again, and the tables after it merge onto it.
        let one = parse("a = 1\n[t]\nx = 1\n").unwrap();
        let two = parse("[t]\ny = 2\n[u]\nz = 3\n").unwrap();
        let scalar = one.node().get("a").unwrap();
        let merged = merge_layers([one.node(), scalar, two.node()]);
        assert_eq!(
            doc_of(merged.node()),
            merge_all(&[doc_of(one.node()), doc_of(scalar), doc_of(two.node())])
        );
    }

    /// `group_keys` on entries that repeat a name, have none, and open in the base.
    #[test]
    fn keys_are_grouped_in_first_appearance_order() {
        let names: [Option<&[u8]>; 7] = [
            Some(b"a"),
            Some(b"b"),
            Some(b"a"),
            None,
            Some(b"b"),
            Some(b"c"),
            Some(b"a"),
        ];
        // Two base entries (`a`, `b`), then entries of later layers.
        let grouped = |base_len: usize| {
            let (mut group_of, mut lead) = ([0; 7], [0; 7]);
            let count = group_keys(&names, base_len, &mut group_of, &mut lead);
            (group_of, lead[..count].to_vec())
        };
        let (group_of, lead) = grouped(2);
        assert_eq!(group_of, [0, 1, 0, SKIP, 1, 2, 0]);
        assert_eq!(lead, [0, 1, 5]);
        // Base entries are one key each, even when they repeat a name.
        let (group_of, lead) = grouped(3);
        assert_eq!(group_of, [0, 1, 2, SKIP, 1, 3, 0]);
        assert_eq!(lead, [0, 1, 2, 5]);
        assert_eq!(run_start(&[true, false, true, true]), Some(2));
        assert_eq!(run_start(&[true, true]), Some(0));
        assert_eq!(run_start(&[true, false]), None);
        assert_eq!(run_start(&[]), Some(0));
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
