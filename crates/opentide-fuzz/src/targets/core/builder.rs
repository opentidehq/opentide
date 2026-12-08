//! The node tree's [`Builder`], which the Python binding's reader
//! (`models/read.rs`) feeds up to the depth limit [`MAX_DEPTH`].
//!
//! Two runs. A value drawn from the bytes (a model, up to the depth limit and
//! a little past it) is built and read back through the handles, and held to
//! what the tree says of its own size. A stream of calls drawn from the bytes,
//! misuse included, is run beside a reference of the builder's rules, and the
//! first misuse is the error `finish` gives.

use arbitrary::{Result, Unstructured};
use opentide_core::json::Json;
use opentide_core::node::{MAX_DEPTH, Mark};
use opentide_core::tree::{BuildError, Builder, Node, NodeRef, Scalar, Value};

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    if u.arbitrary::<bool>()? {
        built(u)
    } else {
        stream(u)
    }
}

/// A value to build: what a tree holds.
#[derive(Debug, Clone)]
enum Model {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Datetime(String),
    Seq(Vec<Model>),
    /// Keys are scalars, and unique by their text: a tree's mapping has
    /// unique keys.
    Map(Vec<(Model, Model)>),
}

impl Model {
    /// The nodes a walk meets: a mapping's keys are nodes.
    fn nodes(&self) -> u64 {
        1 + match self {
            Model::Seq(items) => items.iter().map(Model::nodes).sum::<u64>(),
            Model::Map(entries) => entries.iter().map(|(k, v)| k.nodes() + v.nodes()).sum(),
            _ => 0,
        }
    }

    /// The JSON a mapping's key is written as.
    fn key_text(&self) -> String {
        match self {
            Model::Str(text) | Model::Datetime(text) => text.clone(),
            Model::Int(n) => n.to_string(),
            Model::Bool(flag) => flag.to_string(),
            Model::Null => "null".to_owned(),
            Model::Float(f) => {
                serde_json::Number::from_f64(*f).map_or_else(|| f.to_string(), |n| n.to_string())
            }
            Model::Seq(_) | Model::Map(_) => unreachable!("a key is a scalar"),
        }
    }

    /// The JSON of the value, as `Json::from_node` makes it.
    fn json(&self) -> Json {
        match self {
            Model::Null => Json::Null,
            Model::Bool(flag) => Json::Bool(*flag),
            Model::Int(n) => Json::Int(*n),
            Model::Float(f) => Json::Float(*f),
            Model::Str(text) | Model::Datetime(text) => Json::Str(text.clone()),
            Model::Seq(items) => Json::Array(items.iter().map(Model::json).collect()),
            Model::Map(entries) => Json::object(
                entries
                    .iter()
                    .map(|(key, value)| (key.key_text(), value.json())),
            ),
        }
    }
}

/// A scalar from the bytes.
fn scalar(u: &mut Unstructured<'_>) -> Result<Model> {
    Ok(match u.int_in_range(0..=6)? {
        0 => Model::Null,
        1 => Model::Bool(u.arbitrary()?),
        2 => Model::Int(u.arbitrary()?),
        3 => Model::Float(f64::from_bits(u.arbitrary()?)),
        4 => Model::Datetime("1979-05-27T07:32:00Z".to_owned()),
        _ => Model::Str(u.arbitrary()?),
    })
}

/// A value from the bytes, `depth` levels down, with `rest` more levels allowed.
fn model(u: &mut Unstructured<'_>, rest: usize) -> Result<Model> {
    if rest == 0 || u.int_in_range(0..=3)? == 0 {
        return scalar(u);
    }
    Ok(if u.arbitrary::<bool>()? {
        let mut items = Vec::new();
        for _ in 0..u.int_in_range(0..=4)? {
            items.push(model(u, rest - 1)?);
        }
        Model::Seq(items)
    } else {
        let mut seen = Vec::new();
        let mut entries = Vec::new();
        for _ in 0..u.int_in_range(0..=4)? {
            let key = if u.int_in_range(0..=3)? == 0 {
                scalar(u)?
            } else {
                Model::Str(u.arbitrary()?)
            };
            let text = key.key_text();
            if seen.contains(&text) {
                continue;
            }
            seen.push(text);
            entries.push((key, model(u, rest - 1)?));
        }
        Model::Map(entries)
    })
}

/// A chain of `depth` collections, each holding the next, and a scalar at the
/// bottom.
fn chain(u: &mut Unstructured<'_>, depth: usize) -> Result<Model> {
    let mut at = scalar(u)?;
    for level in 0..depth {
        at = if level % 2 == 0 {
            Model::Seq(vec![at])
        } else {
            Model::Map(vec![(Model::Str("k".to_owned()), at)])
        };
    }
    Ok(at)
}

/// `model` as the next node of `builder`.
fn feed(builder: &mut Builder, model: &Model) {
    match model {
        Model::Null => {
            builder.scalar(Scalar::Null);
        }
        Model::Bool(flag) => {
            builder.scalar(Scalar::Bool(*flag));
        }
        Model::Int(n) => {
            builder.scalar(Scalar::Int(*n));
        }
        Model::Float(f) => {
            builder.scalar(Scalar::Float(*f));
        }
        Model::Str(text) => {
            builder.scalar(Scalar::Str(text));
        }
        Model::Datetime(text) => {
            builder.scalar(Scalar::Datetime(text));
        }
        Model::Seq(items) => {
            builder.seq();
            for item in items {
                feed(builder, item);
            }
            builder.end();
        }
        Model::Map(entries) => {
            builder.map();
            for (key, value) in entries {
                feed(builder, key);
                feed(builder, value);
            }
            builder.end();
        }
    }
}

/// The nodes a walk from `node` meets.
fn walk(node: Node<'_>) -> u64 {
    1 + match node.value() {
        Value::Seq(items) => items.iter().map(walk).sum::<u64>(),
        Value::Map(entries) => entries.iter().map(|e| walk(e.key) + walk(e.value)).sum(),
        _ => 0,
    }
}

/// `node` holds `model`, at `mark` throughout.
fn same(node: Node<'_>, model: &Model, mark: (usize, usize)) {
    let at = |at: Mark| (at.line(), at.column());
    assert_eq!(
        (at(node.start()), at(node.end())),
        (mark, mark),
        "{model:?}"
    );
    match (node.value(), model) {
        (Value::Null, Model::Null) => {}
        (Value::Bool(a), Model::Bool(b)) => assert_eq!(a, *b),
        (Value::Int(a), Model::Int(b)) => assert_eq!(a, *b),
        (Value::Float(a), Model::Float(b)) => assert_eq!(a.to_bits(), b.to_bits()),
        (Value::Str(a), Model::Str(b)) => assert_eq!(a, b),
        (Value::Datetime(a), Model::Datetime(b)) => assert_eq!(a, b),
        (Value::Seq(items), Model::Seq(expected)) => {
            assert_eq!(items.len(), expected.len());
            for (item, expected) in items.iter().zip(expected) {
                same(item, expected, mark);
            }
        }
        (Value::Map(entries), Model::Map(expected)) => {
            assert_eq!(entries.len(), expected.len());
            for (entry, (key, value)) in entries.iter().zip(expected) {
                same(entry.key, key, mark);
                same(entry.value, value, mark);
            }
        }
        (got, expected) => panic!("a tree holds {got:?}, the model {expected:?}"),
    }
}

/// The depth of a drawn tree: at the limit, just under it, a little past it
/// (the reader refuses that, and nothing below reads it again), anywhere
/// from none to well past it, or drawn as a value (0).
fn depth_for(choice: u32, u: &mut Unstructured<'_>) -> Result<usize> {
    Ok(match choice {
        0 => MAX_DEPTH,
        1 => MAX_DEPTH - 1,
        2 => MAX_DEPTH + 1,
        3 => u.int_in_range(0..=MAX_DEPTH + 8)?,
        _ => 0,
    })
}

/// A tree drawn from the bytes: every node is where and what it was built as,
/// the tree's bound covers a walk of it, and a graft of it counts again.
fn built(u: &mut Unstructured<'_>) -> Result<()> {
    let depth = depth_for(u.int_in_range(0..=5)?, u)?;
    built_at(u, depth).map(|_checks| ())
}

/// What a built tree was held to: its nodes, and which checks its depth let
/// run (none past the limit: the reader refuses it).
#[derive(Debug, Default, PartialEq, Eq)]
struct Checks {
    nodes: u64,
    /// Read back through the handles and as JSON.
    read: bool,
    /// Grafted twice, the bound counting each copy.
    grafted: bool,
    /// And the graft walked and written as JSON.
    walked: bool,
}

/// [`built`] for a tree of `depth` collections (0: a value drawn from the
/// bytes).
fn built_at(u: &mut Unstructured<'_>, depth: usize) -> Result<Checks> {
    let drawn = if depth > 0 {
        chain(u, depth)?
    } else {
        let rest = u.int_in_range(0..=6)?;
        model(u, rest)?
    };
    let mark = (u.int_in_range(0..=999)?, u.int_in_range(0..=999)?);
    let mut builder = Builder::new();
    builder.at(Mark::new(0, mark.0, mark.1));
    feed(&mut builder, &drawn);
    let tree = builder.finish().expect("a model builds");
    let root = tree.node();
    let nodes = drawn.nodes();
    assert!(
        root.expansion_bound() >= nodes,
        "the bound {} is under the {nodes} nodes a walk meets",
        root.expansion_bound()
    );
    // Past the limit the reader refuses a tree, and nothing walks it.
    let limit = MAX_DEPTH + 1;
    let mut checks = Checks {
        nodes,
        ..Checks::default()
    };
    if depth < limit {
        checks.read = true;
        same(root, &drawn, mark);
        assert_eq!(walk(root), nodes);
        assert_eq!(
            Json::from_node(root).to_compact(),
            drawn.json().to_compact(),
            "{drawn:?}"
        );
        let held: NodeRef = root.to_ref();
        assert_eq!(held, tree, "a held handle is the tree");
        assert!(root.same_value(held.node()));
        assert_eq!(root.type_name(), held.node().type_name());
        let _ = format!("{root:?}");
    }
    if depth < limit - 1 {
        checks.grafted = true;
        // A graft copies the tree each time and the bound counts each copy.
        let mut again = Builder::new();
        again.seq().graft(root).graft(root).end();
        let twice = again.finish().expect("a graft builds");
        assert!(
            twice.node().expansion_bound() > 2 * nodes,
            "{} for two grafts of {nodes} nodes",
            twice.node().expansion_bound()
        );
        if depth < limit - 2 {
            checks.walked = true;
            assert_eq!(walk(twice.node()), 2 * nodes + 1);
            let json = Json::from_node(twice.node());
            assert_eq!(
                json.to_compact(),
                Json::Array(vec![drawn.json(), drawn.json()]).to_compact()
            );
        }
    }
    Ok(checks)
}

/// One call of a builder.
#[derive(Debug, Clone, Copy)]
enum Op {
    Scalar,
    Seq,
    Map,
    End,
    GraftScalar,
    GraftCollection,
    At,
}

/// The call a draw picks: scalars are the commonest, then the ends.
fn op_for(choice: u32) -> Op {
    match choice {
        0..=2 => Op::Scalar,
        3 => Op::Seq,
        4 => Op::Map,
        5 | 6 => Op::End,
        7 => Op::GraftScalar,
        8 => Op::GraftCollection,
        _ => Op::At,
    }
}

/// What a builder says of its calls, as the doc says it: the first misuse is
/// kept and `finish` returns it.
#[derive(Default)]
struct Reference {
    /// Each open collection: whether it is a mapping, and how many children it has.
    open: Vec<(bool, usize)>,
    root: bool,
    error: Option<BuildError>,
}

impl Reference {
    fn fail(&mut self, error: BuildError) {
        self.error.get_or_insert(error);
    }

    /// A node, `collection` or not, made at this place.
    fn attach(&mut self, collection: bool) {
        match self.open.last_mut() {
            None if self.root => self.fail(BuildError::SecondRoot),
            None => self.root = true,
            Some((map, children)) => {
                if *map && *children % 2 == 0 && collection {
                    self.fail(BuildError::KeyNotScalar);
                } else {
                    *children += 1;
                }
            }
        }
    }

    fn call(&mut self, op: Op) {
        match op {
            Op::Scalar | Op::GraftScalar => self.attach(false),
            Op::GraftCollection => self.attach(true),
            Op::Seq => self.open.push((false, 0)),
            Op::Map => self.open.push((true, 0)),
            Op::At => {}
            Op::End => match self.open.pop() {
                None => self.fail(BuildError::NothingOpen),
                Some((map, children)) => {
                    if map && children % 2 == 1 {
                        self.fail(BuildError::KeyWithoutValue);
                    }
                    self.attach(true);
                }
            },
        }
    }

    fn finish(&self) -> Option<BuildError> {
        if let Some(error) = self.error {
            Some(error)
        } else if !self.open.is_empty() {
            Some(BuildError::Unfinished)
        } else if !self.root {
            Some(BuildError::Empty)
        } else {
            None
        }
    }
}

/// A stream of calls, run on a builder and on the reference.
fn stream(u: &mut Unstructured<'_>) -> Result<()> {
    let mut donor = Builder::new();
    donor.scalar(Scalar::Int(1));
    let scalar_donor = donor.finish().expect("a scalar builds");
    let mut donor = Builder::new();
    donor.seq().scalar(Scalar::Int(1)).end();
    let collection_donor = donor.finish().expect("a sequence builds");

    let mut builder = Builder::new();
    let mut reference = Reference::default();
    for _ in 0..u.int_in_range(0..=48)? {
        let op = op_for(u.int_in_range(0..=9)?);
        reference.call(op);
        match op {
            Op::Scalar => {
                builder.scalar(Scalar::Str("s"));
            }
            Op::Seq => {
                builder.seq();
            }
            Op::Map => {
                builder.map();
            }
            Op::End => {
                builder.end();
            }
            Op::GraftScalar => {
                builder.graft(scalar_donor.node());
            }
            Op::GraftCollection => {
                builder.graft(collection_donor.node());
            }
            Op::At => {
                builder.at(Mark::new(1, 2, 3));
            }
        }
    }
    let expected = reference.finish();
    match (builder.finish(), expected) {
        (Ok(tree), None) => {
            let root = tree.node();
            let nodes = walk(root);
            assert!(
                root.expansion_bound() >= nodes,
                "the bound {} is under the {nodes} nodes a walk meets",
                root.expansion_bound()
            );
            let _ = format!("{root:?}");
            let _ = Json::from_node(root).to_compact();
        }
        (Err(got), Some(expected)) => assert_eq!(got, expected),
        (got, expected) => panic!("the builder gave {got:?}, the rules say {expected:?}"),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..600)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    #[test]
    fn a_draw_picks_a_call_by_its_weight() {
        let picked: Vec<String> = (0..=9).map(|n| format!("{:?}", op_for(n))).collect();
        assert_eq!(
            picked,
            [
                "Scalar",
                "Scalar",
                "Scalar",
                "Seq",
                "Map",
                "End",
                "End",
                "GraftScalar",
                "GraftCollection",
                "At"
            ]
        );
    }

    #[test]
    fn a_draw_picks_a_depth_at_the_limit_under_it_or_past_it() {
        let mut u = Unstructured::new(&[0; 8]);
        assert_eq!(depth_for(0, &mut u).ok(), Some(MAX_DEPTH));
        assert_eq!(depth_for(1, &mut u).ok(), Some(MAX_DEPTH - 1));
        assert_eq!(depth_for(2, &mut u).ok(), Some(MAX_DEPTH + 1));
        assert_eq!(depth_for(4, &mut u).ok(), Some(0));
        assert_eq!(depth_for(5, &mut u).ok(), Some(0));
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let depth = depth_for(3, &mut Unstructured::new(&bytes)).expect("a depth");
            assert!(depth <= MAX_DEPTH + 8);
            seen.insert(depth);
        }
        assert!(seen.iter().any(|d| *d > MAX_DEPTH), "never past the limit");
        assert!(
            seen.iter().any(|d| *d < MAX_DEPTH / 2),
            "never well under it"
        );
    }

    fn nesting(model: &Model) -> usize {
        match model {
            Model::Seq(items) => 1 + items.iter().map(nesting).max().unwrap_or(0),
            Model::Map(entries) => 1 + entries.iter().map(|(_, v)| nesting(v)).max().unwrap_or(0),
            _ => 0,
        }
    }

    #[test]
    fn a_drawn_model_nests_no_deeper_than_it_was_allowed() {
        let mut deepest = 0;
        for seed in 0..400 {
            for rest in [0, 1, 3] {
                let bytes = bytes_of(seed);
                let drawn = model(&mut Unstructured::new(&bytes), rest).expect("a model");
                let depth = nesting(&drawn);
                assert!(
                    depth <= rest,
                    "{depth} levels with {rest} allowed: {drawn:?}"
                );
                if rest == 3 {
                    deepest = deepest.max(depth);
                }
            }
        }
        assert_eq!(deepest, 3);
    }

    #[test]
    fn a_tree_of_every_depth_class_builds_reads_back_and_grafts() {
        // The first byte picks the run (a tree or a stream), the next the
        // depth class: every class, with bytes of every shape after.
        for first in 0..=255_u8 {
            for tail in [0_u8, 7, 200] {
                let mut bytes = vec![first, first.rotate_left(3)];
                bytes.extend(bytes_of(u32::from(first) + u32::from(tail)));
                bytes.extend([tail; 8]);
                assert!(run(&mut Unstructured::new(&bytes)).is_ok());
            }
        }
    }

    #[test]
    fn the_reference_of_the_builders_rules_names_the_first_misuse() {
        let run = |ops: &[Op]| {
            let mut reference = Reference::default();
            for op in ops {
                reference.call(*op);
            }
            reference.finish()
        };
        assert_eq!(run(&[Op::Scalar]), None);
        assert_eq!(run(&[Op::Scalar, Op::Scalar]), Some(BuildError::SecondRoot));
        assert_eq!(run(&[Op::End]), Some(BuildError::NothingOpen));
        assert_eq!(run(&[Op::Seq]), Some(BuildError::Unfinished));
        assert_eq!(run(&[]), Some(BuildError::Empty));
        assert_eq!(
            run(&[Op::Map, Op::Seq, Op::End]),
            Some(BuildError::KeyNotScalar)
        );
        assert_eq!(
            run(&[Op::Map, Op::Scalar, Op::End]),
            Some(BuildError::KeyWithoutValue)
        );
        assert_eq!(run(&[Op::Map, Op::Scalar, Op::Seq, Op::End, Op::End]), None);
        assert_eq!(run(&[Op::Seq, Op::Seq, Op::End, Op::End]), None);
    }

    #[test]
    fn a_run_builds_a_tree_or_runs_a_stream_by_its_first_draw() {
        for first in [0_u8, 1] {
            let mut bytes = vec![first];
            bytes.extend(bytes_of(u32::from(first) + 9));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "{first}: nothing was read");
        }
    }

    #[test]
    fn a_drawn_scalar_is_each_kind_a_tree_holds() {
        let mut kinds = std::collections::BTreeSet::new();
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let drawn = scalar(&mut Unstructured::new(&bytes)).expect("a scalar");
            kinds.insert(match drawn {
                Model::Null => "null",
                Model::Bool(_) => "bool",
                Model::Int(_) => "int",
                Model::Float(_) => "float",
                Model::Str(_) => "str",
                Model::Datetime(_) => "datetime",
                Model::Seq(_) | Model::Map(_) => "collection",
            });
        }
        assert_eq!(
            kinds.into_iter().collect::<Vec<_>>(),
            ["bool", "datetime", "float", "int", "null", "str"]
        );
    }

    #[test]
    fn a_chain_alternates_sequences_and_mappings_down_to_a_scalar() {
        for depth in 1..=7 {
            let bytes = bytes_of(depth as u32);
            let mut at = chain(&mut Unstructured::new(&bytes), depth).expect("a chain");
            // The outermost collection is the last level built: a sequence
            // for an even level, a mapping for an odd one.
            let mut level = depth;
            while level > 0 {
                level -= 1;
                at = match (at, level % 2) {
                    (Model::Seq(mut items), 0) => {
                        assert_eq!(items.len(), 1);
                        items.remove(0)
                    }
                    (Model::Map(mut entries), 1) => {
                        assert_eq!(entries.len(), 1);
                        assert_eq!(entries[0].0.key_text(), "k");
                        entries.remove(0).1
                    }
                    (other, parity) => panic!("level {level} ({parity}) is {other:?}"),
                };
            }
            assert!(!matches!(at, Model::Seq(_) | Model::Map(_)), "{at:?}");
        }
    }

    #[test]
    fn a_model_with_room_is_mostly_a_collection_with_mostly_text_keys() {
        let (mut scalars, mut collections) = (0, 0);
        let (mut text_keys, mut other_keys) = (0, 0);
        for seed in 0..1500 {
            let bytes = bytes_of(seed);
            let drawn = model(&mut Unstructured::new(&bytes), 2).expect("a model");
            match &drawn {
                Model::Seq(_) | Model::Map(_) => collections += 1,
                _ => scalars += 1,
            }
            if let Model::Map(entries) = &drawn {
                for (key, _) in entries {
                    if matches!(key, Model::Str(_)) {
                        text_keys += 1;
                    } else {
                        other_keys += 1;
                    }
                }
            }
        }
        assert!(
            scalars > 100 && collections > scalars,
            "{scalars} {collections}"
        );
        assert!(other_keys > 20, "keys are always text: {other_keys}");
        assert!(
            text_keys > 3 * other_keys,
            "{text_keys} text, {other_keys} other keys"
        );
    }

    #[test]
    fn a_tree_is_held_to_the_model_it_was_built_from() {
        let tree = |model: &Model, mark: Mark| {
            let mut builder = Builder::new();
            builder.at(mark);
            feed(&mut builder, model);
            builder.finish().expect("a model builds")
        };
        let model = Model::Seq(vec![Model::Int(1), Model::Str("a".to_owned())]);
        let built = tree(&model, Mark::new(0, 4, 5));
        same(built.node(), &model, (4, 5));
        let fails = |expected: Model, mark: (usize, usize)| {
            let built = tree(&model, Mark::new(0, 4, 5));
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                same(built.node(), &expected, mark);
            }))
            .is_err()
        };
        assert!(fails(model.clone(), (4, 6)), "a mark");
        assert!(fails(
            Model::Seq(vec![Model::Int(2), Model::Str("a".to_owned())]),
            (4, 5)
        ));
        assert!(fails(Model::Seq(vec![Model::Int(1)]), (4, 5)), "a length");
        assert!(fails(Model::Null, (4, 5)), "a kind");
        let map = Model::Map(vec![(Model::Str("k".to_owned()), Model::Bool(true))]);
        let mapped = tree(&map, Mark::new(0, 1, 1));
        same(mapped.node(), &map, (1, 1));
        let other = Model::Map(vec![(Model::Str("j".to_owned()), Model::Bool(true))]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                same(mapped.node(), &other, (1, 1));
            }))
            .is_err()
        );
    }

    #[test]
    fn a_tree_of_each_depth_near_the_limit_builds_reads_back_and_grafts() {
        let mut depths = vec![0, 1, 2, 3, 10];
        depths.extend(MAX_DEPTH - 3..=MAX_DEPTH + 9);
        for depth in depths {
            for seed in 0..6 {
                let bytes = bytes_of(seed);
                assert!(
                    built_at(&mut Unstructured::new(&bytes), depth).is_ok(),
                    "depth {depth}"
                );
            }
        }
    }

    #[test]
    fn a_tree_is_held_to_the_checks_its_depth_allows() {
        let limit = MAX_DEPTH + 1;
        for depth in [
            0,
            1,
            2,
            5,
            MAX_DEPTH - 3,
            MAX_DEPTH - 2,
            MAX_DEPTH - 1,
            MAX_DEPTH,
            MAX_DEPTH + 1,
            MAX_DEPTH + 2,
            MAX_DEPTH + 9,
        ] {
            let bytes = bytes_of(depth as u32);
            let checks = built_at(&mut Unstructured::new(&bytes), depth).expect("a tree");
            assert_eq!(checks.read, depth < limit, "read at depth {depth}");
            assert_eq!(
                checks.grafted,
                depth + 1 < limit,
                "grafted at depth {depth}"
            );
            assert_eq!(checks.walked, depth + 2 < limit, "walked at depth {depth}");
            if depth > 0 {
                assert!(checks.nodes > depth as u64, "{checks:?} at depth {depth}");
            }
        }
        // Depth 0 is a drawn value, which is often more than a scalar.
        let wide = (0..60).any(|seed| {
            let bytes = bytes_of(seed);
            built_at(&mut Unstructured::new(&bytes), 0).is_ok_and(|c| c.nodes > 1)
        });
        assert!(wide, "depth 0 never drew a collection");
        let scalar_chain = built_at(&mut Unstructured::new(&bytes_of(3)), 1).expect("a tree");
        assert!(scalar_chain.nodes >= 2);
    }
}
