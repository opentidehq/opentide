//! `setup`: what a rule changes in the entity graph before it reads it.
//!
//! Proved: which operations are kept ([`Lowering::read_setup`]), what a `graph_exclude`
//! joins on (`exclusion`), and the plan that the operations make of the graph
//! ([`Lowering::graph`]). A `graph_override` and a `graph_append` are boxes.
use opentide_core::ByteSpan;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as MeansValue, texts};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path as FieldPath;
use opentide_yaral::reading::{Change, Does, Kind, Part, Query, Sign};
use vstd::prelude::*;

use super::Lowering;
use super::expr::conjuncts_of;
use super::fields::{self, Source, Step};
#[cfg(verus_keep_ghost)]
use super::fits::input_of;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, below_root, named_root, said, walked, written_as};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Keys, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_equal, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, says_term};

use crate::words::{BoxRows, JoinKind, ListKey, MissingKey};

verus! {

/// What one conjunct of a `graph_exclude` joins on: a table, and the field of the entity, as
/// its column is named, with the column of the table that equals it. Only `=` without
/// `nocase`, between a field that has a variable and names only, and a column.
pub(super) open spec fn equated(part: Part) -> Option<(Text, (Text, Text))> {
    match part.is {
        Kind::Compare(left, Sign::Eq, right, false) => match (left.is, right.is) {
            (Kind::Field(field), Kind::Column(table, column)) => joined_on(field, table, column),
            (Kind::Column(table, column), Kind::Field(field)) => joined_on(field, table, column),
            _ => None,
        },
        _ => None,
    }
}

/// The same, once the field and the column are told apart.
pub(super) open spec fn joined_on(field: FieldPath, table: String, column: String) -> Option<
    (Text, (Text, Text)),
> {
    let steps = walked(named_root(field.steps@), below_root(field.steps@)).steps;
    if field.of@.len() > 0 && (forall|i: int|
        0 <= i < steps.len() ==> (#[trigger] steps[i]) is Field) {
        Some((table@, (written_as(steps), column@)))
    } else {
        None
    }
}

/// The parts of a chain of `and`, or the part itself.
pub(super) open spec fn chain_of(part: Part) -> Seq<Part> {
    match part.is {
        Kind::And(parts) => parts@,
        _ => seq![part],
    }
}

/// What a `graph_exclude` joins on, where it is read: every conjunct equates a field with a
/// column, all of one table. That table, and the pairs in the order written.
pub(super) open spec fn excluded_on(join: Part) -> Option<(Text, Seq<(Text, Text)>)> {
    let parts = chain_of(join);
    if parts.len() > 0 && (forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] equated(parts[i])) is Some && (equated(parts[i])->0).0
            == (equated(parts.last())->0).0) {
        Some(
            (
                (equated(parts.last())->0).0,
                Seq::new(parts.len(), |i: int| (equated(parts[i])->0).1),
            ),
        )
    } else {
        None
    }
}

/// The texts of some pairs.
pub(super) open spec fn pairs_of(of: Seq<(String, String)>) -> Seq<(Text, Text)> {
    of.map_values(|p: (String, String)| (p.0@, p.1@))
}

/// What an operation excludes by: nothing for any but a `graph_exclude` that is read.
pub(super) open spec fn excludes(operation: Change) -> Option<(Text, Seq<(Text, Text)>)> {
    match operation.does {
        Does::Exclude(Some(join)) => excluded_on(join),
        _ => None,
    }
}

/// The texts of some strings.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// A list of texts, as a node has it.
pub(super) open spec fn listed_texts(of: Seq<Text>) -> formal::Json {
    formal::Json::List(of.map_values(|t: Text| formal::Json::Str(t)))
}

/// A name at the end of some, unless it is one of them.
pub(super) open spec fn with_one(names: Seq<Text>, one: Text) -> Seq<Text> {
    if names.contains(one) {
        names
    } else {
        names.push(one)
    }
}

/// The same for each of some more, in their order.
pub(super) open spec fn with_each(names: Seq<Text>, more: Seq<Text>) -> Seq<Text>
    decreases more.len(),
{
    if more.len() == 0 {
        names
    } else {
        with_one(with_each(names, more.drop_last()), more.last())
    }
}

/// The fields of the entity that an operation joins on, by their columns' names.
pub(super) open spec fn field_names(operation: Change) -> Seq<Text> {
    match excludes(operation) {
        Some(on) => on.1.map_values(|p: (Text, Text)| p.0),
        None => Seq::empty(),
    }
}

/// The columns asked of the graph: those asked for, then the fields that the operations join
/// on and are not among them yet.
pub(super) open spec fn columns_with(asked: Seq<Text>, operations: Seq<Change>) -> Seq<Text>
    decreases operations.len(),
{
    if operations.len() == 0 {
        asked
    } else {
        with_each(columns_with(asked, operations.drop_last()), field_names(operations.last()))
    }
}

pub(super) open spec fn followed(of: Seq<&Change>) -> Seq<Change> {
    of.map_values(|c: &Change| *c)
}

/// The operations of `setup` that are about one input, in their order.
pub(super) open spec fn changes_of(setup: Seq<(usize, &Change)>, input: usize) -> Seq<Change>
    decreases setup.len(),
{
    if setup.len() == 0 {
        Seq::empty()
    } else if setup.last().0 == input {
        changes_of(setup.drop_last(), input).push(*setup.last().1)
    } else {
        changes_of(setup.drop_last(), input)
    }
}

/// Whether some texts are in ascending order, none twice.
pub(super) open spec fn ascending(of: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < of.len() - 1 ==> #[trigger] goes_before(of, i)
}

pub(super) open spec fn goes_before(of: Seq<Text>, i: int) -> bool {
    texts(of[i], of[i + 1]) is Before
}

/// Whether a value is this node, wherever it says it stands.
pub(super) open spec fn is_placed(
    j: formal::Json,
    name: Seq<char>,
    members: Seq<(Seq<char>, formal::Json)>,
) -> bool {
    exists|node: formal::Json| #[trigger] is_node(node, name, members) && dressed(j, node)
}

/// Whether a term reads this column.
pub(super) open spec fn reads_the(term: Term, name: Text) -> bool {
    get(term.formal(), "field"@) == Some(formal::Json::Str(name))
}

/// What an anti join of `graph_exclude` says.
pub(super) open spec fn anti_members(
    left: formal::Json,
    right: formal::Json,
    on: Seq<(Term, Term)>,
) -> Seq<(Seq<char>, formal::Json)> {
    seq![
        ("kind"@, JoinKind::Anti.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(on)),
        ("missing_key"@, MissingKey::Alone.formal()),
        ("list_key"@, ListKey::Each.formal()),
    ]
}

/// Whether `j` keeps the rows of `left` that match no row of the table: the table is read with
/// the columns of the pairs, each once and in ascending order, and each field equals its
/// column, an element of a list being a match.
pub(super) open spec fn joins_on(
    j: formal::Json,
    left: formal::Json,
    right: formal::Json,
    table: Text,
    pairs: Seq<(Text, Text)>,
    names: Seq<Text>,
    on: Seq<(Term, Term)>,
) -> bool {
    &&& is_placed(
        right,
        "reference"@,
        seq![("name"@, formal::Json::Str(table)), ("columns"@, listed_texts(names))],
    )
    &&& ascending(names)
    &&& forall|x: Text| #[trigger]
        names.contains(x) <==> exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == x
    &&& on.len() == pairs.len()
    &&& forall|k: int|
        0 <= k < pairs.len() ==> reads_the((#[trigger] on[k]).0, pairs[k].0) && reads_the(
            on[k].1,
            pairs[k].1,
        )
    &&& is_placed(j, "join"@, anti_members(left, right, on))
}

/// The same, with the table's node and the terms of the keys left open.
pub(super) open spec fn joined_out(
    j: formal::Json,
    left: formal::Json,
    table: Text,
    pairs: Seq<(Text, Text)>,
) -> bool {
    exists|right: formal::Json, names: Seq<Text>, on: Seq<(Term, Term)>| #[trigger]
        joins_on(j, left, right, table, pairs, names, on)
}

/// Whether a term is this text, placed.
pub(super) open spec fn is_text(term: Term, text: Text) -> bool {
    exists|bare: Term| #[trigger] says_only(bare, text) && dressed(term.formal(), bare.formal())
}

pub(super) open spec fn says_only(term: Term, text: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(term.formal(), x) ==> x == means::Term::Const(MeansValue::Str(text))
}

/// The members of a box that is told one text, over one plan.
pub(super) open spec fn box_members(call: Boxed, left: formal::Json) -> Seq<
    (Seq<char>, formal::Json),
> {
    call.says().insert(1, ("inputs"@, formal::Json::List(seq![left]))).push(
        ("rows"@, BoxRows::Any.formal()),
    )
}

/// Whether `j` is the unsupported box of this name over `left`, told this text.
pub(super) open spec fn boxed_as(
    j: formal::Json,
    left: formal::Json,
    name: Text,
    text: Text,
) -> bool {
    exists|call: Boxed|
        {
            &&& call.name@ == name
            &&& call.why == Why::Unsupported
            &&& call.reads is None
            &&& call.same_answer is None
            &&& call.on_failure is None
            &&& call.args@.len() == 1
            &&& (call.args@[0] matches Argument::Of(term) && is_text(term, text))
            &&& #[trigger] is_placed(j, "box"@, box_members(call, left))
        }
}

/// What one operation makes of the graph: the anti join of a `graph_exclude` that is read,
/// else a box that is told what the query writes.
pub(super) open spec fn operated(
    j: formal::Json,
    left: formal::Json,
    operation: Change,
    written: Text,
) -> bool {
    match excludes(operation) {
        Some(on) => joined_out(j, left, on.0, on.1),
        None => boxed_as(
            j,
            left,
            if operation.does is Append {
                "graph_append"@
            } else {
                "graph_override"@
            },
            written,
        ),
    }
}

/// What the query writes at a place.
pub(super) closed spec fn written_in(lowering: Lowering<'_, '_>) -> spec_fn(ByteSpan) -> Text {
    |at: ByteSpan| lowering.session.written_at(at)
}

/// Each operation over what the ones before it made, in their order: `steps` are the plans from
/// `base` to `j`.
pub(super) open spec fn in_turn(
    steps: Seq<formal::Json>,
    j: formal::Json,
    base: formal::Json,
    operations: Seq<Change>,
    written: spec_fn(ByteSpan) -> Text,
) -> bool {
    &&& steps.len() == operations.len() + 1
    &&& steps[0] == base
    &&& steps.last() == j
    &&& forall|k: int|
        0 <= k < operations.len() ==> operated(
            #[trigger] steps[k + 1],
            steps[k],
            operations[k],
            written(operations[k].at),
        )
}

pub(super) open spec fn operated_in_turn(
    j: formal::Json,
    base: formal::Json,
    operations: Seq<Change>,
    written: spec_fn(ByteSpan) -> Text,
) -> bool {
    exists|steps: Seq<formal::Json>| #[trigger] in_turn(steps, j, base, operations, written)
}

} // verus!
verus! {

/// One operation more, over what those before it made.
proof fn lemma_operated_next(
    j: formal::Json,
    m: formal::Json,
    base: formal::Json,
    before: Seq<Change>,
    operation: Change,
    written: spec_fn(ByteSpan) -> Text,
)
    requires
        operated_in_turn(m, base, before, written),
        operated(j, m, operation, written(operation.at)),
    ensures
        operated_in_turn(j, base, before.push(operation), written),
{
    let all = before.push(operation);
    let steps = choose|steps: Seq<formal::Json>| #[trigger]
        in_turn(steps, m, base, before, written);
    let more = steps.push(j);
    assert forall|k: int| 0 <= k < all.len() implies operated(
        #[trigger] more[k + 1],
        more[k],
        all[k],
        written(all[k].at),
    ) by {
        if k < before.len() {
            assert(more[k + 1] == steps[k + 1] && more[k] == steps[k] && all[k] == before[k]);
        } else {
            assert(more[k + 1] == j && more[k] == m);
        }
    }
    assert(in_turn(more, j, base, all, written));
}

} // verus!
verus! {

/// The operations kept for the graph, each with the input it is about.
pub(super) open spec fn held(of: Seq<(usize, &Change)>) -> Seq<(int, Change)> {
    of.map_values(|p: (usize, &Change)| (p.0 as int, *p.1))
}

/// The input of the graph that an operation changes, where it does something and its
/// variable names one.
pub(super) open spec fn changed_input(lowering: Lowering<'_, '_>, operation: Change) -> Option<
    int,
> {
    if operation.does is Nothing {
        None
    } else {
        match operation.variable {
            Some(name) => match input_of(lowering, name@) {
                Some(i) => if lowering.inputs@[i].source is Graph {
                    Some(i)
                } else {
                    None
                },
                None => None,
            },
            None => None,
        }
    }
}

/// The operations of `setup` that change the graph an input reads, in their order.
pub(super) open spec fn kept_of(lowering: Lowering<'_, '_>, operations: Seq<Change>) -> Seq<
    (int, Change),
>
    decreases operations.len(),
{
    if operations.len() == 0 {
        Seq::empty()
    } else {
        let before = kept_of(lowering, operations.drop_last());
        match changed_input(lowering, operations.last()) {
            Some(i) => before.push((i, operations.last())),
            None => before,
        }
    }
}

/// Whether nothing that a plan reads is changed but `setup`: the session's messages and
/// stages may be.
pub(super) open spec fn only_setup(was: Lowering<'_, '_>, is: Lowering<'_, '_>) -> bool {
    &&& is.session.source() == was.session.source()
    &&& is.profile == was.profile
    &&& is.search == was.search
    &&& is.inputs == was.inputs
    &&& is.placeholders == was.placeholders
    &&& is.stages == was.stages
    &&& is.outcomes == was.outcomes
    &&& is.defined == was.defined
    &&& is.optional == was.optional
    &&& is.rows == was.rows
    &&& is.keys == was.keys
    &&& is.staged == was.staged
    &&& is.matched == was.matched
    &&& is.aggregating == was.aggregating
    &&& is.made == was.made
    &&& is.counts == was.counts
    &&& is.quantified == was.quantified
}

} // verus!
/// The table of `graph_exclude`, and the fields and columns that are equal.
#[verus_spec(r =>
    ensures
        r is Some <==> excluded_on(*join) is Some,
        r matches Some(on) ==> (on.0@, pairs_of(on.1@)) == excluded_on(*join)->0,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one walk, with its proof")
)]
fn exclusion(join: &Part) -> Option<(String, Vec<(String, String)>)> {
    let mut keys: Vec<(String, String)> = Vec::new();
    let mut tables: Vec<String> = Vec::new();
    let parts = conjuncts_of(join);
    proof! { assert(parts@ == chain_of(*join)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            parts@ == chain_of(*join),
            keys@.len() == i,
            tables@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] equated(parts@[k])) == Some(
                (tables@[k]@, (keys@[k].0@, keys@[k].1@)),
            ),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let part = &parts[i];
        let Kind::Compare(left, Sign::Eq, right, false) = &part.is else {
            proof! { assert(equated(parts@[i as int]) is None); }
            return None;
        };
        let (field, table, column) = match (&left.is, &right.is) {
            (Kind::Field(field), Kind::Column(table, column)) => (field, table, column),
            (Kind::Column(table, column), Kind::Field(field)) => (field, table, column),
            _ => {
                proof! { assert(equated(parts@[i as int]) is None); }
                return None;
            }
        };
        proof! { assert(equated(parts@[i as int]) == joined_on(*field, *table, *column)); }
        // A field without a variable is no entity's.
        if field.of.as_str().unicode_len() == 0 {
            proof! { assert(equated(parts@[i as int]) is None); }
            return None;
        }
        let (root, raw) = fields::root_of(&field.steps);
        let steps = fields::walk(root, raw).steps;
        proof_decl! { let ghost said_steps = walked(named_root(field.steps@), below_root(field.steps@)).steps; }
        proof! { assert(said_steps =~= all_said(steps@)); }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= steps@.len(),
                said_steps =~= all_said(steps@),
                forall|j: int| 0 <= j < k ==> (#[trigger] said_steps[j]) is Field,
                equated(parts@[i as int]) == joined_on(*field, *table, *column),
                said_steps == walked(named_root(field.steps@), below_root(field.steps@)).steps,
                parts@ == chain_of(*join),
                i < parts@.len(),
            decreases steps@.len() - k,
        ))]
        while k < steps.len() {
            if !matches!(steps[k], Step::Field { .. }) {
                proof! {
                    assert(said_steps[k as int] == said(steps@[k as int]));
                    assert(!(said_steps[k as int] is Field));
                    assert(equated(parts@[i as int]) is None);
                }
                return None;
            }
            proof! { assert(said_steps[k as int] == said(steps@[k as int])); }
            k += 1;
        }
        tables.push(table.clone());
        keys.push((fields::written(&steps), column.clone()));
        i += 1;
    }
    let table = tables.pop()?;
    proof_decl! { let ghost all = tables@.push(table); }
    proof! {
        assert(equated(parts@.last()) == equated(parts@[i - 1]));
        assert(all[i - 1] == table);
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= tables@.len(),
            tables@.len() + 1 == parts@.len(),
            keys@.len() == parts@.len(),
            parts@ == chain_of(*join),
            equated(parts@.last()) is Some,
            (equated(parts@.last())->0).0 == table@,
            forall|j: int| 0 <= j < tables@.len() ==> (#[trigger] equated(parts@[j])) == Some(
                (tables@[j]@, (keys@[j].0@, keys@[j].1@)),
            ),
            forall|j: int| 0 <= j < k ==> (#[trigger] tables@[j])@ == table@,
        decreases tables@.len() - k,
    ))]
    while k < tables.len() {
        if tables[k].as_str() != table.as_str() {
            proof! { assert((equated(parts@[k as int])->0).0 != (equated(parts@.last())->0).0); }
            return None;
        }
        k += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < parts@.len() implies (#[trigger] equated(parts@[j])) is Some
            && (equated(parts@[j])->0).0 == table@ && (equated(parts@[j])->0).1 == (keys@[j].0@, keys@[j].1@) by {
            if j < tables@.len() {
                assert(tables@[j]@ == table@);
            } else {
                assert(parts@[j] == parts@.last());
            }
        }
        assert(pairs_of(keys@) =~= Seq::new(parts@.len(), |j: int| (equated(parts@[j])->0).1));
    }
    Some((table, keys))
}

#[verus_verify]
impl<'a> Lowering<'a, '_> {
    /// Keeps the operations of `setup` for the entity variables they are about.
    #[verus_spec(
        ensures
            parts.setup@.len() == 0 ==> *final(self) == *old(self),
            held(final(self).setup@) == held(old(self).setup@) + kept_of(*old(self), parts.setup@),
            only_setup(*old(self), *final(self)),
    )]
    pub(super) fn read_setup(&mut self, parts: &'a Query) {
        if parts.setup.is_empty() {
            proof! {
                assert(kept_of(*old(self), parts.setup@) =~= Seq::empty());
                assert(held(self.setup@) + Seq::empty() =~= held(self.setup@));
            }
            return;
        }
        self.keep_setup(parts);
    }

    /// The same where there is a `setup`.
    #[verus_spec(
        ensures
            held(final(self).setup@) == held(old(self).setup@) + kept_of(*old(self), parts.setup@),
            only_setup(*old(self), *final(self)),
    )]
    fn keep_setup(&mut self, parts: &'a Query) {
        let mut i = 0;
        proof! {
            assert(parts.setup@.take(0) =~= Seq::empty());
            assert(held(self.setup@) + Seq::empty() =~= held(self.setup@));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.setup@.len(),
                only_setup(*old(self), *self),
                held(self.setup@) == held(old(self).setup@) + kept_of(*old(self), parts.setup@.take(i as int)),
            decreases parts.setup@.len() - i,
        ))]
        while i < parts.setup.len() {
            let operation = &parts.setup[i];
            proof_decl! { let ghost was = self.setup@; }
            proof! {
                assert(parts.setup@.take(i + 1).drop_last() =~= parts.setup@.take(i as int));
                assert(parts.setup@.take(i + 1).last() == *operation);
            }
            i += 1;
            if matches!(operation.does, Does::Nothing) {
                self.session
                    .leave_out(operation.at, "`setup` has operations on the graph alone");
                continue;
            }
            let input = match &operation.variable {
                Some(name) => match self.input_named(name.as_str()) {
                    Some(k) if matches!(self.inputs[k].source, Source::Graph) => Some(k),
                    _ => None,
                },
                None => None,
            };
            match input {
                Some(input) => {
                    self.session.stage(operation.at);
                    self.setup.push((input, operation));
                    proof! {
                        assert(held(self.setup@) =~= held(was).push((input as int, *operation)));
                    }
                }
                None => self.session.leave_out(
                    operation.at,
                    "no event of the query is an entity of the graph this changes",
                ),
            }
        }
        proof! { assert(parts.setup@.take(i as int) =~= parts.setup@); }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The entity graph as an input reads it, after its operations, and the
    /// columns these need of it.
    #[verus_spec(r =>
        ensures
            exists|base: formal::Json|
                is_placed(
                    base,
                    "reference"@,
                    seq![
                        ("name"@, formal::Json::Str("graph"@)),
                        ("columns"@, listed_texts(columns_with(views(columns@), changes_of(self.setup@, input)))),
                    ],
                ) && #[trigger] operated_in_turn(
                    r.formal(),
                    base,
                    changes_of(self.setup@, input),
                    written_in(*self),
                ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    pub(super) fn graph(&self, input: usize, mut columns: Vec<String>, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost asked = views(columns@);
            let ghost written = written_in(*self);
        }
        let mut mine: Vec<&Change> = Vec::new();
        let mut i = 0;
        proof! { assert(self.setup@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.setup@.len(),
                followed(mine@) == changes_of(self.setup@.take(i as int), input),
            decreases self.setup@.len() - i,
        ))]
        while i < self.setup.len() {
            proof! {
                assert(self.setup@.take(i + 1).drop_last() =~= self.setup@.take(i as int));
                assert(self.setup@.take(i + 1).last() == self.setup@[i as int]);
            }
            let (of, operation) = self.setup[i];
            if of == input {
                proof! { assert(followed(mine@.push(operation)) =~= followed(mine@).push(*operation)); }
                mine.push(operation);
            }
            i += 1;
        }
        proof! { assert(self.setup@.take(i as int) =~= self.setup@); }
        proof_decl! { let ghost all = followed(mine@); }
        let mut n = 0;
        proof! { assert(all.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= mine@.len(),
                all == followed(mine@),
                views(columns@) == columns_with(asked, all.take(n as int)),
            decreases mine@.len() - n,
        ))]
        while n < mine.len() {
            proof! {
                assert(all.take(n + 1).drop_last() =~= all.take(n as int));
                assert(all.take(n + 1).last() == *mine@[n as int]);
            }
            proof_decl! { let ghost before = views(columns@); }
            let out = excluded(mine[n]);
            proof! {
                if out is None {
                    assert(field_names(*mine@[n as int]) =~= Seq::<Text>::empty());
                }
            }
            if let Some((_, keys)) = out {
                let mut k = 0;
                proof_decl! { let ghost fields = field_names(*mine@[n as int]); }
                proof! {
                    assert(fields =~= pairs_of(keys@).map_values(|p: (Text, Text)| p.0));
                    assert(fields.take(0) =~= Seq::empty());
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= keys@.len(),
                        fields.len() == keys@.len(),
                        forall|j: int| 0 <= j < keys@.len() ==> #[trigger] fields[j] == keys@[j].0@,
                        views(columns@) == with_each(before, fields.take(k as int)),
                    decreases keys@.len() - k,
                ))]
                while k < keys.len() {
                    proof! {
                        assert(fields.take(k + 1).drop_last() =~= fields.take(k as int));
                        assert(fields.take(k + 1).last() == keys@[k as int].0@);
                    }
                    add_once(&mut columns, &keys[k].0);
                    k += 1;
                }
                proof! { assert(fields.take(k as int) =~= fields); }
            }
            n += 1;
        }
        proof! { assert(all.take(n as int) =~= all); }
        proof_decl! { let ghost asked_of = columns@; }
        let made = Plan::reference("graph", columns);
        proof_decl! { let ghost node = made.formal(); }
        let mut plan = made.at(at, &[]);
        proof_decl! { let ghost base = plan.formal(); }
        proof! {
            assert(each(asked_of) == listed_texts(views(asked_of))) by {
                assert(each(asked_of)->List_0 =~= listed_texts(views(asked_of))->List_0);
            }
            assert(is_placed(
                base,
                "reference"@,
                seq![
                    ("name"@, formal::Json::Str("graph"@)),
                    ("columns"@, listed_texts(columns_with(asked, all))),
                ],
            )) by {
                assert(dressed(base, node));
            }
        }
        let mut n = 0;
        proof! {
            assert(all.take(0) =~= Seq::empty());
            assert(in_turn(seq![base], base, base, all.take(0), written));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= mine@.len(),
                all == followed(mine@),
                written == written_in(*self),
                operated_in_turn(plan.formal(), base, all.take(n as int), written),
            decreases mine@.len() - n,
        ))]
        while n < mine.len() {
            let operation = mine[n];
            proof_decl! { let ghost before = plan.formal(); }
            let place = self.session.place(operation.at);
            plan = if let Some((table, keys)) = excluded(operation) {
                anti_joined(plan, table.as_str(), keys.as_slice(), place)
            } else {
                // A `graph_exclude` that is not read is named as an override is.
                let name = if matches!(operation.does, Does::Append) {
                    "graph_append"
                } else {
                    "graph_override"
                };
                let text = self.session.written(operation.at);
                boxed_over(plan, name, text, place)
            };
            proof! {
                assert(all.take(n + 1).drop_last() =~= all.take(n as int));
                assert(all.take(n + 1).last() == *operation);
                assert(written(operation.at) == self.session.written_at(operation.at));
                assert(excludes(*operation) is None ==> boxed_as(
                    plan.formal(),
                    before,
                    if operation.does is Append { "graph_append"@ } else { "graph_override"@ },
                    written(operation.at),
                ));
                assert(excludes(*operation) is Some ==> joined_out(
                    plan.formal(),
                    before,
                    (excludes(*operation)->0).0,
                    (excludes(*operation)->0).1,
                ));
                assert(operated(plan.formal(), before, *operation, written(operation.at)));
                lemma_operated_next(plan.formal(), before, base, all.take(n as int), *operation, written);
                assert(all.take(n as int).push(*operation) =~= all.take(n + 1));
            }
            n += 1;
        }
        proof! { assert(all.take(n as int) =~= all); }
        plan
    }
}

/// What an operation excludes by, where it is a `graph_exclude` that is read.
#[verus_spec(r =>
    ensures
        r is Some <==> excludes(*operation) is Some,
        r matches Some(on) ==> (on.0@, pairs_of(on.1@)) == excludes(*operation)->0,
)]
fn excluded(operation: &Change) -> Option<(String, Vec<(String, String)>)> {
    match &operation.does {
        Does::Exclude(Some(join)) => exclusion(join),
        Does::Exclude(None) | Does::Override | Does::Append | Does::Nothing => None,
    }
}

/// A name at the end of some, unless it is one of them.
#[verus_spec(
    ensures
        views(final(names)@) == with_one(views(old(names)@), one@),
)]
fn add_once(names: &mut Vec<String>, one: &str) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            names@ == old(names)@,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != one@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == one {
            proof! { assert(views(names@)[i as int] == one@); }
            return;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < views(names@).len() implies views(names@)[k] != one@ by {
            assert(names@[k]@ != one@);
        }
    }
    names.push(String::from_str(one));
    proof! { assert(views(names@) =~= views(old(names)@).push(one@)); }
}

/// Whether a text is greater than another, by code point.
#[verus_spec(r =>
    ensures
        r == (texts(first@, second@) is After),
)]
fn is_after(first: &str, second: &str) -> bool {
    let (ones, others) = (characters(first), characters(second));
    let (left, right) = (ones.len(), others.len());
    let mut i = 0;
    proof! {
        assert(first@.skip(0) =~= first@);
        assert(second@.skip(0) =~= second@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ones@ == first@,
            others@ == second@,
            left == first@.len(),
            right == second@.len(),
            i <= left,
            i <= right,
            texts(first@, second@) == texts(first@.skip(i as int), second@.skip(i as int)),
        decreases left - i,
    ))]
    while i < left && i < right {
        let (a, b) = (ones[i], others[i]);
        proof! {
            assert(first@.skip(i as int)[0] == a && second@.skip(i as int)[0] == b);
        }
        if a != b {
            return (a as u32) > (b as u32);
        }
        proof! {
            assert(first@.skip(i as int).skip(1) =~= first@.skip(i + 1));
            assert(second@.skip(i as int).skip(1) =~= second@.skip(i + 1));
        }
        i += 1;
    }
    left > right
}

/// A name among some that are in order, at its place, unless it is one of them.
#[verus_spec(
    requires
        ascending(views(old(names)@)),
    ensures
        ascending(views(final(names)@)),
        forall|x: Text| #[trigger] views(final(names)@).contains(x) <==> views(old(names)@).contains(x)
            || x == one@,
)]
fn add_in_order(names: &mut Vec<String>, one: &str) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            names@ == old(names)@,
            i > 0 ==> texts(names@[i - 1]@, one@) is Before,
        ensures
            i <= names@.len(),
            names@ == old(names)@,
            i > 0 ==> texts(names@[i - 1]@, one@) is Before,
            i < names@.len() ==> !(texts(one@, names@[i as int]@) is After),
        decreases names@.len() - i,
    ))]
    while i < names.len() && is_after(one, names[i].as_str()) {
        proof! { lemma_texts(one@, names@[i as int]@); }
        i += 1;
    }
    proof_decl! { let ghost was = views(names@); }
    if i < names.len() && names[i].as_str() == one {
        proof! {
            assert(was[i as int] == one@);
            assert(was.contains(one@));
        }
        return;
    }
    proof! {
        if i < names@.len() {
            lemma_texts(one@, names@[i as int]@);
        }
    }
    let added = one.to_owned();
    names.insert(i, added);
    proof! {
        assert(views(names@) =~= was.insert(i as int, one@));
        lemma_inserted(was, i as int, one@);
    }
}

verus! {

/// A text put between the one it is after and the one it is before keeps the order.
#[verifier::spinoff_prover]
proof fn lemma_inserted(was: Seq<Text>, i: int, one: Text)
    requires
        ascending(was),
        0 <= i <= was.len(),
        i > 0 ==> texts(was[i - 1], one) is Before,
        i < was.len() ==> texts(one, was[i]) is Before,
    ensures
        ascending(was.insert(i, one)),
        forall|x: Text| #[trigger] was.insert(i, one).contains(x) <==> was.contains(x) || x == one,
{
    let now = was.insert(i, one);
    assert forall|k: int| 0 <= k < now.len() - 1 implies #[trigger] goes_before(now, k) by {
        if k < i - 1 {
            assert(now[k] == was[k] && now[k + 1] == was[k + 1]);
            assert(goes_before(was, k));
        } else if k == i - 1 {
            assert(now[k] == was[k] && now[k + 1] == one);
        } else if k == i {
            assert(now[k] == one && now[k + 1] == was[k]);
        } else {
            let j = k - 1;
            assert(now[k] == was[j] && now[k + 1] == was[j + 1]);
            assert(goes_before(was, j));
        }
    }
    assert forall|x: Text| #[trigger] now.contains(x) <==> was.contains(x) || x == one by {
        if now.contains(x) {
            let k = choose|k: int| 0 <= k < now.len() && now[k] == x;
            if k < i {
                assert(was[k] == x);
            } else if k > i {
                assert(was[k - 1] == x);
            }
        }
        if was.contains(x) {
            let k = choose|k: int| 0 <= k < was.len() && was[k] == x;
            if k < i {
                assert(now[k] == x);
            } else {
                assert(now[k + 1] == x);
            }
        }
        if x == one {
            assert(now[i] == x);
        }
    }
}

} // verus!
/// The columns of the table that some pairs equate, each once and in ascending order.
#[verus_spec(r =>
    ensures
        ascending(views(r@)),
        forall|x: Text| #[trigger] views(r@).contains(x) <==> exists|k: int|
            0 <= k < keys@.len() && (#[trigger] pairs_of(keys@)[k]).1 == x,
)]
fn columns_of(keys: &[(String, String)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    proof! { assert(views(names@) =~= Seq::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            ascending(views(names@)),
            forall|x: Text| #[trigger] views(names@).contains(x) <==> exists|k: int|
                0 <= k < i && (#[trigger] pairs_of(keys@)[k]).1 == x,
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        proof_decl! { let ghost was = views(names@); }
        add_in_order(&mut names, keys[i].1.as_str());
        proof! {
            assert(pairs_of(keys@)[i as int].1 == keys@[i as int].1@);
            assert forall|x: Text| #[trigger] views(names@).contains(x) <==> exists|k: int|
                0 <= k < i + 1 && (#[trigger] pairs_of(keys@)[k]).1 == x by {
                if was.contains(x) {
                    let k = choose|k: int| 0 <= k < i && (#[trigger] pairs_of(keys@)[k]).1 == x;
                    assert(pairs_of(keys@)[k].1 == x);
                }
            }
        }
        i += 1;
    }
    names
}

/// The terms of the fields and columns that are equal.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int| 0 <= k < keys@.len() ==> reads_the((#[trigger] r@[k]).0, pairs_of(keys@)[k].0)
            && reads_the(r@[k].1, pairs_of(keys@)[k].1),
)]
fn equal_columns(keys: &[(String, String)], place: ByteSpan) -> Vec<(Term, Term)> {
    let mut on: Vec<(Term, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            on@.len() == i,
            forall|k: int| 0 <= k < i ==> reads_the((#[trigger] on@[k]).0, pairs_of(keys@)[k].0)
                && reads_the(on@[k].1, pairs_of(keys@)[k].1),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        on.push((
            column_at(keys[i].0.as_str(), place),
            column_at(keys[i].1.as_str(), place),
        ));
        i += 1;
    }
    on
}

/// An anti join of a plan with a table on some equal columns: one address of an entity in the
/// table is a match.
#[verus_spec(r =>
    ensures
        joined_out(r.formal(), plan.formal(), table@, pairs_of(keys@)),
)]
fn anti_joined(plan: Plan, table: &str, keys: &[(String, String)], place: ByteSpan) -> Plan {
    proof_decl! {
        let ghost left = plan.formal();
        let ghost pairs = pairs_of(keys@);
    }
    let names = columns_of(keys);
    proof_decl! {
        let ghost columns = names@;
        let ghost listed = views(names@);
    }
    let made = Plan::reference(table, names);
    proof_decl! { let ghost node = made.formal(); }
    let right = made.at(place, &[]);
    proof_decl! { let ghost table_at = right.formal(); }
    proof! {
        assert(each(columns)->List_0 =~= listed_texts(listed)->List_0);
        assert(dressed(table_at, node));
    }
    let on = equal_columns(keys, place);
    proof_decl! { let ghost equal_to = on@; }
    let on = Keys::By(
        on,
        Choice::of(MissingKey::Alone),
        Some(Choice::of(ListKey::Each)),
    );
    let made = Plan::join(JoinKind::Anti, plan, right, on);
    proof_decl! { let ghost node = made.formal(); }
    let r = made.at(place, &[]);
    proof! {
        assert(dressed(r.formal(), node));
        assert(is_node(
            node,
            "join"@,
            anti_members(left, table_at, equal_to),
        )) by {
            assert(anti_members(left, table_at, equal_to) =~= seq![
                ("kind"@, JoinKind::Anti.formal()),
                ("left"@, left),
                ("right"@, table_at),
                ("on"@, each_equal(equal_to)),
            ] + seq![
                ("missing_key"@, MissingKey::Alone.formal()),
                ("list_key"@, ListKey::Each.formal()),
            ]);
        }
        assert(joins_on(r.formal(), left, table_at, table@, pairs, listed, equal_to));
    }
    r
}

/// A column of the row, placed.
#[verus_spec(r =>
    ensures
        reads_the(r, name@),
)]
fn column_at(name: &str, place: ByteSpan) -> Term {
    let made = Term::field(name, None);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(place, &[]);
    proof! {
        reveal_strlit("field");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        assert("field"@.len() == 5);
        assert("field"@[0] != "written"@[0]);
        assert(get(r.formal(), "field"@) == get(bare, "field"@));
    }
    r
}

/// The box of an operation that is not computed, over a plan: it is told what the query writes.
#[verus_spec(r =>
    ensures
        boxed_as(r.formal(), plan.formal(), name@, text@),
)]
fn boxed_over(plan: Plan, name: &str, text: &str, place: ByteSpan) -> Plan {
    proof_decl! { let ghost left = plan.formal(); }
    let said = Term::text(text);
    proof_decl! { let ghost bare = said; }
    let said = said.at(place, &[]);
    proof_decl! { let ghost term = said; }
    let of = Boxed::new(name, Why::Unsupported, vec![Argument::Of(said)]);
    proof_decl! { let ghost call = of; }
    let inputs = vec![plan];
    proof! { assert(each(inputs@)->List_0 =~= seq![left]); }
    let made = Plan::boxed(of, inputs, BoxRows::Any);
    proof_decl! { let ghost node = made.formal(); }
    let r = made.at(place, &[]);
    proof! {
        assert(dressed(r.formal(), node));
        assert(is_node(node, "box"@, box_members(call, left)));
        assert(dressed(term.formal(), bare.formal()));
        assert(says_only(bare, text@));
        assert(is_text(term, text@));
        assert(call.args@[0] == Argument::Of(term));
        assert(is_placed(r.formal(), "box"@, box_members(call, left)));
    }
    r
}
