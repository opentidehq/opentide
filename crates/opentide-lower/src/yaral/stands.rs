//! What a lowering's state means: what each column that it has a name for has
//! to hold, so that a term that reads the column is worth what the query reads.
//!
//! [`stands`] is that, for one place a column is read from. The plan that puts
//! the values in the columns is not proved yet (#5246): it has to make
//! [`stands`] true of the rows it gives. A column only gets more columns beside
//! it ([`extends`]), so what stands of a later state stood of an earlier one.
//!
//! What [`stands`] says nothing of, and what the theorem therefore does not
//! speak of, is in [`Asked::unread`]: a variable with no column where it is
//! read, a field of no input, a field above a group, and a field whose schema
//! is not its input's.
use std::collections::{BTreeMap, BTreeSet};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};

use super::fields::Input;
#[cfg(verus_keep_ghost)]
use super::fields::{self, Source, column_name, has, input_extends};
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Read};
use super::query::Stage;
use super::{Ctx, Lowering, Placeholder};
#[cfg(verus_keep_ghost)]
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- The containers of names ------------------------------------------------
/// Whether a set of names has one. vstd says nothing of the order of `String`,
/// so what the set answers is taken as it is.
pub(super) uninterp spec fn among(of: BTreeSet<String>, name: Seq<char>) -> bool;

/// Whether `defined` has a name.
pub(super) uninterp spec fn typed_here(of: BTreeMap<String, Typed>, name: Seq<char>) -> bool;

/// The inputs that bind a placeholder, where it is one.
pub(super) uninterp spec fn binding(of: BTreeMap<String, Placeholder>, name: Seq<char>) -> Option<
    Seq<usize>,
>;

/// Whether the stage an input reads has a window.
pub(super) uninterp spec fn windowed(of: BTreeMap<String, Stage>, source: Source) -> bool;

// ---- Columns ----------------------------------------------------------------
/// The schema that the fields of an input are of.
pub(super) open spec fn source_root(source: Source) -> meaning::Root {
    match source {
        Source::Graph => meaning::Root::Entity,
        Source::Detections => meaning::Root::Detection,
        _ => meaning::Root::Event,
    }
}

/// Whether a path reads this input: its variable, and its schema.
pub(super) open spec fn path_in(input: Input, p: meaning::Path) -> bool {
    p.of == input.var@ && p.root == source_root(input.source)
}

/// Whether the input has the event's own id and time as columns of the module.
pub(super) open spec fn own(source: Source) -> bool {
    source is Events || source is Detections
}

/// The fields that are the event's own columns there, by the name a path has.
pub(super) open spec fn event_column(input: Input, name: Seq<char>) -> bool {
    own(input.source) && (name == "metadata.id"@ || name == "metadata.event_timestamp"@ || name
        == "metadata.event_timestamp.seconds"@)
}

/// A path's name, whatever it ends in.
pub(super) open spec fn spelled(steps: Seq<meaning::Step>) -> Seq<char> {
    column_name(steps, true)
}

/// Which side of a join a column of an input is read from.
pub(super) open spec fn side_of(ctx: Ctx, input: usize) -> Option<Seq<char>> {
    match ctx {
        Ctx::Where { right } => Some(
            if input == right {
                "right"@
            } else {
                "left"@
            },
        ),
        _ => None,
    }
}

/// What a column of an input is called where `ctx` reads it: under the
/// variable's name above a join of several.
pub(super) open spec fn shown_name(
    l: Lowering<'_, '_>,
    ctx: Ctx,
    input: usize,
    name: Seq<char>,
) -> Seq<char> {
    if l.inputs@.len() > 1 && !(ctx is Below) && input < l.inputs@.len() && !(name.len() >= 4
        && name.take(4) == "$ph."@) {
        l.inputs@[input as int].shown@ + "."@ + name
    } else {
        name
    }
}

/// The row that a side of a join is, or the row.
pub(super) open spec fn side_row(at: Scope, side: Option<Seq<char>>) -> Seq<(Seq<char>, Value)> {
    match side {
        None => at.row,
        Some(side) => if at.of.contains_key(side) {
            at.of[side]
        } else {
            Seq::empty()
        },
    }
}

/// What a term that reads a column of an input has.
pub(super) open spec fn cell(
    l: Lowering<'_, '_>,
    ctx: Ctx,
    at: Scope,
    input: usize,
    name: Seq<char>,
) -> Value {
    one(column(Value::Map(side_row(at, side_of(ctx, input))), shown_name(l, ctx, input, name)))
}

/// A column of the row at hand, which is above the joins and the group.
pub(super) open spec fn row_cell(at: Scope, name: Seq<char>) -> Value {
    one(column(Value::Map(at.row), name))
}

/// The input that a placeholder is read from: its own below the joins, the
/// other in a join's `where`, and above them the first that binds it.
pub(super) open spec fn placed(ctx: Ctx, inputs: Seq<usize>) -> usize {
    match ctx {
        Ctx::Below(one) => one,
        Ctx::Where { right } => other_than(inputs, right),
        _ => if inputs.len() > 0 {
            inputs[0]
        } else {
            0
        },
    }
}

/// The first of some inputs that is not `right`, or `right` where none is.
pub(super) open spec fn other_than(inputs: Seq<usize>, right: usize) -> usize
    decreases inputs.len(),
{
    if inputs.len() == 0 {
        right
    } else if inputs[0] != right {
        inputs[0]
    } else {
        other_than(inputs.drop_first(), right)
    }
}

/// The value of an event's own column, where its event may not be there.
pub(super) open spec fn or_empty(v: Value, zero: Value, filled: bool) -> Value {
    if filled && v is Missing {
        zero
    } else {
        v
    }
}

// ---- What stands ------------------------------------------------------------
/// The profile's row of a function.
pub(super) open spec fn function_row(profile: Profile, name: Seq<char>) -> Option<meaning::Row> {
    match profile.row_at("function"@, name) {
        Some(row) => Some(meaning::row_of(row.lowers)),
        None => None,
    }
}

/// The query that is asked is the one being lowered, and each variable is one
/// input.
pub(super) open spec fn stands_query(l: Lowering<'_, '_>, q: Asked) -> bool {
    &&& admits(q.world.module, q.world.env)
    &&& q.search == l.search
    &&& q.text == l.session.read_text()
    &&& forall|name: Seq<char>| #[trigger] (q.row)(name) == function_row(*l.profile, name)
    &&& forall|i: int, j: int|
        0 <= i < l.inputs@.len() && 0 <= j < l.inputs@.len() && (#[trigger] l.inputs@[i]).var@ == (
        #[trigger] l.inputs@[j]).var@ ==> i == j
}

/// The fields of the inputs.
pub(super) open spec fn stands_fields(l: Lowering<'_, '_>, ctx: Ctx, at: Scope, q: Asked) -> bool {
    // A field of a UDM event or an entity is the column that a read names.
    &&& forall|i: usize, p: meaning::Path, whole: bool|
        #![trigger path_in(l.inputs@[i as int], p), column_name(p.steps, whole)]
        i < l.inputs@.len() && path_in(l.inputs@[i as int], p) && !(
        l.inputs@[i as int].source is Stage) && !event_column(l.inputs@[i as int], spelled(p.steps))
            && has(l.inputs@[i as int], column_name(p.steps, whole)) ==> (q.read)(
            if whole {
                Read::Whole(p)
            } else {
                Read::Field(p)
            },
        ) == cell(
            l,
            ctx,
            at,
            i,
            column_name(p.steps, whole),
        )
        // A stage has its columns by their names.
    &&& forall|i: usize, p: meaning::Path|
        #![trigger path_in(l.inputs@[i as int], p), spelled(p.steps)]
        i < l.inputs@.len() && path_in(l.inputs@[i as int], p)
            && l.inputs@[i as int].source is Stage && !(windowed(
            *l.stages,
            l.inputs@[i as int].source,
        ) && (spelled(p.steps) == "window_start"@ || spelled(p.steps) == "window_end"@)) ==> (
        q.read)(Read::Field(p)) == cell(l, ctx, at, i, spelled(p.steps)) && (q.read)(Read::Whole(p))
            == cell(
            l,
            ctx,
            at,
            i,
            spelled(p.steps),
        )
        // "`metadata.id` is the event's id and `metadata.event_timestamp` its time":
        // of an event that may not be there, the id reads as "".
    &&& forall|i: usize, p: meaning::Path|
        #![trigger path_in(l.inputs@[i as int], p), spelled(p.steps)]
        i < l.inputs@.len() && path_in(l.inputs@[i as int], p) && own(l.inputs@[i as int].source)
            && spelled(p.steps) == "metadata.id"@ ==> {
            let v = or_empty(
                cell(l, ctx, at, i, "$id"@),
                Value::Str(Seq::empty()),
                among_inputs(l.optional, i) && ctx is Above,
            );
            (q.read)(Read::Field(p)) == v && (q.read)(Read::Whole(p)) == v
        }
    &&& forall|i: usize, p: meaning::Path|
        #![trigger path_in(l.inputs@[i as int], p), spelled(p.steps)]
        i < l.inputs@.len() && path_in(l.inputs@[i as int], p) && own(l.inputs@[i as int].source)
            && spelled(p.steps) == "metadata.event_timestamp"@ ==> {
            let v = cell(l, ctx, at, i, "$time"@);
            (q.read)(Read::Field(p)) == v && (q.read)(Read::Whole(p)) == v
        }
}

/// Whether the set of the inputs that may have no event has one.
pub(super) uninterp spec fn among_inputs(of: BTreeSet<usize>, input: usize) -> bool;

/// The columns of the data tables.
pub(super) open spec fn stands_tables(l: Lowering<'_, '_>, ctx: Ctx, at: Scope, q: Asked) -> bool {
    forall|i: usize, table: Seq<char>, name: Seq<char>|
        #![trigger l.inputs@[i as int].var@, (q.read)(Read::Column(table, name))]
        i < l.inputs@.len() && l.inputs@[i as int].source is Table && l.inputs@[i as int].var@
            == "%"@ + table && has(l.inputs@[i as int], name) ==> (q.read)(
            Read::Column(table, name),
        ) == cell(l, ctx, at, i, name)
}

/// What a variable is: an outcome's column, a placeholder's, or nothing here.
pub(super) open spec fn variable_stands(
    l: Lowering<'_, '_>,
    ctx: Ctx,
    at: Scope,
    q: Asked,
    name: Seq<char>,
) -> bool {
    if among(l.outcomes, name) && (ctx is Grouped || (l.rows && typed_here(l.defined, name))) {
        (q.read)(Read::Variable(name)) == row_cell(at, name)
    } else if binding(l.placeholders, name) is Some && (ctx is Grouped ==> among(l.keys, name)) {
        if ctx is Grouped {
            (q.read)(Read::Variable(name)) == row_cell(at, name)
        } else {
            (q.read)(Read::Variable(name)) == cell(
                l,
                ctx,
                at,
                placed(ctx, binding(l.placeholders, name)->Some_0),
                "$ph."@ + name,
            )
        }
    } else {
        (q.unread)(Read::Variable(name))
    }
}

/// What has no column here is not read.
pub(super) open spec fn stands_unread(l: Lowering<'_, '_>, ctx: Ctx, q: Asked) -> bool {
    // A field of no input, or of another schema than its input's; above the
    // group, any field.
    &&& forall|p: meaning::Path|
        (ctx is Grouped || forall|i: int|
            0 <= i < l.inputs@.len() ==> !path_in(#[trigger] l.inputs@[i], p)) ==> #[trigger] (
        q.unread)(Read::Field(p)) && (q.unread)(
            Read::Whole(p),
        )
    // `graph.` once more is not a field of the entity.
    &&& forall|p: meaning::Path|
        p.root == meaning::Root::Entity && p.steps.len() > 1 && (
        p.steps[0] matches meaning::Step::Field(name, _) && name == "graph"@) ==> #[trigger] (
        q.unread)(Read::Field(p)) && (q.unread)(Read::Whole(p))
    &&& forall|table: Seq<char>, name: Seq<char>|
        (ctx is Grouped || forall|i: int|
            0 <= i < l.inputs@.len() ==> (#[trigger] l.inputs@[i]).var@ != "%"@ + table)
            ==> #[trigger] (q.unread)(Read::Column(table, name))
}

/// The element that stands for the path of an `any` or `all`.
pub(super) open spec fn stands_bound(l: Lowering<'_, '_>, at: Scope, q: Asked) -> bool {
    match l.quantified {
        Some((found, element)) => q.bound matches Some(bound) && bound.0 == found && worth(
            q.world,
            element,
            at,
            bound.1,
        ),
        None => q.bound is None,
    }
}

/// Whether a lowering's state stands for a query, where `ctx` reads it.
pub(super) open spec fn stands(l: Lowering<'_, '_>, ctx: Ctx, at: Scope, q: Asked) -> bool {
    &&& stands_query(l, q)
    &&& stands_fields(l, ctx, at, q)
    &&& stands_tables(l, ctx, at, q)
    &&& forall|name: Seq<char>| #[trigger] variable_stands(l, ctx, at, q, name)
    &&& stands_unread(l, ctx, q)
    &&& stands_bound(
        l,
        at,
        q,
    )
    // The window of a query with a group is a column of the row.
    &&& forall|start: bool| #[trigger]
        (q.read)(Read::Bound(start)) == row_cell(
            at,
            if start {
                "window_start"@
            } else {
                "window_end"@
            },
        )
}

// ---- What a lowering keeps --------------------------------------------------
/// Whether a lowering is another with more columns: nothing else that
/// [`stands`] reads has changed.
pub(super) open spec fn extends(old: Lowering<'_, '_>, new: Lowering<'_, '_>) -> bool {
    &&& new.search == old.search && new.profile == old.profile && new.rows == old.rows
    &&& new.session.read_text() == old.session.read_text()
    &&& new.stages == old.stages && new.placeholders == old.placeholders
    &&& new.outcomes == old.outcomes && new.defined == old.defined && new.keys == old.keys
    &&& new.optional == old.optional && new.quantified == old.quantified
    &&& new.inputs@.len() == old.inputs@.len()
    &&& forall|i: int|
        0 <= i < old.inputs@.len() ==> input_extends(#[trigger] old.inputs@[i], new.inputs@[i])
}

pub(super) proof fn lemma_extends_itself(l: Lowering<'_, '_>)
    ensures
        extends(l, l),
{
    assert forall|i: int| 0 <= i < l.inputs@.len() implies input_extends(
        #[trigger] l.inputs@[i],
        l.inputs@[i],
    ) by {
        fields::lemma_extends_refl(l.inputs@[i]);
    }
}

pub(super) proof fn lemma_extends_twice(
    a: Lowering<'_, '_>,
    b: Lowering<'_, '_>,
    c: Lowering<'_, '_>,
)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
    assert forall|i: int| 0 <= i < a.inputs@.len() implies input_extends(
        #[trigger] a.inputs@[i],
        c.inputs@[i],
    ) by {
        fields::lemma_extends_trans(a.inputs@[i], b.inputs@[i], c.inputs@[i]);
    }
}

/// What stands of a later state stood of an earlier one.
pub(super) proof fn lemma_stood(
    a: Lowering<'_, '_>,
    b: Lowering<'_, '_>,
    ctx: Ctx,
    at: Scope,
    q: Asked,
)
    requires
        extends(a, b),
        stands(b, ctx, at, q),
    ensures
        stands(a, ctx, at, q),
{
    hide(admits);
    assert forall|i: int| 0 <= i < a.inputs@.len() implies {
        let (x, y) = (#[trigger] a.inputs@[i], b.inputs@[i]);
        x.var == y.var && x.shown == y.shown && x.source == y.source
    } by {
        assert(input_extends(a.inputs@[i], b.inputs@[i]));
    }
    assert forall|i: usize, name: Seq<char>|
        i < a.inputs@.len() && #[trigger] has(a.inputs@[i as int], name) implies has(
        b.inputs@[i as int],
        name,
    ) by {
        fields::lemma_has_kept(a.inputs@[i as int], b.inputs@[i as int], name);
    }
    assert forall|i: usize, name: Seq<char>| i < a.inputs@.len() implies #[trigger] cell(
        a,
        ctx,
        at,
        i,
        name,
    ) == cell(b, ctx, at, i, name) by {
        assert(a.inputs@[i as int].shown == b.inputs@[i as int].shown);
    }
    assert(stands_query(a, q)) by {
        assert forall|i: int, j: int|
            0 <= i < a.inputs@.len() && 0 <= j < a.inputs@.len() && (#[trigger] a.inputs@[i]).var@
                == (#[trigger] a.inputs@[j]).var@ implies i == j by {
            assert(a.inputs@[i].var == b.inputs@[i].var && a.inputs@[j].var == b.inputs@[j].var);
        }
    }
    assert(stands_fields(a, ctx, at, q)) by {
        assert forall|i: usize, p: meaning::Path, whole: bool|
            #![trigger path_in(a.inputs@[i as int], p), column_name(p.steps, whole)]
            i < a.inputs@.len() && path_in(a.inputs@[i as int], p) && !(
            a.inputs@[i as int].source is Stage) && !event_column(
                a.inputs@[i as int],
                spelled(p.steps),
            ) && has(a.inputs@[i as int], column_name(p.steps, whole)) implies (q.read)(
            if whole {
                Read::Whole(p)
            } else {
                Read::Field(p)
            },
        ) == cell(a, ctx, at, i, column_name(p.steps, whole)) by {
            assert(a.inputs@[i as int].var == b.inputs@[i as int].var);
            assert(path_in(b.inputs@[i as int], p));
        }
        assert forall|i: usize, p: meaning::Path|
            #![trigger path_in(a.inputs@[i as int], p), spelled(p.steps)]
            i < a.inputs@.len() && path_in(a.inputs@[i as int], p) implies path_in(
            b.inputs@[i as int],
            p,
        ) && b.inputs@[i as int].source == a.inputs@[i as int].source by {
            assert(a.inputs@[i as int].var == b.inputs@[i as int].var);
        }
    }
    assert(stands_tables(a, ctx, at, q)) by {
        assert forall|i: usize, table: Seq<char>, name: Seq<char>|
            #![trigger a.inputs@[i as int].var@, (q.read)(Read::Column(table, name))]
            i < a.inputs@.len() && a.inputs@[i as int].source is Table && a.inputs@[i as int].var@
                == "%"@ + table && has(a.inputs@[i as int], name) implies (q.read)(
            Read::Column(table, name),
        ) == cell(a, ctx, at, i, name) by {
            assert(a.inputs@[i as int].var == b.inputs@[i as int].var);
            assert(b.inputs@[i as int].var@ == "%"@ + table);
        }
    }
    assert forall|name: Seq<char>| #[trigger] variable_stands(a, ctx, at, q, name) by {
        assert(variable_stands(b, ctx, at, q, name));
        if binding(a.placeholders, name) is Some {
            let inputs = binding(a.placeholders, name)->Some_0;
            let i = placed(ctx, inputs);
            if i < a.inputs@.len() {
                assert(cell(a, ctx, at, i, "$ph."@ + name) == cell(b, ctx, at, i, "$ph."@ + name));
            } else {
                assert(shown_name(a, ctx, i, "$ph."@ + name) == shown_name(
                    b,
                    ctx,
                    i,
                    "$ph."@ + name,
                ));
            }
        }
    }
    assert(stands_unread(a, ctx, q)) by {
        assert forall|p: meaning::Path|
            (ctx is Grouped || forall|i: int|
                0 <= i < a.inputs@.len() ==> !path_in(
                    #[trigger] a.inputs@[i],
                    p,
                )) implies #[trigger] (q.unread)(Read::Field(p)) && (q.unread)(Read::Whole(p)) by {
            if !(ctx is Grouped) {
                assert forall|i: int| 0 <= i < b.inputs@.len() implies !path_in(
                    #[trigger] b.inputs@[i],
                    p,
                ) by {
                    assert(a.inputs@[i].var == b.inputs@[i].var);
                    assert(!path_in(a.inputs@[i], p));
                }
            }
        }
        assert forall|p: meaning::Path|
            p.root == meaning::Root::Entity && p.steps.len() > 1 && (
            p.steps[0] matches meaning::Step::Field(name, _) && name
                == "graph"@) implies #[trigger] (q.unread)(Read::Field(p)) && (q.unread)(
            Read::Whole(p),
        ) by {}
        assert forall|table: Seq<char>, name: Seq<char>|
            (ctx is Grouped || forall|i: int|
                0 <= i < a.inputs@.len() ==> (#[trigger] a.inputs@[i]).var@ != "%"@
                    + table) implies #[trigger] (q.unread)(Read::Column(table, name)) by {
            if !(ctx is Grouped) {
                assert forall|i: int| 0 <= i < b.inputs@.len() implies (
                #[trigger] b.inputs@[i]).var@ != "%"@ + table by {
                    assert(a.inputs@[i].var == b.inputs@[i].var);
                }
            }
        }
    }
}

} // verus!
