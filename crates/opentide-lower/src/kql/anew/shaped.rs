//! The columns of an `mv-apply` whose pipeline makes its rows anew (#5243): the meaning says them
//! of the shape of each stage, and of what the stage makes.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::super::Kql;
use super::super::applied_plan::{
    covers_applied, lemma_columns_alike, lemma_same_lists, walks_chosen,
};
use super::super::applied_rows::lemma_applied_stages;
use super::super::meaning::tables::expanded::{
    applied, applied_columns, applied_stages, as_named, expanded, names_once, stages_of, sub_table,
    well_listed,
};
use super::super::meaning::tables::shapes::{shape_applied, shape_step};
use super::super::meaning::tables::step;
use super::super::meaning::{Asked, Tabled};
use super::super::sorted::order_is_read;
use super::super::sourced::{lemma_kind_shape, same_columns};
use super::super::staged::{
    after_stage, after_stages, at_work, carries, covers_applied_anew, covers_stage, sees,
    walks_stage_by,
};
use super::super::tree::{Does, Expand, Stage};
use super::super::types::{Table, Type};
use super::base::{lemma_one_alike, names_in, one_of};
use super::covered::{covers_one, expansion, is_kind, is_passed, walks_anew};
use super::listed::lemma_plain_lists;

verus! {

/// The shapes of such stages are the columns of what they make, from two tables of the same ones.
#[verifier::spinoff_prover]
proof fn lemma_shapes(
    q: Asked,
    start: Tabled,
    other: Tabled,
    some: Tabled,
    s: Stage,
    of: Seq<Stage>,
    n: nat,
)
    requires
        s.is matches Does::Apply(_, stages, _) && stages@ == of,
        same_columns(other, start),
        n <= of.len(),
        each_covered(q, some, of),
    ensures
        same_columns(shape_applied(q, other, s, n), after_stages(q, start, of, n)),
    decreases n,
{
    hide(after_stage);
    hide(shape_step);
    hide(shape_applied);
    hide(covers_stage);
    lemma_shape_begins(q, other, s, n);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_shapes(q, start, other, some, s, of, m);
        let st = of[m as int];
        assert(is_kind(st));
        assert(covered_at(q, some, of, m as int));
        assert(after_stages(q, start, of, n) == after_stage(q, after_stages(q, start, of, m), st));
        lemma_kind_shape(
            q,
            shape_applied(q, other, s, m),
            after_stages(q, start, of, m),
            after_stages(q, some, of, m),
            st,
        );
    }
}

/// The columns after one more stage, said where nothing else is read.
#[verifier::spinoff_prover]
proof fn lemma_shape_begins(q: Asked, start: Tabled, s: Stage, n: nat)
    requires
        s.is matches Does::Apply(_, stages, _) && n <= stages@.len(),
    ensures
        n == 0 ==> shape_applied(q, start, s, n) == start,
        s.is matches Does::Apply(_, stages, _) && (n > 0 ==> shape_applied(q, start, s, n)
            == shape_step(q, shape_applied(q, start, s, (n - 1) as nat), stages@[n - 1])),
{
}

/// The columns that an `mv-apply` of plain lists leaves, said alone.
#[verifier::spinoff_prover]
proof fn lemma_shape_left(q: Asked, t: Tabled, s: Stage, x: Expand)
    requires
        s.is matches Does::Apply(y, _, _) && y == x,
        well_listed(t, x),
        as_named(t.columns, x, false) == x,
    ensures
        ({
            let shape = shape_applied(q, sub_table(t, x, none_of()), s, stages_of(s));
            shape_step(q, t, s) == (Tabled {
                columns: applied_columns(t, x, shape),
                open: t.open || shape.open,
                ..t
            })
        }),
{
}

/// The same of what it means.
#[verifier::spinoff_prover]
proof fn lemma_applied_left(q: Asked, t: Tabled, s: Stage, x: Expand)
    requires
        s.is matches Does::Apply(y, _, _) && y == x,
        well_listed(t, x),
        as_named(t.columns, x, false) == x,
    ensures
        ({
            let shape = applied_stages(q, sub_table(t, x, none_of()), s, stages_of(s));
            applied(q, t, s) == (Tabled {
                columns: applied_columns(t, x, shape),
                open: t.open || shape.open,
                may: applied(q, t, s).may,
                ..t
            })
        }),
        step(q, t, s) == applied(q, t, s),
{
}

/// Each stage of such an `mv-apply` is covered over what the ones before it make.
#[verifier::spinoff_prover]
proof fn lemma_covers_each(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    params: Map<Text, Value>,
    k: int,
)
    requires
        covers_applied_anew(q, t, s),
        is_passed(q, t, s, cols, none_of_row(), params),
        s.is matches Does::Apply(_, of, _) && 0 <= k < of@.len(),
    ensures
        s.is matches Does::Apply(_, of, _) && covered_at(
            q,
            expanded(q, one_of(t, cols, none_of_row(), params), expansion(s)),
            of@,
            k,
        ),
{
    hide(after_stages);
    hide(covers_one);
    hide(super::covered::covers_apart);
}

/// Whether each stage is of the kind, and covered over what the ones before it make.
spec fn each_covered(q: Asked, some: Tabled, of: Seq<Stage>) -> bool {
    &&& forall|k: int| 0 <= k < of.len() ==> is_kind(#[trigger] of[k])
    &&& forall|k: int| #[trigger] covered_at(q, some, of, k)
}

/// Whether the stage with this number is covered over what the ones before it make.
spec fn covered_at(q: Asked, some: Tabled, of: Seq<Stage>, k: int) -> bool {
    0 <= k < of.len() ==> covers_stage(q, after_stages(q, some, of, k as nat), of[k])
}

/// Those of such an `mv-apply` are.
#[verifier::spinoff_prover]
proof fn lemma_each_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    params: Map<Text, Value>,
)
    requires
        covers_applied_anew(q, t, s),
        is_passed(q, t, s, cols, none_of_row(), params),
    ensures
        s.is matches Does::Apply(x, of, _) && well_listed(t, x) && as_named(t.columns, x, false)
            == x && of@.len() == stages_of(s) && each_covered(
            q,
            expanded(q, one_of(t, cols, none_of_row(), params), expansion(s)),
            of@,
        ),
{
    hide(after_stages);
    hide(covers_stage);
    hide(covers_applied_anew);
    hide(is_passed);
    hide(is_kind);
    hide(expanded);
    hide(one_of);
    hide(well_listed);
    hide(as_named);
    hide(expansion);
    lemma_lists_named(q, t, s, cols, params);
    if let Does::Apply(_, of, _) = s.is {
        let some = expanded(q, one_of(t, cols, none_of_row(), params), expansion(s));
        assert forall|k: int| #[trigger] covered_at(q, some, of@, k) by {
            if 0 <= k < of@.len() {
                lemma_covers_each(q, t, s, cols, params, k);
            }
        }
    }
}

/// The row without any column.
spec fn none_of_row() -> Record {
    Seq::empty()
}

/// Its lists have names, and are columns of the table or computed.
#[verifier::spinoff_prover]
proof fn lemma_lists_named(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    params: Map<Text, Value>,
)
    requires
        covers_applied_anew(q, t, s),
        is_passed(q, t, s, cols, none_of_row(), params),
    ensures
        s.is matches Does::Apply(x, of, _) && well_listed(t, x) && as_named(t.columns, x, false)
            == x && forall|k: int| 0 <= k < of@.len() ==> is_kind(#[trigger] of@[k]),
{
    hide(after_stages);
    hide(covers_stage);
    reveal_with_fuel(covers_applied_anew, 1);
    if let Does::Apply(x, of, _) = s.is {
        let none = none_of_row();
        assert(covers_one(q, t, s, cols, none, params));
        lemma_one_alike(t, cols, none, params);
        lemma_plain_lists(one_of(t, cols, none, params), t, x, names_in(cols));
    }
}

/// The columns that the pipeline leaves are the same, whichever way they are said.
#[verifier::spinoff_prover]
proof fn lemma_shapes_same(
    q: Asked,
    was: Tabled,
    before: Tabled,
    some: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
)
    requires
        s.is matches Does::Apply(y, stages, _) && y == x && stages@ == of,
        same_columns(was, before),
        each_covered(q, some, of),
    ensures
        ({
            let (a, b) = (sub_table(was, x, none_of()), sub_table(before, x, none_of()));
            let made = applied_stages(q, b, s, of.len());
            &&& same_columns(shape_applied(q, a, s, of.len()), made)
            &&& same_columns(shape_applied(q, b, s, of.len()), made)
        }),
{
    hide(after_stage);
    hide(shape_step);
    hide(shape_applied);
    hide(covers_stage);
    hide(applied_columns);
    hide(well_listed);
    let (start, other) = (sub_table(before, x, none_of()), sub_table(was, x, none_of()));
    lemma_same_lists(was, before, x);
    assert(same_columns(other, start));
    assert(same_columns(start, start));
    lemma_shapes(q, start, other, some, s, of, of.len());
    lemma_shapes(q, start, start, some, s, of, of.len());
    assert forall|k: int| 0 <= k < of.len() implies !((#[trigger] of[k]).is is Sort) by {
        assert(is_kind(of[k]));
    }
    lemma_applied_stages(q, start, s, of.len());
}

/// The same once those columns are put into the table's.
#[verifier::spinoff_prover]
proof fn lemma_same_end(q: Asked, was: Tabled, before: Tabled, s: Stage, x: Expand)
    requires
        same_columns(was, before),
        s.is matches Does::Apply(y, _, _) && y == x,
        well_listed(before, x),
        as_named(before.columns, x, false) == x,
        ({
            let (a, b) = (sub_table(was, x, none_of()), sub_table(before, x, none_of()));
            let made = applied_stages(q, b, s, stages_of(s));
            &&& same_columns(shape_applied(q, a, s, stages_of(s)), made)
            &&& same_columns(shape_applied(q, b, s, stages_of(s)), made)
        }),
    ensures
        same_columns(shape_step(q, was, s), after_stage(q, before, s)),
        after_stage(q, before, s) == applied(q, before, s),
{
    hide(applied_columns);
    hide(applied_stages);
    hide(applied);
    hide(shape_step);
    hide(shape_applied);
    hide(well_listed);
    hide(sub_table);
    hide(as_named);
    hide(step);
    let made = applied_stages(q, sub_table(before, x, none_of()), s, stages_of(s));
    let a = shape_applied(q, sub_table(before, x, none_of()), s, stages_of(s));
    let b = shape_applied(q, sub_table(was, x, none_of()), s, stages_of(s));
    lemma_same_lists(was, before, x);
    lemma_columns_alike(before, x, a, made);
    lemma_columns_alike(before, x, b, made);
    assert(applied_columns(was, x, b) == applied_columns(before, x, b));
    lemma_shape_left(q, was, s, x);
    lemma_shape_left(q, before, s, x);
    lemma_applied_left(q, before, s, x);
}

/// What a covered `mv-apply` of the kind makes of a table's columns does not depend on its rows.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_anew_same(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        same_columns(was, before),
        covers_applied_anew(q, before, s),
    ensures
        same_columns(shape_step(q, was, s), after_stage(q, before, s)),
        after_stage(q, before, s) == applied(q, before, s),
{
    hide(after_stages);
    hide(covers_one);
    hide(covers_stage);
    hide(applied_columns);
    hide(applied_stages);
    hide(applied);
    hide(step);
    hide(shape_step);
    hide(shape_applied);
    hide(well_listed);
    hide(sub_table);
    hide(covers_applied_anew);
    hide(is_passed);
    hide(is_kind);
    hide(expanded);
    hide(as_named);
    hide(after_stage);
    hide(same_columns);
    hide(one_of);
    hide(each_covered);
    let none = none_of_row();
    let (cols, params) = choose|cols: Seq<(String, Type)>, params: Map<Text, Value>| #[trigger]
        is_passed(q, before, s, cols, none, params);
    assert(is_passed(q, before, s, cols, none, params) && s.is is Apply) by {
        lemma_some_passed(q, before, s);
    }
    if let Does::Apply(x, of, _) = s.is {
        let some = expanded(q, one_of(before, cols, none, params), expansion(s));
        lemma_each_covered(q, before, s, cols, params);
        lemma_shapes_same(q, was, before, some, s, x, of@);
        lemma_same_end(q, was, before, s, x);
    }
}

/// Some columns are passed on, for a row without any.
proof fn lemma_some_passed(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_anew(q, t, s),
    ensures
        s.is is Apply,
        exists|cols: Seq<(String, Type)>, params: Map<Text, Value>| #[trigger]
            is_passed(q, t, s, cols, none_of_row(), params),
{
    hide(covers_one);
    hide(covers_stage);
    hide(is_passed);
    reveal_with_fuel(covers_applied_anew, 1);
    let none: Record = Seq::empty();
    assert(none_of_row() == none);
}

/// No rows.
spec fn none_of() -> Seq<Record> {
    Seq::empty()
}

/// A covered `mv-apply` is covered one way or the other.
#[verifier::spinoff_prover]
proof fn lemma_either_way(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Apply,
        covers_stage(q, t, s),
    ensures
        covers_applied(q, t, s) || covers_applied_anew(q, t, s),
{
}

/// The walk of such an `mv-apply` is that of the stage, where the other way took none.
pub(in crate::kql) proof fn lemma_anew_stage(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        of.is is Apply,
        walks_chosen(k.ordered, k, from, k, Err(from), of),
        walks_anew(k.ordered, k, from, after, Ok(to), of),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    hide(applied);
    hide(carries);
    hide(after_stage);
    hide(covers_applied_anew);
    hide(covers_applied);
    hide(covers_stage);
    hide(at_work);
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        lemma_either_way(q, t, of);
        assert(k.ordered == order_is_read(q.names)) by {
            reveal(at_work);
        }
        assert(!covers_applied(q, t, of));
        lemma_anew_same(q, t, t, of);
    }
}

} // verus!
