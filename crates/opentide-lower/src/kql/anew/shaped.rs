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
use super::super::applied_plan::{lemma_columns_alike, lemma_same_lists, walks_chosen};
use super::super::applied_rows::lemma_applied_stages;
use super::super::meaning::tables::expanded::{
    applied, applied_columns, applied_stages, as_named, expanded, names_once, sub_table, well_listed,
};
use super::super::meaning::tables::shapes::{shape_applied, shape_step};
use super::super::meaning::{Asked, Tabled};
use super::super::sorted::order_is_read;
use super::super::sourced::{lemma_kind_shape, same_columns};
use super::super::staged::{
    after_stage, after_stages, at_work, carries, covers_applied_anew, covers_stage, sees,
    walks_stage_by,
};
use super::super::tree::{Does, Stage};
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
        forall|k: int| 0 <= k < of.len() ==> is_kind(#[trigger] of[k]),
        forall|k: int|
            0 <= k < of.len() ==> covers_stage(
                q,
                after_stages(q, some, of, k as nat),
                #[trigger] of[k],
            ),
    ensures
        same_columns(shape_applied(q, other, s, n), after_stages(q, start, of, n)),
    decreases n,
{
    hide(after_stage);
    hide(shape_step);
    hide(covers_stage);
    reveal_with_fuel(shape_applied, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_shapes(q, start, other, some, s, of, m);
        let st = of[m as int];
        lemma_kind_shape(
            q,
            shape_applied(q, other, s, m),
            after_stages(q, start, of, m),
            after_stages(q, some, of, m),
            st,
        );
    }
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
    hide(shape_applied);
    reveal_with_fuel(covers_applied_anew, 1);
    let (cols, params) = choose|cols: Seq<(String, Type)>, params: Map<Text, Value>| #[trigger]
        is_passed(q, before, s, cols, Seq::empty(), params);
    let none: Record = Seq::empty();
    if let Does::Apply(x, of, _) = s.is {
        let n = of@.len();
        let some = expanded(q, one_of(before, cols, none, params), expansion(s));
        assert forall|k: int| 0 <= k < of@.len() implies covers_stage(
            q,
            after_stages(q, some, of@, k as nat),
            #[trigger] of@[k],
        ) by {
            assert(is_passed(q, before, s, cols, none, params));
        }
        assert(well_listed(before, x) && as_named(before.columns, x, false) == x) by {
            reveal(covers_one);
            assert(covers_one(q, before, s, cols, none, params));
            lemma_one_alike(before, cols, none, params);
            lemma_plain_lists(
                one_of(before, cols, none, params),
                before,
                x,
                names_in(cols),
            );
        }
        lemma_same_lists(was, before, x);
        let (start, other) = (sub_table(before, x, none_of()), sub_table(was, x, none_of()));
        assert(same_columns(other, start));
        assert(same_columns(start, start));
        lemma_shapes(q, start, other, some, s, of@, n);
        lemma_shapes(q, start, start, some, s, of@, n);
        assert forall|k: int| 0 <= k < of@.len() implies !((#[trigger] of@[k]).is is Sort) by {
            assert(is_kind(of@[k]));
        }
        lemma_applied_stages(q, start, s, n);
        let made = applied_stages(q, start, s, n);
        let (a, b) = (shape_applied(q, start, s, n), shape_applied(q, other, s, n));
        assert(same_columns(a, made) && same_columns(b, made));
        lemma_columns_alike(before, x, a, made);
        lemma_columns_alike(before, x, b, made);
        assert(applied_columns(was, x, b) == applied_columns(before, x, b));
        reveal_with_fuel(shape_step, 1);
        reveal_with_fuel(applied, 1);
        assert(shape_step(q, was, s).columns == applied_columns(was, x, b));
        assert(shape_step(q, before, s).columns == applied_columns(before, x, a));
        assert(applied(q, before, s).columns == applied_columns(before, x, made));
    }
}

/// No rows.
spec fn none_of() -> Seq<Record> {
    Seq::empty()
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
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        assert(covers_applied_anew(q, t, of));
        lemma_anew_same(q, t, t, of);
    }
}

} // verus!
