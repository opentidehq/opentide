//! What the proof covers of an `mv-apply` whose pipeline makes its rows anew (#5243), and what
//! the walk of one promises.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::Stop;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use crate::esql::value::doubled;
use super::super::Kql;
use super::super::applied_sparse::plain_columns;
use super::super::applied_where::adds_only;
use super::super::frame::known;
use super::super::kept::covers_kept;
use super::super::meaning::tables::expanded::{applied, expands};
use super::super::meaning::{Asked, Tabled};
use super::super::sorted::order_is_read;
use super::super::staged::{at_work, carries, covers_expansion, sees};
use super::super::tree::{Does, Name, Stage};
use super::super::types::{Table, Type};
use super::base::{one_of, passes};
use super::full::is_anew;
use super::returned::{covers_anew, ends_as, hides_well};
use super::stands::{apart, may_be_row, texts_of};

verus! {

/// The `mv-expand` of the lists of an `mv-apply`.
pub(in crate::kql) open spec fn expansion(s: Stage) -> Stage {
    match s.is {
        Does::Apply(x, _, _) => Stage { is: Does::Expand(x), at: s.at },
        _ => s,
    }
}

/// Whether a name is one of these.
pub(in crate::kql) open spec fn is_asked(names: Seq<Name>, name: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k]).text@ == name
}

/// The columns of a table that an `mv-apply` passes on, which writes these names.
pub(in crate::kql) open spec fn passed_of(columns: Seq<(Text, Type)>, names: Seq<Name>) -> Seq<
    (Text, Type),
> {
    columns.filter(|c: (Text, Type)| is_asked(names, c.0))
}

/// A stage of a kind that is shown in such a pipeline.
pub(in crate::kql) open spec fn is_kind(s: Stage) -> bool {
    match s.is {
        Does::Count(_) | Does::Project(_) | Does::Summarize(..) => true,
        Does::Where(Some(_)) | Does::Take(..) | Does::Top(_, Some(_)) | Does::Extend(_) => true,
        _ => false,
    }
}

/// Whether all are, and one makes its rows anew.
pub(in crate::kql) open spec fn kinds_anew(of: Seq<Stage>) -> bool {
    &&& forall|k: int| 0 <= k < of.len() ==> is_kind(#[trigger] of[k])
    &&& is_anew(of, of.len())
}

/// Whether an `mv-apply` is one whose stages may leave each row of the table as it is: of `where`
/// and `extend`, with a `project` at the end or none. Those are
/// [`super::super::applied_plan::covers_applied`]'s, and not covered here.
pub(in crate::kql) open spec fn stays_in_place(of: Seq<Stage>) -> bool {
    adds_only(of) || (of.len() > 0 && of.last().is is Project && adds_only(of.drop_last()))
}

/// Whether these parameters pass a row on: one that the table may have, or the row without any
/// column, by which alone the columns of the pipeline are told where the table has no row.
pub(in crate::kql) open spec fn is_passed(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
) -> bool {
    &&& s.is matches Does::Apply(x, _, _) && x.asked matches Some(names) && known(cols)
        == passed_of(t.columns, names@)
    &&& passes(params, cols, row)
    &&& may_be_row(q, t, row) || row.len() == 0
}

/// What is asked of one row: that the pipeline is covered over the table of it, and that no
/// column of it, nor of the pipeline, has the name of one that holds what is passed on.
pub(in crate::kql) open spec fn covers_one(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
) -> bool {
    let ex = expansion(s);
    let one = one_of(t, cols, row, params);
    let was = ends_as(q, t, s, ex, cols, row, params);
    &&& covers_anew(q, t, s, ex, cols, row, params)
    &&& !was.open && plain_columns(was.columns) && apart(was.columns)
    &&& s.is matches Does::Apply(x, _, _) && {
        &&& covers_expansion(q, one, x) && !covers_kept(q, one, x)
        &&& may_be_row(q, t, row) ==> hides_well(t, x, was, texts_of(cols), row) && !expands(
            q,
            t,
            s,
            row,
            Err(Stop::Row),
        )
    }
}

/// What is asked of such an `mv-apply` but for its stages, each of which has to be covered over
/// the table that the ones before it make of a row ([`super::super::staged::covers_stage`]).
pub(in crate::kql) open spec fn covers_apart(q: Asked, t: Tabled, s: Stage) -> bool {
    &&& s.is matches Does::Apply(x, of, _) && x.asked is Some && x.index is None && x.limit is None
        && kinds_anew(of@) && !stays_in_place(of@)
    &&& !t.open && t.beside is None && t.stored == Map::<Text, Text>::empty()
    &&& apart(t.columns)
    &&& forall|i: int|
        0 <= i < t.columns.len() ==> doubled((#[trigger] t.columns[i]).0) == t.columns[i].0
            && q.names.contains(t.columns[i].0)
    &&& exists|cols: Seq<(String, Type)>, params: Map<Text, Value>| #[trigger]
        is_passed(q, t, s, cols, Seq::empty(), params)
    &&& forall|cols: Seq<(String, Type)>, row: Record, params: Map<Text, Value>| #[trigger]
        is_passed(q, t, s, cols, row, params) ==> covers_one(q, t, s, cols, row, params)
}

/// What the walk of such an `mv-apply` promises: of each that is covered it makes a table, and
/// what that gives, the meaning allows.
pub(in crate::kql) open spec fn walks_anew(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    made: Result<Table, Table>,
    s: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && super::super::staged::covers_applied_anew(
            q,
            t,
            s,
        ) && ordered == order_is_read(q.names) ==> (made matches Ok(to) && carries(
            before,
            from,
            after,
            to,
            q,
            t,
            applied(q, t, s),
        ))
}

} // verus!
