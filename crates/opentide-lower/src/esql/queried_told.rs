//! Where a run has the column of a query in parentheses: a module that holds its two plans, each
//! evaluated once, gives in the second what is found in the rows of the first.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Expr, Pipeline, Says};
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::expr::Lower;
use super::fits::{cols_of, extends, finds_in, no_query};
use super::meaning::one_column;
use super::queried_found::{column_values, is_findings, lemma_finds, not_nested};
use super::queried_proof::{found_under, has_table, is_found, reads_found};
use super::several_proof::{Run, may_lead, ran};
use super::staged::{How, is_read, is_table, lemma_named_read, once_of, once_place, with_left};
use super::stages::only_column;
use super::steps::is_begun;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, says_plan, says_term};
use crate::session::is_named;

verus! {

/// Whether the plans of a module have the two of a query in parentheses: that of its rows, and
/// behind it that of what is found in them.
pub(super) open spec fn has_both(named: Seq<(Text, formal::Json)>, sub: Pipeline) -> bool {
    exists|i: int, j: int| #[trigger] both_at(named, sub, i, j)
}

/// The same, with their places.
pub(super) open spec fn both_at(
    named: Seq<(Text, formal::Json)>,
    sub: Pipeline,
    i: int,
    j: int,
) -> bool {
    &&& 0 <= i < j < named.len()
    &&& named[i].0 == found_under(sub.at, true)
    &&& named[j].0 == found_under(sub.at, false)
    &&& is_findings(named[j].1, found_under(sub.at, true))
}

/// Whether a term is a field of the row, of this name.
pub(super) open spec fn reads_field(of: Term, stored: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means::Term::Field(stored, None)
}

/// Whether the plan of the rows is that of a lowered query ([`ran`]), with its one column.
pub(super) open spec fn rows_at(
    named: Seq<(Text, formal::Json)>,
    run: Run<'_>,
    i: int,
    set: Seq<(String, Term)>,
) -> bool {
    let cols = cols_of(run.now.env);
    &&& 0 <= i < named.len()
    &&& run.now.s.named() == named.take(i)
    &&& set.len() == 1 && set[0].0@ == "value"@
    &&& is_node(
        named[i].1,
        "map"@,
        seq![("input"@, run.r), ("set"@, each_pair(set)), ("keep"@, each(Seq::<String>::empty()))],
    )
    &&& forall|name: Text| #[trigger]
        only_column(cols, name) && !run.now.env.open ==> reads_field(
            set[0].1,
            cols.known[name].stored,
        )
}

/// Whether a lowering has made the two plans of a query in parentheses, behind those it had.
pub(super) open spec fn makes_both(before: Lower<'_>, after: Lower<'_>, sub: Pipeline) -> bool {
    &&& has_both(after.s.named(), sub)
    &&& may_lead(sub) ==> exists|run: Run<'_>, i: int, set: Seq<(String, Term)>|
        {
            &&& #[trigger] rows_at(after.s.named(), run, i, set)
            &&& both_at(after.s.named(), sub, i, i + 1)
            &&& ran(run, sub)
            &&& is_begun(run.first, sub)
            &&& run.first.text@ == before.text@
            &&& run.first.s == before.s
        }
}

/// Whether the lowering has made the two plans of a query in parentheses, unless it had them,
/// behind what the value that is looked for may have named.
pub(super) open spec fn has_found(before: Lower<'_>, after: Lower<'_>, sub: Pipeline) -> bool {
    exists|mid: Lower<'_>| extends(before, mid) && #[trigger] found_by(mid, after, sub)
}

/// The same right before they are made.
pub(super) open spec fn found_by(before: Lower<'_>, after: Lower<'_>, sub: Pipeline) -> bool {
    !is_named(before.s.named(), found_under(sub.at, false)) ==> makes_both(before, after, sub)
}

/// Whether the column of a query in parentheses is what the plan of its rows has. Both plans
/// are evaluated once. [`one_column`] leaves open which rows a query has that takes some of
/// them, and their order: those of the run are one answer.
pub(super) open spec fn found_at(h: How, sub: Pipeline) -> bool {
    &&& has_both(h.named, sub)
    &&& once_of(h.t, found_under(sub.at, false)) is Some
    &&& once_of(h.t, found_under(sub.at, true)) matches Some(rows) && {
        &&& one_column(h.t.env, h.t.now, sub) == column_values(rows)
        &&& forall|k: int| 0 <= k < rows.len() ==> not_nested(#[trigger] column_values(rows)[k])
    }
}

/// The same of each query that a condition looks in.
pub(super) open spec fn found_told(h: How, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> found_told(h, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> found_told(h, #[trigger] parts@[i]),
        Says::Not(x) => found_told(h, *x),
        Says::InQuery(_, _, sub) => found_at(h, *sub),
        _ => true,
    }
}

/// Such a run has the column.
#[verifier::spinoff_prover]
proof fn lemma_reads_found(h: How, w: World, sub: Pipeline)
    requires
        is_read(h, w),
        found_at(h, sub),
    ensures
        reads_found(w, sub),
{
    let (i, j) = choose|i: int, j: int| #[trigger] both_at(h.named, sub, i, j);
    let (under, over) = (found_under(sub.at, true), found_under(sub.at, false));
    assert(h.named[i].0 == under && h.named[j].0 == over);
    let rows = once_of(h.t, under)->Some_0;
    let out = once_of(h.t, over)->Some_0;
    assert(is_table(h, w, i) && is_table(h, w, j));
    assert(w.module.plans.contains_key(under) && w.module.plans.contains_key(over));
    let near = w.deeper();
    assert(near == with_left(w, near.left));
    assert(near.deeper() == with_left(w, near.deeper().left));
    let p = w.module.plans[over];
    assert(says_plan(h.named[j].1, p));
    assert forall|run: opentide_semantics::env::RunId| #[trigger]
        table(near, p, once_place(run, over)) == Ok::<Table, Stop>(out) && is_found(
            out,
            column_values(rows),
        ) by {
        let at = once_place(run, over);
        assert forall|q: means::Plan|
            q == (means::Plan::Ref { plan: under }) implies #[trigger] table(near, q, at.part(0))
            == Ok::<Table, Stop>(rows) by {
            let below = lemma_named_read(near, q, under, at.part(0));
            assert(table(
                near.deeper(),
                w.module.plans[under],
                once_place(at.part(0).site.run, under),
            ) == Ok::<Table, Stop>(rows));
        }
        lemma_finds(near, h.named[j].1, under, p, at, rows);
        assert(table(with_left(w, near.left), p, once_place(run, over)) == Ok::<Table, Stop>(out));
    }
    assert(has_table(w, over, out)) by {
        assert forall|q: means::Plan, at: Scope|
            q == (means::Plan::Ref { plan: over }) implies #[trigger] table(w, q, at) == Ok::<
            Table,
            Stop,
        >(out) by {
            let below = lemma_named_read(w, q, over, at);
            assert(table(near, p, once_place(at.site.run, over)) == Ok::<Table, Stop>(out));
        }
    }
    assert(table(near, p, once_place(w.run.id, over)) == Ok::<Table, Stop>(out));
}

/// Such a run has the column of each query that a condition looks in.
pub(super) proof fn lemma_finds_told(h: How, w: World, of: Expr)
    requires
        is_read(h, w),
        found_told(h, of),
    ensures
        finds_in(w, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_finds_told(h, w, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_finds_told(h, w, parts@[i]);
            }
        },
        Says::Not(x) => lemma_finds_told(h, w, *x),
        Says::InQuery(_, _, sub) => lemma_reads_found(h, w, *sub),
        _ => {},
    }
}

/// A condition that looks in no query asks nothing of the plans.
pub(super) proof fn lemma_none_told(h: How, of: Expr)
    requires
        no_query(of),
    ensures
        found_told(h, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies found_told(
                h,
                #[trigger] parts@[i],
            ) by {
                lemma_none_told(h, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies found_told(
                h,
                #[trigger] parts@[i],
            ) by {
                lemma_none_told(h, parts@[i]);
            }
        },
        Says::Not(x) => lemma_none_told(h, *x),
        _ => {},
    }
}

/// What a module has beside fewer plans it has beside more.
pub(super) proof fn lemma_both_more(
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    sub: Pipeline,
)
    requires
        has_both(named, sub),
        named.is_prefix_of(more),
    ensures
        has_both(more, sub),
{
    let (i, j) = choose|i: int, j: int| #[trigger] both_at(named, sub, i, j);
    assert(more[i] == named[i] && more[j] == named[j]);
    assert(both_at(more, sub, i, j));
}

} // verus!
