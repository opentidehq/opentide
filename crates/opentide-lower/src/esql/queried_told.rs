//! Where a run has the column of a query in parentheses: a module that holds its two plans, each
//! evaluated once, gives in the second what is found in the rows of the first.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Does, Expr, Pipeline, Says, Step};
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
use super::stages::{Told, only_column};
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

/// Whether the plans of a module have the two of a query in parentheses as the lowering makes
/// them, from a state with this text, these names and this last cut: that of its rows is that
/// of a lowered query ([`ran`]), which [`may_lead`] says more of.
pub(super) open spec fn looked_at(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    sub: Pipeline,
) -> bool {
    &&& has_both(named, sub)
    &&& may_lead(sub) ==> exists|run: Run<'_>, i: int, set: Seq<(String, Term)>|
        {
            &&& #[trigger] rows_at(named, run, i, set)
            &&& both_at(named, sub, i, i + 1)
            &&& ran(run, sub)
            &&& is_begun(run.first, sub)
            &&& run.first.text@ == text
            &&& run.first.names@ == names
            &&& run.first.last_cut == cut
        }
}

/// Whether the plans of a module have the two of each query that a condition looks in.
pub(super) open spec fn holds_both(named: Seq<(Text, formal::Json)>, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> holds_both(named, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> holds_both(named, #[trigger] parts@[i]),
        Says::Not(x) => holds_both(named, *x),
        Says::InQuery(_, _, sub) => has_both(named, *sub),
        _ => true,
    }
}

/// What a module has beside fewer plans it has beside more.
pub(super) proof fn lemma_holds_more(
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    of: Expr,
)
    requires
        holds_both(named, of),
        named.is_prefix_of(more),
    ensures
        holds_both(more, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies holds_both(
                more,
                #[trigger] parts@[i],
            ) by {
                lemma_holds_more(named, more, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies holds_both(
                more,
                #[trigger] parts@[i],
            ) by {
                lemma_holds_more(named, more, parts@[i]);
            }
        },
        Says::Not(x) => lemma_holds_more(named, more, *x),
        Says::InQuery(_, _, sub) => {
            let (i, j) = choose|i: int, j: int| #[trigger] both_at(named, *sub, i, j);
            assert(more[i] == named[i] && more[j] == named[j]);
            assert(both_at(more, *sub, i, j));
        },
        _ => {},
    }
}

/// [`looked_at`] for each query that a condition looks in.
pub(super) open spec fn looks(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    of: Expr,
) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> looks(text, names, cut, named, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> looks(text, names, cut, named, #[trigger] parts@[i]),
        Says::Not(x) => looks(text, names, cut, named, *x),
        Says::InQuery(_, _, sub) => looked_at(text, names, cut, named, *sub),
        _ => true,
    }
}

/// What a module has beside fewer plans it has beside more.
pub(super) proof fn lemma_looks_more(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    of: Expr,
)
    requires
        looks(text, names, cut, named, of),
        named.is_prefix_of(more),
    ensures
        looks(text, names, cut, more, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies looks(
                text,
                names,
                cut,
                more,
                #[trigger] parts@[i],
            ) by {
                lemma_looks_more(text, names, cut, named, more, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies looks(
                text,
                names,
                cut,
                more,
                #[trigger] parts@[i],
            ) by {
                lemma_looks_more(text, names, cut, named, more, parts@[i]);
            }
        },
        Says::Not(x) => lemma_looks_more(text, names, cut, named, more, *x),
        Says::InQuery(_, _, sub) => lemma_looked_more(text, names, cut, named, more, *sub),
        _ => {},
    }
}

/// The same of the condition of a command, where it is a `WHERE`.
pub(super) open spec fn looks_in(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    does: Does,
) -> bool {
    does matches Does::Where(c) ==> looks(text, names, cut, named, c)
}

/// The same of each of the first `n` commands from `from` on.
pub(super) open spec fn all_looked(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    steps: Seq<Step>,
    from: int,
    n: int,
) -> bool {
    forall|i: int| from <= i < n ==> looks_in(text, names, cut, named, (#[trigger] steps[i]).does)
}

/// What a module has of some commands it has beside more plans.
pub(super) proof fn lemma_all_looked_more(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    steps: Seq<Step>,
    from: int,
    n: int,
)
    requires
        all_looked(text, names, cut, named, steps, from, n),
        named.is_prefix_of(more),
        0 <= from,
        n <= steps.len(),
    ensures
        all_looked(text, names, cut, more, steps, from, n),
{
    hide(looks);
    assert forall|i: int| from <= i < n implies looks_in(
        text,
        names,
        cut,
        more,
        (#[trigger] steps[i]).does,
    ) by {
        if let Does::Where(c) = steps[i].does {
            lemma_looks_more(text, names, cut, named, more, c);
        }
    }
}

/// Such a module has the plans.
pub(super) proof fn lemma_looks_hold(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    of: Expr,
)
    requires
        looks(text, names, cut, named, of),
    ensures
        holds_both(named, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies holds_both(
                named,
                #[trigger] parts@[i],
            ) by {
                lemma_looks_hold(text, names, cut, named, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies holds_both(
                named,
                #[trigger] parts@[i],
            ) by {
                lemma_looks_hold(text, names, cut, named, parts@[i]);
            }
        },
        Says::Not(x) => lemma_looks_hold(text, names, cut, named, *x),
        _ => {},
    }
}

proof fn lemma_looked_more(
    text: Text,
    names: Seq<String>,
    cut: u32,
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    sub: Pipeline,
)
    requires
        looked_at(text, names, cut, named, sub),
        named.is_prefix_of(more),
    ensures
        looked_at(text, names, cut, more, sub),
{
    let (i, j) = choose|i: int, j: int| #[trigger] both_at(named, sub, i, j);
    assert(more[i] == named[i] && more[j] == named[j]);
    assert(both_at(more, sub, i, j));
    if may_lead(sub) {
        let (run, i, set) = choose|run: Run<'_>, i: int, set: Seq<(String, Term)>|
            {
                &&& #[trigger] rows_at(named, run, i, set)
                &&& both_at(named, sub, i, i + 1)
                &&& ran(run, sub)
                &&& is_begun(run.first, sub)
                &&& run.first.text@ == text
                &&& run.first.names@ == names
                &&& run.first.last_cut == cut
            };
        assert(more[i] == named[i] && more[i + 1] == named[i + 1]);
        assert(more.take(i) =~= named.take(i)) by {
            assert forall|k: int| 0 <= k < i implies more[k] == named[k] by {}
        }
        assert(rows_at(more, run, i, set));
        assert(both_at(more, sub, i, i + 1));
    }
}

/// Whether the column of a query in parentheses is what the plan of its rows has. Both plans
/// are evaluated once. [`one_column`] leaves open which rows a query has that takes some of
/// them, and their order: those of the run are one answer, and
/// [`lemma_column_meant`](super::queried_meant::lemma_column_meant) says that the query may
/// give it.
pub(super) open spec fn found_at(t: Told, sub: Pipeline) -> bool {
    &&& once_of(t, found_under(sub.at, false)) is Some
    &&& once_of(t, found_under(sub.at, true)) matches Some(rows) && {
        &&& one_column(t.env, t.now, t.events, sub) == column_values(rows)
        &&& forall|k: int| 0 <= k < rows.len() ==> not_nested(#[trigger] column_values(rows)[k])
    }
}

/// The same of each query that a condition looks in.
pub(super) open spec fn found_told(t: Told, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> found_told(t, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> found_told(t, #[trigger] parts@[i]),
        Says::Not(x) => found_told(t, *x),
        Says::InQuery(_, _, sub) => found_at(t, *sub),
        _ => true,
    }
}

/// Such a run has the column.
#[verifier::spinoff_prover]
proof fn lemma_reads_found(h: How, w: World, sub: Pipeline)
    requires
        is_read(h, w),
        found_at(h.t, sub),
        has_both(h.named, sub),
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
        found_told(h.t, of),
        holds_both(h.named, of),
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
pub(super) proof fn lemma_none_told(t: Told, of: Expr)
    requires
        no_query(of),
    ensures
        found_told(t, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies found_told(
                t,
                #[trigger] parts@[i],
            ) by {
                lemma_none_told(t, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies found_told(
                t,
                #[trigger] parts@[i],
            ) by {
                lemma_none_told(t, parts@[i]);
            }
        },
        Says::Not(x) => lemma_none_told(t, *x),
        _ => {},
    }
}

} // verus!
