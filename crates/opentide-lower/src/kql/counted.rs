//! `count` (#5243): the lowering of the stage makes the one row that KQL's meaning says, of how
//! many rows there are.
//!
//! Which rows come and in what order changes nothing of it, so it is covered of every table. A
//! name that begins with a `$` is not: a module writes it twice.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::aggregate::aggregate;
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, over, with};
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

use super::Kql;
use super::frame::known;
use super::meaning::tables::counted;
use super::meaning::tables::rows::set_value;
use super::meaning::{Asked, Tabled, found, kept_as};
use super::staged::{stood, 
    after_stage, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
    walks_stage,
};
use super::tree::{Does, Stage};
use super::types::{Table, Type};
use crate::cql::flow::folds::lemma_group_node;
use crate::cql::flow::folds_count::lemma_counting;
use crate::esql::value::doubled;
use crate::form::{Agg, Value as _};
use crate::made::nodes::{aggregate_json, is_node, says_aggregate};
use crate::made::says_plan;
use crate::told::folded::{
    every, group_at, group_own, lemma_exact_of_all, lemma_one_row, lemma_read_order, row_said,
};

verus! {

/// Whether the proof covers a `count` whose column has this name.
pub(in crate::kql) open spec fn covers_count(name: Text) -> bool {
    doubled(name) == name
}

/// Whether a table is of how many rows another has.
pub(in crate::kql) open spec fn is_counted(from: Table, to: Table, name: Text) -> bool {
    &&& known(to.columns@) == seq![(name, Type::Long)]
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
    &&& is_node(
        to.plan.formal(),
        "group"@,
        seq![
            ("input"@, from.plan.formal()),
            ("keys"@, formal::Json::List(Seq::empty())),
            ("aggs"@, formal::Json::List(seq![aggregate_json(name, Agg::Rows)])),
            ("on_empty"@, OnEmpty::Row.formal()),
        ],
    )
}

/// Such a `group` gives the one row, at one place.
proof fn lemma_counted_here(q: Asked, t: Tabled, name: Text, w: World, p: means_as::Plan, at: Scope)
    requires
        covers_count(name),
        p matches means_as::Plan::Group { input, names, keys, aggs, max_groups, on_empty, .. }
            && gives_so(q, t, w, *input, at.part(0)) && names.len() == 0 && keys.terms.len() == 0
            && max_groups is None && aggs.len() == 1 && says_aggregate(
            aggregate_json(name, Agg::Rows),
            aggs[0],
        ) && on_empty == Some(means_as::Choice::Set(OnEmpty::Row)),
    ensures
        gives_so(q, counted(t, name), w, p, at),
{
    let u = counted(t, name);
    if let means_as::Plan::Group { input, aggs, .. } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                opentide_semantics::equation::group_is(w, p, at);
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let a = aggs[0];
                lemma_counting(aggregate_json(name, Agg::Rows), name, None, a);
                lemma_exact_of_all(w, a, rows, at, None, |row: Record| true);
                lemma_read_order(w.env, rows, at);
                let n = Value::Int(rows.len() as int);
                let said = seq![n];
                assert(aggregate(
                    w.env,
                    opentide_semantics::meaning::agg(w, a),
                    rows,
                    every(rows.len()),
                    group_at(at).site,
                    group_own(at),
                ) == Ok::<Value, Stop>(n)) by {
                    reveal(opentide_semantics::meaning::agg);
                }
                lemma_one_row(w, p, at, rows, said);
                let made = table(w, p, at)->Ok_0;
                let row = with(Seq::empty(), name, n);
                assert(row_said(aggs, said) == row) by {
                    let of = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
                    assert(of =~= seq![(name, n)]);
                    assert(of.drop_last() =~= Seq::empty());
                    reveal_with_fuel(over, 2);
                }
                assert(kept_as(Map::empty(), name) == name);
                assert(set_value(Map::empty(), Seq::empty(), name, n) == row);
                assert(bare_rows(made) =~= seq![row]);
                assert(bare_rows(rows).len() == rows.len());
                assert((t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))));
                assert(fits_row(q, u, row)) by {
                    assert(row =~= seq![(name, n)]);
                    assert forall|c: Text| #[trigger] found(u.columns, c) != Some(Type::Str) by {
                        reveal_with_fuel(found, 2);
                    }
                }
            },
        }
    }
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_counted_plan(
    q: Asked,
    t: Tabled,
    name: Text,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        covers_count(name),
        is_counted(from, to, name),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, counted(t, name)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let aggs = seq![aggregate_json(name, Agg::Rows)];
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(counted(t, name), at) implies #[trigger] gives_so(
        q,
        counted(t, name),
        w,
        p,
        at,
    ) by {
        lemma_group_node(r, j, aggs, OnEmpty::Row.formal(), p);
        if let means_as::Plan::Group { input, on_empty, aggs: of, .. } = p {
            crate::made::nodes::lemma_set(OnEmpty::Row, on_empty->0);
            assert(says_aggregate(aggs[0], of[0]));
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_counted_here(q, t, name, w, p, at);
        }
    }
}

/// What the lowering of `count` makes is such a `group` of the table it had.
pub(in crate::kql) proof fn lemma_counted(k: Kql, from: Table, to: Table, name: Text, s: Stage)
    requires
        s.is matches Does::Count(n) && n@ == name,
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_counted(from, to, name),
    ensures
        walks_stage(k, from, k, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            s,
        ) implies carries(k, from, k, to, q, t, after_stage(q, t, s)) by {
        let u = counted(t, name);
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            lemma_counted_plan(q, t, name, k.s.named(), from, to);
        }
    }
}

/// The name that Kusto gives the column is covered.
proof fn check_count_is_covered(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Count(name) && name@ == "Count"@,
    ensures
        super::staged::covers_stage(q, t, s),
{
    reveal_strlit("Count");
}

} // verus!
