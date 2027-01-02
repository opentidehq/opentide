//! `summarize arg_max(t, *)` without a key: one row of all (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6133
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::values_in;
use super::super::frame::had_room;
use super::super::frame::{known, walks_terms};
use super::super::grouped::{all_differ, lemma_after_is, lemma_shape_is};
use super::super::grouped::{covers_keys, lemma_keys_mean};
use super::super::meaning::tables::grouped::{aggregates_of, keyed_plainly, keys_of};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::shapes::shape_step;
use super::super::meaning::{Asked, Tabled};
use super::super::narrowed::read;
use super::super::scalar::Row;
use super::super::staged::{after_stage, at_work, carries, covers_stage, sees, walks_stage};
use super::super::staged::{fits_row, reads_table, stands};
use super::super::tabular::picked::{is_only, is_row_of, order_said, picked_values};
use super::super::tree::{Item, Stage};
use super::super::types::{Table, Type};
use super::beside::lemma_picks_unnamed;
use super::told::{ends, lemma_ends_said, picked_covers};
use super::{
    Shown, greatest_of, lemma_picked_columns, named_in, pick_of, picked_by, picked_columns,
    picks_from, shown_of,
};
use crate::form::From;
use crate::form::{Agg, Aggregate, Choice, Order, Term, Value as _};
use crate::made::nodes::{aggregate_json, is_node};
use crate::made::{call_json, each, each_pair, put_in, says_term};
use crate::words::OnEmpty;

mod rows;
mod told;

use rows::*;

verus! {

/// Whether a `summarize` is written as one that picks one row of all.
pub(in crate::kql) open spec fn picks_alone(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    &&& aggs.len() == 1
    &&& pick_of(aggs[0]) is Some
    &&& keys.len() == 0
    &&& all_differ(picked_by(keys, aggs) + named_in(shown_of(aggs)))
}

/// The same as `is_keep_of` of no keys: the node says nothing of a missing key.
pub(in crate::kql) open spec fn is_keep_all(
    node: formal::Json,
    from: formal::Json,
    x: Term,
    greatest: bool,
    ordered: bool,
) -> bool {
    is_node(
        node,
        "keep"@,
        seq![
            ("input"@, from),
            (
                "n"@,
                formal::Json::Object(
                    seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())],
                ),
            ),
            ("per"@, each(Seq::<Term>::empty())),
            ("order"@, order_said(x, greatest, ordered)),
        ],
    )
}

/// Whether a table keeps one row of all of another: `makes_picked` of no keys.
pub(in crate::kql) open spec fn makes_picked_all(
    from: Table,
    to: Table,
    x: Term,
    greatest: bool,
    by: Seq<Text>,
    shown: Shown,
) -> bool {
    &&& to.copies == from.copies
    &&& to.split == from.split
    &&& exists|order: Order| #[trigger] order.formal() == order_said(x, greatest, shown.ordered)
    &&& match shown.names {
        None => is_keep_all(to.plan.formal(), from.plan.formal(), x, greatest, shown.ordered),
        Some(names) => exists|kept: formal::Json, list: Seq<String>|
            {
                &&& #[trigger] is_only(to.plan.formal(), kept, list)
                &&& is_keep_all(kept, from.plan.formal(), x, greatest, shown.ordered)
                &&& read(list) == by + names
            },
    }
    &&& known(to.columns@) == picked_columns(known(from.columns@), by, shown)
    &&& !to.open
    &&& to.order@.len() == 0
}

/// A column of the row, as a term is written.
pub(in crate::kql) open spec fn column_json(name: Text) -> formal::Json {
    formal::Json::Object(seq![("field"@, formal::Json::Str(name))])
}

/// Whether an aggregate gives the first value of a column in the order its rows come, an
/// absent one too.
pub(in crate::kql) open spec fn is_first_of(made: formal::Json, name: Text) -> bool {
    exists|of: Term, order: Choice<Order>|
        {
            &&& of.formal() == column_json(name)
            &&& order.formal() == formal::Json::List(Seq::empty())
            &&& put_in(
                #[trigger] aggregate_json(name, Agg::First(of, order)),
                "skip_missing"@,
                false.formal(),
                made,
            )
        }
}

/// Whether a term is a column, or `""` where that is absent.
pub(in crate::kql) open spec fn is_or_empty(term: formal::Json, name: Text) -> bool {
    exists|args: Seq<Term>|
        {
            &&& args.len() == 2
            &&& args[0].formal() == column_json(name)
            &&& forall|x: means::Term| #[trigger]
                says_term(args[1].formal(), x) ==> x == means::Term::Const(
                    opentide_semantics::value::Value::Str(Seq::empty()),
                )
            &&& term == call_json("coalesce"@, #[trigger] each(args))
        }
}

/// The names of the columns that are texts.
pub(in crate::kql) open spec fn texts_of(columns: Seq<(Text, Type)>) -> Seq<Text> {
    columns.filter(|c: (Text, Type)| c.1 == Type::Str).map_values(|c: (Text, Type)| c.0)
}

/// Whether a node is the first value of each of these columns, of all rows of another, one
/// row of no rows too.
pub(in crate::kql) open spec fn is_firsts(
    node: formal::Json,
    from: formal::Json,
    names: Seq<Text>,
) -> bool {
    exists|firsts: Seq<Aggregate>|
        {
            &&& firsts.len() == names.len()
            &&& forall|i: int|
                0 <= i < names.len() ==> is_first_of((#[trigger] firsts[i]).formal(), names[i])
            &&& #[trigger] is_group_of(node, from, firsts)
        }
}

/// Whether a node is a `group` without keys of these aggregates, one row of no rows too.
pub(in crate::kql) open spec fn is_group_of(
    node: formal::Json,
    from: formal::Json,
    firsts: Seq<Aggregate>,
) -> bool {
    is_node(
        node,
        "group"@,
        seq![
            ("input"@, from),
            ("keys"@, each_pair(Seq::<(String, Term)>::empty())),
            ("aggs"@, each(firsts)),
            ("on_empty"@, OnEmpty::Row.formal()),
        ],
    )
}

/// Whether a table is the first values of the columns of another, with `""` for a text that
/// no row gave.
pub(in crate::kql) open spec fn makes_alone(
    kept: Table,
    to: Table,
    made: formal::Json,
    set: Seq<(String, Term)>,
) -> bool {
    let texts = texts_of(known(kept.columns@));
    &&& to.copies == kept.copies
    &&& to.split == kept.split
    &&& to.columns@ == kept.columns@
    &&& to.open == kept.open
    &&& to.order@ == kept.order@
    &&& is_firsts(made, kept.plan.formal(), known(kept.columns@).map_values(|c: (Text, Type)| c.0))
    &&& set.len() == texts.len()
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0@ == texts[i] && is_or_empty(
            set[i].1.formal(),
            texts[i],
        )
    &&& if set.len() == 0 {
        to.plan.formal() == made
    } else {
        is_node(to.plan.formal(), "map"@, seq![("input"@, made), ("set"@, each_pair(set))])
    }
}

/// What the walk of such a stage leaves.
pub(in crate::kql) ghost struct Alone<'a> {
    pub(in crate::kql) row0: Row<'a>,
    pub(in crate::kql) row1: Row<'a>,
    pub(in crate::kql) made: Seq<(Term, Type)>,
    pub(in crate::kql) kept: Table,
    pub(in crate::kql) node: formal::Json,
    pub(in crate::kql) set: Seq<(String, Term)>,
}

/// What the lowering of such a stage does.
pub(in crate::kql) open spec fn is_walked_alone(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: Alone,
) -> bool {
    &&& is_row_of(w.row0, from)
    &&& walks_terms(k, w.row0, after, w.row1, picked_values(keys, aggs), w.made)
    &&& from.copies.keeps_none() && from.order@.len() == 0 ==> {
        &&& makes_picked_all(
            from,
            w.kept,
            w.made.last().0,
            greatest_of(aggs),
            picked_by(keys, aggs),
            shown_of(aggs),
        )
        &&& makes_alone(w.kept, to, w.node, w.set)
    }
}

/// Whether no column of a row holds a list of one value, which the first value of a group
/// reads as that value.
pub(in crate::kql) open spec fn is_whole(
    t: Tabled,
    row: opentide_semantics::value::Record,
) -> bool {
    forall|c: int|
        0 <= c < t.columns.len() ==> opentide_semantics::value::one(
            super::super::meaning::tables::cell(t, row, (#[trigger] t.columns[c]).0),
        ) == super::super::meaning::tables::cell(t, row, t.columns[c].0)
}

/// Whether the proof covers such a `summarize` over the rows of a table: what it asks of one
/// with keys.
pub(in crate::kql) open spec fn covers_alone(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    &&& picks_alone(keys, aggs)
    &&& picks_from(t, picked_by(keys, aggs), shown_of(aggs))
    &&& exists|row: opentide_semantics::value::Record|
        super::super::staged::fits_row(q, t, row) && #[trigger] super::super::grouped::covers_keys(
            super::super::meaning::tables::on_row(q, t, row),
            super::super::meaning::tables::on_row(q, t, Seq::empty()),
            ends(keys, aggs),
        )
    &&& forall|rows: Seq<opentide_semantics::value::Record>, i: int|
        (t.may)(Ok(rows)) && super::super::staged::all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> #[trigger] picked_covers(q, t, keys, aggs, rows[i]) && (shown_of(aggs).names is None
            ==> is_whole(t, rows[i]))
}

/// Such a stage is not one whose aggregates are told.
pub(in crate::kql) proof fn lemma_told_alone_none(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_alone(keys, aggs),
    ensures
        !super::super::grouped::tells_groups(keys, aggs),
{
    lemma_picks_unnamed(aggs[0]);
}

/// The columns after the stage do not depend on which rows may come.
pub(in crate::kql) proof fn lemma_same_alone(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_alone(q, before, keys_of(s), aggregates_of(s)),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, s), after_stage(q, before, s));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    assert(keyed_plainly(s));
    lemma_picked_columns(q, was, s);
    lemma_picked_columns(q, before, s);
    lemma_shape_is(q, was, s);
    lemma_after_is(q, before, s);
}

/// The table made has the columns that KQL's has.
proof fn lemma_alone_columns(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_walked_alone(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
    ensures
        from.copies.keeps_none() && from.order@.len() == 0 ==> known(to.columns@) == after_stage(
            q,
            t,
            s,
        ).columns,
{
    hide(after_stage);
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    lemma_picked_columns(q, t, s);
}

/// The rest of what is carried: the walk, then the node made gives what KQL does, one row of
/// no rows too.
proof fn lemma_alone_gives(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_walked_alone(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        sees(q, w),
        from.copies.keeps_none() && from.order@.len() == 0 ==> known(to.columns@) == after_stage(
            q,
            t,
            s,
        ).columns,
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let e = ends(keys, aggs);
    let u = after_stage(q, t, s);
    let Alone { row0, row1, made, .. } = walked;
    lemma_ends_said(keys, aggs);
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_keys(
            on_row(q, t, row),
            on_row(q, t, Seq::empty()),
            e,
        );
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, row0, after, row1, e, made, q, t, row, w, here);
    let v = crate::kql::frame::lemma_run_with(q, w, after.s.named());
    lemma_keys_mean(k, row0, after, row1, e, made, q, t, row, v, here);
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    if had_room(k, after) {
        assert(known(to.columns@) == u.columns);
        crate::kql::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            crate::kql::staged::lemma_more_named(
                from.plan.formal(),
                k.s.named(),
                after.s.named(),
                q,
                t,
            );
            lemma_alone_plan(k, from, after, s, walked, to, q, t);
        }
    }
}

/// What the lowering of such a `summarize` makes is what the query means.
pub(in crate::kql) proof fn lemma_alone(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    to: Table,
)
    requires
        s.is is Summarize,
        picks_alone(keys_of(s), aggregates_of(s)),
        is_walked_alone(k, from, after, to, keys_of(s), aggregates_of(s), walked),
    ensures
        walks_stage(k, from, after, to, s),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_told_alone_none(keys, aggs);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(covers_alone(q, t, keys, aggs));
        lemma_alone_columns(k, from, after, s, walked, to, q, t);
        lemma_alone_gives(k, from, after, s, walked, to, q, w, t);
    }
}

} // verus!
