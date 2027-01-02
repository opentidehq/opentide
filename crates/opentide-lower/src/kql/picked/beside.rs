//! `n=count(), arg_max(t, *), dcount(a) by k`: a row picked of each group, and beside it what
//! other aggregates say of the group (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use crate::kql::grouped::saids_of;
use crate::kql::grouped::what_asks;
use opentide_semantics::demand::read_from;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use self::told::lemma_beside_carry;
use super::super::Kql;
use super::super::extended::item_value;
use super::super::extended::values_in;
use super::super::frame::{known, walks_terms};
use super::super::grouped::{
    Made, aggregate_name, all_differ, all_suit, are_aggs, covers_calls, ends_so, has_values,
    made_type, read_of, read_type, rest_of, said, walks_calls, which_of,
};
use super::super::grouped::{lemma_after_is, lemma_shape_is};
use super::super::meaning::tables::grouped::{
    agg_names, aggregate_names, aggregate_number, aggregate_types, aggregates_of, gets_of,
    key_types, keyed_plainly, keys_of, one_name, several_types, summary_columns, summary_names,
    types_given, with_types,
};
use super::super::meaning::tables::named::{apart, first_names, last_number};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::any_order;
use super::super::meaning::tables::shapes::shape_step;
use super::super::meaning::{Asked, Tabled, found};
use super::super::narrowed::read;
use super::super::scalar::Row;
use super::super::staged::{after_stage, at_work, carries, covers_stage, sees};
use super::super::staged::{all_fit, fits_row, walks_stage};
use super::super::tabular::picked::{
    can_pick, is_keep_of, is_only, is_row_of, order_said, per_of, picked_values,
};
use super::super::tree::{Call, Gives, Item, Says, Stage};
use super::super::types::{Table, Type};
use super::told::{ends, picked_covers};
use super::{
    Shown, few_of, greatest_of, key_column, named_in, pick_of, picked_by, picked_columns,
    picks_from, picks_rows, shown_of,
};
use crate::esql::value::doubled;
use crate::form::{Order, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair};
use crate::words::MissingKey;

mod columns;
mod ended;
mod kept;
mod out;
mod shown;
mod told;
mod window;

verus! {

/// Where the aggregate that picks a row is among them.
pub(in crate::kql) open spec fn picking_at(aggs: Seq<Item>) -> int {
    choose|p: int| 0 <= p < aggs.len() && pick_of(#[trigger] aggs[p]) is Some
}

/// The aggregate that picks a row, alone.
pub(in crate::kql) open spec fn the_pick(aggs: Seq<Item>) -> Seq<Item> {
    seq![aggs[picking_at(aggs)]]
}

/// The others, in the order written.
pub(in crate::kql) open spec fn others_of(aggs: Seq<Item>) -> Seq<Item> {
    aggs.remove(picking_at(aggs))
}

/// The names of the columns of the others.
pub(in crate::kql) open spec fn other_names(aggs: Seq<Item>) -> Seq<Text> {
    others_of(aggs).map_values(|it: Item| aggregate_name(it)->0)
}

/// Every name that the query says or makes: the keys, what is picked by and named, then the
/// other aggregates' columns.
pub(in crate::kql) open spec fn names_beside(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Text> {
    picked_by(keys, the_pick(aggs)) + named_in(shown_of(the_pick(aggs))) + other_names(aggs)
}

/// Whether a `summarize` is written as one that picks a row of each group, with other
/// aggregates beside it.
pub(in crate::kql) open spec fn picks_beside(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    &&& aggs.len() >= 2
    &&& 0 <= picking_at(aggs) < aggs.len()
    &&& pick_of(aggs[picking_at(aggs)]) is Some
    &&& forall|k: int|
        0 <= k < aggs.len() && k != picking_at(aggs) ==> pick_of(#[trigger] aggs[k]) is None
            && aggregate_name(aggs[k]) is Some
    &&& keys.len() > 0
    &&& forall|i: int| 0 <= i < keys.len() ==> key_column(#[trigger] keys[i]) is Some
    &&& all_differ(names_beside(keys, aggs))
}

/// Whether the table is one to pick from, and no other aggregate's name is a column of it.
pub(in crate::kql) open spec fn can_pick_beside(
    open: bool,
    columns: Seq<(Text, Type)>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    &&& can_pick(open, columns, picked_by(keys, the_pick(aggs)), shown_of(the_pick(aggs)))
    &&& forall|i: int|
        0 <= i < other_names(aggs).len() ==> found(columns, #[trigger] other_names(aggs)[i]) is None
}

/// The columns that come out, in Kusto's order: the keys, then item by item. `others` are the
/// columns of the other aggregates, `at` of them written before the one that picks.
pub(in crate::kql) open spec fn beside_columns(
    columns: Seq<(Text, Type)>,
    by: Seq<Text>,
    shown: Shown,
    others: Seq<(Text, Type)>,
    at: int,
) -> Seq<(Text, Type)> {
    let picked = picked_columns(columns, by, shown);
    let keys = few_of(by, shown).len() as int;
    picked.take(keys) + others.take(at) + picked.skip(keys) + others.skip(at)
}

/// The columns of the other aggregates, by what the walk made of their values.
pub(in crate::kql) open spec fn typed_of(aggs: Seq<Item>, calls: Seq<Made>) -> Seq<(Text, Type)> {
    Seq::new(
        others_of(aggs).len(),
        |k: int|
            (other_names(aggs)[k], made_type(calls[k], what_asks(item_value(others_of(aggs)[k])))),
    )
}

/// What a `window` over each whole group is.
pub(in crate::kql) open spec fn is_window_of(
    node: formal::Json,
    from: formal::Json,
    per: Seq<Term>,
    aggs: Seq<formal::Json>,
) -> bool {
    is_node(
        node,
        "window"@,
        seq![
            ("input"@, from),
            ("partition"@, each(per)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("order"@, formal::Json::List(Seq::empty())),
            ("frame"@, formal::Json::Str("all"@)),
            ("aggs"@, formal::Json::List(aggs)),
        ],
    )
}

/// What is made of it where some aggregate asks for a column after.
pub(in crate::kql) open spec fn is_completed(
    node: formal::Json,
    window: formal::Json,
    set: Seq<(String, Term)>,
) -> bool {
    if set.len() == 0 {
        node == window
    } else {
        is_node(node, "map"@, seq![("input"@, window), ("set"@, each_pair(set))])
    }
}

/// Whether a table is a `window` of another, over it a `keep` of one row of each group, and
/// over that the columns in their order alone.
pub(in crate::kql) open spec fn makes_beside(
    from: Table,
    to: Table,
    per: Seq<Term>,
    x: Term,
    greatest: bool,
    by: Seq<Text>,
    shown: Shown,
    others: Seq<(Text, Type)>,
    at: int,
    aggs: Seq<formal::Json>,
    set: Seq<(String, Term)>,
) -> bool {
    &&& to.copies.keeps_none()
    &&& to.split == from.split
    &&& exists|order: Order| #[trigger] order.formal() == order_said(x, greatest, shown.ordered)
    &&& exists|window: formal::Json, made: formal::Json, kept: formal::Json, list: Seq<String>|
        {
            &&& #[trigger] is_only(to.plan.formal(), kept, list)
            &&& #[trigger] is_window_of(window, from.plan.formal(), per, aggs)
            &&& #[trigger] is_completed(made, window, set)
            &&& is_keep_of(kept, made, per, x, greatest, shown.ordered)
            &&& read(list) == known(to.columns@).map_values(|c: (Text, Type)| c.0)
        }
    &&& known(to.columns@) == beside_columns(known(from.columns@), by, shown, others, at)
    &&& !to.open
    &&& to.order@.len() == 0
}

/// What the walk of such a stage leaves: the keys and the value picked by, then what the other
/// aggregates ask, and what was made of them.
pub(in crate::kql) ghost struct Walked<'a> {
    pub(in crate::kql) row0: Row<'a>,
    pub(in crate::kql) mid: Kql<'a>,
    pub(in crate::kql) row1: Row<'a>,
    pub(in crate::kql) rowb: Row<'a>,
    pub(in crate::kql) row2: Row<'a>,
    pub(in crate::kql) made: Seq<(Term, Type)>,
    pub(in crate::kql) calls: Seq<Made>,
    pub(in crate::kql) aggs: Seq<formal::Json>,
    pub(in crate::kql) set: Seq<(String, Term)>,
    pub(in crate::kql) ends: Seq<int>,
}

/// Whether the table made is `makes_beside` of what the walk left.
pub(in crate::kql) open spec fn walk_makes(
    from: Table,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: Walked,
) -> bool {
    let pick = the_pick(aggs);
    makes_beside(
        from,
        to,
        per_of(w.made, shown_of(pick)),
        w.made.last().0,
        greatest_of(pick),
        picked_by(keys, pick),
        shown_of(pick),
        typed_of(aggs, w.calls),
        picking_at(aggs),
        w.aggs,
        w.set,
    )
}

/// What the lowering of such a stage does.
pub(in crate::kql) open spec fn is_walked_beside(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: Walked,
) -> bool {
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    &&& is_row_of(w.row0, from)
    &&& is_row_of(w.rowb, from)
    &&& walks_terms(k, w.row0, w.mid, w.row1, picked_values(keys, pick), w.made)
    &&& walks_calls(w.mid, w.rowb, after, w.row2, saids_of(values_in(others)), w.calls)
    &&& from.copies.keeps_none() && from.order@.len() == 0 && all_suit(
        w.calls,
        saids_of(values_in(others)),
    ) ==> {
        &&& ends_so(w.set, w.ends, other_names(aggs), w.calls, saids_of(values_in(others)))
        &&& are_aggs(w.aggs, other_names(aggs), saids_of(values_in(others)), w.calls)
        &&& walk_makes(from, to, keys, aggs, w)
    }
}

/// Whether the proof covers such a `summarize` at a row that may come.
pub(in crate::kql) open spec fn beside_covers(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
) -> bool {
    &&& picked_covers(q, t, keys, the_pick(aggs), row)
    &&& covers_calls(on_row(q, t, row), on_row(q, t, Seq::empty()), values_in(others_of(aggs)))
}

/// Whether the proof covers such a `summarize` over the rows of a table: what it asks of a
/// picking alone, and of the other aggregates what it asks of those of a `group`.
pub(in crate::kql) open spec fn covers_beside(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    let shape = on_row(q, t, Seq::empty());
    &&& picks_beside(keys, aggs)
    &&& picks_from(t, picked_by(keys, pick), shown_of(pick))
    &&& forall|i: int|
        0 <= i < other_names(aggs).len() ==> found(
            t.columns,
            #[trigger] other_names(aggs)[i],
        ) is None && doubled(other_names(aggs)[i]) == other_names(
            aggs,
        )[i]
    // `*` keeps no column with a `.`: one that a row has not is read through another, which
    // the columns named after the group may leave out.
    &&& shown_of(pick).names is None ==> forall|c: int|
        0 <= c < t.columns.len() ==> !(#[trigger] t.columns[c]).0.contains(
            '.',
        )
        // No column is read through a value that another aggregate adds: `a.b` beside an `a`.
    &&& forall|c: int, i: int|
        0 <= c < t.columns.len() && 0 <= i < other_names(aggs).len() ==> !read_from(
            (#[trigger] t.columns[c]).0,
            #[trigger] other_names(aggs)[i],
        )
    &&& forall|i: int|
        0 <= i < others.len() && read_of(item_value(#[trigger] others[i])) is Some ==> any_order(t)
    &&& forall|i: int|
        0 <= i < others.len() ==> has_values(
            shape,
            keys,
            what_asks(item_value(#[trigger] others[i])),
        )
    &&& exists|row: Record|
        {
            &&& fits_row(q, t, row)
            &&& #[trigger] covers_calls(on_row(q, t, row), shape, values_in(others))
            &&& super::super::grouped::covers_keys(on_row(q, t, row), shape, ends(keys, pick))
        }
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> #[trigger] beside_covers(q, t, keys, aggs, rows[i])
}

/// No aggregate that picks a row is one that a `group` is proved to take.
pub(in crate::kql) proof fn lemma_picks_unnamed(it: Item)
    requires
        pick_of(it) is Some,
    ensures
        aggregate_name(it) is None,
{
    reveal(which_of);
    reveal_strlit("arg_max");
    reveal_strlit("arg_min");
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
        "max" "maxif" "any" "take_any" "take_anyif" "anyif" "avg" "avgif" "stdev" "stdevif" "stdevp"
        "variance" "varianceif" "variancep" "variancepif" "binary_all_and" "binary_all_or" "binary_all_xor"
        "percentile" "covariance" "covariancep" "covarianceif" "covariancepif"];
}

/// So such a stage is not one whose aggregates are told, and it does not pick alone.
pub(in crate::kql) proof fn lemma_told_beside_none(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_beside(keys, aggs),
    ensures
        !super::super::grouped::tells_groups(keys, aggs),
{
    let p = picking_at(aggs);
    lemma_picks_unnamed(aggs[p]);
}

/// Nor what the arguments of a call that gives several give.
proof fn lemma_same_gets(was: Tabled, before: Tabled, keys: Seq<Item>, c: Call, n: nat)
    requires
        was.columns == before.columns,
    ensures
        gets_of(was, keys, c, n) == gets_of(before, keys, c, n),
    decreases n,
{
    reveal_with_fuel(gets_of, 2);
    if 0 < n <= c.args@.len() {
        lemma_same_gets(was, before, keys, c, (n - 1) as nat);
    }
}

/// So a call that gives several has the same names.
proof fn lemma_same_call(was: Tabled, before: Tabled, keys: Seq<Item>, c: Call)
    requires
        was.columns == before.columns,
    ensures
        agg_names(was, keys, c) == agg_names(before, keys, c),
        one_name(was, c) == one_name(before, c),
{
    lemma_same_gets(was, before, keys, c, c.args@.len());
    assert(agg_names(was, keys, c) =~= agg_names(before, keys, c));
}

/// Nor the numbers of the columns that nothing names.
proof fn lemma_same_number(was: Tabled, before: Tabled, aggs: Seq<Item>, start: nat, n: nat)
    requires
        was.columns == before.columns,
    ensures
        aggregate_number(was, aggs, start, n) == aggregate_number(before, aggs, start, n),
    decreases n,
{
    reveal_with_fuel(aggregate_number, 2);
    if 0 < n <= aggs.len() {
        lemma_same_number(was, before, aggs, start, (n - 1) as nat);
    }
}

/// The names of the aggregates do not depend on which rows may come.
proof fn lemma_same_agg_names(was: Tabled, before: Tabled, keys: Seq<Item>, aggs: Seq<Item>, n: nat)
    requires
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        aggregate_names(was, keys, aggs, n) == aggregate_names(before, keys, aggs, n),
    decreases n,
{
    reveal_with_fuel(aggregate_names, 2);
    if 0 < n <= aggs.len() {
        lemma_same_agg_names(was, before, keys, aggs, (n - 1) as nat);
        let start = last_number(was.columns, was.columns, keys, 0, keys.len());
        lemma_same_number(was, before, aggs, start, n);
        match aggs[n - 1].gives {
            Gives::Named(_, Some(e)) | Gives::Unnamed(e) | Gives::Several(_, Some(e)) => {
                if let Says::Call(c) = e.says {
                    lemma_same_call(was, before, keys, c);
                }
            },
            _ => {},
        }
    }
}

/// Nor do their types.
proof fn lemma_same_agg_types(q: Asked, was: Tabled, before: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        aggregate_types(q, was, s, n) == aggregate_types(q, before, s, n),
    decreases n,
{
    reveal_with_fuel(aggregate_types, 2);
    reveal(types_given);
    assert(on_row(q, was, Seq::empty()) == on_row(q, before, Seq::empty()));
    if 0 < n <= aggregates_of(s).len() {
        lemma_same_agg_types(q, was, before, s, (n - 1) as nat);
        match aggregates_of(s)[n - 1].gives {
            Gives::Named(_, Some(e)) | Gives::Unnamed(e) | Gives::Several(_, Some(e)) => {
                if let Says::Call(c) = e.says {
                    lemma_same_gets(was, before, keys_of(s), c, c.args@.len());
                    assert(several_types(was, keys_of(s), c) =~= several_types(
                        before,
                        keys_of(s),
                        c,
                    ));
                }
            },
            _ => {},
        }
    }
}

/// Nor do the types of the keys.
proof fn lemma_same_key_types(q: Asked, was: Tabled, before: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        key_types(q, was, s, n) == key_types(q, before, s, n),
    decreases n,
{
    assert(on_row(q, was, Seq::empty()) == on_row(q, before, Seq::empty()));
    if 0 < n <= keys_of(s).len() {
        lemma_same_key_types(q, was, before, s, (n - 1) as nat);
    }
}

/// The columns are the same where their names and types are.
#[verifier::spinoff_prover]
proof fn lemma_same_columns(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        was.columns == before.columns,
        aggregate_names(was, keys_of(s), aggregates_of(s), aggregates_of(s).len())
            == aggregate_names(before, keys_of(s), aggregates_of(s), aggregates_of(s).len()),
        aggregate_types(q, was, s, aggregates_of(s).len()) == aggregate_types(
            q,
            before,
            s,
            aggregates_of(s).len(),
        ),
        key_types(q, was, s, keys_of(s).len()) == key_types(q, before, s, keys_of(s).len()),
    ensures
        summary_columns(q, was, s) == summary_columns(q, before, s),
{
    assert(summary_names(was, s) == summary_names(before, s));
}

/// What a `summarize` makes has the columns of its shape.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_same_summary(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        keyed_plainly(s),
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
    hide(after_stage);
    hide(shape_step);
    hide(summary_columns);
    hide(on_row);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_shape_is(q, was, s);
    lemma_after_is(q, before, s);
    lemma_same_agg_names(was, before, keys, aggs, aggs.len());
    lemma_same_agg_types(q, was, before, s, aggs.len());
    lemma_same_key_types(q, was, before, s, keys.len());
    lemma_same_columns(q, was, before, s);
}

/// What such a stage makes has the columns of its shape.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_same_beside(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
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
    assert(keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys_of(s).len() implies !((#[trigger] keys_of(
            s,
        )[j]).gives is Several) by {
            assert(key_column(keys_of(s)[j]) is Some);
        }
    }
    lemma_same_summary(q, was, before, s);
}

/// What the lowering of such a `summarize` makes is what the query means.
pub(in crate::kql) proof fn lemma_beside(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
    ensures
        walks_stage(k, from, after, to, s),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_told_beside_none(keys, aggs);
    assert(!picks_rows(keys, aggs));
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
        if crate::kql::around::rounds::covers_around(q, t, keys, aggs) {
            crate::kql::around::walked::lemma_around_alone(keys, aggs);
        }
        assert(covers_beside(q, t, keys, aggs));
        lemma_beside_carry(k, from, after, s, walked, to, q, w, t);
    }
}

} // verus!
