//! What the module of a picked row with other aggregates beside it gives is what KQL's
//! `summarize` allows (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use super::super::super::frame::covered;
use super::super::super::grouped::{covers_read, gives_one, tested};
use super::super::super::meaning::tables::rows::reads_freely;
use super::super::super::meaning::{plain, read, type_of, value};
use super::super::super::tabular::asks::Which;
use super::super::super::tree::Expr;
use crate::kql::grouped::what_asks;
use crate::kql::grouped::{lemma_calls_asked, lemma_covered_said, lemma_said_asked, saids_of};
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::keys::with_ints;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::one;
use opentide_semantics::value::{Record, Value, column, in_order};
use vstd::prelude::*;

use super::super::super::grouped::{
    aggregate_name, counts, has_values, lemma_counts_is, read_of, read_type, rest_of, said,
};
use super::super::super::meaning::tables::cell;
use super::super::super::meaning::{found, kept_as};
use super::super::super::tabular::picked::picked_expr;
use super::super::super::tree::{Item, Says};
use super::super::told::lemma_long_covered;

use super::super::super::Kql;
use super::super::super::extended::{item_value, values_in};
use super::super::super::frame::{given_everywhere, goes_with, had_room, known, walks_terms};
use super::super::super::grouped::may_say;
use super::super::super::grouped::{all_suit, lemma_after_is};
use super::super::super::grouped::{
    covers_call, covers_calls, covers_keys, item_type, lemma_calls_mean, lemma_keys_mean,
    lemma_suits, made_type, means_call, same_table, suits_made, walks_calls,
};
use super::super::super::meaning::tables::grouped::{
    aggregates_of, keyed_plainly, keys_of, rows_at, rows_of, shown_as, shows_alike, summaries,
    summary_names,
};
use super::super::super::meaning::tables::on_row;
use super::super::super::meaning::tables::rows::then;
use super::super::super::meaning::tables::unbound;
use super::super::super::meaning::{Asked, Tabled};
use super::super::super::narrowed::lemma_one_each;
use super::super::super::scalar::Row;
use super::super::super::sorted::lemma_stop_orders;
use super::super::super::staged::{
    after_stage, all_apart, all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so,
    reads_table, runs, sees, stands, typed_split,
};
use super::super::super::tree::{Gives, Stage};
use super::super::super::types::{Table, Type};
use super::super::rows::{keys_fates, said_of};
use super::super::told::{ends, lemma_ends_said};
use super::super::{few_of, greatest_of, key_column, picked_by, shown_of, x_of};
use super::super::{groups_rows, is_best, picks_at};
use super::columns::{lemma_before, lemma_beside_columns, lemma_walk_made};
use super::kept::lemma_beside_kept;
use super::out::lemma_beside_out;
use super::*;
use crate::form::Term;
use crate::made::says_plan;

verus! {

/// The place among the others of the aggregate at `k`.
pub(super) open spec fn other_at(aggs: Seq<Item>, k: int) -> int {
    if k < picking_at(aggs) {
        k
    } else {
        k - 1
    }
}

/// The groups of the rows of a table, the row picked of each and what the other aggregates
/// may say of each.
pub(super) open spec fn is_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
) -> bool {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    let by = picked_by(keys, pick);
    &&& (t.may)(Ok(all))
    &&& all_fit(q, t, all)
    &&& forall|i: int| 0 <= i < all.len() ==> picks_at(t, #[trigger] all[i], by, shown_of(pick))
    &&& groups_rows(t, all, few_of(by, shown_of(pick)), members)
    &&& picks.len() == members.len()
    &&& vals.len() == members.len()
    &&& forall|g: int|
        0 <= g < members.len() ==> is_best(
            t,
            all,
            members[g],
            #[trigger] picks[g],
            greatest_of(pick),
            x_of(by, shown_of(pick)),
        )
    &&& forall|g: int| 0 <= g < picks.len() ==> 0 <= #[trigger] picks[g] < all.len()
    &&& forall|g: int|
        0 <= g < members.len() ==> (#[trigger] vals[g]).len() == others.len() && forall|j: int|
            0 <= j < others.len() ==> may_say(
                q,
                t,
                others[j],
                rows_at(all, members[g]),
                #[trigger] vals[g][j],
            )
}

/// What each aggregate gives each group: the picked row's cells, or one value.
pub(super) open spec fn given_each(
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
) -> Seq<Seq<Fate<Seq<Value>>>> {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    Seq::new(
        picks.len(),
        |g: int|
            Seq::new(
                aggs.len(),
                |k: int|
                    if k == picking_at(aggs) {
                        said_of(t, all[picks[g]], picked_by(keys, pick), shown_of(pick))
                    } else {
                        Ok::<Seq<Value>, Stop>(seq![vals[g][other_at(aggs, k)]])
                    },
            ),
    )
}

/// The rows that the meaning makes of those.
pub(super) open spec fn made_rows(
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
) -> Seq<Record> {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    rows_of(
        summary_names(t, s),
        keys.len(),
        keys_fates(t, all, few_of(picked_by(keys, pick), shown_of(pick))),
        members,
        given_each(t, s, all, picks, vals),
    )
}

/// Whether some rows show those, one for each group.
pub(super) open spec fn shows_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    out: Seq<Record>,
) -> bool {
    let made = made_rows(t, s, all, members, picks, vals);
    &&& is_made(q, t, s, all, members, picks, vals)
    &&& out.len() == members.len()
    &&& forall|g: int|
        0 <= g < out.len() ==> shows_alike(shown_as(q, t, s), #[trigger] out[g], made[g])
    &&& forall|g: int| 0 <= g < out.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] out[g])
}

/// Some row that may come is covered, by the keys and by what the other aggregates ask.
pub(super) open spec fn is_seen(
    q: Asked,
    t: Tabled,
    e: Seq<Item>,
    others: Seq<Item>,
    row: Record,
) -> bool {
    &&& fits_row(q, t, row)
    &&& covers_calls(on_row(q, t, row), on_row(q, t, Seq::empty()), values_in(others))
    &&& covers_keys(on_row(q, t, row), on_row(q, t, Seq::empty()), e)
}

/// A covered stage has one.
pub(super) proof fn lemma_beside_seen(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        covers_beside(q, t, keys, aggs),
    ensures
        picks_beside(keys, aggs),
        picks_rows(keys, the_pick(aggs)),
        forall|j: int|
            0 <= j < others_of(aggs).len() ==> aggregate_name(
                #[trigger] others_of(aggs)[j],
            ) is Some,
        exists|row: Record| #[trigger]
            is_seen(q, t, ends(keys, the_pick(aggs)), others_of(aggs), row),
{
    let first = picked_by(keys, the_pick(aggs)) + named_in(shown_of(the_pick(aggs)));
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
        != #[trigger] first[j] by {
        assert(names_beside(keys, aggs)[i] == first[i]);
        assert(names_beside(keys, aggs)[j] == first[j]);
    }
    assert(picks_rows(keys, the_pick(aggs)));
    let (e, others) = (ends(keys, the_pick(aggs)), others_of(aggs));
    let shape = on_row(q, t, Seq::empty());
    let row = choose|row: Record|
        {
            &&& fits_row(q, t, row)
            &&& #[trigger] covers_calls(on_row(q, t, row), shape, values_in(others))
            &&& covers_keys(on_row(q, t, row), shape, e)
        };
    assert(is_seen(q, t, e, others, row));
    assert forall|j: int| 0 <= j < others_of(aggs).len() implies aggregate_name(
        #[trigger] others_of(aggs)[j],
    ) is Some by {
        let at = if j < picking_at(aggs) {
            j
        } else {
            j + 1
        };
        assert(others_of(aggs)[j] == aggs[at]);
    }
}

/// Both walks go on, and every other aggregate of a covered stage suits what it reads and has
/// the type that the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_beside_go_on(
    k: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    e: Seq<Item>,
    others: Seq<Item>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_terms(k, row0, mid, row1, values_in(e), made),
        walks_calls(mid, rowb, after, row2, saids_of(values_in(others)), calls),
        reads_table(k, row0, q, t),
        all_apart(k.s.named()),
        same_table(row0, rowb),
        sees(q, w),
        forall|j: int| 0 <= j < others.len() ==> aggregate_name(#[trigger] others[j]) is Some,
        exists|row: Record| #[trigger] is_seen(q, t, e, others, row),
    ensures
        goes_with(unbound(q), k, after),
        had_room(k, after) ==> all_suit(calls, saids_of(values_in(others))),
        had_room(k, after) ==> forall|n: int|
            0 <= n < others.len() ==> #[trigger] made_type(
                calls[n],
                what_asks(item_value(others[n])),
            ) == item_type(on_row(q, t, Seq::empty()), others[n]),
{
    let shape = on_row(q, t, Seq::empty());
    let row = choose|row: Record| #[trigger] is_seen(q, t, e, others, row);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, row0, mid, row1, e, made, q, t, row, w, here);
    crate::kql::staged::lemma_reads_on(k, mid, row0, rowb, q, t);
    lemma_calls_asked(on_row(q, t, row), on_row(q, t, Seq::empty()), values_in(others));
    lemma_calls_mean(
        mid,
        rowb,
        after,
        row2,
        saids_of(values_in(others)),
        calls,
        q,
        t,
        row,
        w,
        here,
    );
    let v = crate::kql::frame::lemma_run_with(q, w, after.s.named());
    lemma_calls_mean(
        mid,
        rowb,
        after,
        row2,
        saids_of(values_in(others)),
        calls,
        q,
        t,
        row,
        v,
        here,
    );
    if had_room(k, after) {
        assert forall|n: int| 0 <= n < others.len() implies suits_made(
            #[trigger] calls[n],
            what_asks(item_value(others[n])),
        ) && made_type(calls[n], what_asks(item_value(others[n]))) == item_type(
            shape,
            others[n],
        ) by {
            let x = item_value(others[n]);
            assert(values_in(others)[n] == x);
            assert(means_call(
                calls[n],
                on_row(q, t, row),
                v,
                here,
                what_asks(values_in(others)[n]),
            ));
            assert(covers_call(on_row(q, t, row), shape, values_in(others)[n]));
            assert(aggregate_name(others[n]) is Some);
            lemma_covered_said(others[n]);
            lemma_said_asked(x);
            lemma_suits(
                calls[n],
                on_row(q, t, row),
                shape,
                v,
                here,
                what_asks(item_value(others[n])),
            );
        }
    }
}

/// Such a stage has its keys written plainly.
pub(super) proof fn lemma_beside_plainly(s: Stage)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
    ensures
        keyed_plainly(s),
{
    assert forall|j: int| 0 <= j < keys_of(s).len() implies !((#[trigger] keys_of(
        s,
    )[j]).gives is Several) by {
        assert(key_column(keys_of(s)[j]) is Some);
    }
}

/// Where the table's rows stop, the stage's do.
proof fn lemma_beside_stops(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    lemma_beside_plainly(s);
    lemma_after_is(q, t, s);
    let may = then(t.may, summaries(q, t, s, summary_names(t, s)));
    let g = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(g));
    assert(may(g));
    lemma_stop_orders(may, stop);
}

/// The plan gives what the stage allows.
proof fn lemma_beside_plan(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        gives(from.plan.formal(), k.s.named(), q, t),
        known(to.columns@) == after_stage(q, t, s).columns,
        crate::kql::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(to.plan.formal(), after.s.named(), q, after_stage(q, t, s)),
{
    hide(after_stage);
    crate::kql::staged::lemma_more_named(from.plan.formal(), k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let u = after_stage(q, t, s);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, after.s.named()) && bare(
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        lemma_beside_kept(k, from, after, s, walked, to, q, t, w, p, at);
        match table(w, p, at) {
            Err(stop) => {
                lemma_beside_stops(q, t, s, stop);
            },
            Ok(out) => {
                let (all, members, picks, vals) = choose|
                    all: Seq<Record>,
                    members: Seq<Seq<int>>,
                    picks: Seq<int>,
                    vals: Seq<Seq<Value>>,
                | #[trigger]
                    shows_made(q, t, s, all, members, picks, vals, bare_rows(out));
                lemma_beside_out(q, t, s, all, members, picks, vals, bare_rows(out));
            },
        }
    }
}

/// The same of what the walk of the stage left.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_beside_goes(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        sees(q, w),
    ensures
        goes_with(unbound(q), k, after),
        had_room(k, after) ==> all_suit(
            walked.calls,
            saids_of(values_in(others_of(aggregates_of(s)))),
        ),
        had_room(k, after) ==> forall|n: int|
            0 <= n < others_of(aggregates_of(s)).len() ==> #[trigger] made_type(
                walked.calls[n],
                what_asks(item_value(others_of(aggregates_of(s))[n])),
            ) == item_type(on_row(q, t, Seq::empty()), others_of(aggregates_of(s))[n]),
        picks_beside(keys_of(s), aggregates_of(s)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, others) = (ends(keys, the_pick(aggs)), others_of(aggs));
    lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, the_pick(aggs));
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, walked.row0, q, t));
    assert(same_table(walked.row0, walked.rowb));
    lemma_beside_go_on(
        k,
        walked.row0,
        walked.mid,
        walked.row1,
        walked.rowb,
        after,
        walked.row2,
        e,
        others,
        walked.made,
        walked.calls,
        q,
        w,
        t,
    );
}

/// The table that the walk makes has no name and no order of its own.
proof fn lemma_walk_left(from: Table, to: Table, keys: Seq<Item>, aggs: Seq<Item>, walked: Walked)
    requires
        walk_makes(from, to, keys, aggs, walked),
    ensures
        !to.open,
        to.copies.keeps_none(),
        to.order@.len() == 0,
        to.split == from.split,
{
}

/// A table at work has typed columns where it is split.
proof fn lemma_split_before(k: Kql, from: Table, q: Asked, t: Tabled)
    requires
        at_work(k, from, q, t),
    ensures
        typed_split(from.split@),
{
}

/// So it is of a walk from a table at work.
proof fn lemma_beside_to(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
    ensures
        !to.open,
        to.copies.keeps_none(),
        to.order@.len() == 0,
        typed_split(to.split@),
{
    hide(is_walked_beside);
    hide(at_work);
    hide(all_suit);
    hide(walk_makes);
    hide(typed_split);
    lemma_before(k, from, q, t);
    lemma_split_before(k, from, q, t);
    lemma_walk_made(k, from, after, walked, to, keys_of(s), aggregates_of(s));
    lemma_walk_left(from, to, keys_of(s), aggregates_of(s), walked);
}

/// The walk reads the table made as the meaning does.
proof fn lemma_beside_at_work(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        at_work(k, from, q, t),
        goes_with(unbound(q), k, after),
        u.columns == known(to.columns@),
        u.open == to.open,
        u.stored == Map::<Text, Text>::empty(),
        to.copies.keeps_none(),
        to.order@.len() == 0,
        typed_split(to.split@),
        u.given == t.given,
    ensures
        at_work(after, to, q, u),
{
    crate::kql::staged::lemma_at_work_on(k, after, from, q, t);
}

/// What is said of the step, from what the walk and the table made say.
proof fn lemma_beside_carried(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        goes_with(unbound(q), k, after),
        had_room(k, after) ==> at_work(after, to, q, u),
        had_room(k, after) && stands(k, from, q, t) ==> gives(
            to.plan.formal(),
            after.s.named(),
            q,
            u,
        ),
    ensures
        carries(k, from, after, to, q, t, u),
{
    hide(at_work);
}

/// The stage leaves what is known of the parameters as it was.
proof fn lemma_after_given(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
    ensures
        after_stage(q, t, s).given == t.given,
{
    hide(after_stage);
    lemma_beside_plainly(s);
    lemma_after_is(q, t, s);
}

/// The same for one query, its rows and the table before.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_beside_carry(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        sees(q, w),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    let u = after_stage(q, t, s);
    lemma_beside_goes(k, from, after, s, walked, to, q, w, t);
    if had_room(k, after) {
        lemma_beside_columns(k, from, after, s, walked, to, q, t);
        lemma_beside_to(k, from, after, s, walked, to, q, t);
        lemma_after_given(q, t, s);
        lemma_beside_at_work(k, from, after, to, q, t, u);
        if stands(k, from, q, t) {
            lemma_beside_plan(k, from, after, s, walked, to, q, t);
        }
    }
    lemma_beside_carried(k, from, after, to, q, t, u);
}

/// `summarize arg_max(t, *), ... by a`, over a closed table of two columns of whole numbers, is
/// covered where what the other aggregate asks of each such row is.
#[verifier::spinoff_prover]
proof fn lemma_picking_beside_one_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
    name: Text,
)
    requires
        keys.len() == 1,
        aggs.len() == 2,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: None })),
        pick_of(aggs[1]) is None,
        aggregate_name(aggs[1]) == Some(name),
        name != "a"@,
        name != "t"@,
        doubled(name) == name,
        !read_from("a"@, name),
        !read_from("t"@, name),
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        picked_expr(the_pick(aggs)).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "t"@) is Int,
        read_of(item_value(aggs[1])) is Some ==> reads_freely(t),
        has_values(on_row(q, t, Seq::empty()), keys, what_asks(item_value(aggs[1]))),
        forall|r: Record|
            column(Value::Map(r), "t"@) is Int ==> #[trigger] covers_call(
                on_row(q, t, r),
                on_row(q, t, Seq::empty()),
                item_value(aggs[1]),
            ),
    ensures
        covers_beside(q, t, keys, aggs),
{
    letters!["a" "t"];
    let asked = item_value(aggs[1]);
    assert(picking_at(aggs) == 0);
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    assert(pick[0] == aggs[0]);
    assert(others =~= seq![aggs[1]]);
    assert(other_names(aggs) =~= seq![name]);
    let by = picked_by(keys, pick);
    let shown = shown_of(pick);
    assert(by =~= seq!["a"@, "t"@]);
    assert(named_in(shown) =~= Seq::<Text>::empty());
    assert(names_beside(keys, aggs) =~= seq!["a"@, "t"@, name]);
    assert("a"@[0] != "t"@[0]);
    assert(picks_beside(keys, aggs));
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("t"@, Type::Long));
    assert(found(t.columns, "a"@) == Some(Type::Long) && found(t.columns, "t"@) == Some(Type::Long)
        && found(t.columns, name) is None) by {
        reveal_with_fuel(found, 3);
    }
    assert(kept_as(t.stored, "a"@) == "a"@);
    assert(kept_as(t.stored, "t"@) == "t"@);
    assert(picks_from(t, by, shown));
    assert(picks_rows(keys, pick)) by {
        assert(by + named_in(shown) =~= by);
    }
    lemma_ends_said(keys, pick);
    let e = ends(keys, pick);
    let shape = on_row(q, t, Seq::empty());
    assert(values_in(others) =~= seq![asked]);
    assert forall|r: Record|
        column(Value::Map(r), "a"@) is Int && column(Value::Map(r), "t"@) is Int && in_order(
            r,
        ) implies #[trigger] beside_covers(q, t, keys, aggs, r) && covers_calls(
        on_row(q, t, r),
        shape,
        values_in(others),
    ) && covers_keys(on_row(q, t, r), shape, e) by {
        assert(e[0] == keys[0]);
        assert(item_value(e[1]) == picked_expr(pick));
        lemma_long_covered(q, t, r, item_value(e[0]), "a"@);
        lemma_long_covered(q, t, r, item_value(e[1]), "t"@);
        assert(cell(t, r, "a"@) == column(Value::Map(r), "a"@));
        assert(cell(t, r, "t"@) == column(Value::Map(r), "t"@));
        assert(covers_call(on_row(q, t, r), shape, asked));
    }
    assert(beside_covers(q, t, keys, aggs, row));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] beside_covers(q, t, keys, aggs, rows[i]) by {
        assert(column(Value::Map(rows[i]), "a"@) is Int);
    }
    assert forall|c: int| 0 <= c < t.columns.len() implies !(#[trigger] t.columns[c]).0.contains(
        '.',
    ) && !read_from(t.columns[c].0, name) by {}
}

/// `summarize arg_max(t, *), n = count() by a` is covered, over a closed table of two columns
/// of whole numbers.
#[verifier::spinoff_prover]
proof fn check_a_picking_beside_a_count_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
)
    requires
        keys.len() == 1,
        aggs.len() == 2,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: None })),
        aggs[1].gives matches Gives::Named(name, Some(e)) && name@ == "n"@ && counts(e),
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        picked_expr(the_pick(aggs)).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "t"@) is Int,
    ensures
        covers_beside(q, t, keys, aggs),
{
    letters!["a" "t" "n"];
    let count = item_value(aggs[1]);
    lemma_counts_is(count);
    assert(aggregate_name(aggs[1]) == Some("n"@));
    if pick_of(aggs[1]) is Some {
        lemma_picks_unnamed(aggs[1]);
    }
    assert("a"@[0] != "n"@[0] && "t"@[0] != "n"@[0]);
    assert(doubled("n"@) == "n"@);
    let shape = on_row(q, t, Seq::empty());
    assert(has_values(shape, keys, what_asks(count)));
    assert(rest_of(what_asks(count).which, read_type(shape, what_asks(count))) is None);
    lemma_picking_beside_one_is_covered(q, t, keys, aggs, row, "n"@);
}

/// `summarize arg_max(t, *), m = avg(t) by a` is covered, over such a table whose rows may come
/// in any order. The mean of no value is a word, made null after the group.
#[verifier::spinoff_prover]
proof fn check_a_picking_beside_a_mean_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    e: Expr,
    x: Expr,
    row: Record,
)
    requires
        keys.len() == 1,
        aggs.len() == 2,
        key_column(keys[0]) == Some("a"@),
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: None })),
        aggs[1].gives matches Gives::Named(name, Some(value)) && name@ == "m"@ && value == e,
        tested(e) is None,
        read_of(e) == Some(x),
        what_asks(e).which is Avg,
        x.says matches Says::Name(n) && n.text@ == "t"@ && n.stands is Nothing,
        item_value(keys[0]).says matches Says::Name(n) && n.stands is Nothing,
        picked_expr(the_pick(aggs)).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        reads_freely(t),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "t"@) is Int,
    ensures
        covers_beside(q, t, keys, aggs),
        rest_of(what_asks(e).which, read_type(on_row(q, t, Seq::empty()), what_asks(e))) is Some,
{
    letters!["a" "t" "m"];
    assert(item_value(aggs[1]) == e);
    assert(aggregate_name(aggs[1]) == Some("m"@));
    if pick_of(aggs[1]) is Some {
        lemma_picks_unnamed(aggs[1]);
    }
    assert("a"@[0] != "m"@[0] && "t"@[0] != "m"@[0]);
    assert(doubled("m"@) == "m"@);
    let shape = on_row(q, t, Seq::empty());
    assert forall|r: Record| column(Value::Map(r), "t"@) is Int implies #[trigger] covers_call(
        on_row(q, t, r),
        shape,
        item_value(aggs[1]),
    ) by {
        lemma_t_is_read(q, t, r, what_asks(e).which, x);
    }
    lemma_t_is_read(q, t, row, what_asks(e).which, x);
    assert(type_of(shape, x) == Type::Long);
    lemma_picking_beside_one_is_covered(q, t, keys, aggs, row, "m"@);
}

/// The column `t` of it is a covered value to read, at a row where it is a whole number.
proof fn lemma_t_is_read(q: Asked, t: Tabled, row: Record, which: Which, x: Expr)
    requires
        which is Avg,
        x.says matches Says::Name(n) && n.text@ == "t"@ && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), "t"@) is Int,
    ensures
        covers_read(on_row(q, t, row), on_row(q, t, Seq::empty()), which, x),
        type_of(on_row(q, t, Seq::empty()), x) == Type::Long,
{
    letters!["a" "t"];
    assert("a"@[0] != "t"@[0]);
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("t"@, Type::Long));
    assert(found(t.columns, "t"@) == Some(Type::Long)) by {
        reveal_with_fuel(found, 3);
    }
    let here = on_row(q, t, row);
    let v = column(Value::Map(row), "t"@);
    assert(kept_as(t.stored, "t"@) == "t"@);
    assert(value(here, x) == plain(here, x));
    assert(plain(here, x) == read(here, "t"@, Type::Long));
    assert(covered(here, x));
    assert(one(v) == v && with_ints(v) == v);
    assert(gives_one(which, Type::Long, value(here, x), v));
}

} // verus!
