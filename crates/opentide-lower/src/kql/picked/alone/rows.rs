//! The plans of a picking aggregate without a key: the `keep`, the `group` and the `map` (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6133
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::as_map;
use opentide_semantics::env::{Scope, Stop, Table as Tuples};
use opentide_semantics::form::{self, readers};
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{
    Record, Text, Value, column, in_order, key, lemma_one_is_settled, one, over,
};
use opentide_semantics::words::OnEmpty;
use opentide_semantics::words::Word;
use vstd::prelude::*;

use super::super::super::super::made::nodes::is_node;
use super::super::super::Kql;
use super::super::super::distinct::lemma_first_type;
use super::super::super::frame::{had_room, known, walks_terms};
use super::super::super::grouped::lemma_after_is;
use super::super::super::meaning::found;
use super::super::super::meaning::tables::cell;
use super::super::super::meaning::tables::grouped::{
    aggregates_of, keyed_plainly, keys_of, places, shown_as, shows_alike, summary_names,
};
use super::super::super::meaning::{Asked, Tabled};
use super::super::super::narrowed::read;
use super::super::super::projected::lemma_filled;
use super::super::super::sourced::lemma_map_read;
use super::super::super::staged::{
    after_stage, all_fit, bare_rows, fits_row, gives, gives_so, lemma_summary_beside, reads_table,
    runs, stood,
};
use super::super::super::tabular::picked::{is_only, order_said, picked_values};
use super::super::super::tree::Stage;
use super::super::super::types::Table;
use super::super::columns::lemma_picked_columns;
use super::super::told::{
    cut, ends, lemma_cut_rows, lemma_cut_shows, lemma_end_given, lemma_ends_said, lemma_order_read,
    lemma_pick_is_best, lemma_picked_fits, lemma_rows_cells, order_read, picked_covers,
    picked_good, picked_x,
};
use super::super::{
    is_best, named_in, picked_by, picks_at, picks_from, picks_some, shown_of, x_of,
};
use super::told::*;
use super::*;
use crate::cql::flow::maps::lemma_projects;
use crate::form::{Agg, Aggregate, Choice, From, Order, Term, Value as _};
use crate::made::nodes::by_whom;
use crate::made::nodes::{
    aggregate_json, lemma_agg_plain, lemma_aggregate_says, says_aggregate, says_order,
};
use crate::made::says_function;
use crate::made::{
    call_json, each, each_pair, lemma_absent, lemma_call, lemma_field, lemma_there, pair, put_in,
    says_plan, says_term, terms_say,
};
use crate::told::applied::{
    lemma_column_there, lemma_over_in_order, lemma_over_map, lemma_staying_less,
};
use crate::told::best::{
    is_best_of_each, is_best_row, lemma_best_node_all, lemma_best_rows, lemma_one_group,
};
use crate::told::either::lemma_first_there;
use crate::told::firsts_of_one::{
    first_value, firsts_named, firsts_row, is_plain_first, lemma_group_of_one,
};
use crate::told::gives as term_gives;
use crate::told::groups::{keys_by, lemma_one_key_in};
use crate::told::keyed::lemma_no_key_node;
use crate::told::rows::lemma_map_on;
use crate::told::rows::{directions, stands as row_stands, within};
use crate::told::windowed::ones;
use crate::told::worth;

verus! {

/// The keys of a `keep` that has no terms of `per`.
spec fn no_keys() -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::<Value>::empty()
}

/// What the `keep` gives of all rows: none of none, else a best one of them, whole.
spec fn is_one_of(q: Asked, t: Tabled, s: Stage, all: Seq<Record>, out: Seq<Record>) -> bool {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    &&& (t.may)(Ok(all))
    &&& all_fit(q, t, all)
    &&& forall|i: int| 0 <= i < all.len() ==> picks_at(t, #[trigger] all[i], by, shown_of(aggs))
    &&& out.len() == (if all.len() == 0 {
        0int
    } else {
        1
    })
    &&& all.len() > 0 ==> exists|pick: int|
        {
            &&& 0 <= pick < all.len()
            &&& #[trigger] is_best(
                t,
                all,
                places(all.len()),
                pick,
                greatest_of(aggs),
                x_of(by, shown_of(aggs)),
            )
            &&& out[0] == all[pick]
        }
}

/// Each row that the table gives is covered.
proof fn lemma_alone_good(q: Asked, t: Tabled, s: Stage, rows: Tuples)
    requires
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys_of(s), aggregates_of(s)),
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            )(#[trigger] rows[i].row),
{
    let all = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies picked_good(
        q,
        t,
        ends(keys_of(s), aggregates_of(s)),
        picked_by(keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)),
    )(#[trigger] rows[i].row) by {
        assert(all[i] == rows[i].row);
        assert(picked_covers(q, t, keys_of(s), aggregates_of(s), all[i]));
        assert(fits_row(q, t, all[i]));
    }
}

/// The best row of the table is the best by the column that it is picked by.
#[verifier::spinoff_prover]
proof fn lemma_alone_best(q: Asked, t: Tabled, s: Stage, rows: Tuples, pick: int)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys_of(s), aggregates_of(s)),
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            )(#[trigger] rows[i].row),
        is_best_row(
            rows,
            order_read(greatest_of(aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
            picked_x(q, t, ends(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
            pick,
        ),
    ensures
        is_best(
            t,
            bare_rows(rows),
            places(rows.len()),
            pick,
            greatest_of(aggregates_of(s)),
            x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        ),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let members = places(rows.len());
    assert(members.len() == rows.len());
    assert forall|k: int| 0 <= k < members.len() implies #[trigger] members[k] == k by {}
    assert(members[pick] == pick);
    if shown_of(aggs).ordered {
        let vf = picked_x(q, t, e, shown_of(aggs).ordered);
        let d = order_read(greatest_of(aggs), true);
        lemma_alone_cells(q, t, s, rows);
        assert forall|k: int| 0 <= k < members.len() implies !(row_stands(
            d,
            as_keys(vf(rows[pick].row)),
            as_keys(vf(rows[#[trigger] members[k]].row)),
            1,
        ) is After) by {
            assert(members[k] == k);
        }
        lemma_pick_is_best(t, rows, vf, members, pick, greatest_of(aggs), by.last());
    }
}

/// The value that a row is picked by is its cell.
proof fn lemma_alone_cells(q: Asked, t: Tabled, s: Stage, rows: Tuples)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)).ordered,
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys_of(s), aggregates_of(s)),
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            )(#[trigger] rows[i].row),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> {
                let x = cell(
                    t,
                    (#[trigger] rows[i]).row,
                    picked_by(keys_of(s), aggregates_of(s)).last(),
                );
                &&& picked_x(q, t, ends(keys_of(s), aggregates_of(s)), true)(rows[i].row) == seq![x]
                &&& key(x) is Missing <==> x is Missing
            },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_rows_cells(q, t, keys, aggs, rows);
}

/// The rows that the `keep` of the table gives are one of it, whole.
#[verifier::spinoff_prover]
proof fn lemma_alone_one(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Tuples,
    of: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> of(#[trigger] rows[i].row) == seq![ones(Seq::empty())],
        is_best_of_each(
            rows,
            of,
            order_read(greatest_of(aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
            picked_x(q, t, ends(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s)).ordered),
            groups,
            picks,
            out,
        ),
    ensures
        is_one_of(q, t, s, bare_rows(rows), bare_rows(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (e, by) = (ends(keys, aggs), picked_by(keys, aggs));
    let all = bare_rows(rows);
    let d = order_read(greatest_of(aggs), shown_of(aggs).ordered);
    let vf = picked_x(q, t, e, shown_of(aggs).ordered);
    lemma_alone_good(q, t, s, rows);
    lemma_one_group(rows, of, d, vf, groups, picks, out, ones(Seq::empty()));
    assert forall|i: int| 0 <= i < all.len() implies picks_at(
        t,
        #[trigger] all[i],
        by,
        shown_of(aggs),
    ) by {
        assert(all[i] == rows[i].row);
    }
    if rows.len() > 0 {
        let pick = choose|pick: int| #[trigger]
            is_best_row(rows, d, vf, pick) && out[0] == rows[pick];
        lemma_alone_best(q, t, s, rows, pick);
        assert(bare_rows(out)[0] == all[pick]);
    }
}

/// The `keep` gives, at one reading and one place, such rows.
#[verifier::spinoff_prover]
proof fn lemma_alone_node(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    q: Asked,
    w: World,
    t: Tabled,
    r: opentide_semantics::json::Json,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(
            k,
            walked.row0,
            after,
            walked.row1,
            picked_values(keys_of(s), aggregates_of(s)),
            walked.made,
        ),
        reads_table(k, walked.row0, q, t),
        had_room(k, after),
        exists|order: Order| #[trigger]
            order.formal() == order_said(
                walked.made.last().0,
                greatest_of(aggregates_of(s)),
                shown_of(aggregates_of(s)).ordered,
            ),
        is_keep_all(
            r,
            from.plan.formal(),
            walked.made.last().0,
            greatest_of(aggregates_of(s)),
            shown_of(aggregates_of(s)).ordered,
        ),
        gives(from.plan.formal(), after.s.named(), q, t),
        says_plan(r, p),
        runs(q, w, after.s.named()),
        stood(t, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|all: Seq<Record>| #[trigger] is_one_of(q, t, s, all, bare_rows(out)),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let e = ends(keys, aggs);
    let made = walked.made;
    let x = made.last().0;
    let greatest = greatest_of(aggs);
    let ordered = shown_of(aggs).ordered;
    lemma_ends_said(keys, aggs);
    assert(made.len() == e.len());
    let order = choose|order: Order| #[trigger] order.formal() == order_said(x, greatest, ordered);
    lemma_best_node_all(r, from.plan.formal(), by_whom(1u32.formal(), From::Engine), order, p);
    if let means_as::Plan::Keep { input, per: by_k, order: said, .. } = p {
        assert(gives_so(q, t, w, *input, at.part(0))) by {
            reveal(gives);
        }
        let kf = no_keys();
        let vf = picked_x(q, t, e, ordered);
        let good = picked_good(q, t, e, picked_by(keys, aggs), shown_of(aggs));
        let keys_said = said->Set_0;
        lemma_order_read(w, order, x, greatest, ordered, keys_said);
        let d = directions(w.env, keys_said);
        assert forall|here: Scope, n: int|
            within(here, at) && good(here.row) && 0 <= n
                < keys_said.len() implies #[trigger] term_gives(
            w,
            keys_said[n].by,
            here,
            vf(here.row)[n],
        ) by {
            lemma_end_given(
                k,
                walked.row0,
                after,
                walked.row1,
                q,
                t,
                e,
                made,
                w,
                here,
                keys_said[n].by,
                made.len() - 1,
            );
        }
        let of = keys_by(w.env, by_k, kf);
        assert forall|row: Record| #[trigger] of(row) == seq![ones(Seq::empty())] by {
            lemma_one_key_in(kf(row));
        }
        let given = table(w, *input, at.part(0));
        if let Ok(rows) = given {
            lemma_alone_good(q, t, s, rows);
        }
        lemma_best_rows(w, p, at, kf, vf, good);
        match given {
            Err(stop) => {},
            Ok(rows) => {
                let out = table(w, p, at)->Ok_0;
                let (groups, picks) = choose|groups: Seq<Group>, picks: Seq<int>| #[trigger]
                    is_best_of_each(rows, of, d, vf, groups, picks, out);
                lemma_alone_one(q, t, s, rows, of, groups, picks, out);
            },
        }
    }
}

/// Such rows, whole, are what is kept.
#[verifier::spinoff_prover]
proof fn lemma_alone_whole(q: Asked, t: Tabled, s: Stage, all: Seq<Record>, out: Seq<Record>)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_one_of(q, t, s, all, out),
    ensures
        is_kept(q, t, s, all, out),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    if all.len() > 0 {
        let pick = choose|pick: int|
            {
                &&& 0 <= pick < all.len()
                &&& #[trigger] is_best(
                    t,
                    all,
                    places(all.len()),
                    pick,
                    greatest_of(aggs),
                    x_of(by, shown_of(aggs)),
                )
                &&& out[0] == all[pick]
            };
        assert(keyed_plainly(s));
        lemma_after_is(q, t, s);
        assert(picks_at(t, all[pick], by, shown_of(aggs)));
        assert(fits_row(q, t, all[pick]));
        lemma_picked_fits(q, t, s, all[pick]);
        assert(shows_alike(shown_as(q, t, s), out[0], all[pick]));
    }
}

/// Such rows, cut to the columns named, are what is kept.
#[verifier::spinoff_prover]
proof fn lemma_alone_cut(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    out: Seq<Record>,
    names: Seq<Text>,
    last: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        shown_of(aggregates_of(s)).names is Some,
        names == picked_by(keys_of(s), aggregates_of(s)) + named_in(shown_of(aggregates_of(s))),
        is_one_of(q, t, s, all, out),
        last.len() == out.len(),
        forall|g: int| 0 <= g < last.len() ==> #[trigger] last[g] == cut(out[g], names),
    ensures
        is_kept(q, t, s, all, last),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    if all.len() > 0 {
        let pick = choose|pick: int|
            {
                &&& 0 <= pick < all.len()
                &&& #[trigger] is_best(
                    t,
                    all,
                    places(all.len()),
                    pick,
                    greatest_of(aggs),
                    x_of(by, shown_of(aggs)),
                )
                &&& out[0] == all[pick]
            };
        assert(fits_row(q, t, all[pick]));
        lemma_cut_shows(q, t, s, all[pick], names);
        assert(last[0] == cut(all[pick], names));
    }
}

/// The `keep` gives no row of no rows, else one that is the best of all.
proof fn lemma_alone_kept(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    q: Asked,
    w: World,
    t: Tabled,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(
            k,
            walked.row0,
            after,
            walked.row1,
            picked_values(keys_of(s), aggregates_of(s)),
            walked.made,
        ),
        reads_table(k, walked.row0, q, t),
        had_room(k, after),
        makes_picked_all(
            from,
            walked.kept,
            walked.made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        gives(from.plan.formal(), after.s.named(), q, t),
        says_plan(walked.kept.plan.formal(), p),
        runs(q, w, after.s.named()),
        stood(t, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|all: Seq<Record>| #[trigger] is_kept(q, t, s, all, bare_rows(out)),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let shown = shown_of(aggs);
    let x = walked.made.last().0;
    let greatest = greatest_of(aggs);
    let to = walked.kept;
    match shown.names {
        None => {
            lemma_alone_node(k, from, after, s, walked, q, w, t, to.plan.formal(), p, at);
            if let Ok(out) = table(w, p, at) {
                let all = choose|all: Seq<Record>| #[trigger]
                    is_one_of(q, t, s, all, bare_rows(out));
                lemma_alone_whole(q, t, s, all, bare_rows(out));
            }
        },
        Some(named) => {
            let (kept_node, list) = choose|kept: opentide_semantics::json::Json, list: Seq<String>|
                {
                    &&& #[trigger] is_only(to.plan.formal(), kept, list)
                    &&& is_keep_all(kept, from.plan.formal(), x, greatest, shown.ordered)
                    &&& read(list) == by + named
                };
            let names = by + named_in(shown);
            lemma_projects(to.plan.formal(), kept_node, Seq::empty(), list, p);
            assert(list.map_values(|n: String| n@) =~= names);
            lemma_cut_rows(w, p, at, names);
            if let means_as::Plan::Map { input, .. } = p {
                lemma_alone_node(k, from, after, s, walked, q, w, t, kept_node, *input, at.part(0));
                if let Ok(rows) = table(w, *input, at.part(0)) {
                    let all = choose|all: Seq<Record>| #[trigger]
                        is_one_of(q, t, s, all, bare_rows(rows));
                    let last = bare_rows(table(w, p, at)->Ok_0);
                    assert forall|g: int| 0 <= g < last.len() implies #[trigger] last[g] == cut(
                        bare_rows(rows)[g],
                        names,
                    ) by {
                        assert(bare_rows(rows)[g] == rows[g].row);
                    }
                    lemma_alone_cut(q, t, s, all, bare_rows(rows), names, last);
                }
            }
        },
    }
}

/// Such an aggregate of the draft is read as the first value of its column, an absent one too.
#[verifier::spinoff_prover]
proof fn lemma_alone_first_says(j: formal::Json, name: Text, a: means_as::Aggregate)
    requires
        is_first_of(j, name),
        says_aggregate(j, a),
    ensures
        is_plain_first(a),
        a.name == name,
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("skip_missing");
    reveal_strlit("first");
    let (of, order) = choose|of: Term, order: Choice<Order>|
        {
            &&& of.formal() == column_json(name)
            &&& order.formal() == formal::Json::List(Seq::empty())
            &&& put_in(
                #[trigger] aggregate_json(name, Agg::First(of, order)),
                "skip_missing"@,
                false.formal(),
                j,
            )
        };
    let base = aggregate_json(name, Agg::First(of, order));
    let all = seq![
        ("name"@, formal::Json::Str(name)),
        ("agg"@, formal::Json::Str("first"@)),
        ("of"@, of.formal()),
        ("order"@, order.formal()),
    ];
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    assert(get(base, "where"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    lemma_aggregate_says(j, a);
    lemma_agg_plain(j, a.agg, "first"@);
    let no = formal::Json::Bool(false);
    assert(false.word() == formal::value_of(no));
    assert(!has_key(no, "open"@));
    assert(form::word_of::<bool>(no) == Some(false));
    assert(get(j, "skip_missing"@) == Some(no));
    let x = a.of->0;
    lemma_field(name, x);
    let o = a.order->0;
    assert(says_order(formal::Json::List(Seq::empty()), o));
    assert(o == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty())) by {
        reveal(says_order);
        let list = formal::Json::List(Seq::empty());
        let deep = choose|deep: nat| #[trigger] form::order(readers(deep), list) == Some(o);
        reveal(form::order);
        assert(o->Set_0 =~= Seq::empty());
    }
}

/// The `group` made is read as such a `group` of the columns named.
#[verifier::spinoff_prover]
proof fn lemma_alone_group_node(
    made: formal::Json,
    from: formal::Json,
    names: Seq<Text>,
    g: means_as::Plan,
)
    requires
        is_firsts(made, from, names),
        says_plan(made, g),
    ensures
        g matches means_as::Plan::Group {
            input,
            names: keys_named,
            keys,
            aggs: of,
            max_groups,
            on_empty,
            ..
        } && {
            &&& says_plan(from, *input)
            &&& keys_named.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& on_empty == Some(means_as::Choice::Set(OnEmpty::Row))
            &&& of.len() == names.len()
            &&& forall|k: int|
                0 <= k < of.len() ==> is_plain_first(#[trigger] of[k]) && of[k].name == names[k]
        },
{
    let firsts = choose|firsts: Seq<Aggregate>|
        {
            &&& firsts.len() == names.len()
            &&& forall|i: int|
                0 <= i < names.len() ==> is_first_of((#[trigger] firsts[i]).formal(), names[i])
            &&& #[trigger] is_group_of(made, from, firsts)
        };
    let aggs = firsts.map_values(|a: Aggregate| a.formal());
    assert(each_pair(Seq::<(String, Term)>::empty()) =~= formal::Json::List(Seq::empty())) by {
        assert(Seq::<(String, Term)>::empty().map_values(|one: (String, Term)| pair(one)) =~= Seq::<
            formal::Json,
        >::empty());
    }
    assert(each(firsts) == formal::Json::List(aggs));
    lemma_no_key_node(made, from, aggs, OnEmpty::Row, g);
    if let means_as::Plan::Group { aggs: of, .. } = g {
        assert forall|k: int| 0 <= k < of.len() implies is_plain_first(#[trigger] of[k])
            && of[k].name == names[k] by {
            assert(aggs[k] == firsts[k].formal());
            assert(is_first_of(firsts[k].formal(), names[k]));
            lemma_alone_first_says(aggs[k], names[k], of[k]);
        }
    }
}

/// A term of `set` gives the column, or `""` where that is absent.
#[verifier::spinoff_prover]
proof fn lemma_alone_set_worth(w: World, r: Term, name: Text, x: means_as::Term, at: Scope)
    requires
        is_or_empty(r.formal(), name),
        says_term(r.formal(), x),
    ensures
        term_gives(
            w,
            x,
            at,
            if one(column(Value::Map(at.row), name)) is Missing {
                Value::Str(Seq::empty())
            } else {
                one(column(Value::Map(at.row), name))
            },
        ),
{
    let args = choose|args: Seq<Term>|
        {
            &&& args.len() == 2
            &&& args[0].formal() == column_json(name)
            &&& forall|x: means_as::Term| #[trigger]
                says_term(args[1].formal(), x) ==> x == means_as::Term::Const(
                    Value::Str(Seq::empty()),
                )
            &&& r.formal() == call_json("coalesce"@, #[trigger] each(args))
        };
    let (value, other) = (args[0], args[1]);
    assert(args =~= seq![value, other]);
    let v = one(column(Value::Map(at.row), name));
    let empty = Value::Str(Seq::empty());
    assert(worth(w, value, at, v)) by {
        assert forall|y: means_as::Term| #[trigger] says_term(value.formal(), y) implies term_gives(
            w,
            y,
            at,
            v,
        ) by {
            lemma_field(name, y);
            reveal(term_gives);
            reveal(opentide_semantics::meaning::term);
        }
    }
    assert(worth(w, other, at, empty)) by {
        assert forall|y: means_as::Term| #[trigger] says_term(other.formal(), y) implies term_gives(
            w,
            y,
            at,
            empty,
        ) by {
            reveal(term_gives);
            reveal(opentide_semantics::meaning::term);
        }
    }
    assert forall|y: means_as::Term| #[trigger] says_term(r.formal(), y) implies (
    y matches means_as::Term::Call(f, xs, false) && terms_say(each(args), xs) && says_function(
        call_json("coalesce"@, each(args)),
        f,
    )) by {
        lemma_call("coalesce"@, each(args), y);
    }
    lemma_first_there(w, r, value, other, at, v, empty);
}

/// Such a `map` over one row gives it, with each text that is absent as `""`.
#[verifier::spinoff_prover]
proof fn lemma_alone_mapped(
    made: formal::Json,
    j: formal::Json,
    set: Seq<(String, Term)>,
    texts: Seq<Text>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        is_node(j, "map"@, seq![("input"@, made), ("set"@, each_pair(set))]),
        says_plan(j, p),
        set.len() == texts.len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0@ == texts[i] && is_or_empty(
                set[i].1.formal(),
                texts[i],
            ),
    ensures
        p matches means_as::Plan::Map { input, .. } && says_plan(made, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).row == over(
                    rows[i].row,
                    filled_set(texts, rows[i].row),
                ),
        },
{
    lemma_map_read(j, made, set, p);
    let values = |row: Record| filled_set(texts, row).map_values(|c: (Text, Value)| c.1);
    let good = |row: Record| true;
    if let means_as::Plan::Map { input, set: said, keep, drop } = p {
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < said.len() implies #[trigger] term_gives(
            w,
            said[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(set[k].0@ == texts[k]);
            assert(said[k].0 == set[k].0@);
            lemma_alone_set_worth(w, set[k].1, texts[k], said[k].1, here);
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).row == over(
                rows[i].row,
                filled_set(texts, rows[i].row),
            ) by {
                let row = rows[i].row;
                lemma_staying_less(row, drop, drop);
                assert(Seq::new(said.len(), |k: int| (said[k].0, values(row)[k])) =~= filled_set(
                    texts,
                    row,
                )) by {
                    assert forall|k: int| 0 <= k < said.len() implies #[trigger] said[k].0
                        == texts[k] by {
                        assert(set[k].0@ == texts[k]);
                    }
                }
            }
        }
    }
}

/// The texts of a row, each as it is or `""`.
spec fn filled_set(texts: Seq<Text>, row: Record) -> Record {
    Seq::new(
        texts.len(),
        |k: int|
            (
                texts[k],
                if one(column(Value::Map(row), texts[k])) is Missing {
                    Value::Str(Seq::empty())
                } else {
                    one(column(Value::Map(row), texts[k]))
                },
            ),
    )
}

/// The names of the columns that are texts: each a column, once, and every text one.
proof fn lemma_alone_texts(columns: Seq<(Text, Type)>)
    requires
        all_differ(columns.map_values(|c: (Text, Type)| c.0)),
    ensures
        all_differ(texts_of(columns)),
        forall|i: int|
            0 <= i < texts_of(columns).len() ==> found(columns, #[trigger] texts_of(columns)[i])
                == Some(Type::Str),
        forall|c: int|
            0 <= c < columns.len() && (#[trigger] columns[c]).1 == Type::Str ==> texts_of(
                columns,
            ).contains(columns[c].0),
    decreases columns.len(),
{
    let is_text = |c: (Text, Type)| c.1 == Type::Str;
    let names = columns.map_values(|c: (Text, Type)| c.0);
    let kept = columns.filter(is_text);
    let texts = texts_of(columns);
    assert forall|i: int| 0 <= i < texts.len() implies found(columns, #[trigger] texts[i]) == Some(
        Type::Str,
    ) by {
        columns.lemma_filter_pred(is_text, i);
        assert(kept.contains(kept[i]));
        columns.lemma_filter_contains_rev(is_text, kept[i]);
        let c = choose|c: int| 0 <= c < columns.len() && columns[c] == kept[i];
        assert forall|a: int, b: int| 0 <= a < b < columns.len() implies (#[trigger] columns[a]).0
            != (#[trigger] columns[b]).0 by {
            assert(names[a] == columns[a].0 && names[b] == columns[b].0);
        }
        lemma_first_type(columns, c);
    }
    assert forall|c: int|
        0 <= c < columns.len() && (#[trigger] columns[c]).1 == Type::Str implies texts.contains(
        columns[c].0,
    ) by {
        columns.lemma_filter_contains(is_text, c);
        let i = choose|i: int| 0 <= i < kept.len() && kept[i] == columns[c];
        assert(texts[i] == columns[c].0);
    }
    assert(all_differ(texts)) by {
        lemma_alone_filter_differs(columns);
    }
}

/// Filtering the columns keeps their names apart.
proof fn lemma_alone_filter_differs(columns: Seq<(Text, Type)>)
    requires
        all_differ(columns.map_values(|c: (Text, Type)| c.0)),
    ensures
        all_differ(texts_of(columns)),
    decreases columns.len(),
{
    reveal(Seq::filter);
    let names = columns.map_values(|c: (Text, Type)| c.0);
    let is_text = |c: (Text, Type)| c.1 == Type::Str;
    if columns.len() > 0 {
        let rest = columns.drop_last();
        assert(rest.map_values(|c: (Text, Type)| c.0) =~= names.drop_last());
        lemma_alone_filter_differs(rest);
        let last = columns.last();
        if is_text(last) {
            let few = texts_of(rest);
            assert(texts_of(columns) =~= few.push(last.0));
            assert forall|i: int| 0 <= i < few.len() implies #[trigger] few[i] != last.0 by {
                assert(rest.filter(is_text).contains(rest.filter(is_text)[i]));
                rest.lemma_filter_contains_rev(is_text, rest.filter(is_text)[i]);
                let c = choose|c: int| 0 <= c < rest.len() && rest[c] == rest.filter(is_text)[i];
                assert(names[c] == few[i]);
                assert(names[columns.len() - 1] == last.0);
            }
        } else {
            assert(texts_of(columns) =~= texts_of(rest));
        }
    }
}

/// The row of the `group`, and that of the `map` after it, has in each column what it should.
#[verifier::spinoff_prover]
proof fn lemma_alone_cells_of(columns: Seq<(Text, Type)>, base: Record, filled: bool)
    requires
        all_differ(columns.map_values(|c: (Text, Type)| c.0)),
        in_order(base),
        forall|c: int|
            0 <= c < columns.len() ==> as_map(base).contains_key((#[trigger] columns[c]).0) && one(
                as_map(base)[columns[c].0],
            ) == as_map(base)[columns[c].0],
        filled ==> texts_of(columns).len() == 0,
    ensures
        ({
            let last = if filled {
                base
            } else {
                over(base, filled_set(texts_of(columns), base))
            };
            &&& in_order(last)
            &&& forall|c: int|
                0 <= c < columns.len() ==> {
                    let n = (#[trigger] columns[c]).0;
                    &&& as_map(last).contains_key(n)
                    &&& as_map(last)[n] == filled_cell(columns, n, as_map(base)[n])
                }
        }),
{
    let texts = texts_of(columns);
    let set = filled_set(texts, base);
    lemma_alone_texts(columns);
    let names = columns.map_values(|c: (Text, Type)| c.0);
    assert forall|a: int, b: int| 0 <= a < b < columns.len() implies (#[trigger] columns[a]).0 != (
    #[trigger] columns[b]).0 by {
        assert(names[a] == columns[a].0 && names[b] == columns[b].0);
    }
    if !filled {
        lemma_over_in_order(base, set);
        lemma_over_map(base, set);
        lemma_filled(set, texts);
    }
    let last = if filled {
        base
    } else {
        over(base, set)
    };
    assert forall|c: int| 0 <= c < columns.len() implies {
        let n = (#[trigger] columns[c]).0;
        &&& as_map(last).contains_key(n)
        &&& as_map(last)[n] == filled_cell(columns, n, as_map(base)[n])
    } by {
        let n = columns[c].0;
        lemma_first_type(columns, c);
        assert(found(columns, n) == Some(columns[c].1));
        if texts.contains(n) {
            let i = choose|i: int| 0 <= i < texts.len() && texts[i] == n;
            assert(found(columns, texts[i]) == Some(Type::Str));
            lemma_column_there(base, n);
            assert(set[i].0 == n);
        } else {
            assert(columns[c].1 != Type::Str);
            if !filled {
                assert(!as_map(set).contains_key(n));
            }
        }
    }
}

/// The row that the `group` gives has each column, with its first value.
proof fn lemma_alone_grouped_row(of: Seq<means_as::Aggregate>, rows: Tuples, names: Seq<Text>)
    requires
        of.len() == names.len(),
        all_differ(names),
        forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).name == names[k],
    ensures
        in_order(firsts_row(of, rows)),
        forall|c: int|
            0 <= c < names.len() ==> as_map(firsts_row(of, rows)).contains_key(#[trigger] names[c])
                && as_map(firsts_row(of, rows))[names[c]] == first_value(rows, names[c]),
{
    let set = firsts_named(of, rows);
    let none: Record = Seq::empty();
    assert(in_order(none));
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    assert(as_map(none) =~= Map::<Text, Value>::empty()) by {
        reveal_with_fuel(as_map, 2);
    }
    assert(as_map(firsts_row(of, rows)) =~= as_map(set));
    assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 == names[k] by {
        assert(of[k].name == names[k]);
    }
    lemma_filled(set, names);
    assert forall|c: int| 0 <= c < names.len() implies as_map(firsts_row(of, rows)).contains_key(
        #[trigger] names[c],
    ) && as_map(firsts_row(of, rows))[names[c]] == first_value(rows, names[c]) by {
        assert(of[c].name == names[c]);
        assert(set[c] == (names[c], first_value(rows, names[c])));
    }
}

/// What the last two nodes give of at most one row, whose row is `last`.
#[verifier::spinoff_prover]
proof fn lemma_alone_final(
    q: Asked,
    t: Tabled,
    s: Stage,
    columns: Seq<(Text, Type)>,
    rows: Tuples,
    of: Seq<means_as::Aggregate>,
    filled: bool,
    last: Record,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        columns == after_stage(q, t, s).columns,
        of.len() == columns.len(),
        forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).name == columns[k].0,
        rows.len() <= 1,
        rows.len() == 1 ==> is_whole(shown_as(q, t, s), rows[0].row),
        filled ==> texts_of(columns).len() == 0,
        last == (if filled {
            firsts_row(of, rows)
        } else {
            over(firsts_row(of, rows), filled_set(texts_of(columns), firsts_row(of, rows)))
        }),
    ensures
        is_last(q, t, s, bare_rows(rows), last),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    assert(picks_some(keys, aggs));
    assert(picks_from(t, picked_by(keys, aggs), shown_of(aggs)));
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    lemma_picked_columns(q, t, s);
    let names = columns.map_values(|c: (Text, Type)| c.0);
    assert(names =~= summary_names(t, s));
    assert(all_differ(names));
    let base = firsts_row(of, rows);
    lemma_alone_grouped_row(of, rows, names);
    assert forall|c: int| 0 <= c < columns.len() implies as_map(base).contains_key(
        (#[trigger] columns[c]).0,
    ) && one(as_map(base)[columns[c].0]) == as_map(base)[columns[c].0] by {
        assert(names[c] == columns[c].0);
        if rows.len() == 1 {
            lemma_one_is_settled(column(Value::Map(rows[0].row), names[c]));
        }
    }
    lemma_alone_cells_of(columns, base, filled);
    let kept = bare_rows(rows);
    assert forall|c: int| 0 <= c < columns.len() implies {
        let n = (#[trigger] after_stage(q, t, s).columns[c]).0;
        &&& as_map(last).contains_key(n)
        &&& as_map(last)[n] == filled_cell(
            columns,
            n,
            if kept.len() == 0 {
                Value::Missing
            } else {
                one(column(Value::Map(kept[0]), n))
            },
        )
    } by {
        assert(names[c] == columns[c].0);
        if rows.len() == 1 {
            assert(kept[0] == rows[0].row);
        }
    }
    if rows.len() == 1 {
        assert(kept[0] == rows[0].row);
    }
    lemma_alone_row_last(q, t, s, kept, last);
}

/// What the lemma on the last two nodes says of the plan under them.
spec fn ends_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    j: formal::Json,
    w: World,
    p: means_as::Plan,
    at: Scope,
    of: means_as::Plan,
    there: Scope,
) -> bool {
    &&& is_under(t, j, of, there)
    &&& match table(w, of, there) {
        Err(stop) => table(w, p, at) matches Err(e) && e == stop,
        Ok(rows) => rows.len() <= 1 && (rows.len() == 1 ==> fits_row(
            q,
            after_stage(q, t, s),
            rows[0].row,
        ) && is_whole(shown_as(q, t, s), rows[0].row)) ==> (table(w, p, at) matches Ok(out)
            && out.len() == 1 && is_last(q, t, s, bare_rows(rows), out[0].row)),
    }
}

/// What the last two nodes are made of.
proof fn lemma_alone_made(kept: Table, to: Table, made: formal::Json, set: Seq<(String, Term)>)
    requires
        makes_alone(kept, to, made, set),
    ensures
        is_firsts(made, kept.plan.formal(), known(kept.columns@).map_values(|c: (Text, Type)| c.0)),
        set.len() == texts_of(known(kept.columns@)).len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0@ == texts_of(known(kept.columns@))[i]
                && is_or_empty(set[i].1.formal(), texts_of(known(kept.columns@))[i]),
        set.len() == 0 ==> to.plan.formal() == made,
        set.len() != 0 ==> is_node(
            to.plan.formal(),
            "map"@,
            seq![("input"@, made), ("set"@, each_pair(set))],
        ),
{
}

/// The `group` and the `map` over at most one row give one row, which is that one or what KQL
/// gives of none.
#[verifier::spinoff_prover]
proof fn lemma_alone_ended(
    walked: Alone,
    to: Table,
    s: Stage,
    q: Asked,
    w: World,
    t: Tabled,
    named: Seq<(opentide_semantics::value::Text, opentide_semantics::json::Json)>,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        makes_alone(walked.kept, to, walked.node, walked.set),
        known(walked.kept.columns@) == after_stage(q, t, s).columns,
        says_plan(to.plan.formal(), p),
        runs(q, w, named),
        stood(t, at),
    ensures
        exists|of: means_as::Plan, there: Scope| #[trigger]
            ends_at(q, t, s, walked.kept.plan.formal(), w, p, at, of, there),
{
    let columns = known(walked.kept.columns@);
    let from = walked.kept.plan.formal();
    lemma_alone_made(walked.kept, to, walked.node, walked.set);
    if walked.set.len() == 0 {
        lemma_alone_unmapped(walked.node, from, columns, s, q, w, t, p, at);
    } else {
        lemma_alone_through_map(
            walked.node,
            to.plan.formal(),
            walked.set,
            from,
            columns,
            s,
            q,
            w,
            t,
            p,
            at,
        );
    }
}

/// The same of a table with no text: the `group` alone.
#[verifier::spinoff_prover]
proof fn lemma_alone_unmapped(
    made: formal::Json,
    from: formal::Json,
    columns: Seq<(Text, Type)>,
    s: Stage,
    q: Asked,
    w: World,
    t: Tabled,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_firsts(made, from, columns.map_values(|c: (Text, Type)| c.0)),
        texts_of(columns).len() == 0,
        columns == after_stage(q, t, s).columns,
        says_plan(made, p),
        stood(t, at),
    ensures
        exists|of: means_as::Plan, there: Scope| #[trigger]
            ends_at(q, t, s, from, w, p, at, of, there),
{
    let names = columns.map_values(|c: (Text, Type)| c.0);
    lemma_alone_group_node(made, from, names, p);
    if let means_as::Plan::Group { input, aggs: of, .. } = p {
        let there = at.part(0);
        lemma_group_of_one(w, p, at);
        assert(is_under(t, from, *input, there));
        if let Ok(rows) = table(w, *input, there) {
            if rows.len() <= 1 && (rows.len() == 1 ==> is_whole(shown_as(q, t, s), rows[0].row)) {
                let out = table(w, p, at)->Ok_0;
                assert forall|k: int| 0 <= k < of.len() implies (#[trigger] of[k]).name
                    == columns[k].0 by {
                    assert(of[k].name == names[k]);
                }
                lemma_alone_final(q, t, s, columns, rows, of, true, out[0].row);
            }
        }
        assert(ends_at(q, t, s, from, w, p, at, *input, there));
    }
}

/// The same through the `map`.
#[verifier::spinoff_prover]
proof fn lemma_alone_through_map(
    made: formal::Json,
    j: formal::Json,
    set: Seq<(String, Term)>,
    from: formal::Json,
    columns: Seq<(Text, Type)>,
    s: Stage,
    q: Asked,
    w: World,
    t: Tabled,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_firsts(made, from, columns.map_values(|c: (Text, Type)| c.0)),
        is_node(j, "map"@, seq![("input"@, made), ("set"@, each_pair(set))]),
        set.len() == texts_of(columns).len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0@ == texts_of(columns)[i] && is_or_empty(
                set[i].1.formal(),
                texts_of(columns)[i],
            ),
        columns == after_stage(q, t, s).columns,
        says_plan(j, p),
        stood(t, at),
    ensures
        exists|of: means_as::Plan, there: Scope| #[trigger]
            ends_at(q, t, s, from, w, p, at, of, there),
{
    let names = columns.map_values(|c: (Text, Type)| c.0);
    let texts = texts_of(columns);
    lemma_alone_mapped(made, j, set, texts, w, p, at);
    if let means_as::Plan::Map { input: mid, .. } = p {
        let gat = at.part(0);
        let g = *mid;
        lemma_alone_group_node(made, from, names, g);
        if let means_as::Plan::Group { input, aggs: of, .. } = g {
            let there = gat.part(0);
            lemma_group_of_one(w, g, gat);
            assert(is_under(t, from, *input, there));
            if let Ok(rows) = table(w, *input, there) {
                if rows.len() <= 1 && (rows.len() == 1 ==> is_whole(
                    shown_as(q, t, s),
                    rows[0].row,
                )) {
                    let some = table(w, g, gat)->Ok_0;
                    let out = table(w, p, at)->Ok_0;
                    assert(some.len() == 1);
                    assert forall|k: int| 0 <= k < of.len() implies (#[trigger] of[k]).name
                        == columns[k].0 by {
                        assert(of[k].name == names[k]);
                    }
                    lemma_alone_final(q, t, s, columns, rows, of, false, out[0].row);
                }
            }
            assert(ends_at(q, t, s, from, w, p, at, *input, there));
        }
    }
}

/// A plan under another, at its place.
pub(super) open spec fn is_under(
    t: Tabled,
    j: opentide_semantics::json::Json,
    p: means_as::Plan,
    at: Scope,
) -> bool {
    says_plan(j, p) && stood(t, at)
}

/// What is kept is at most one row, which fits.
proof fn lemma_alone_few(q: Asked, t: Tabled, s: Stage, all: Seq<Record>, kept: Seq<Record>)
    requires
        is_kept(q, t, s, all, kept),
    ensures
        kept.len() <= 1,
        kept.len() == 1 ==> fits_row(q, after_stage(q, t, s), kept[0]),
{
}

/// Rows kept under the last two nodes are what the stage allows, and so is what those give.
#[verifier::spinoff_prover]
proof fn lemma_alone_finished(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Alone,
    q: Asked,
    w: World,
    t: Tabled,
    p: means_as::Plan,
    at: Scope,
    of: means_as::Plan,
    there: Scope,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(
            k,
            walked.row0,
            after,
            walked.row1,
            picked_values(keys_of(s), aggregates_of(s)),
            walked.made,
        ),
        reads_table(k, walked.row0, q, t),
        had_room(k, after),
        makes_picked_all(
            from,
            walked.kept,
            walked.made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        gives(from.plan.formal(), after.s.named(), q, t),
        runs(q, w, after.s.named()),
        ends_at(q, t, s, walked.kept.plan.formal(), w, p, at, of, there),
    ensures
        gives_so(q, after_stage(q, t, s), w, p, at),
{
    let u = after_stage(q, t, s);
    lemma_alone_kept(k, from, after, s, walked, q, w, t, of, there);
    match table(w, of, there) {
        Err(stop) => {
            lemma_alone_stops(q, t, s, stop);
        },
        Ok(rows) => {
            let all = choose|all: Seq<Record>| #[trigger] is_kept(q, t, s, all, bare_rows(rows));
            let kept = bare_rows(rows);
            assert(kept.len() == rows.len());
            if rows.len() == 1 {
                assert(kept[0] == rows[0].row);
            }
            lemma_alone_few(q, t, s, all, kept);
            super::told::lemma_alone_whole(q, t, s, all, kept);
            let out = table(w, p, at)->Ok_0;
            let last = out[0].row;
            lemma_alone_means(q, t, s, all, kept, last);
            assert(bare_rows(out) =~= seq![last]);
        },
    }
}

/// The plan of the table made gives what the stage allows.
pub(super) proof fn lemma_alone_plan(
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
        walks_terms(
            k,
            walked.row0,
            after,
            walked.row1,
            picked_values(keys_of(s), aggregates_of(s)),
            walked.made,
        ),
        reads_table(k, walked.row0, q, t),
        had_room(k, after),
        makes_picked_all(
            from,
            walked.kept,
            walked.made.last().0,
            greatest_of(aggregates_of(s)),
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        makes_alone(walked.kept, to, walked.node, walked.set),
        known(to.columns@) == after_stage(q, t, s).columns,
        gives(from.plan.formal(), after.s.named(), q, t),
    ensures
        gives(to.plan.formal(), after.s.named(), q, after_stage(q, t, s)),
{
    hide(after_stage);
    reveal(gives);
    let u = after_stage(q, t, s);
    lemma_summary_beside(q, t, s);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, after.s.named()) && stood(
            u,
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        lemma_alone_ended(walked, to, s, q, w, t, after.s.named(), p, at);
        let (of, there) = choose|of: means_as::Plan, there: Scope| #[trigger]
            ends_at(q, t, s, walked.kept.plan.formal(), w, p, at, of, there);
        lemma_alone_finished(k, from, after, s, walked, q, w, t, p, at, of, there);
    }
}

} // verus!
