//! What a `join()` of any number of fields, inner, left or negated, gives: the pairs of
//! the rows of the query with the rows that [`joins_right`](super::joins_right) keeps are
//! the stage that the pages say.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::keyed_test::{keeps_unmet, lemma_unmet_rows, unmet};
#[cfg(verus_keep_ghost)]
use super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{each_makes, within_limit};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::joined;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, in_any_order, joins};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::joins::{key_says, places};
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, carries, joinable, kept_rows, keyed, mark, pair_plan, sets_right};
#[cfg(verus_keep_ghost)]
use super::joins_made::{lemma_kept_row, lemma_one_row, lemma_pairs_at, parts_of, read_stays};
#[cfg(verus_keep_ghost)]
use super::joins_meets::{
    joined_table, lemma_mark, lemma_plain_right, lemma_rows, lemma_sides, lemma_some_pair,
    main_values, meets, pairs_with, right_values, sides, unmatched,
};
#[cfg(verus_keep_ghost)]
use super::joins_parts::{
    lemma_filter_runs, lemma_flatten_runs, lemma_has_turn, lemma_places, lemma_runs_alike,
    lemma_runs_hold, lemma_runs_zipped,
};
#[cfg(verus_keep_ghost)]
use super::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::orders::{lemma_all, lemma_none};
#[cfg(verus_keep_ghost)]
use super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, alike, all_alike, an_order, arranged, behind, event_of, events, fit, flows,
    in_turn, sits, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{
    has_pair, is_out, is_pair, lemma_pair_columns, pairs_for, pairs_of, without_pair,
};
#[cfg(verus_keep_ghost)]
use crate::told::orders::{
    lemma_run_turned, lemma_same_turned, lemma_turned_same, lemma_turned_twice, run_on, turned,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::paired;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, MissingKey as Missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{json as formal, module as means};
use vstd::prelude::*;

verus! {

/// The fields that a join sets, none of them known to hold a number: one may hold the
/// empty text.
pub open spec fn added(inc: Seq<Text>) -> Seq<(Text, bool)> {
    inc.map_values(|name: Text| (name, false))
}

/// What the subquery's flow may give is what `sub` gives of the events it reads.
pub open spec fn reads_sub(source_may: May, sub: Stage, sub_may: May) -> bool {
    forall|g: Ground, read: Events| #[trigger]
        sub_may(g, read) ==> exists|source: Events, result: Events|
            #![trigger sub(g, source, result)]
            source_may(g, source) && sub(g, source, result) && all_alike(result, read)
}

/// Whether the order of the rows reads none of the columns that a join writes, and what
/// else is known of a row outlives them: `after` is the shape behind it.
pub open spec fn outlives(s: Shape, after: Shape, a: Joining) -> bool {
    &&& after.query == s.query
    &&& after.cols == sets_in(s.cols, added(a.inc))
    &&& after.by == s.by
    &&& an_order(s.by)
    &&& exists|keys: Seq<Text>| #[trigger]
        heeds(s.by, keys) && (forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]))
            && !keys.contains(mark()) && forall|i: int|
            0 <= i < a.by.len() ==> !keys.contains(#[trigger] keyed(i))
    &&& forall|g: Ground, x: Record, y: Record|
        #![trigger (s.also)(g, x), (after.also)(g, y)]
        (s.also)(g, x) && (forall|c: Text|
            !own(c) && !a.inc.map_values(|name: Text| column_of(name)).contains(c)
                ==> #[trigger] value_at(y, c) == value_at(x, c)) ==> (after.also)(g, y)
}

/// The join of the rows of the query with those of its subquery is the stage of `join()`.
///
/// Not proved: as stated it is false for a left join that includes `@timestamp`,
/// `@ingesttimestamp` or `@id` before a stage has set the field. A row that no row was
/// found for then has no column of that name, and the layout behind the join says that the
/// field is one. [`lemma_joined_read`] is the same with that case left out.
#[verifier::external_body]
pub(in crate::cql) proof fn lemma_joined(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    left: bool,
)
    requires
        flows(j_main, names, s, may),
        flows(j_sub, names, t, sub_may),
        reads_sub(source_may, sub, sub_may),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        sets_right(names, t, a, of),
        outlives(s, after, a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> pair_plan(p, j_main, j_sub, a, of, mains, left),
    ensures
        flows(
            j,
            names,
            after,
            behind(
                may,
                joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false),
            ),
        ),
{
}

// ---- The whole table
/// The rows that the rows of the query give, all after one another in any order, are a
/// flow of the events that the stage gives.
#[verifier::spinoff_prover]
proof fn lemma_table_sits(
    g: Ground,
    s: Shape,
    after: Shape,
    may: May,
    stage: Stage,
    main: Table,
    parts: Seq<Table>,
    out: Table,
    made: Seq<Events>,
    makes: spec_fn(Event, Events) -> bool,
)
    requires
        sits(g, s, may, main),
        an_order(after.by),
        parts.len() == main.len(),
        made.len() == main.len(),
        forall|i: int|
            0 <= i < main.len() ==> makes(
                event_of(g, s.query, s.cols, main[i].row),
                #[trigger] made[i],
            ),
        forall|i: int|
            0 <= i < main.len() ==> all_alike(
                #[trigger] made[i],
                parts[i].map_values(|t: Tuple| event_of(g, after.query, after.cols, t.row)),
            ),
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < parts[i].len() ==> fit(
                g,
                after,
                (#[trigger] parts[i][k]).row,
            ),
        run_on(parts).to_multiset() == out.to_multiset(),
        forall|before: Events, gives: Events|
            may(g, before) && each_makes(before, makes, gives) ==> #[trigger] stage(
                g,
                before,
                gives,
            ),
    ensures
        sits(g, after, behind(may, stage), out),
{
    hide(sound);
    let ev = |t: Tuple| event_of(g, after.query, after.cols, t.row);
    let turn = choose|turn: Seq<int>| #[trigger] in_turn(g, s.by, main, turn);
    assert(is_order(turn, main.len()));
    let before = arranged(events(g, s, main), turn);
    assert(may(g, before));
    let (made_, parts_) = (turned(made, turn), turned(parts, turn));
    assert forall|i: int| 0 <= i < before.len() implies makes(before[i], #[trigger] made_[i]) by {
        let k = turn[i];
        assert(before[i] == event_of(g, s.query, s.cols, main[k].row));
        assert(made_[i] == made[k]);
    }
    assert forall|i: int| 0 <= i < made_.len() implies all_alike(
        #[trigger] made_[i],
        parts_[i].map_values(ev),
    ) by {
        let k = turn[i];
        assert(made_[i] == made[k] && parts_[i] == parts[k]);
    }
    lemma_runs_alike(made_, parts_, ev);
    lemma_flatten_runs(made_);
    let flat = made_.flatten();
    let all = run_on(parts_);
    lemma_turned_same(parts, turn);
    lemma_run_turned(parts, parts_);
    let perm = lemma_same_turned(all, out);
    assert forall|m: int| 0 <= m < out.len() implies fit(g, after, (#[trigger] out[m]).row) by {
        let holds = |t: Tuple| fit(g, after, t.row);
        assert forall|i: int, k: int|
            0 <= i < parts_.len() && 0 <= k < parts_[i].len() implies holds(
            #[trigger] parts_[i][k],
        ) by {
            assert(parts_[i] == parts[turn[i]]);
        }
        lemma_runs_hold(parts_, holds);
        assert(out[m] == all[perm[m]]);
        assert(holds(all[perm[m]]));
    }
    lemma_has_turn(g, after.by, out);
    assert forall|o: Seq<int>| #[trigger] in_turn(g, after.by, out, o) implies behind(may, stage)(
        g,
        arranged(events(g, after, out), o),
    ) by {
        assert(is_order(o, out.len()));
        let order = turned(perm, o);
        lemma_turned_twice(all, perm, o);
        let gives = order.map_values(|i: int| flat[i]);
        assert(in_any_order(flat, gives)) by {
            assert(is_order(order, flat.len()));
        }
        assert(each_makes(before, makes, gives)) by {
            assert(made_.len() == before.len());
        }
        assert(stage(g, before, gives));
        assert(all_alike(gives, arranged(events(g, after, out), o))) by {
            assert forall|m: int| 0 <= m < gives.len() implies alike(
                #[trigger] gives[m],
                arranged(events(g, after, out), o)[m],
            ) by {
                let k = o[m];
                let j = perm[k];
                assert(order[m] == j);
                assert(gives[m] == flat[j]);
                assert(out[k] == all[j]);
                assert(alike(flat[j], all.map_values(ev)[j]));
                assert(arranged(events(g, after, out), o)[m] == ev(out[k]));
            }
        }
        assert(may(g, before) && stage(g, before, gives));
    }
}

/// The table of an inner or a left join is, as often, the rows that each row gives.
#[verifier::spinoff_prover]
proof fn lemma_table_parts(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    main: Table,
    right: Table,
    left: bool,
    way: Clash,
    parts: Seq<Table>,
)
    requires
        parts.len() == main.len(),
        forall|i: int|
            0 <= i < main.len() ==> #[trigger] parts[i] == parts_of(
                g,
                s,
                fields,
                main[i],
                right,
                left,
                way,
            ),
    ensures
        run_on(parts).to_multiset() == joined_table(
            g,
            s,
            fields,
            main,
            right,
            left,
            way,
        ).to_multiset(),
{
    let (m, lv, rv) = (unmatched(left), main_values(g, s, fields), right_values(fields.len()));
    let pairs = Seq::new(main.len(), |i: int| pairs_for(m, main[i], right, lv, rv, way));
    lemma_flatten_runs(pairs);
    assert(pairs_of(m, main, right, lv, rv, way) == run_on(pairs));
    if left {
        let alone = Seq::new(
            main.len(),
            |i: int|
                if pairs[i].len() == 0 {
                    seq![main[i]]
                } else {
                    Table::empty()
                },
        );
        assert forall|i: int| 0 <= i < main.len() implies #[trigger] parts[i] == pairs[i]
            + alone[i] by {
            if pairs[i].len() == 0 {
                assert(parts[i] =~= pairs[i] + alone[i]);
            } else {
                assert(parts[i] =~= pairs[i] + alone[i]);
            }
        }
        lemma_runs_zipped(pairs, alone, parts);
        lemma_alone(g, s, fields, main, right, way, alone);
    } else {
        assert(parts =~= pairs);
    }
}

/// The rows of a left join without a pair are those whose pairs are none.
#[verifier::spinoff_prover]
proof fn lemma_alone(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    main: Table,
    right: Table,
    way: Clash,
    alone: Seq<Table>,
)
    requires
        alone.len() == main.len(),
        forall|i: int|
            0 <= i < main.len() ==> #[trigger] alone[i] == if pairs_for(
                Missing::Alone,
                main[i],
                right,
                main_values(g, s, fields),
                right_values(fields.len()),
                way,
            ).len() == 0 {
                seq![main[i]]
            } else {
                Table::empty()
            },
    ensures
        without_pair(
            Missing::Alone,
            main,
            right,
            main_values(g, s, fields),
            right_values(fields.len()),
        ) == run_on(alone),
{
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    let stays = |row: Record| !has_pair(m, lv(row), right, rv);
    let passes = |t: Tuple| stays(t.row);
    assert forall|i: int| 0 <= i < main.len() implies #[trigger] alone[i] == if passes(main[i]) {
        seq![main[i]]
    } else {
        Seq::<Tuple>::empty()
    } by {
        lemma_has_pair(g, s, fields, main[i], right, way);
    }
    lemma_filter_runs(main, passes, alone);
    assert(without_pair(m, main, right, lv, rv) =~= main.filter(passes)) by {
        assert((|row: Record|
            !crate::told::joined::is_out(m, lv(row)) && !has_pair(m, lv(row), right, rv))
            =~= stays);
        assert((|t: Tuple| stays(t.row)) =~= passes);
    }
}

/// A row of a left join has a pair exactly when its pairs are some.
#[verifier::spinoff_prover]
proof fn lemma_has_pair(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    one: Tuple,
    right: Table,
    way: Clash,
)
    ensures
        has_pair(
            Missing::Alone,
            main_values(g, s, fields)(one.row),
            right,
            right_values(fields.len()),
        ) == (pairs_for(
            Missing::Alone,
            one,
            right,
            main_values(g, s, fields),
            right_values(fields.len()),
            way,
        ).len() > 0),
{
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    let has = |r: int| pairs_with(g, s, fields, true, one.row, right, r);
    lemma_pairs_at(g, s, fields, one, right, true, way, has);
    lemma_places(right.len(), has);
    let hits = places(right.len(), has);
    if has_pair(m, lv(one.row), right, rv) {
        let r = choose|r: int|
            0 <= r < right.len() && is_pair(m, lv(one.row), #[trigger] rv(right[r].row));
        assert(has(r));
        assert(hits.contains(r));
    }
    if hits.len() > 0 {
        let r = hits[0];
        assert(has(r));
        assert(is_pair(m, lv(one.row), rv(right[r].row)));
    }
}

// ---- The stages
/// The join of an inner or a left join, where every field that a left join includes is
/// still read as it was from a row that no row was found for.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_joined_read(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    left: bool,
)
    requires
        flows(j_main, names, s, may),
        flows(j_sub, names, t, sub_may),
        reads_sub(source_may, sub, sub_may),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        sets_right(names, t, a, of),
        outlives(s, after, a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> pair_plan(p, j_main, j_sub, a, of, mains, left),
        left ==> forall|i: int| 0 <= i < a.inc.len() ==> read_stays(s.cols, #[trigger] a.inc[i]),
    ensures
        flows(
            j,
            names,
            after,
            behind(
                may,
                joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false),
            ),
        ),
{
    hide(sits);
    hide(joined);
    hide(sound);
    hide(pair_plan);
    hide(kept_rows);
    hide(outlives);
    let stage = joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false);
    let last = |g: Ground, rows: Table| sits(g, after, behind(may, stage), rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(pair_plan(p, j_main, j_sub, a, of, mains, left));
        let (main, under, first, kat, right) = lemma_sides(
            w,
            p,
            at,
            j_main,
            j_sub,
            names,
            s,
            may,
            t,
            sub_may,
            fields,
            a,
            of,
            mains,
            left,
        );
        let way = taken(w.env, p->Join_clash);
        assert(a.inc.len() > 0 ==> way == Clash::Right) by {
            reveal(pair_plan);
        }
        lemma_joined_table(
            g,
            s,
            after,
            may,
            t,
            sub_may,
            sub,
            source_may,
            fields,
            include,
            a,
            left,
            main,
            under,
            first,
            kat,
            right,
            way,
        );
    }
    assert(table_of(j, names, last)) by {
        reveal(table_of);
    }
}

/// The table of an inner or a left join is a flow of the events that `join()` gives.
#[verifier::spinoff_prover]
proof fn lemma_joined_table(
    g: Ground,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    left: bool,
    main: Table,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    way: Clash,
)
    requires
        sits(g, s, may, main),
        sits(g, t, sub_may, under),
        kept_rows(g, t, a, under, first, kat, right),
        reads_sub(source_may, sub, sub_may),
        outlives(s, after, a),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        left ==> forall|i: int| 0 <= i < a.inc.len() ==> read_stays(s.cols, #[trigger] a.inc[i]),
        a.inc.len() > 0 ==> way == Clash::Right,
    ensures
        sits(
            g,
            after,
            behind(
                may,
                joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false),
            ),
            joined_table(g, s, fields, main, right, left, way),
        ),
{
    hide(sound);
    hide(joined);
    hide(joined_table);
    hide(parts_of);
    hide(fit);
    hide(outlives);
    hide(read_stays);
    let stage = joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false);
    assert(an_order(after.by)) by {
        reveal(outlives);
    }
    assert(first.no_duplicates() && (forall|x: int|
        0 <= x < first.len() ==> 0 <= #[trigger] first[x] < under.len()) && first.len()
        == if under.len() < a.limit {
        under.len()
    } else {
        a.limit
    });
    let (source, result, rows) = lemma_rows(g, t, source_may, sub, sub_may, a.limit, under, first);
    lemma_all_sound(g, t, sub_may, under);
    assert(sides(g, t, a, under, first, kat, right, rows));
    let makes = |e: Event, made: Events|
        joins::join_event(rows, fields, a.by, include, a.max, left, e, made);
    let parts = Seq::new(main.len(), |i: int| parts_of(g, s, fields, main[i], right, left, way));
    let ev = |t: Tuple| event_of(g, after.query, after.cols, t.row);
    let one_made = |i: int, made: Events|
        makes(event_of(g, s.query, s.cols, main[i].row), made) && all_alike(
            made,
            parts[i].map_values(ev),
        );
    let made = Seq::new(main.len(), |i: int| choose|made: Events| #[trigger] one_made(i, made));
    assert forall|i: int| 0 <= i < main.len() implies one_made(i, #[trigger] made[i]) && forall|
        k: int,
    |
        0 <= k < parts[i].len() ==> fit(g, after, (#[trigger] parts[i][k]).row) by {
        lemma_one_fits(g, s, may, main, i);
        let one = lemma_one_row(
            g,
            s,
            after,
            t,
            a,
            fields,
            include,
            left,
            main[i],
            under,
            first,
            kat,
            right,
            rows,
            way,
        );
        assert(one_made(i, one));
    }
    lemma_table_parts(g, s, fields, main, right, left, way, parts);
    assert forall|before: Events, gives: Events|
        may(g, before) && each_makes(before, makes, gives) implies #[trigger] stage(
        g,
        before,
        gives,
    ) by {
        lemma_join_stage(
            g,
            source_may,
            sub,
            fields,
            a.by,
            include,
            a.max,
            a.limit,
            left,
            before,
            source,
            result,
            rows,
            gives,
        );
    }
    assert forall|i: int| 0 <= i < main.len() implies makes(
        event_of(g, s.query, s.cols, main[i].row),
        #[trigger] made[i],
    ) by {
        assert(one_made(i, made[i]));
    }
    assert forall|i: int| 0 <= i < main.len() implies all_alike(
        #[trigger] made[i],
        parts[i].map_values(ev),
    ) by {
        assert(one_made(i, made[i]));
    }
    assert forall|i: int, k: int| 0 <= i < parts.len() && 0 <= k < parts[i].len() implies fit(
        g,
        after,
        (#[trigger] parts[i][k]).row,
    ) by {
        assert(one_made(i, made[i]));
    }
    lemma_table_sits(
        g,
        s,
        after,
        may,
        stage,
        main,
        parts,
        joined_table(g, s, fields, main, right, left, way),
        made,
        makes,
    );
}

/// Every row of a table of a flow is sound.
proof fn lemma_all_sound(g: Ground, t: Shape, may: May, rows: Table)
    requires
        sits(g, t, may, rows),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> sound(g, t.query, t.cols, #[trigger] rows[i].row),
{
    assert forall|i: int| 0 <= i < rows.len() implies sound(
        g,
        t.query,
        t.cols,
        #[trigger] rows[i].row,
    ) by {
        assert(fit(g, t, rows[i].row));
    }
}

/// A row of a table of a flow is sound, and what else is known of it holds.
proof fn lemma_one_fits(g: Ground, s: Shape, may: May, rows: Table, i: int)
    requires
        sits(g, s, may, rows),
        0 <= i < rows.len(),
    ensures
        sound(g, s.query, s.cols, rows[i].row),
        (s.also)(g, rows[i].row),
{
    assert(fit(g, s, rows[i].row));
}

/// The stage of an inner or a left join gives what the witnesses say it does.
proof fn lemma_join_stage(
    g: Ground,
    source_may: May,
    sub: Stage,
    fields: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    max: nat,
    limit: nat,
    left: bool,
    before: Events,
    source: Events,
    result: Events,
    rows: Events,
    gives: Events,
)
    requires
        source_may(g, source),
        sub(g, source, result),
        within_limit(result, limit, rows),
        each_makes(
            before,
            |e: Event, made: Events|
                joins::join_event(rows, fields, names, include, max, left, e, made),
            gives,
        ),
    ensures
        joined(source_may, sub, fields, names, include, max, limit, left, false)(g, before, gives),
{
    let under = |x: Events, y: Events| sub(g, x, y);
    assert(under(source, result));
    assert(joins::join(
        rows_asked(g),
        before,
        source,
        under,
        fields,
        names,
        include,
        max,
        limit,
        left,
        gives,
    ));
}

// ---- !join()
/// The mark of a row found is on every pair, and on no row of the query.
#[verifier::spinoff_prover]
proof fn lemma_marks(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    x: Record,
    u: Record,
    r: Record,
    way: Clash,
)
    requires
        sound(g, s.query, s.cols, x),
        value_at(x, mark()) is Missing,
        sound(g, t.query, t.cols, u),
        carries(g, t, a, u, r),
        joinable(a),
        a.hit,
        a.inc.len() == 0,
    ensures
        !unmet(paired(x, r, way)),
        unmet(x),
{
    hide(sound);
    hide(carries);
    let y = paired(x, r, way);
    lemma_mark();
    assert(value_at(r, mark()) == Value::Bool(true)) by {
        reveal(carries);
    }
    lemma_pair_columns(x, r, way, mark());
    assert forall|c: Text| !own(c) implies super::flat(#[trigger] value_at(x, c)) by {
        reveal(sound);
    }
    assert forall|c: Text| !own(c) implies super::flat(#[trigger] value_at(y, c)) by {
        lemma_plain_right(g, t, a, u, r);
        lemma_pair_columns(x, r, way, c);
        assert(super::flat(value_at(x, c)) && super::flat(value_at(r, c)));
    }
    lemma_reads(g, s.query, s.cols, y, mark());
    lemma_reads(g, s.query, s.cols, x, mark());
}

/// The rows of the left join that the filter keeps are the rows that no row was found
/// for.
#[verifier::spinoff_prover]
proof fn lemma_unmet_table(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    main: Table,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    way: Clash,
)
    requires
        sides(g, t, a, under, first, kat, right, rows),
        forall|i: int| 0 <= i < main.len() ==> sound(g, s.query, s.cols, #[trigger] main[i].row),
        forall|i: int| 0 <= i < main.len() ==> value_at(#[trigger] main[i].row, mark()) is Missing,
        joinable(a),
        a.hit,
        a.inc.len() == 0,
    ensures
        kept(joined_table(g, s, fields, main, right, true, way), |row: Record| unmet(row))
            == without_pair(
            Missing::Alone,
            main,
            right,
            main_values(g, s, fields),
            right_values(fields.len()),
        ),
{
    hide(sound);
    hide(unmet);
    hide(sides);
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    let passes = |t: Tuple| unmet(t.row);
    let pairs = pairs_of(m, main, right, lv, rv, way);
    let alone = without_pair(m, main, right, lv, rv);
    let each = Seq::new(main.len(), |i: int| pairs_for(m, main[i], right, lv, rv, way));
    lemma_flatten_runs(each);
    let unmet_not = |t: Tuple| !unmet(t.row);
    assert forall|i: int, k: int| 0 <= i < each.len() && 0 <= k < each[i].len() implies unmet_not(
        #[trigger] each[i][k],
    ) by {
        let has = |r: int| pairs_with(g, s, fields, true, main[i].row, right, r);
        lemma_pairs_at(g, s, fields, main[i], right, true, way, has);
        lemma_places(right.len(), has);
        let r = places(right.len(), has)[k];
        assert(0 <= r < right.len());
        lemma_marked(g, s, t, a, main[i].row, under, first, kat, right, rows, r, way);
    }
    lemma_runs_hold(each, unmet_not);
    assert forall|i: int| 0 <= i < pairs.len() implies !passes(#[trigger] pairs[i]) by {
        assert(unmet_not(run_on(each)[i]));
    }
    lemma_none(pairs, passes);
    assert forall|i: int| 0 <= i < alone.len() implies passes(#[trigger] alone[i]) by {
        let stays_row = |row: Record| !has_pair(m, lv(row), right, rv);
        let stays = |t: Tuple| stays_row(t.row);
        assert(alone =~= main.filter(stays)) by {
            assert((|row: Record| !is_out(m, lv(row)) && !has_pair(m, lv(row), right, rv))
                =~= stays_row);
            assert((|t: Tuple| stays_row(t.row)) =~= stays);
        }
        main.lemma_filter_contains_rev(stays, alone[i]);
        let k = choose|k: int| 0 <= k < main.len() && main[k] == alone[i];
        lemma_own_unmet(g, s, main[k].row);
    }
    lemma_all(alone, passes);
    Seq::filter_distributes_over_add(pairs, alone, passes);
    assert(Seq::<Tuple>::empty() + alone =~= alone);
    let unmet_row = |row: Record| unmet(row);
    assert(kept(pairs + alone, unmet_row) =~= (pairs + alone).filter(passes)) by {
        assert((|t: Tuple| unmet_row(t.row)) =~= passes);
    }
}

/// A pair of the row has the mark.
proof fn lemma_marked(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    r: int,
    way: Clash,
)
    requires
        sound(g, s.query, s.cols, x),
        value_at(x, mark()) is Missing,
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        a.hit,
        a.inc.len() == 0,
        0 <= r < right.len(),
    ensures
        !unmet(paired(x, right[r].row, way)),
{
    lemma_kept_row(g, t, a, under, first, kat, right, rows, r);
    lemma_marks(g, s, t, a, x, under[first[kat[r]]].row, right[r].row, way);
}

/// A row of the query has no mark.
proof fn lemma_own_unmet(g: Ground, s: Shape, x: Record)
    requires
        sound(g, s.query, s.cols, x),
        value_at(x, mark()) is Missing,
    ensures
        unmet(x),
{
    lemma_mark();
    lemma_reads(g, s.query, s.cols, x, mark());
}

/// The table behind the filter is a flow of the events that `!join()` gives.
#[verifier::spinoff_prover]
proof fn lemma_negated_table(
    g: Ground,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    main: Table,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    way: Clash,
)
    requires
        sits(g, s, may, main),
        sits(g, t, sub_may, under),
        kept_rows(g, t, a, under, first, kat, right),
        reads_sub(source_may, sub, sub_may),
        outlives(s, after, a),
        joinable(a),
        a.hit,
        a.inc.len() == 0,
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> value_at(row, mark()) is Missing,
    ensures
        sits(
            g,
            after,
            behind(may, joined(source_may, sub, fields, a.by, include, 1, a.limit, false, true)),
            kept(joined_table(g, s, fields, main, right, true, way), |row: Record| unmet(row)),
        ),
{
    hide(sound);
    hide(joined);
    hide(joined_table);
    hide(fit);
    hide(outlives);
    hide(unmet);
    let stage = joined(source_may, sub, fields, a.by, include, 1, a.limit, false, true);
    assert(an_order(after.by) && after.cols == sets_in(s.cols, added(a.inc)) && after.query
        == s.query) by {
        reveal(outlives);
    }
    assert(added(a.inc) =~= Seq::<(Text, bool)>::empty());
    assert(after.cols == s.cols);
    assert(first.no_duplicates() && (forall|x: int|
        0 <= x < first.len() ==> 0 <= #[trigger] first[x] < under.len()) && first.len()
        == if under.len() < a.limit {
        under.len()
    } else {
        a.limit
    });
    let (source, result, rows) = lemma_rows(g, t, source_may, sub, sub_may, a.limit, under, first);
    lemma_all_sound(g, t, sub_may, under);
    lemma_all_sound(g, s, may, main);
    assert(sides(g, t, a, under, first, kat, right, rows));
    assert forall|i: int| 0 <= i < main.len() implies value_at(
        #[trigger] main[i].row,
        mark(),
    ) is Missing by {
        lemma_one_fits(g, s, may, main, i);
    }
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    lemma_unmet_table(g, s, t, a, fields, main, under, first, kat, right, rows, way);
    let found = |e: Event|
        exists|k: int| 0 <= k < rows.len() && joins::keys_meet(e, fields, #[trigger] rows[k], a.by);
    let makes = |e: Event, made: Events|
        made =~= if exists|k: int|
            0 <= k < rows.len() && joins::keys_meet(e, fields, #[trigger] rows[k], a.by) {
            Seq::empty()
        } else {
            seq![e]
        };
    let parts = Seq::new(
        main.len(),
        |i: int|
            if has_pair(m, lv(main[i].row), right, rv) {
                Table::empty()
            } else {
                seq![main[i]]
            },
    );
    let made = Seq::new(
        main.len(),
        |i: int|
            if has_pair(m, lv(main[i].row), right, rv) {
                Seq::<Event>::empty()
            } else {
                seq![event_of(g, s.query, s.cols, main[i].row)]
            },
    );
    let ev = |t: Tuple| event_of(g, after.query, after.cols, t.row);
    assert forall|i: int| 0 <= i < main.len() implies makes(
        event_of(g, s.query, s.cols, main[i].row),
        #[trigger] made[i],
    ) && all_alike(made[i], parts[i].map_values(ev)) by {
        lemma_found(g, s, t, a, fields, main[i].row, under, first, kat, right, rows);
    }
    assert forall|i: int, k: int| 0 <= i < parts.len() && 0 <= k < parts[i].len() implies fit(
        g,
        after,
        (#[trigger] parts[i][k]).row,
    ) by {
        lemma_one_fits(g, s, may, main, i);
        lemma_still_fits(g, s, after, a, main[i].row);
    }
    lemma_unfound(g, s, fields, main, right, parts);
    assert forall|before: Events, gives: Events|
        may(g, before) && each_makes(before, makes, gives) implies #[trigger] stage(
        g,
        before,
        gives,
    ) by {
        lemma_not_stage(
            g,
            source_may,
            sub,
            fields,
            a.by,
            include,
            a.limit,
            before,
            source,
            result,
            rows,
            gives,
        );
    }
    lemma_table_sits(
        g,
        s,
        after,
        may,
        stage,
        main,
        parts,
        without_pair(m, main, right, lv, rv),
        made,
        makes,
    );
}

/// A row has a pair exactly when its event meets a row of the subquery.
#[verifier::spinoff_prover]
proof fn lemma_found(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
    ensures
        has_pair(Missing::Alone, main_values(g, s, fields)(x), right, right_values(fields.len()))
            == (exists|k: int|
            0 <= k < rows.len() && joins::keys_meet(
                event_of(g, s.query, s.cols, x),
                fields,
                #[trigger] rows[k],
                a.by,
            )),
{
    hide(sound);
    hide(sides);
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    let e = event_of(g, s.query, s.cols, x);
    lemma_some_pair(g, s, t, a, fields, true, x, under, first, kat, right, rows);
    if has_pair(m, lv(x), right, rv) {
        let r = choose|r: int|
            0 <= r < right.len() && is_pair(m, lv(x), #[trigger] rv(right[r].row));
        assert(pairs_with(g, s, fields, true, x, right, r));
        let k = choose|k: int|
            0 <= k < rows.len() && #[trigger] meets(g, s, fields, a.by, x, rows, k);
        assert(joins::keys_meet(e, fields, rows[k], a.by));
    }
    if exists|k: int| 0 <= k < rows.len() && joins::keys_meet(e, fields, #[trigger] rows[k], a.by) {
        let k = choose|k: int|
            0 <= k < rows.len() && joins::keys_meet(e, fields, #[trigger] rows[k], a.by);
        assert(meets(g, s, fields, a.by, x, rows, k));
        let r = choose|r: int|
            0 <= r < right.len() && #[trigger] pairs_with(g, s, fields, true, x, right, r);
        assert(is_pair(m, lv(x), rv(right[r].row)));
    }
}

/// A row of the query is a row of the flow behind a join that sets no field.
proof fn lemma_still_fits(g: Ground, s: Shape, after: Shape, a: Joining, x: Record)
    requires
        sound(g, s.query, s.cols, x),
        (s.also)(g, x),
        outlives(s, after, a),
        joinable(a),
        a.inc.len() == 0,
    ensures
        fit(g, after, x),
{
    assert(added(a.inc) =~= Seq::<(Text, bool)>::empty());
    assert(after.cols == s.cols);
    assert((after.also)(g, x));
}

/// The rows without a pair are, one after another, those that `parts` has.
proof fn lemma_unfound(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    main: Table,
    right: Table,
    parts: Seq<Table>,
)
    requires
        parts.len() == main.len(),
        forall|i: int|
            0 <= i < main.len() ==> #[trigger] parts[i] == if has_pair(
                Missing::Alone,
                main_values(g, s, fields)(main[i].row),
                right,
                right_values(fields.len()),
            ) {
                Table::empty()
            } else {
                seq![main[i]]
            },
    ensures
        run_on(parts) == without_pair(
            Missing::Alone,
            main,
            right,
            main_values(g, s, fields),
            right_values(fields.len()),
        ),
{
    let (m, lv, rv) = (Missing::Alone, main_values(g, s, fields), right_values(fields.len()));
    let stays = |row: Record| !has_pair(m, lv(row), right, rv);
    let passes = |t: Tuple| stays(t.row);
    assert forall|i: int| 0 <= i < main.len() implies #[trigger] parts[i] == if passes(main[i]) {
        seq![main[i]]
    } else {
        Seq::<Tuple>::empty()
    } by {}
    lemma_filter_runs(main, passes, parts);
    assert(without_pair(m, main, right, lv, rv) =~= main.filter(passes)) by {
        assert((|row: Record|
            !crate::told::joined::is_out(m, lv(row)) && !has_pair(m, lv(row), right, rv))
            =~= stays);
        assert((|t: Tuple| stays(t.row)) =~= passes);
    }
}

/// The stage of `!join()` gives what the witnesses say it does.
proof fn lemma_not_stage(
    g: Ground,
    source_may: May,
    sub: Stage,
    fields: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    limit: nat,
    before: Events,
    source: Events,
    result: Events,
    rows: Events,
    gives: Events,
)
    requires
        source_may(g, source),
        sub(g, source, result),
        within_limit(result, limit, rows),
        each_makes(
            before,
            |e: Event, made: Events|
                made =~= if exists|k: int|
                    0 <= k < rows.len() && joins::keys_meet(e, fields, #[trigger] rows[k], names) {
                    Seq::empty()
                } else {
                    seq![e]
                },
            gives,
        ),
    ensures
        joined(source_may, sub, fields, names, include, 1, limit, false, true)(g, before, gives),
{
    let under = |x: Events, y: Events| sub(g, x, y);
    assert(under(source, result));
    assert(joins::join_not(rows_asked(g), before, source, under, fields, names, limit, gives));
}

/// The filter over a left join that marks the rows found is the stage of `!join()`. No
/// row of the query has the mark before it.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_not_joined(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    unmet: Predicate,
)
    requires
        flows(j_main, names, s, may),
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> value_at(row, mark()) is Missing,
        flows(j_sub, names, t, sub_may),
        reads_sub(source_may, sub, sub_may),
        joinable(a),
        a.hit,
        a.inc.len() == 0,
        sets_right(names, t, a, of),
        outlives(s, after, a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        keeps_unmet(unmet),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input, condition } && says(
                unmet.formal(),
                condition,
            ) && pair_plan(*input, j_main, j_sub, a, of, mains, true)),
    ensures
        flows(
            j,
            names,
            after,
            behind(may, joined(source_may, sub, fields, a.by, include, 1, a.limit, false, true)),
        ),
{
    hide(sits);
    hide(joined);
    hide(sound);
    hide(pair_plan);
    hide(kept_rows);
    hide(outlives);
    let stage = joined(source_may, sub, fields, a.by, include, 1, a.limit, false, true);
    let last = |g: Ground, rows: Table| sits(g, after, behind(may, stage), rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(p is Filter);
        let input = *p->Filter_input;
        let (main, under, first, kat, right) = lemma_sides(
            w,
            input,
            at.part(0),
            j_main,
            j_sub,
            names,
            s,
            may,
            t,
            sub_may,
            fields,
            a,
            of,
            mains,
            true,
        );
        lemma_unmet_rows(w, p, at, unmet);
        let way = taken(w.env, input->Join_clash);
        lemma_negated_table(
            g,
            s,
            after,
            may,
            t,
            sub_may,
            sub,
            source_may,
            fields,
            include,
            a,
            main,
            under,
            first,
            kat,
            right,
            way,
        );
    }
    assert(table_of(j, names, last)) by {
        reveal(table_of);
    }
}

} // verus!
