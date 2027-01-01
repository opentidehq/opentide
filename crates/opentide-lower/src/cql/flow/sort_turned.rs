//! The rows that a `keep` of `tail()` has stand newest first. Every order of them
//! that has the oldest first gives what `tail()` gives too.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, then, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{all_dated, dated, headed, tailed};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::sort_nodes::by_fields;
#[cfg(verus_keep_ghost)]
use super::sort_page::{
    keyed, keyed_by_time, lemma_numbers, missing_first, page_order, profiled, texts_first,
};
#[cfg(verus_keep_ghost)]
use super::sort_rows::{plain_view, sorts_said, sorts_said_as, viewed};
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{
    Way, all_of, all_parts, all_values, by_keys, in_columns, in_letters, number_key, parts,
    values_of,
};
#[cfg(verus_keep_ghost)]
use super::{
    Before, By, May, Says, Shape, Stage, alike, all_alike, arranged, asked, behind, event_of,
    events, firsts, fit, flows, in_turn, sits,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_sorted_order, lemma_stands_order, stands};

#[cfg(verus_keep_ghost)]
use super::sort_ends::{lemma_newest, lemma_one_way, other_way, time_key};
verus! {

/// Keys that are all there, and tie where the two orders agree on a direction,
/// stand two rows one way round as the other way round stands them swapped.
proof fn lemma_swapped(p: Seq<(Dir, Place)>, r: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, n: nat)
    requires
        r.len() == p.len(),
        a.len() == p.len(),
        b.len() == p.len(),
        n <= p.len(),
        forall|i: int|
            0 <= i < p.len() ==> !((#[trigger] a[i]) is Missing) && !(b[i] is Missing) && (((
            p[i].0 is Desc) != (r[i].0 is Desc)) || keys(a[i], b[i]) is Tied),
    ensures
        stands(p, a, b, n) == stands(r, b, a, n),
    decreases n,
{
    if n > 0 {
        lemma_swapped(p, r, a, b, (n - 1) as nat);
        let i = n - 1;
        assert(!(a[i] is Missing));
        let one = seq![(Dir::Asc, Place::Last)];
        lemma_stands_order(one, seq![a[i]], seq![b[i]], seq![b[i]]);
        reveal_with_fuel(stands, 2);
        assert(keys(b[i], a[i]) == turned(keys(a[i], b[i])));
    }
}

/// A row whose event is dated and has a time has every part of its key, and ties
/// with any other such row in the parts that do not turn.
proof fn lemma_keys_there(
    g: Ground,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    a: Record,
    b: Record,
    view: spec_fn(Event) -> Event,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
        fit(g, s, a),
        fit(g, s, b),
        in_columns(ways, a) == seen(sources, asked(g, s.query, s.cols, a)),
        in_columns(ways, b) == seen(sources, asked(g, s.query, s.cols, b)),
        dated(field, view(event_of(g, s.query, s.cols, a))),
        dated(field, view(event_of(g, s.query, s.cols, b))),
        there(rows::time_of(view(event_of(g, s.query, s.cols, a)))),
        there(rows::time_of(view(event_of(g, s.query, s.cols, b)))),
    ensures
        by_keys(ways, false)(g, a, b) == by_keys(ways, true)(g, b, a),
{
    hide(fit);
    hide(event_of);
    hide(asked);
    hide(values_of);
    hide(parts);
    hide(sorts_said_as);
    let e = g.env;
    let (x, y) = (in_columns(ways, a), in_columns(ways, b));
    let (p, r) = (all_parts(e, ways, false), all_parts(e, ways, true));
    let (left, right) = (all_values(e, ways, a), all_values(e, ways, b));
    lemma_one_way(e, ways, x, false);
    lemma_one_way(e, ways, y, true);
    lemma_has_key(g, s, field, ways, sources, timed, a, view);
    lemma_has_key(g, s, field, ways, sources, timed, b, view);
    let (ka, kb) = (as_keys(left), as_keys(right));
    lemma_parts_turn(e, ways[0]);
    assert(x.last() == x[0] && y.last() == y[0]);
    assert(ka.len() == p.len() && kb.len() == p.len());
    assert forall|i: int| 0 <= i < p.len() implies !((#[trigger] ka[i]) is Missing) && !(
    kb[i] is Missing) && (((p[i].0 is Desc) != (r[i].0 is Desc)) || keys(ka[i], kb[i]) is Tied) by {
        assert(x.last() == x[0] && y.last() == y[0]);
        if ways[0].2 is Mixed && i == 0 {
            lemma_stands_order(
                seq![(Dir::Asc, Place::Last)],
                seq![ka[0]],
                seq![ka[0]],
                seq![ka[0]],
            );
            assert(ka[0] == kb[0]);
            reveal_with_fuel(stands, 2);
        }
    }
    lemma_swapped(p, r, ka, kb, p.len());
}

/// Turned round, every part of a key goes the other way, but whether it is there.
proof fn lemma_parts_turn(e: Env, way: Way)
    ensures
        parts(e, way, false).len() == parts(e, way, true).len(),
        forall|i: int|
            0 <= i < parts(e, way, false).len() && !(way.2 is Mixed && i == 0) ==> ((
            #[trigger] parts(e, way, false)[i]).0 is Desc) != (parts(e, way, true)[i].0 is Desc),
{
}

/// Every value of the key of such a row is there; the first of a mixed one says
/// only that.
proof fn lemma_has_key(
    g: Ground,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    a: Record,
    view: spec_fn(Event) -> Event,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
        fit(g, s, a),
        in_columns(ways, a) == seen(sources, asked(g, s.query, s.cols, a)),
        dated(field, view(event_of(g, s.query, s.cols, a))),
        there(rows::time_of(view(event_of(g, s.query, s.cols, a)))),
    ensures
        ({
            let v = values_of(g.env, ways[0], in_columns(ways, a)[0]);
            &&& v.len() == parts(g.env, ways[0], false).len()
            &&& forall|i: int| 0 <= i < v.len() ==> !(key(#[trigger] v[i]) is Missing)
            &&& forall|i: int| 0 <= i < v.len() ==> !(as_keys(v)[i] is Missing)
            &&& ways[0].2 is Mixed ==> v[0] == Value::Int(1)
        }),
{
    hide(fit);
    hide(event_of);
    hide(asked);
    hide(number_key);
    hide(in_letters);
    hide(cast);
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    let by = time_key(field, true);
    let e = view(event_of(g, s.query, s.cols, a));
    let x = e(field);
    assert(rows::time_of(e) == super::super::stages::number_of(x));
    assert(super::super::stages::read::orders::compared_by(by, e));
    let q = asked(g, s.query, s.cols, a);
    let has = sources[0](q);
    assert(in_columns(ways, a)[0] == has);
    assert(by[0].field == field);
    if timed {
        assert(keyed_by_time(by[0], ways[0], has, x));
        reveal(cast);
        assert(there(has));
    } else {
        assert(keyed(by[0], ways[0], has, x));
        lemma_numbers(x);
    }
}

/// Rows stand in some order of any keys.
proof fn lemma_some_order(g: Ground, ways: Seq<Way>, rows_of: Table)
    ensures
        exists|order: Seq<int>| #[trigger] in_turn(g, by_keys(ways, false), rows_of, order),
{
    let n = rows_of.len();
    let p = all_parts(g.env, ways, false);
    let key = |i: int| as_keys(all_values(g.env, ways, rows_of[i].row));
    let cmp = |i: int, j: int| stands(p, key(i), key(j), p.len());
    let items = Seq::new(n, |i: int| i);
    let of = |i: int| i;
    assert forall|a: int, b: int| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        lemma_stands_order(p, key(a), key(b), key(b));
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        lemma_stands_order(p, key(a), key(b), key(c));
    }
    lemma_sorted_order(items, cmp, of);
    let order = opentide_semantics::function::sorted(items, cmp);
    assert(is_order(order, n)) by {
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] order[i] < n by {
            assert(items.contains(order[i]));
        }
        assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] order[i]
            != #[trigger] order[j] by {
            assert(of(order[i]) != of(order[j]));
        }
    }
    assert(in_turn(g, by_keys(ways, false), rows_of, order)) by {
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies by_keys(ways, false)(
            g,
            rows_of[#[trigger] order[i]].row,
            rows_of[#[trigger] order[j]].row,
        ) by {
            assert(!(cmp(order[i], order[j]) is After));
        }
    }
}

/// A view of events keeps alike what is alike.
pub(in crate::cql) open spec fn keeps_alike(view: spec_fn(Event) -> Event) -> bool {
    forall|a: Event, b: Event| alike(a, b) ==> #[trigger] alike(view(a), view(b))
}

/// What a stage has to hold of the newest by the keys, which `keep` gives newest first: it
/// holds of them in both directions, and of any events where those it is given are not all
/// dated and timed as `view` has them.
pub(in crate::cql) open spec fn takes_newest(
    out: Stage,
    field: Text,
    ways: Seq<Way>,
    view: spec_fn(Event) -> Event,
    limit: nat,
) -> bool {
    &&& forall|g: Ground, before: Events, after: Events|
        !(all_dated(field, before.map_values(view)) && rows::all_timed(before.map_values(view)))
            ==> #[trigger] out(g, before, after)
    &&& forall|g: Ground, before: Events, newest: Events|
        all_dated(field, before.map_values(view)) && rows::all_timed(before.map_values(view))
            && #[trigger] firsts(
            viewed(page_order(time_key(field, false), other_way(ways)), view),
            limit,
        )(g, before, newest) ==> out(g, before, newest) && out(g, before, newest.reverse())
}

/// The rows that a `keep` of the newest has, which stand newest first, give what
/// `tail()` gives in every order that has the oldest first.
pub(in crate::cql) proof fn lemma_either_way(
    j: formal::Json,
    names: Names,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    may: May,
    limit: nat,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said(s, time_key(field, true), ways, sources, timed),
        s.by == by_keys(ways, true),
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> in_columns(ways, row) == seen(
                sources,
                asked(g, s.query, s.cols, row),
            ),
        flows(
            j,
            names,
            s,
            behind(may, firsts(page_order(time_key(field, false), other_way(ways)), limit)),
        ),
    ensures
        flows(j, names, Shape { by: by_keys(ways, false), ..s }, behind(may, tailed(field, limit))),
{
    let view = plain_view();
    let is = page_order(time_key(field, false), other_way(ways));
    assert(viewed(is, view) =~= is);
    lemma_plain_takes(field, ways, limit);
    lemma_either_way_as(
        j,
        names,
        s,
        field,
        ways,
        sources,
        timed,
        may,
        limit,
        view,
        tailed(field, limit),
    );
}

/// `tail()` of the events as they are holds of the newest by the keys.
pub(in crate::cql) proof fn lemma_plain_takes(field: Text, ways: Seq<Way>, limit: nat)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
    ensures
        takes_newest(tailed(field, limit), field, ways, plain_view(), limit),
{
    let view = plain_view();
    let turn = other_way(ways);
    let is = page_order(time_key(field, false), turn);
    assert(viewed(is, view) =~= is);
    let out = tailed(field, limit);
    assert forall|g: Ground, before: Events, after: Events|
        !(all_dated(field, before.map_values(view)) && rows::all_timed(
            before.map_values(view),
        )) implies #[trigger] out(g, before, after) by {
        assert(before.map_values(view) =~= before);
    }
    assert forall|g: Ground, before: Events, newest: Events|
        all_dated(field, before.map_values(view)) && rows::all_timed(before.map_values(view))
            && #[trigger] firsts(viewed(is, view), limit)(g, before, newest) implies out(
        g,
        before,
        newest,
    ) && out(g, before, newest.reverse()) by {
        assert(before.map_values(view) =~= before);
        lemma_newest(g, field, turn, limit, before, newest);
        assert(rows::tail(rows_asked(g), before, limit, newest));
        assert(rows::tail(rows_asked(g), before, limit, newest.reverse()));
    }
}

/// The same of the events as `view` has them.
pub(in crate::cql) proof fn lemma_either_way_as(
    j: formal::Json,
    names: Names,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    may: May,
    limit: nat,
    view: spec_fn(Event) -> Event,
    out_stage: Stage,
)
    requires
        takes_newest(out_stage, field, ways, view, limit),
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
        keeps_alike(view),
        s.by == by_keys(ways, true),
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> in_columns(ways, row) == seen(
                sources,
                asked(g, s.query, s.cols, row),
            ),
        flows(
            j,
            names,
            s,
            behind(
                may,
                firsts(viewed(page_order(time_key(field, false), other_way(ways)), view), limit),
            ),
        ),
    ensures
        flows(j, names, Shape { by: by_keys(ways, false), ..s }, behind(may, out_stage)),
{
    let kept = behind(
        may,
        firsts(viewed(page_order(time_key(field, false), other_way(ways)), view), limit),
    );
    let t = Shape { by: by_keys(ways, false), ..s };
    let out = behind(may, out_stage);
    assert forall|g: Ground, rows_of: Table| #[trigger] sits(g, s, kept, rows_of) implies sits(
        g,
        t,
        out,
        rows_of,
    ) by {
        assert forall|i: int| 0 <= i < rows_of.len() implies fit(
            g,
            t,
            (#[trigger] rows_of[i]).row,
        ) by {
            assert(fit(g, s, rows_of[i].row));
        }
        lemma_some_order(g, ways, rows_of);
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, rows_of, order) implies out(
            g,
            arranged(events(g, t, rows_of), order),
        ) by {
            lemma_one_order(
                g,
                s,
                field,
                ways,
                sources,
                timed,
                may,
                limit,
                rows_of,
                order,
                view,
                out_stage,
            );
            assert(events(g, t, rows_of) =~= events(g, s, rows_of));
        }
        let first = choose|d: Seq<int>| #[trigger] in_turn(g, by_keys(ways, false), rows_of, d);
        assert(in_turn(g, t.by, rows_of, first));
        assert(sits(g, t, out, rows_of));
    }
    reveal(table_of);
}

/// Rows in an order of the keys are, from the last to the first, in the order that turns
/// each key, where each has a date and a time.
proof fn lemma_turned(
    g: Ground,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    rows_of: Table,
    order: Seq<int>,
    view: spec_fn(Event) -> Event,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
        s.by == by_keys(ways, true),
        in_turn(g, by_keys(ways, false), rows_of, order),
        forall|i: int|
            #![trigger rows_of[i]]
            0 <= i < rows_of.len() ==> {
                let row = rows_of[i].row;
                let e = view(event_of(g, s.query, s.cols, row));
                &&& fit(g, s, row)
                &&& in_columns(ways, row) == seen(sources, asked(g, s.query, s.cols, row))
                &&& dated(field, e)
                &&& there(rows::time_of(e))
            },
    ensures
        in_turn(g, s.by, rows_of, order.reverse()),
{
    let n = rows_of.len();
    let back = order.reverse();
    assert(order.len() == n);
    assert(is_order(back, n)) by {
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] back[i] < n by {
            assert(back[i] == order[n - 1 - i]);
        }
        assert forall|i: int, k: int| 0 <= i < k < n implies #[trigger] back[i]
            != #[trigger] back[k] by {
            assert(back[i] == order[n - 1 - i] && back[k] == order[n - 1 - k]);
            assert(order[n - 1 - k] != order[n - 1 - i]);
        }
    }
    assert forall|i: int, k: int| 0 <= i < k < back.len() implies (s.by)(
        g,
        rows_of[#[trigger] back[i]].row,
        rows_of[#[trigger] back[k]].row,
    ) by {
        let (x, y) = (order[n - 1 - k], order[n - 1 - i]);
        assert(back[i] == y && back[k] == x);
        assert(0 <= x < n && 0 <= y < n);
        let (a, b) = (rows_of[x].row, rows_of[y].row);
        assert(by_keys(ways, false)(g, a, b));
        lemma_keys_there(g, s, field, ways, sources, timed, a, b, view);
    }
}

/// What is turned twice is in the order it had.
proof fn lemma_turned_twice(all: Events, order: Seq<int>, newest: Events)
    requires
        order.len() == all.len(),
        is_order(order, all.len()),
        all_alike(newest, arranged(all, order.reverse())),
    ensures
        all_alike(newest.reverse(), arranged(all, order)),
{
    let n = order.len();
    let (back, oldest, after) = (order.reverse(), newest.reverse(), arranged(all, order));
    let other = arranged(all, back);
    assert(newest.len() == n);
    assert forall|i: int| 0 <= i < n implies super::alike(#[trigger] oldest[i], after[i]) by {
        let k = n - 1 - i;
        assert(super::alike(newest[k], other[k]));
        assert(oldest[i] == newest[k]);
        assert(other[k] == all[back[k]]);
        assert(back[k] == order[i]);
    }
}

/// The same of one table and one order.
proof fn lemma_one_order(
    g: Ground,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    may: May,
    limit: nat,
    rows_of: Table,
    order: Seq<int>,
    view: spec_fn(Event) -> Event,
    out_stage: Stage,
)
    requires
        takes_newest(out_stage, field, ways, view, limit),
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
        keeps_alike(view),
        s.by == by_keys(ways, true),
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> in_columns(ways, row) == seen(
                sources,
                asked(g, s.query, s.cols, row),
            ),
        sits(
            g,
            s,
            behind(
                may,
                firsts(viewed(page_order(time_key(field, false), other_way(ways)), view), limit),
            ),
            rows_of,
        ),
        in_turn(g, by_keys(ways, false), rows_of, order),
    ensures
        behind(may, out_stage)(g, arranged(events(g, s, rows_of), order)),
{
    let turn = other_way(ways);
    let is = page_order(time_key(field, false), turn);
    let first = firsts(viewed(is, view), limit);
    let kept = behind(may, first);
    let stage = out_stage;
    let all = events(g, s, rows_of);
    let vall = all.map_values(view);
    let after = arranged(all, order);
    let found = choose|d: Seq<int>| #[trigger] in_turn(g, s.by, rows_of, d);
    let shown = arranged(all, found);
    assert(kept(g, shown));
    let (before, made) = choose|before: Events, made: Events| #[trigger]
        may(g, before) && #[trigger] first(g, before, made) && all_alike(made, shown);
    assert(all_alike(after, after));
    let (vbefore, vmade) = (before.map_values(view), made.map_values(view));
    lemma_viewed_firsts(g, is, view, limit, before, made);
    if !(all_dated(field, vbefore) && rows::all_timed(vbefore)) {
        assert(stage(g, before, after));
        assert(behind(may, stage)(g, after));
        return;
    }
    assert(all_alike(vmade, arranged(vall, found))) by {
        assert forall|i: int| 0 <= i < vmade.len() implies alike(
            #[trigger] vmade[i],
            #[trigger] arranged(vall, found)[i],
        ) by {
            assert(alike(made[i], shown[i]));
            assert(0 <= found[i] < rows_of.len());
        }
    }
    lemma_rows_dated(g, s, field, turn, limit, vbefore, vmade, rows_of, found, view);
    let n = rows_of.len();
    let back = order.reverse();
    assert(order.len() == n);
    assert forall|i: int| #![trigger rows_of[i]] 0 <= i < rows_of.len() implies {
        let row = rows_of[i].row;
        &&& fit(g, s, row)
        &&& in_columns(ways, row) == seen(sources, asked(g, s.query, s.cols, row))
        &&& dated(field, view(event_of(g, s.query, s.cols, row)))
        &&& there(rows::time_of(view(event_of(g, s.query, s.cols, row))))
    } by {
        assert(all[i] == event_of(g, s.query, s.cols, rows_of[i].row));
        assert(fit(g, s, rows_of[i].row));
        assert((s.also)(g, rows_of[i].row));
        assert(dated(field, vall[i]) && there(rows::time_of(vall[i])));
    }
    lemma_turned(g, s, field, ways, sources, timed, rows_of, order, view);
    let other = arranged(all, back);
    assert(kept(g, other));
    let (earlier, newest) = choose|earlier: Events, newest: Events| #[trigger]
        may(g, earlier) && #[trigger] first(g, earlier, newest) && all_alike(newest, other);
    let (vearlier, vnewest) = (earlier.map_values(view), newest.map_values(view));
    lemma_viewed_firsts(g, is, view, limit, earlier, newest);
    if !(all_dated(field, vearlier) && rows::all_timed(vearlier)) {
        assert(stage(g, earlier, after));
        assert(behind(may, stage)(g, after));
        return;
    }
    let oldest = newest.reverse();
    assert(first(g, earlier, newest));
    assert(stage(g, earlier, oldest));
    lemma_turned_twice(all, order, newest);
    assert(behind(may, stage)(g, after));
}

/// Where what a `keep` chose from is dated and timed, so is the event of each row.
proof fn lemma_rows_dated(
    g: Ground,
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    made: Events,
    rows_of: Table,
    found: Seq<int>,
    view: spec_fn(Event) -> Event,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        firsts(page_order(time_key(field, false), ways), limit)(g, before, made),
        all_dated(field, before),
        rows::all_timed(before),
        all_alike(made, arranged(events(g, s, rows_of).map_values(view), found)),
        is_order(found, rows_of.len()),
    ensures
        forall|x: int|
            0 <= x < rows_of.len() ==> dated(
                field,
                #[trigger] events(g, s, rows_of).map_values(view)[x],
            ) && there(rows::time_of(events(g, s, rows_of).map_values(view)[x])),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    let all = events(g, s, rows_of).map_values(view);
    let shown = arranged(all, found);
    let n = rows_of.len();
    let is = page_order(time_key(field, false), ways);
    let one = |a: Event, b: Event| is(g, a, b);
    assert(rows::first_of(before, one, limit, made));
    let order = choose|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> one(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& made =~= Seq::new(rows::fewer(limit, before.len()), |i: int| before[order[i]])
        };
    assert forall|x: int| 0 <= x < n implies dated(field, #[trigger] all[x]) && there(
        rows::time_of(all[x]),
    ) by {
        super::orders::lemma_order_has(found, n, x);
        let k = choose|k: int| 0 <= k < found.len() && found[k] == x;
        assert(made.len() == shown.len());
        assert(super::alike(made[k], shown[k]));
        assert(shown[k] == all[x]);
        let from = order[k];
        assert(0 <= from < before.len());
        assert(made[k] == before[from]);
        assert(dated(field, before[from]));
        assert(there(rows::time_of(before[from])));
        assert(before[from]("@timestamp"@) == all[x]("@timestamp"@));
        assert(before[from]("@ingesttimestamp"@) == all[x]("@ingesttimestamp"@));
    }
}

/// The first in an order of a view of events are, viewed, the first in that order.
pub(in crate::cql) proof fn lemma_viewed_firsts(
    g: Ground,
    is: Before,
    view: spec_fn(Event) -> Event,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        firsts(viewed(is, view), limit)(g, before, made),
    ensures
        firsts(is, limit)(g, before.map_values(view), made.map_values(view)),
{
    let (vb, vm) = (before.map_values(view), made.map_values(view));
    let seen = |a: Event, b: Event| viewed(is, view)(g, a, b);
    let one = |a: Event, b: Event| is(g, a, b);
    assert(rows::first_of(before, seen, limit, made));
    let order = choose|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> seen(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& made =~= Seq::new(rows::fewer(limit, before.len()), |i: int| before[order[i]])
        };
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies one(
        vb[#[trigger] order[i]],
        vb[#[trigger] order[j]],
    ) by {
        assert(0 <= order[i] < before.len() && 0 <= order[j] < before.len());
        assert(seen(before[order[i]], before[order[j]]));
    }
    assert(vm =~= Seq::new(rows::fewer(limit, vb.len()), |i: int| vb[order[i]])) by {
        assert forall|i: int| 0 <= i < vm.len() implies #[trigger] vm[i] == vb[order[i]] by {
            assert(0 <= order[i] < before.len());
        }
    }
    assert(is_order(order, vb.len()));
}

/// An order that goes by the fields of events goes by them through a view of them too.
pub(in crate::cql) proof fn lemma_viewed_by_fields(is: Before, view: spec_fn(Event) -> Event)
    requires
        by_fields(is),
        keeps_alike(view),
    ensures
        by_fields(viewed(is, view)),
{
    assert forall|g: Ground, a: Event, b: Event, x: Event, y: Event|
        #![trigger viewed(is, view)(g, a, b), viewed(is, view)(g, x, y)]
        alike(a, x) && alike(b, y) implies viewed(is, view)(g, a, b) == viewed(is, view)(
        g,
        x,
        y,
    ) by {
        assert(alike(view(a), view(x)) && alike(view(b), view(y)));
    }
}

} // verus!
