//! Several `collect()` of one field each in one `groupBy()`: the `group` lists each under
//! a scratch column of its own, one `map` puts them all together and another drops the
//! scratch columns.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, value_at};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, From, Keys, Limit, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names as Plans};
use crate::words::{MissingKey, OnEmpty, PastGroups};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general::{general_node, general_row};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_mapped::{
    lemma_general_at, lemma_general_holds, lemma_general_mapped_flows, remade, said_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_meant::answers;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_rows::grouped_to;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::{can_group, text_said};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{
    lemma_put_together, put_together, says_collected, says_texts, texts_listed,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::own_names;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_noughts::set_names;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::lemma_last;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::read::known_number;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, as_function, stats_of, unparened,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::aggregate_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Events};
use super::super::super::{Columns, DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::written::{each_once, given, items_in, names_written, without_parens};
#[cfg(verus_keep_ghost)]
use super::collects::collected_parts;
#[cfg(verus_keep_ghost)]
use super::group_functions::{
    lemma_functions_answer, lemma_functions_read, lemma_read_of, of_a_count, said_of,
};
use super::group_functions::{UNLESS_TOLD, column_alone, grouped_by_columns, stats_list_of};
use super::groups::groups_written;
use super::latest::events_by_time;
#[cfg(verus_keep_ghost)]
use super::lists::COLLECTED_MOST;
use super::lists::{Column, Function, columns_read, latest_among, named_already};
#[cfg(verus_keep_ghost)]
use super::lists::{
    all_written, grouped_as, grouped_said, lemma_columns_named, lemma_latest_names,
    lemma_read_items, named, names_of, readings, scratched, texts_told, worths_of,
};

verus! {

/// The place in `of` of a number that is there once.
pub(super) open spec fn place_of(of: Seq<int>, j: int) -> int {
    choose|i: int| 0 <= i < of.len() && of[i] == j
}

/// What the first `map` gives of a row: each list put together.
pub(super) open spec fn all_put(under: Seq<Text>, cs: Seq<int>, seps: Seq<Text>) -> spec_fn(
    Env,
    Record,
) -> Seq<Value> {
    |e: Env, row: Record|
        Seq::new(cs.len(), |i: int| put_together(value_at(row, column_of(under[cs[i]])), seps[i]))
}

/// The values of the columns behind the nodes, where the aggregates gave some.
pub(super) open spec fn all_turned(cs: Seq<int>, seps: Seq<Text>) -> spec_fn(
    Env,
    Seq<Value>,
) -> Seq<Value> {
    |e: Env, got: Seq<Value>|
        Seq::new(
            got.len(),
            |j: int|
                if cs.contains(j) {
                    put_together(got[j], seps[place_of(cs, j)])
                } else {
                    got[j]
                },
        )
}

/// The columns of a grouping with several lists, as the two `map`s are to find them.
pub(super) open spec fn scratched_apart(
    fields: Seq<Text>,
    under: Seq<Text>,
    finals: Seq<Text>,
    cs: Seq<int>,
) -> bool {
    &&& under.len() == finals.len()
    &&& (fields + under).no_duplicates()
    &&& (fields + finals).no_duplicates()
    &&& cs.no_duplicates()
    &&& forall|i: int| 0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < finals.len()
    &&& forall|j: int| 0 <= j < finals.len() && !cs.contains(j) ==> #[trigger] under[j] == finals[j]
    &&& forall|i: int|
        0 <= i < cs.len() ==> !finals.contains(under[#[trigger] cs[i]]) && !fields.contains(
            under[cs[i]],
        )
}

/// The columns of `groupBy()` with several `collect()` are made as the two `map`s make them.
proof fn lemma_remade_many(
    fields: Seq<Text>,
    under: Seq<Text>,
    finals: Seq<Text>,
    cs: Seq<int>,
    seps: Seq<Text>,
    of: Seq<Text>,
    gone: Seq<Text>,
)
    requires
        scratched_apart(fields, under, finals, cs),
        of == Seq::new(cs.len(), |i: int| column_of(finals[cs[i]])),
        gone == Seq::new(cs.len(), |i: int| column_of(under[cs[i]])),
    ensures
        remade(fields, under, finals, of, gone, all_put(under, cs, seps), all_turned(cs, seps)),
{
    reveal(remade);
    let (vals, turned) = (all_put(under, cs, seps), all_turned(cs, seps));
    let n = fields.len() as int;
    // A scratch column is no column of a field or of the result.
    assert forall|i: int, x: Text|
        #![trigger column_of(x), cs[i]]
        0 <= i < cs.len() && (fields.contains(x) || finals.contains(x)) implies column_of(x)
        != column_of(under[cs[i]]) by {
        lemma_columns_apart(x, under[cs[i]]);
    }
    assert forall|j: int, k: int|
        0 <= j < finals.len() && 0 <= k < finals.len() && j != k implies column_of(
        #[trigger] finals[j],
    ) != column_of(#[trigger] finals[k]) by {
        assert((fields + finals)[n + j] == finals[j] && (fields + finals)[n + k] == finals[k]);
        lemma_columns_apart(finals[j], finals[k]);
    }
    assert forall|f: int, k: int| 0 <= f < fields.len() && 0 <= k < finals.len() implies column_of(
        #[trigger] fields[f],
    ) != column_of(#[trigger] finals[k]) by {
        assert((fields + finals)[f] == fields[f] && (fields + finals)[n + k] == finals[k]);
        lemma_columns_apart(fields[f], finals[k]);
    }
    assert forall|f: int| 0 <= f < fields.len() implies !gone.contains(
        column_of(#[trigger] fields[f]),
    ) && !of.contains(column_of(fields[f])) by {
        assert(fields.contains(fields[f]));
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] gone[i] != column_of(fields[f])
            && of[i] != column_of(fields[f]) by {
            assert(gone[i] == column_of(under[cs[i]]));
            assert(of[i] == column_of(finals[cs[i]]));
        }
    }
    assert forall|k: int| 0 <= k < finals.len() implies !gone.contains(
        column_of(#[trigger] finals[k]),
    ) && (of.contains(column_of(finals[k])) || under.contains(finals[k])) by {
        assert(finals.contains(finals[k]));
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] gone[i] != column_of(
            finals[k],
        ) by {
            assert(gone[i] == column_of(under[cs[i]]));
        }
        if cs.contains(k) {
            let i = place_of(cs, k);
            assert(of[i] == column_of(finals[k]));
        } else {
            assert(under[k] == finals[k]);
        }
    }
    assert forall|j: int| 0 <= j < under.len() implies gone.contains(column_of(#[trigger] under[j]))
        || finals.contains(under[j]) by {
        if cs.contains(j) {
            let i = place_of(cs, j);
            assert(gone[i] == column_of(under[j]));
        } else {
            assert(finals[j] == under[j]);
        }
    }
    assert forall|i: int| 0 <= i < of.len() implies exists|k: int|
        0 <= k < finals.len() && column_of(#[trigger] finals[k]) == #[trigger] of[i] by {
        assert(column_of(finals[cs[i]]) == of[i]);
    }
    assert forall|e: Env, values: Seq<Value>, got: Seq<Value>, k: int|
        values.len() == fields.len() && got.len() == under.len() && 0 <= k
            < finals.len() implies #[trigger] turned(e, got)[k] == {
        let row = #[trigger] general_row(fields, values, under, got);
        let at = column_of(finals[k]);
        if of.contains(at) {
            vals(e, row)[last_of(of, at)]
        } else {
            value_at(row, at)
        }
    } by {
        let row = general_row(fields, values, under, got);
        let at = column_of(finals[k]);
        lemma_general_at(fields, values, under, got);
        if cs.contains(k) {
            let i = place_of(cs, k);
            assert(of[i] == at);
            assert(of.contains(at));
            lemma_last(of, at);
            let l = last_of(of, at);
            assert(of[l] == column_of(finals[cs[l]]));
            assert(cs[l] == k);
            assert(l == i);
        } else {
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] != at by {
                assert(cs[i] != k);
                assert(of[i] == column_of(finals[cs[i]]));
            }
            assert(!of.contains(at));
            assert(under[k] == finals[k]);
        }
    }
}

pub(super) proof fn lemma_many_collected_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Plans,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    under: Seq<Text>,
    said: Seq<Said>,
    finals: Seq<Text>,
    final_said: Seq<Said>,
    cs: Seq<int>,
    seps: Seq<Text>,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flow::flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && flow::worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == under.len(),
        said.len() == under.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(under[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        scratched_apart(fields, under, finals, cs),
        seps.len() == cs.len(),
        set.len() == cs.len(),
        forall|i: int| 0 <= i < cs.len() ==> (#[trigger] set[i]).0@ == column_of(finals[cs[i]]),
        drop.map_values(|one: String| one@) == Seq::new(cs.len(), |i: int| column_of(under[cs[i]])),
        forall|i: int, w: World, here: Scope|
            0 <= i < cs.len() && holds(here.row, column_of(under[cs[i]]))
                ==> #[trigger] crate::told::worth(
                w,
                set[i].1,
                here,
                put_together(value_at(here.row, column_of(under[cs[i]])), seps[i]),
            ),
        final_said.len() == finals.len(),
        forall|i: int|
            0 <= i < cs.len() ==> said[#[trigger] cs[i]] == says_texts(
                finals[cs[i]],
                COLLECTED_MOST as nat,
            ) && final_said[cs[i]] == says_collected(finals[cs[i]], COLLECTED_MOST as nat, seps[i]),
        forall|j: int|
            0 <= j < finals.len() && !cs.contains(j) ==> #[trigger] final_said[j] == said[j],
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(g, t, fields, finals, final_said, as_function(rows_asked(g), inner)),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        flow::flows(dropped, names_p, t, flow::behind(may, alone(reading))),
{
    hide(general_node);
    hide(answers);
    let gone = drop.map_values(|one: String| one@);
    let of = set_names(set);
    assert(of =~= Seq::new(cs.len(), |i: int| column_of(finals[cs[i]])));
    let (vals, turned) = (all_put(under, cs, seps), all_turned(cs, seps));
    lemma_remade_many(fields, under, finals, cs, seps, of, gone);
    assert forall|w: World, here: Scope, values: Seq<Value>, got: Seq<Value>, read: Events, i: int|
        #![trigger set[i], crate::told::worth(w, set[i].1, here, vals(w.env, here.row)[i]), said_all(said, w.env, read, got), general_row(fields, values, under, got)]
        values.len() == fields.len() && got.len() == under.len() && here.row == general_row(
            fields,
            values,
            under,
            got,
        ) && said_all(said, w.env, read, got) && 0 <= i < set.len() implies crate::told::worth(
        w,
        set[i].1,
        here,
        vals(w.env, here.row)[i],
    ) by {
        assert(0 <= cs[i] < finals.len());
        lemma_general_holds(fields, values, under, got, column_of(under[cs[i]]));
        assert(under.contains(under[cs[i]]));
        assert(holds(here.row, column_of(under[cs[i]])));
    }
    assert forall|e: Env, read: Events, got: Seq<Value>|
        got.len() == under.len() && #[trigger] said_all(said, e, read, got) implies said_all(
        final_said,
        e,
        read,
        turned(e, got),
    ) by {
        assert forall|j: int| 0 <= j < final_said.len() implies (#[trigger] final_said[j])(
            e,
            read,
            turned(e, got)[j],
        ) by {
            assert(said[j](e, read, got[j]));
            if cs.contains(j) {
                let i = place_of(cs, j);
                assert(cs[i] == j);
                let field = finals[j];
                let kept = choose|kept: Seq<Text>| #[trigger]
                    aggregates::collected(read, field, COLLECTED_MOST as nat, kept) && got[j]
                        == texts_listed(kept);
                lemma_put_together(kept, seps[i]);
                assert(aggregates::collected(read, field, COLLECTED_MOST as nat, kept));
            }
        }
    }
    assert forall|e: Env, row: Record| (#[trigger] vals(e, row)).len() == set.len() by {}
    lemma_general_mapped_flows(
        grouped,
        placed,
        mapped,
        again,
        dropped,
        input,
        set,
        drop,
        names_p,
        s,
        may,
        t,
        fields,
        pairs,
        aggs,
        under,
        said,
        finals,
        final_said,
        vals,
        turned,
        limit,
        most,
        inner,
        reading,
    );
}

} // verus!

verus! {

/// The grouped names of several lists are apart, as the two `map`s need them.
proof fn lemma_lists_columns(
    columns: Seq<Column>,
    texts: Seq<Text>,
    fields: Seq<Text>,
    cs: Seq<int>,
)
    requires
        texts.len() == columns.len(),
        scratches_apart(columns, texts, fields),
        own_names(names_of(columns)),
        fields.no_duplicates(),
        forall|f: int| 0 <= f < fields.len() ==> !names_of(columns).contains(#[trigger] fields[f]),
        cs.no_duplicates(),
        forall|i: int|
            0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < columns.len() && scratched(
                columns[cs[i]].of,
            ),
        forall|k: int|
            0 <= k < columns.len() && scratched((#[trigger] columns[k]).of) ==> cs.contains(k),
    ensures
        scratched_apart(
            fields,
            Seq::new(columns.len(), |k: int| grouped_as(columns[k], texts[k])),
            names_of(columns),
            cs,
        ),
{
    let finals = names_of(columns);
    let under = Seq::new(columns.len(), |k: int| grouped_as(columns[k], texts[k]));
    let n = fields.len() as int;
    assert forall|a: int, b: int|
        0 <= a < fields.len() + finals.len() && 0 <= b < fields.len() + finals.len() && a
            != b implies (fields + finals)[a] != (fields + finals)[b] by {
        if a < n && b >= n {
            assert(finals.contains(finals[b - n]));
        } else if b < n && a >= n {
            assert(finals.contains(finals[a - n]));
        } else if a >= n {
            assert(finals[a - n] != finals[b - n]);
        }
    }
    assert forall|a: int, b: int|
        0 <= a < fields.len() + under.len() && 0 <= b < fields.len() + under.len() && a
            != b implies (fields + under)[a] != (fields + under)[b] by {
        if a >= n && b >= n {
            let (x, y) = (a - n, b - n);
            assert(columns[x].name@ == finals[x] && columns[y].name@ == finals[y]);
            assert(finals.contains(finals[x]) && finals.contains(finals[y]));
        } else if a < n && b >= n {
            let y = b - n;
            assert(finals.contains(finals[y]));
            assert(fields.contains(fields[a]));
        } else if b < n && a >= n {
            let x = a - n;
            assert(finals.contains(finals[x]));
            assert(fields.contains(fields[b]));
        }
    }
    assert forall|j: int| 0 <= j < finals.len() && !cs.contains(j) implies #[trigger] under[j]
        == finals[j] by {
        assert(!scratched(columns[j].of));
    }
    assert forall|i: int| 0 <= i < cs.len() implies !finals.contains(under[#[trigger] cs[i]])
        && !fields.contains(under[cs[i]]) by {
        assert(under[cs[i]] == texts[cs[i]]);
    }
}

/// Whether each scratch column is no column of a function or of the key, and no other's.
pub(super) open spec fn scratches_apart(
    columns: Seq<Column>,
    texts: Seq<Text>,
    fields: Seq<Text>,
) -> bool {
    &&& forall|k: int|
        0 <= k < columns.len() && scratched((#[trigger] columns[k]).of) ==> texts[k].len() > 0
            && !names_of(columns).contains(texts[k]) && !fields.contains(texts[k])
    &&& forall|a: int, b: int|
        0 <= a < columns.len() && 0 <= b < columns.len() && a != b && scratched(
            (#[trigger] columns[a]).of,
        ) && scratched((#[trigger] columns[b]).of) ==> texts[a] != texts[b]
}

/// The nodes of a `groupBy()` with several `collect()`, said of its columns.
proof fn lemma_lists_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Plans,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    columns: Seq<Column>,
    texts: Seq<Text>,
    places: Seq<usize>,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flow::flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && flow::worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == columns.len(),
        texts.len() == columns.len(),
        columns.len() <= usize::MAX,
        forall|k: int|
            0 <= k < columns.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(grouped_as(columns[k], texts[k])),
                grouped_said(columns[k]),
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        own_names(names_of(columns)),
        fields.no_duplicates(),
        forall|f: int| 0 <= f < fields.len() ==> !names_of(columns).contains(#[trigger] fields[f]),
        scratches_apart(columns, texts, fields),
        places.map_values(|c: usize| c as int).no_duplicates(),
        forall|i: int|
            0 <= i < places.len() ==> #[trigger] places[i] < columns.len()
                && columns[places[i] as int].of is Collected,
        forall|k: int|
            0 <= k < columns.len() && (#[trigger] columns[k]).of is Collected ==> places.contains(
                k as usize,
            ),
        forall|k: int| 0 <= k < columns.len() ==> !((#[trigger] columns[k]).of is Sum),
        forall|k: int|
            0 <= k < columns.len() && (#[trigger] columns[k]).of is Collected ==> collected_parts(
                columns[k].of,
            ).0 == columns[k].name@,
        set.len() == places.len(),
        drop.len() == places.len(),
        forall|i: int|
            0 <= i < places.len() ==> (#[trigger] set[i]).0@ == column_of(
                collected_parts(columns[places[i] as int].of).0,
            ),
        forall|i: int|
            0 <= i < places.len() ==> (#[trigger] drop[i])@ == column_of(texts[places[i] as int]),
        forall|i: int, w: World, here: Scope|
            0 <= i < places.len() && holds(here.row, column_of(texts[places[i] as int]))
                ==> #[trigger] crate::told::worth(
                w,
                set[i].1,
                here,
                put_together(
                    value_at(here.row, column_of(texts[places[i] as int])),
                    collected_parts(columns[places[i] as int].of).1,
                ),
            ),
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(
                g,
                t,
                fields,
                names_of(columns),
                said_of(columns),
                as_function(rows_asked(g), inner),
            ),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        flow::flows(dropped, names_p, t, flow::behind(may, alone(reading))),
{
    hide(general_node);
    hide(answers);
    let cs = places.map_values(|c: usize| c as int);
    let seps = Seq::new(cs.len(), |i: int| collected_parts(columns[cs[i]].of).1);
    let finals = names_of(columns);
    let said = said_of(columns);
    let under = Seq::new(columns.len(), |k: int| grouped_as(columns[k], texts[k]));
    let saids = Seq::new(columns.len(), |k: int| grouped_said(columns[k]));
    assert forall|k: int|
        0 <= k < columns.len() && scratched((#[trigger] columns[k]).of) implies cs.contains(k) by {
        assert(!(columns[k].of is Sum));
        let i = choose|i: int| 0 <= i < places.len() && places[i] == k as usize;
        assert(cs[i] == k);
    }
    assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] < columns.len()
        && scratched(columns[cs[i]].of) by {
        assert(places[i] < columns.len());
    }
    lemma_lists_columns(columns, texts, fields, cs);
    assert forall|i: int| 0 <= i < cs.len() implies saids[#[trigger] cs[i]] == says_texts(
        finals[cs[i]],
        COLLECTED_MOST as nat,
    ) && said[cs[i]] == says_collected(finals[cs[i]], COLLECTED_MOST as nat, seps[i]) by {
        let c = cs[i];
        assert(places[i] < columns.len());
        assert(columns[c].of is Collected);
        assert(finals[c] == columns[c].name@);
    }
    assert forall|j: int| 0 <= j < finals.len() && !cs.contains(j) implies #[trigger] said[j]
        == saids[j] by {
        assert(!scratched(columns[j].of));
    }
    assert forall|k: int| 0 <= k < aggs.len() implies says_in(
        names_p,
        s,
        #[trigger] aggs[k],
        column_of(under[k]),
        saids[k],
    ) by {}
    assert forall|i: int| 0 <= i < cs.len() implies (#[trigger] set[i]).0@ == column_of(
        finals[cs[i]],
    ) by {
        assert(places[i] < columns.len());
    }
    assert(drop.map_values(|one: String| one@) =~= Seq::new(
        cs.len(),
        |i: int| column_of(under[cs[i]]),
    )) by {
        assert forall|i: int| 0 <= i < cs.len() implies (#[trigger] drop[i])@ == column_of(
            under[cs[i]],
        ) by {
            assert(places[i] < columns.len());
        }
    }
    assert forall|i: int, w: World, here: Scope|
        0 <= i < cs.len() && holds(
            here.row,
            column_of(under[cs[i]]),
        ) implies #[trigger] crate::told::worth(
        w,
        set[i].1,
        here,
        put_together(value_at(here.row, column_of(under[cs[i]])), seps[i]),
    ) by {
        assert(places[i] < columns.len());
        assert(under[cs[i]] == texts[places[i] as int]);
    }
    lemma_many_collected_flows(
        grouped,
        placed,
        mapped,
        again,
        dropped,
        input,
        set,
        drop,
        names_p,
        s,
        may,
        t,
        fields,
        pairs,
        aggs,
        under,
        saids,
        finals,
        said,
        cs,
        seps,
        limit,
        most,
        inner,
        reading,
    );
}

} // verus!

/// The places of the columns of `collect()`, where there is one and no `sum()` is beside
/// them.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(places) ==> {
            &&& places@.len() > 0
            &&& places@.map_values(|c: usize| c as int).no_duplicates()
            &&& forall|i: int|
                0 <= i < places@.len() ==> #[trigger] places@[i] < columns@.len()
                    && columns@[places@[i] as int].of is Collected
            &&& forall|k: int|
                0 <= k < columns@.len() && (#[trigger] columns@[k]).of is Collected
                    ==> places@.contains(k as usize)
            &&& forall|k: int| 0 <= k < columns@.len() ==> !((#[trigger] columns@[k]).of is Sum)
        },
)]
fn collected_places(columns: &[Column]) -> Option<Vec<usize>> {
    let mut places: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int, b: int| 0 <= a < b < places@.len() ==> places@[a] < places@[b],
            forall|a: int|
                0 <= a < places@.len() ==> #[trigger] places@[a] < i && columns@[places@[a] as int].of is Collected,
            forall|k: int|
                0 <= k < i && (#[trigger] columns@[k]).of is Collected ==> places@.contains(k as usize),
            forall|k: int| 0 <= k < i ==> !((#[trigger] columns@[k]).of is Sum),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Function::Sum(..) = &columns[i].of {
            return None;
        }
        if let Function::Collected(..) = &columns[i].of {
            proof_decl! { let ghost was = places@; }
            places.push(i);
            proof! {
                assert(places@[was.len() as int] == i);
                assert forall|k: int|
                    0 <= k < i + 1 && (#[trigger] columns@[k]).of is Collected implies places@.contains(
                    k as usize,
                ) by {
                    if k < i {
                        let a = choose|a: int| 0 <= a < was.len() && was[a] == k as usize;
                        assert(places@[a] == was[a]);
                    }
                }
            }
        }
        i += 1;
    }
    if places.is_empty() {
        return None;
    }
    Some(places)
}

/// Whether a name is one of some.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == texts_of(names@).contains(name@),
)]
fn among(names: &[String], name: &str) -> bool {
    let target = name.to_owned();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            target@ == name@,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i] == target {
            proof! { assert(texts_of(names@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < texts_of(names@).len() implies texts_of(names@)[k] != name@ by {
            assert(texts_of(names@)[k] == names@[k]@);
        }
    }
    false
}

#[verus_verify]
impl Lowerer<'_> {
    /// A scratch column for each column that needs one, and an empty text for the others.
    #[verus_spec(r =>
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r matches Some(scratches) ==> scratches@.len() == columns@.len() && scratches_apart(
                columns@,
                scratches@.map_values(|one: String| one@),
                texts_of(names@),
            ),
    )]
    fn scratch_names(&mut self, columns: &[Column], names: &[String]) -> Option<Vec<String>> {
        let mut scratches: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                scratches@.len() == i,
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.plans() == old(self).plans(),
                forall|k: int|
                    #![trigger scratches@[k]]
                    0 <= k < i && scratched(columns@[k].of) ==> scratches@[k]@.len() > 0
                        && !names_of(columns@).contains(scratches@[k]@) && !texts_of(names@).contains(scratches@[k]@),
                forall|a: int, b: int|
                    #![trigger scratches@[a], scratches@[b]]
                    0 <= a < b < i && scratched(columns@[a].of) && scratched(columns@[b].of)
                        ==> scratches@[a]@ != scratches@[b]@,
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let scratch = if let Function::Collected(..) = &columns[i].of {
                let scratch = self.name("values");
                if scratch.is_empty()
                    || named_already(columns, scratch.as_str())
                    || among(names, scratch.as_str())
                    || among(scratches.as_slice(), scratch.as_str())
                {
                    return None;
                }
                scratch
            } else if let Function::Sum(..) = &columns[i].of {
                return None;
            } else {
                String::new()
            };
            proof_decl! { let ghost was = scratches@; }
            proof_decl! { let ghost new = scratch@; }
            scratches.push(scratch);
            proof! {
                assert(scratches@ =~= was.push(scratches@[i as int]));
                assert forall|a: int, b: int|
                    #![trigger scratches@[a], scratches@[b]]
                    0 <= a < b < i + 1 && scratched(columns@[a].of) && scratched(columns@[b].of)
                        implies scratches@[a]@ != scratches@[b]@ by {
                    assert(scratches@[a] == was[a]);
                    if b < i {
                        assert(scratches@[b] == was[b]);
                    } else {
                        assert(texts_of(was)[a] == was[a]@);
                        assert(texts_of(was).contains(was[a]@));
                    }
                }
            }
            i += 1;
        }
        proof! {
            let texts = scratches@.map_values(|one: String| one@);
            assert forall|k: int|
                0 <= k < columns@.len() && scratched((#[trigger] columns@[k]).of) implies texts[k].len() > 0
                    && !names_of(columns@).contains(texts[k]) && !texts_of(names@).contains(texts[k]) by {
                assert(texts[k] == scratches@[k]@);
            }
            assert forall|a: int, b: int|
                0 <= a < columns@.len() && 0 <= b < columns@.len() && a != b && scratched(
                    (#[trigger] columns@[a]).of,
                ) && scratched((#[trigger] columns@[b]).of) implies texts[a] != texts[b] by {
                assert(texts[a] == scratches@[a]@ && texts[b] == scratches@[b]@);
                if a < b {
                    assert(scratches@[a]@ != scratches@[b]@);
                } else {
                    assert(scratches@[b]@ != scratches@[a]@);
                }
            }
        }
        Some(scratches)
    }

    /// The aggregates of the columns, each with its own scratch column.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            scratches@.len() == columns@.len(),
            s.cols == cols.layout(),
            s.query == self.query@,
            forall|k: int|
                0 <= k < columns@.len() ==> (#[trigger] columns@[k]).name@.len() > 0 && named(
                    columns@[k].of,
                ),
            forall|k: int|
                #![trigger columns@[k]]
                0 <= k < columns@.len() ==> (columns@[k].of matches Function::Latest(f)
                    ==> columns@[k].name@ == f@ && !s.cols.made.contains(column_of("@timestamp"@))
                    && !s.cols.lists.contains(column_of("@timestamp"@))),
            texts_told(columns@, s.cols),
        ensures
            r@.len() == columns@.len(),
            forall|k: int|
                0 <= k < columns@.len() ==> says_in(
                    self.plans(),
                    s,
                    (#[trigger] r@[k]).formal(),
                    column_of(grouped_as(columns@[k], scratches@[k]@)),
                    grouped_said(columns@[k]),
                ),
    )]
    fn aggregates_each(&self, columns: &[Column], scratches: &[String], cols: &Columns) -> Vec<Aggregate> {
        let mut aggs: Vec<Aggregate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                aggs@.len() == i,
                scratches@.len() == columns@.len(),
                s.cols == cols.layout(),
                s.query == self.query@,
                forall|k: int|
                    0 <= k < columns@.len() ==> (#[trigger] columns@[k]).name@.len() > 0 && named(
                        columns@[k].of,
                    ),
                forall|k: int|
                    #![trigger columns@[k]]
                    0 <= k < columns@.len() ==> (columns@[k].of matches Function::Latest(f)
                        ==> columns@[k].name@ == f@ && !s.cols.made.contains(column_of("@timestamp"@))
                        && !s.cols.lists.contains(column_of("@timestamp"@))),
                texts_told(columns@, s.cols),
                forall|k: int|
                    0 <= k < i ==> says_in(
                        self.plans(),
                        s,
                        (#[trigger] aggs@[k]).formal(),
                        column_of(grouped_as(columns@[k], scratches@[k]@)),
                        grouped_said(columns@[k]),
                    ),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let one = slice_subrange(columns, i, i + 1);
            proof! {
                assert forall|k: int| 0 <= k < one@.len() implies #[trigger] one@[k] == columns@[i + k] by {}
                assert(texts_told(one@, s.cols)) by {
                    assert forall|k: int|
                        #![trigger one@[k]]
                        0 <= k < one@.len() implies (one@[k].of matches Function::Count(Some(f), true)
                            ==> !known_number(s.cols, f@)) && (one@[k].of matches Function::Collected(f, _)
                            ==> !known_number(s.cols, f@)) && (one@[k].of matches Function::Sum(f)
                            ==> !known_number(s.cols, f@)) by {
                        assert(one@[k] == columns@[i + k]);
                    }
                }
            }
            proof_with! { Ghost(s) }
            let mut made = self.column_aggregates(one, scratches[i].as_str(), cols);
            proof_decl! {
                let ghost was = aggs@;
                let ghost new = made@;
            }
            aggs.append(&mut made);
            proof! {
                assert(aggs@ == was + new);
                assert(one@[0] == columns@[i as int]);
                assert forall|k: int| 0 <= k < i + 1 implies says_in(
                    self.plans(),
                    s,
                    (#[trigger] aggs@[k]).formal(),
                    column_of(grouped_as(columns@[k], scratches@[k]@)),
                    grouped_said(columns@[k]),
                ) by {
                    if k < i {
                        assert(aggs@[k] == was[k]);
                    } else {
                        assert(aggs@[k] == new[0]);
                    }
                }
            }
            i += 1;
        }
        aggs
    }

    /// What the first `map` sets and what the second drops.
    #[verus_spec(r =>
        requires
            scratches@.len() == columns@.len(),
            forall|i: int|
                0 <= i < places@.len() ==> #[trigger] places@[i] < columns@.len()
                    && columns@[places@[i] as int].of is Collected,
        ensures
            r.0@.len() == places@.len(),
            r.1@.len() == places@.len(),
            forall|i: int|
                0 <= i < places@.len() ==> (#[trigger] r.0@[i]).0@ == column_of(
                    collected_parts(columns@[places@[i] as int].of).0,
                ),
            forall|i: int|
                0 <= i < places@.len() ==> (#[trigger] r.1@[i])@ == column_of(scratches@[places@[i] as int]@),
            forall|i: int, w: World, here: Scope|
                0 <= i < places@.len() && holds(here.row, column_of(scratches@[places@[i] as int]@))
                    ==> #[trigger] crate::told::worth(
                    w,
                    r.0@[i].1,
                    here,
                    put_together(
                        value_at(here.row, column_of(scratches@[places@[i] as int]@)),
                        collected_parts(columns@[places@[i] as int].of).1,
                    ),
                ),
    )]
    fn list_terms(
        &self,
        columns: &[Column],
        scratches: &[String],
        places: &[usize],
        at: ByteSpan,
    ) -> (Vec<(String, Term)>, Vec<String>) {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut gone: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= places@.len(),
                set@.len() == i,
                gone@.len() == i,
                scratches@.len() == columns@.len(),
                forall|i: int|
                    0 <= i < places@.len() ==> #[trigger] places@[i] < columns@.len()
                        && columns@[places@[i] as int].of is Collected,
                forall|k: int|
                    0 <= k < i ==> (#[trigger] set@[k]).0@ == column_of(
                        collected_parts(columns@[places@[k] as int].of).0,
                    ),
                forall|k: int|
                    0 <= k < i ==> (#[trigger] gone@[k])@ == column_of(scratches@[places@[k] as int]@),
                forall|k: int, w: World, here: Scope|
                    0 <= k < i && holds(here.row, column_of(scratches@[places@[k] as int]@))
                        ==> #[trigger] crate::told::worth(
                        w,
                        set@[k].1,
                        here,
                        put_together(
                            value_at(here.row, column_of(scratches@[places@[k] as int]@)),
                            collected_parts(columns@[places@[k] as int].of).1,
                        ),
                    ),
            decreases places@.len() - i,
        ))]
        while i < places.len() {
            let c = places[i];
            proof! { assert(columns@[places@[i as int] as int].of is Collected); }
            if let Function::Collected(field, separator) = &columns[c].of {
                let column = stored(field.as_str());
                let value = self.together_term(scratches[c].as_str(), separator.as_str(), at);
                proof_decl! {
                    let ghost was = set@;
                    let ghost had = gone@;
                }
                set.push((column, value));
                gone.push(stored(scratches[c].as_str()));
                proof! {
                    assert forall|k: int| 0 <= k < i implies #[trigger] set@[k] == was[k] by {}
                    assert forall|k: int| 0 <= k < i implies #[trigger] gone@[k] == had[k] by {}
                }
            }
            i += 1;
        }
        (set, gone)
    }

    /// `groupBy()` by named fields with functions of which some are `collect()`. Where the call is not of that form, the
    /// flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "groupBy"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)) && exists|
                s: flow::Stage,
            |
                aggregate_means(
                    old(self).query@,
                    old(flow).cols.layout(),
                    *call,
                    old(self).depth as nat,
                    s,
                    final(flow).cols.layout(),
                ) && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn group_lists_step(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("limit");
            reveal_strlit("function");
            reveal_strlit("_count");
        }
        let parameters = ["field", "function", "limit"];
        if call.stray || !each_once(call, &parameters) || self.depth >= DEPTH {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "function"@, "limit"@]);
        }
        let Some(function) = given(call, "function") else {
            return false;
        };
        // `function=([…])` is the list in the parentheses.
        let (within, deep) = without_parens(function, self.depth);
        if deep >= DEPTH || (deep > self.depth && deep + 1 >= DEPTH) {
            return false;
        }
        // `stats([…])` as the function gives what its list gives.
        let (under_stats, _level) = match stats_list_of(within) {
            Some(list) if deep + 2 < DEPTH => (list, deep + 1),
            _ => (within, deep),
        };
        let written = match items_in(under_stats) {
            Some(items) => columns_read(items.as_slice()),
            None => column_alone(under_stats),
        };
        let Some(columns) = written else {
            return false;
        };
        if given(call, "field").is_none() {
            return false;
        }
        if latest_among(columns.as_slice()) && !events_by_time(&flow.cols) {
            return false;
        }
        if !self.counts_texts(columns.as_slice(), &flow.cols, at) {
            return false;
        }
        let Some(names) = names_written(call, "field") else {
            return false;
        };
        if !self.grouped_texts(&names, &flow.cols, at) {
            return false;
        }
        // No function writes over a field of the key.
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                forall|k: int| 0 <= k < next ==> !names_of(columns@).contains((#[trigger] names@[k])@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            if named_already(columns.as_slice(), names[next].as_str()) {
                return false;
            }
            next += 1;
        }
        // Each `collect()` writes under a scratch column of its own, which no function and
        // no key has. A `sum()` among them is left out.
        let Some(places) = collected_places(columns.as_slice()) else {
            return false;
        };
        let Some(scratches) = self.scratch_names(columns.as_slice(), &names) else {
            return false;
        };
        let (limit, _most) = match given(call, "limit") {
            None => (Limit::by(From::Default, UNLESS_TOLD), UNLESS_TOLD),
            Some(arg) => {
                let Some(most) = groups_written(arg) else {
                    return false;
                };
                (Limit::stated(most), most)
            }
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost layout = was.cols.layout();
            let ghost fields = texts_of(names@);
            let ghost limited = limit.formal();
            let ghost made_names = names_of(columns@);
            let ghost worths = worths_of(columns@);
            let ghost items = items_of(*under_stats);
        }
        proof! {
            assert(all_written(items, columns@));
            lemma_columns_named(items, columns@);
            lemma_latest_names(layout, items, _level as nat, columns@);
        }
        let pairs = self.named_keys(&names, &flow.cols, at);
        proof_with! { Ghost(s) }
        let aggs = self.aggregates_each(columns.as_slice(), &scratches, &flow.cols);
        proof_decl! { let ghost functions = aggs@; }
        proof_decl! { let ghost keyed = pairs@; }
        let keys = Keys::by(pairs, MissingKey::Same);
        proof_decl! { let ghost (listed_keys, options) = (keys.of(), keys.options()); }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let grouped = input.group(keys, aggs, OnEmpty::None);
        proof_decl! { let ghost bare_node = grouped.formal(); }
        let group = grouped.at_most(limit, PastGroups::Partial);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(keyed.len() == names@.len());
            assert(listed_keys == keyed);
            assert(options =~= seq![("missing_key"@, crate::words::MissingKey::Same.formal())]);
            let base = seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(listed)),
            ];
            assert(crate::made::nodes::is_node(bare_node, "group"@, base)) by {
                assert(crate::made::each(functions) =~= opentide_semantics::json::Json::List(
                    listed,
                ));
                assert(seq![("input"@, under), ("keys"@, crate::made::each_pair(listed_keys))]
                    + options + seq![("aggs"@, crate::made::each(functions))] + Seq::empty()
                    =~= base);
            }
            assert(limited == _most.formal() || limited == crate::made::nodes::by_whom(
                _most.formal(),
                From::Default,
            ));
            let more = seq![
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ];
            assert(crate::made::nodes::is_node(node, "group"@, base + more));
            assert(base + more =~= seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(listed)),
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ]);
        }
        flow.plan = placed::plan(&self.s, group, at);
        proof_decl! {
            let ghost placed_g = flow.plan.formal();
            let ghost mut set_g: Seq<(String, Term)> = Seq::empty();
            let ghost mut mapped_g = placed_g;
            let ghost mut again_g = placed_g;
            let ghost mut dropped_g = placed_g;
            let ghost mut gone_g: Seq<String> = Seq::empty();
        }
        let (set, gone) = self.list_terms(columns.as_slice(), &scratches, &places, at);
        proof! {
            set_g = set@;
            gone_g = gone@;
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let mapped = input.map(set);
        proof! { mapped_g = mapped.formal(); }
        let again = placed::plan(&self.s, mapped, at);
        proof! { again_g = again.formal(); }
        let dropped = again.without(gone);
        proof! { dropped_g = dropped.formal(); }
        flow.plan = placed::plan(&self.s, dropped, at);
        self.closes(&flow.cols);
        let cols = grouped_by_columns(&names, columns.as_slice());
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let (args, depth) = (args_of(*call), self.depth as nat);
            let of = readings(layout, items, _level as nat);
            lemma_read_of(layout, args, depth, *within, *under_stats, deep as nat, _level as nat, columns@);
            let reading = lemma_functions_read(layout, args, depth, *under_stats, _level as nat, columns@, fields, _most as nat);
            let inner = stats_of(of);
            let said = said_of(columns@);
            let t = flow.shape(query);
            assert(t.cols == flow.cols.layout());
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by == flow::ways::by_keys(Seq::empty(), false));
            assert forall|g: Ground, row: Record|
                (forall|c: Text| #[trigger] of_a_count(columns@, c) ==> !(value_at(row, column_of(c)) is Missing))
                    implies #[trigger] (t.also)(g, row) by {
                assert forall|c: Text| #[trigger] flow.cols.kept().0.contains(c) implies !(value_at(
                    row,
                    column_of(c),
                ) is Missing) by {
                    assert(of_a_count(columns@, c));
                }
            }
            assert forall|f: int| 0 <= f < fields.len() implies (#[trigger] fields[f]).len() > 0
                && fields[f] != aggregates::count_as() && !made_names.contains(fields[f]) by {
                assert(fields[f] == names@[f]@);
            }
            lemma_functions_answer(layout, _level as nat, items, columns@, fields, t);
            let texts = scratches@.map_values(|one: String| one@);
            assert forall|j: int| 0 <= j < listed.len() implies says_in(
                plans,
                s,
                #[trigger] listed[j],
                column_of(grouped_as(columns@[j], texts[j])),
                grouped_said(columns@[j]),
            ) by {
                assert(listed[j] == functions[j].formal());
                assert(texts[j] == scratches@[j]@);
            }
            assert forall|f: int| 0 <= f < fields.len() implies (#[trigger] keyed[f]).0@ == column_of(
                fields[f],
            ) && flow::worth_there(plans, s.query, s.cols, keyed[f].1, text_said(fields[f])) by {
                assert(fields[f] == names@[f]@);
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_columns_named(items, columns@);
            lemma_latest_names(layout, items, _level as nat, columns@);
            assert forall|k: int|
                0 <= k < columns@.len() && (#[trigger] columns@[k]).of is Collected implies collected_parts(
                columns@[k].of,
            ).0 == columns@[k].name@ by {}
            assert forall|i: int|
                0 <= i < places@.len() implies (#[trigger] gone_g[i])@ == column_of(texts[places@[i] as int]) by {
                assert(places@[i] < columns@.len());
                assert(texts[places@[i] as int] == scratches@[places@[i] as int]@);
            }
            assert forall|i: int, w: World, here: Scope|
                0 <= i < places@.len() && holds(here.row, column_of(texts[places@[i] as int])) implies #[trigger] crate::told::worth(
                w,
                set_g[i].1,
                here,
                put_together(
                    value_at(here.row, column_of(texts[places@[i] as int])),
                    collected_parts(columns@[places@[i] as int].of).1,
                ),
            ) by {
                assert(places@[i] < columns@.len());
                assert(texts[places@[i] as int] == scratches@[places@[i] as int]@);
            }
            assert(columns@.len() <= usize::MAX) by {
                assert(columns.len() == columns@.len());
            }
            lemma_lists_flows(
                node,
                placed_g,
                mapped_g,
                again_g,
                dropped_g,
                under,
                set_g,
                gone_g,
                plans,
                s,
                was.said@,
                t,
                fields,
                keyed,
                listed,
                columns@,
                texts,
                places@,
                limited,
                _most,
                inner,
                reading,
            );
            lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            assert(staged(*flow));
            assert(aggregate_means(query, layout, *call, depth, alone(reading), flow.cols.layout())) by {
                reveal_strlit("appendAggregation");
                reveal_strlit("groupBy");
                assert("groupBy"@[0] == 'g' && "appendAggregation"@[0] == 'a');
            }
            assert(flow.may() == flow::behind(was.may(), alone(reading)));
        }
        true
    }
}
