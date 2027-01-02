//! Several `collect()` of one field each in one `groupBy()`: the `group` lists each under
//! a scratch column of its own, one `map` puts them all together and another drops the
//! scratch columns.
use opentide_semantics::env::{Env, Scope};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, value_at};
use vstd::prelude::*;

use super::super::super::flow;
use super::super::super::flow::aggregates::general::{general_node, general_row};
use super::super::super::flow::aggregates::general_mapped::{
    lemma_general_at, lemma_general_holds, lemma_general_mapped_flows, remade, said_all,
};
use super::super::super::flow::aggregates::general_meant::answers;
use super::super::super::flow::aggregates::groups::{can_group, text_said};
use super::super::super::flow::aggregates::members::says_in;
use super::super::super::flow::columns::lemma_columns_apart;
use super::super::super::flow::folds::Said;
use super::super::super::flow::folds_collect::{
    lemma_put_together, put_together, says_collected, says_texts, texts_listed,
};
use super::super::super::flow::folds_noughts::set_names;
use super::super::super::flow::layouts::lemma_last;
use super::super::super::flow::maps::last_of;
use super::super::super::meaning::column_of;
use super::super::super::stages::aggregates;
use super::super::super::stages::read::aggregates::{Reading, alone, as_function};
use super::super::super::stages::read::columns::rows_asked;
use super::super::super::stages::{Asked, Events};
use super::lists::COLLECTED_MOST;
use crate::told::plans::Names;
use crate::form::Term;
use crate::form::Value as _;
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan};
use crate::told::plans::Ground;

verus! {

/// The place in `of` of a number that is there once.
pub(super) open spec fn place_of(of: Seq<int>, j: int) -> int {
    choose|i: int| 0 <= i < of.len() && of[i] == j
}

/// What the first `map` gives of a row: each list put together.
pub(super) open spec fn all_put(under: Seq<Text>, cs: Seq<int>, seps: Seq<Text>) -> spec_fn(Env, Record) -> Seq<
    Value,
> {
    |e: Env, row: Record|
        Seq::new(cs.len(), |i: int| put_together(value_at(row, column_of(under[cs[i]])), seps[i]))
}

/// The values of the columns behind the nodes, where the aggregates gave some.
pub(super) open spec fn all_turned(cs: Seq<int>, seps: Seq<Text>) -> spec_fn(Env, Seq<Value>) -> Seq<Value> {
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
    &&& forall|j: int|
        0 <= j < finals.len() && !cs.contains(j) ==> #[trigger] under[j] == finals[j]
    &&& forall|i: int| 0 <= i < cs.len() ==> !finals.contains(under[#[trigger] cs[i]])
        && !fields.contains(under[cs[i]])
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
    assert forall|f: int, k: int|
        0 <= f < fields.len() && 0 <= k < finals.len() implies column_of(#[trigger] fields[f])
        != column_of(#[trigger] finals[k]) by {
        assert((fields + finals)[f] == fields[f] && (fields + finals)[n + k] == finals[k]);
        lemma_columns_apart(fields[f], finals[k]);
    }
    assert forall|f: int| 0 <= f < fields.len() implies !gone.contains(
        column_of(#[trigger] fields[f]),
    ) && !of.contains(column_of(fields[f])) by {
        assert(fields.contains(fields[f]));
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] gone[i] != column_of(
            fields[f],
        ) && of[i] != column_of(fields[f]) by {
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
    names_p: Names,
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
            0 <= i < cs.len() && holds(here.row, column_of(under[cs[i]])) ==> #[trigger] crate::told::worth(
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
            ) && final_said[cs[i]] == says_collected(
                finals[cs[i]],
                COLLECTED_MOST as nat,
                seps[i],
            ),
        forall|j: int| 0 <= j < finals.len() && !cs.contains(j) ==> #[trigger] final_said[j] == said[j],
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
