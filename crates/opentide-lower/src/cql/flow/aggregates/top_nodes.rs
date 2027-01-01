//! What single nodes of `top()` give of their rows.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Stop, Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use crate::told::windows::{is_over, is_parted, lemma_window_on};

verus! {

/// A `window` with no keys, no order and the whole frame, whose one aggregate is a count of
/// rows, gives each row of its input once, with the number of rows under the count's name.
pub proof fn lemma_window_count(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.terms.len() == 0
            &&& partition.missing is None
            &&& taken(w.env, partition.list) is Whole
            &&& order is Set && order->Set_0.len() == 0
            &&& frame is All
            &&& before is None && after is None
            &&& aggs.len() == 1
            &&& aggs[0].agg is Count && aggs[0].of is None && aggs[0].condition is None
            &&& !aggs[0].each && aggs[0].order is None && aggs[0].estimate is None
        },
    ensures
        p matches means::Plan::Window { input, aggs, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|turn: Seq<int>| #[trigger]
                is_order(turn, rows.len()) && out == Seq::new(
                    rows.len(),
                    |i: int|
                        Tuple {
                            row: over(
                                rows[turn[i]].row,
                                seq![(aggs[0].name, Value::Int(rows.len() as int))],
                            ),
                            behind: rows[turn[i]].behind,
                        },
                ),
        },
{
    let none = |r: Record| Seq::<Value>::empty();
    let read = seq![None::<spec_fn(Record) -> Value>];
    let meets = seq![None::<spec_fn(Record) -> bool>];
    let span = |r: Record| Value::Missing;
    let good = |r: Record| true;
    lemma_window_on(w, p, at, none, none, read, meets, span, good);
    if let means::Plan::Window { input, order, frame, aggs, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let ways = crate::told::rows::directions(w.env, order->Set_0);
            let (parts, outs) = choose|parts: Seq<Seq<int>>, outs: Seq<Table>|
                #![trigger parts.len(), outs.len()]
                {
                    &&& is_parted(rows, none, ways, none, parts)
                    &&& outs.len() == parts.len()
                    &&& forall|g: int|
                        0 <= g < parts.len() ==> (#[trigger] outs[g]).len() == parts[g].len()
                    &&& forall|g: int, i: int|
                        0 <= g < parts.len() && 0 <= i < parts[g].len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            parts[g],
                            i,
                            #[trigger] outs[g][i],
                        )
                    &&& out == outs.flatten()
                };
            // With no key there is one part at most.
            assert(parts.len() <= 1) by {
                if parts.len() > 1 {
                    assert(parts[0].len() > 0 && parts[1].len() > 0);
                    let a = parts[0][0];
                    let b = parts[1][0];
                    assert(none(rows[a].row) == none(rows[b].row));
                }
            }
            if parts.len() == 0 {
                assert(rows.len() == 0) by {
                    if rows.len() > 0 {
                        assert(crate::told::windows::in_a_part(parts, 0));
                    }
                }
                let turn = Seq::<int>::empty();
                assert(outs =~= Seq::<Table>::empty());
                assert(is_order(turn, rows.len()));
                assert(out =~= Seq::<Tuple>::empty());
            } else {
                let part = parts[0];
                assert forall|r: int| 0 <= r < rows.len() implies part.contains(r) by {
                    assert(crate::told::windows::in_a_part(parts, r));
                }
                part.unique_seq_to_set();
                vstd::set_lib::lemma_int_range(0, rows.len() as int);
                assert(part.to_set() =~= vstd::set_lib::set_int_range(0, rows.len() as int)) by {
                    assert forall|r: int| #[trigger]
                        part.to_set().contains(r) <==> 0 <= r < rows.len() by {
                        if part.contains(r) {
                            let i = choose|i: int| 0 <= i < part.len() && part[i] == r;
                            assert(0 <= parts[0][i] < rows.len());
                        }
                    }
                }
                assert(is_order(part, rows.len()));
                assert(outs =~= seq![outs[0]]);
                outs.lemma_flatten_one_element();
                assert(out == outs[0]);
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] out[i] == (Tuple {
                    row: over(
                        rows[part[i]].row,
                        seq![(aggs[0].name, Value::Int(rows.len() as int))],
                    ),
                    behind: rows[part[i]].behind,
                }) by {
                    let t = outs[0][i];
                    assert(is_over(w.env, rows, aggs, frame, span, read, meets, parts[0], i, t));
                    let said = choose|said: Seq<Value>|
                        #![trigger said.len()]
                        said.len() == aggs.len() && (forall|k: int|
                            0 <= k < aggs.len() ==> crate::told::windows::is_said_at(
                                w.env,
                                aggs[k],
                                rows,
                                part,
                                i,
                                crate::told::windows::frame_rows(w.env, frame, rows, span, part, i),
                                read[k],
                                meets[k],
                                #[trigger] said[k],
                            )) && t.row == over(
                            rows[part[i]].row,
                            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
                        );
                    assert(crate::told::windows::is_said_at(
                        w.env,
                        aggs[0],
                        rows,
                        part,
                        i,
                        part,
                        read[0],
                        meets[0],
                        said[0],
                    ));
                    assert(said[0] == Value::Int(rows.len() as int));
                    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= seq![
                        (aggs[0].name, Value::Int(rows.len() as int)),
                    ]);
                }
                assert(out =~= Seq::new(
                    rows.len(),
                    |i: int|
                        Tuple {
                            row: over(
                                rows[part[i]].row,
                                seq![(aggs[0].name, Value::Int(rows.len() as int))],
                            ),
                            behind: rows[part[i]].behind,
                        },
                ));
            }
        }
    }
}

} // verus!
