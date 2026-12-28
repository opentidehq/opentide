//! What stands behind the rows of a plan, node by node: what does behind those
//! of the plans it takes its rows from.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backed::*;
#[cfg(verus_keep_ghost)]
use crate::each::{all, all_flat, all_kept, all_none, lemma_one};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::filled::sequence_backed;
#[cfg(verus_keep_ghost)]
use crate::keys::{first_in, last_in};
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::spent::{each_is_there, is_there, there};
use crate::value::*;
use crate::words::*;

verus! {

/// `filter`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_filter(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Filter { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use filter_backed;

}

/// `map`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_map(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Map { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use map_backed;

}

/// `hop`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_hop(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Hop { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use {hop_backed, all_none};

}

/// `group`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_group(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Group { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use group_backed;

}

/// `window`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_window(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Window { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use window_backed;

}

/// `session`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_session(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Session { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use session_backed;

}

/// `scan`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_scan(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Scan { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use scan_backed;

}

/// `fill`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_fill(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Fill { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use fill_backed;

}

/// `keep`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_keep(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Keep { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use keep_backed;

}

/// `write`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_write(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Write { input, .. } && backed_if(table(w, *input, at), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
}

/// `path`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_path(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Path { link, .. } && backed_if(table(w, *link, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use path_backed;

}

/// `join`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_join(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Join { kind, left, right, .. } && backed_if(
            table(w, *left, at.part(0)),
            ids,
        ) && (kind is Semi || kind is Anti || backed_if(table(w, *right, at.part(1)), ids)),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use join_backed;

}

/// `apply`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_apply(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Apply { input, plan, .. } && backed_if(table(w, *input, at.part(0)), ids)
            && forall|at: Scope| #[trigger] there(at) ==> backed_if(table(w, *plan, at), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    broadcast use apply_backed;

}

/// `expand`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_expand(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Expand { input, .. } && backed_if(table(w, *input, at.part(0)), ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    if let Plan::Expand { input, columns, index, missing, empty, maps } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (missing, empty, maps) = (
                taken(w.env, missing),
                taken(w.env, empty),
                taken(w.env, maps),
            );
            let of = rows.map_values(
                |t: Tuple| nodes::expanded(t, columns, index, missing, empty, maps),
            );
            assert forall|i: int| 0 <= i < of.len() implies all(
                #[trigger] of[i],
                from_those(ids),
            ) by {
                lemma_row(rows, ids, i);
                expanded_backed(rows[i], columns, index, missing, empty, maps, ids);
            }
            all_flat(of, from_those(ids));
            assert(table(w, p, at)->Ok_0 =~= of.flatten());
        }
    }
}

/// The inputs of a `union`, or of a box.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_inputs(w: World, of: Seq<Plan>, at: Scope, ids: ISet<Text>)
    requires
        forall|i: int|
            0 <= i < of.len() ==> backed_if(table(w, #[trigger] of[i], at.part(i as nat)), ids),
    ensures
        tables(w, of, at) matches Ok(found) ==> found.len() == of.len() && forall|i: int|
            0 <= i < found.len() ==> backed(#[trigger] found[i], ids),
{
    reveal(tables);
    reveal(table);
    broadcast use each_is_there;

    if let Ok(found) = tables(w, of, at) {
        assert forall|i: int| 0 <= i < found.len() implies backed(#[trigger] found[i], ids) by {
            assert(backed_if(table(w, of[i], at.part(i as nat)), ids));
        }
    }
}

/// `union`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_union(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Union { inputs, .. } && forall|i: int|
            0 <= i < inputs.len() ==> backed_if(
                table(w, #[trigger] inputs[i], at.part(i as nat)),
                ids,
            ),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(tables);
    reveal(table);
    if let Plan::Union { inputs, tag } = p {
        lemma_inputs(w, inputs, at, ids);
        if let Ok(found) = tables(w, inputs, at) {
            union_backed(found, tag, ids);
        }
    }
}

/// The steps of a sequence.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_steps(w: World, of: Seq<Step>, at: Scope, ids: ISet<Text>)
    requires
        forall|k: int|
            0 <= k < of.len() && !(#[trigger] of[k]).forbid ==> backed_if(
                table(w, *of[k].input, at.part(k as nat)),
                ids,
            ),
    ensures
        steps(w, of, at) matches Ok(found) ==> found.len() == of.len() && forall|k: int|
            0 <= k < found.len() && !(#[trigger] found[k]).forbid ==> backed(found[k].table, ids),
{
    reveal(steps);
    reveal(step);
    reveal(table);
    broadcast use each_is_there;

    if let Ok(found) = steps(w, of, at) {
        assert forall|k: int| 0 <= k < found.len() && !(#[trigger] found[k]).forbid implies backed(
            found[k].table,
            ids,
        ) by {
            assert(step(w, of[k], at.part(k as nat)) == Ok::<_, Stop>(found[k]));
            assert(found[k].forbid == of[k].forbid);
        }
    }
}

/// `sequence`: a forbidden step and `until` bring none.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_sequence(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Sequence { steps, .. } && forall|k: int|
            0 <= k < steps.len() && !(#[trigger] steps[k]).forbid ==> backed_if(
                table(w, *steps[k].input, at.part(0).part(k as nat)),
                ids,
            ),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(reads);
    reveal(ordering);
    reveal(steps);
    reveal(table);
    reveal(missing_key);
    if let Plan::Sequence { steps: of, order, until, missing, .. } = p {
        lemma_steps(w, of, at.part(0), ids);
        let ends = match until {
            None => Ok(None),
            Some(u) => match table(w, *u.input, at.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(Some((rows, reads(w, u.by), taken(w.env, u.edges)))),
            },
        };
        if let (Ok(found), Ok(until)) = (steps(w, of, at.part(0)), ends) {
            let order = ordering(w, order);
            let missing = missing_key(w, missing);
            let s = sequence_of(w.env, p, found, order, until, missing);
            assert(s.steps == found) by {
                reveal(sequence_of);
            }
            sequence_backed(w.env, s, w.run.times(), at.part(9), ids);
        }
    }
}

/// What a box answers with.
#[verifier::spinoff_prover]
proof fn lemma_answered(
    w: World,
    call: Opaque,
    found: Seq<Table>,
    rows: BoxRows,
    sets: Option<Seq<Text>>,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        forall|i: int| 0 <= i < found.len() ==> backed(#[trigger] found[i], ids),
    ensures
        backed_if(answered(w, call, found, rows, sets, at), ids),
{
    reveal(answered);
    broadcast use each_row_backed;

    assert forall|says: Reply, names: Option<Seq<Text>>|
        backed_if(#[trigger] said_of_all(says, names, found), ids) by {
        reveal(said_of_all);
        all_flat(found, from_those(ids));
        lemma_behind(found.flatten(), ids);
        reveal(all);
    }
    assert forall|says: Reply, drops: bool, names: Option<Seq<Text>>, i: int|
        found.len() > 0 && 0 <= i < found[0].len() implies backed_if(
        #[trigger] said_of_one(says, drops, names, found[0][i]),
        ids,
    ) by {
        reveal(said_of_one);
        assert(backed(found[0], ids));
        lemma_row(found[0], ids, i);
        reveal(all);
        reveal(within);
    }
}

/// A box: "any of its inputs'".
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_box(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p matches Plan::Opaque { inputs, .. } && forall|i: int|
            0 <= i < inputs.len() ==> backed_if(
                table(w, #[trigger] inputs[i], at.part(i as nat)),
                ids,
            ),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(tables);
    reveal(table);
    if let Plan::Opaque { call, inputs, rows, sets } = p {
        lemma_inputs(w, inputs, at, ids);
        if let Ok(found) = tables(w, inputs, at) {
            lemma_answered(w, call, found, rows, sets, at.part(9), ids);
        }
    }
}

/// `ref`, by the plan it names.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_ref(w: World, plan: Text, at: Scope, ids: ISet<Text>)
    requires
        w.left > 0 && w.module.plans.contains_key(plan) ==> forall|at: Scope| #[trigger]
            there(at) ==> backed_if(table(w.deeper(), w.module.plans[plan], at), ids),
    ensures
        backed_if(table(w, Plan::Ref { plan }, at), ids),
{
    reveal(table);
    all_none(from_those(ids));
    is_there(Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(plan)] }));
    is_there(Scope { site: at.site.at(Crumb::Plan(plan)), ..at });
}

/// Rows no event stands behind.
proof fn lemma_no_event(rows: Seq<Record>, ids: ISet<Text>)
    ensures
        backed(nodes::unbacked(rows), ids),
{
    reveal(all);
    reveal(within);
}

/// The rows of `values`.
#[verifier::spinoff_prover]
proof fn lemma_written(
    w: World,
    columns: Seq<Text>,
    rows: Seq<Seq<Term>>,
    at: Scope,
    ids: ISet<Text>,
)
    ensures
        backed_if(written(w, columns, rows, at), ids),
{
    hide(nodes::unbacked);
    reveal(written);
    broadcast use {each_row_backed, all_none};

    assert forall|rows: Seq<Record>| backed(#[trigger] nodes::unbacked(rows), ids) by {
        lemma_no_event(rows, ids);
    }
}

/// `values` and `reference`: no event stands behind their rows.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_unbacked(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        p is Values || p is Reference,
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(written);
    reveal(table);
    match p {
        Plan::Values { columns, rows } => {
            lemma_written(w, columns, rows, at.part(9), ids);
            assert(table(w, p, at) == written(w, columns, rows, at.part(9)));
        },
        Plan::Reference { name, .. } => {
            let rows = (w.env.references)(name).map_values(|row: Record| nodes::stored(row));
            lemma_no_event(rows, ids);
            assert(table(w, p, at) == Ok::<_, Stop>(nodes::unbacked(rows)));
        },
        _ => {},
    }
}

/// The names of the sources a plan reads events of.
pub open spec fn names_of(p: Plan) -> Option<Seq<Text>> {
    match p {
        Plan::Source { names, .. } => Some(names),
        Plan::Alerts { rule, .. } => Some(seq!["alerts:"@ + rule]),
        _ => None,
    }
}

/// The events of a run that are of some sources.
pub open spec fn events_of(run: Run, names: Seq<Text>) -> ISet<Text> {
    ISet::new(
        |id: Text|
            exists|i: int|
                0 <= i < run.events.len() && (#[trigger] run.events[i]).id == id && nodes::named(
                    names,
                    run.events[i].source,
                ),
    )
}

/// A row of a source has its own event behind it.
proof fn lemma_events(
    run: Run,
    names: Seq<Text>,
    clock: Clock,
    from: Value,
    to: Value,
    edges: Edges,
    ids: ISet<Text>,
)
    requires
        events_of(run, names).subset_of(ids),
    ensures
        backed(nodes::source(run.events, names, clock, from, to, edges), ids),
{
    let good = |v: Event| ids.contains(v.id) || !nodes::named(names, v.source);
    assert(all(run.events, good)) by {
        reveal(all);
        assert forall|i: int| 0 <= i < run.events.len() implies good(#[trigger] run.events[i]) by {
            if nodes::named(names, run.events[i].source) {
                assert(events_of(run, names).contains(run.events[i].id));
            }
        }
    }
    let read = |v: Event|
        {
            let at = if clock is Time {
                v.time
            } else {
                v.arrived
            };
            &&& nodes::named(names, v.source)
            &&& match one(from) {
                Value::Time(t) => t < at || (t == at && first_in(edges)),
                _ => true,
            }
            &&& match one(to) {
                Value::Time(t) => at < t || (t == at && last_in(edges)),
                _ => true,
            }
        };
    let kept = run.events.filter(read);
    all_kept(run.events, read, good);
    let rows = nodes::source(run.events, names, clock, from, to, edges);
    assert forall|i: int| 0 <= i < rows.len() implies within(#[trigger] rows[i], ids) by {
        lemma_one(kept, good, i);
        run.events.lemma_filter_pred(read, i);
        reveal(within);
    }
    reveal(all);
}

/// The events that a source reads.
#[verifier::spinoff_prover]
proof fn lemma_reached(
    w: World,
    names: Seq<Text>,
    clock: Choice<Clock>,
    reach: Reach,
    at: Scope,
    ids: ISet<Text>,
)
    requires
        events_of(w.run, names).subset_of(ids),
    ensures
        backed_if(reached(w, names, clock, reach, at), ids),
{
    hide(nodes::source);
    reveal(reached);
    assert forall|clock: Clock, from: Value, to: Value, edges: Edges|
        backed(#[trigger] nodes::source(w.run.events, names, clock, from, to, edges), ids) by {
        lemma_events(w.run, names, clock, from, to, edges, ids);
    }
}

/// `source` and `alerts`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub proof fn lemma_source(w: World, p: Plan, at: Scope, ids: ISet<Text>)
    requires
        names_of(p) matches Some(names) && events_of(w.run, names).subset_of(ids),
    ensures
        backed_if(table(w, p, at), ids),
{
    reveal(table);
    match p {
        Plan::Source { names, clock, window } => {
            lemma_reached(w, names, clock, window, at.part(9), ids);
            assert(table(w, p, at) == reached(w, names, clock, window, at.part(9)));
        },
        Plan::Alerts { rule, clock, window } => {
            let names = seq!["alerts:"@ + rule];
            lemma_reached(w, names, clock, window, at.part(9), ids);
            assert(table(w, p, at) == reached(w, names, clock, window, at.part(9)));
        },
        _ => {},
    }
}

} // verus!
