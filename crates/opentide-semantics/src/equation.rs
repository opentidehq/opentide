//! What the table of a plan is, node by node: `table` said again as one
//! equation for each kind of node, over what its inputs give and what its parts
//! read. A proof about a node starts from its equation, and never opens
//! `table` itself.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::keys::{By, KeyedBy, Sets, set};
use crate::keys::{Reads, Says};
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::nodes::Sessions;
#[cfg(verus_keep_ghost)]
use crate::sequence::sequence;
use crate::value::*;
#[cfg(verus_keep_ghost)]
use crate::words::*;

verus! {

/// What a term reads.
pub open spec fn reading(w: World, x: Term) -> Reads {
    |at: Scope| term(w, x, at)
}

/// What a predicate says.
pub open spec fn saying(w: World, p: Predicate) -> Says {
    |at: Scope| pred(w, p, at)
}

/// What a plan gives wherever it is read.
pub open spec fn giving(w: World, p: Plan) -> spec_fn(Scope) -> Fate<Table> {
    |at: Scope| table(w, p, at)
}

/// What a step makes of a table, or where that stopped.
pub open spec fn then(found: Fate<Table>, step: spec_fn(Table) -> Fate<Table>) -> Fate<Table> {
    match found {
        Ok(rows) => step(rows),
        Err(stop) => Err(stop),
    }
}

/// The keys of a side of a join.
pub open spec fn side_of(
    w: World,
    on: Seq<(Term, Term)>,
    missing: Option<Choice<MissingKey>>,
    list: Choice<ListKey>,
    first: bool,
) -> KeyedBy {
    KeyedBy {
        terms: Seq::new(
            on.len(),
            |i: int|
                reading(
                    w,
                    if first {
                        on[i].0
                    } else {
                        on[i].1
                    },
                ),
        ),
        missing: missing_key(w, missing),
        list: taken(w.env, list),
    }
}

/// What ends a sequence.
pub open spec fn ending(w: World, until: Option<Until>, at: Scope) -> Fate<
    Option<(Table, Seq<Reads>, Edges)>,
> {
    match until {
        None => Ok(None),
        Some(u) => match table(w, *u.input, at) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(Some((rows, reads(w, u.by), taken(w.env, u.edges)))),
        },
    }
}

broadcast proof fn filter_same(t: Table, f: Says, g: Says, at: Scope)
    requires
        forall|x: Scope| #[trigger] f(x) == g(x),
    ensures
        #[trigger] nodes::filter(t, f, at) == #[trigger] nodes::filter(t, g, at),
{
    assert(f =~= g);
}

broadcast proof fn hop_same(
    t: Table,
    f: Reads,
    g: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    at: Scope,
)
    requires
        forall|x: Scope| #[trigger] f(x) == g(x),
    ensures
        #[trigger] nodes::hop(t, f, size, step, origin, partial, run, names, at)
            == #[trigger] nodes::hop(t, g, size, step, origin, partial, run, names, at),
{
    assert(f =~= g);
}

broadcast proof fn scan_same(
    e: Env,
    t: Table,
    by: KeyedBy,
    order: Seq<By>,
    state: Sets,
    steps: Seq<(Says, Sets)>,
    f: Says,
    g: Says,
    at: Scope,
)
    requires
        forall|x: Scope| #[trigger] f(x) == g(x),
    ensures
        #[trigger] nodes::scan(e, t, by, order, state, steps, f, at) == #[trigger] nodes::scan(
            e,
            t,
            by,
            order,
            state,
            steps,
            g,
            at,
        ),
{
    assert(f =~= g);
}

broadcast proof fn session_same(
    e: Env,
    t: Table,
    by: KeyedBy,
    order: Seq<By>,
    a: Sessions,
    b: Sessions,
    name: Text,
    first: Option<Text>,
    at: Scope,
)
    requires
        a == (Sessions { time: a.time, ..b }),
        forall|x: Scope| #[trigger] (a.time)(x) == (b.time)(x),
    ensures
        #[trigger] nodes::session(e, t, by, order, a, name, first, at) == #[trigger] nodes::session(
            e,
            t,
            by,
            order,
            b,
            name,
            first,
            at,
        ),
{
    assert(a.time =~= b.time);
}

/// Whether two of what may be left out read the same.
pub open spec fn both_read(a: Option<Reads>, b: Option<Reads>) -> bool {
    match (a, b) {
        (Some(f), Some(g)) => forall|x: Scope| #[trigger] f(x) == g(x),
        (None, None) => true,
        _ => false,
    }
}

broadcast proof fn path_same(
    t: Table,
    from: Reads,
    to: Reads,
    min: nat,
    max: Option<nat>,
    time: Option<Reads>,
    from_b: Reads,
    to_b: Reads,
    time_b: Option<Reads>,
    start: Option<Says>,
    end: Option<Says>,
    names: (Text, Text, Text),
    at: Scope,
)
    requires
        forall|x: Scope| #[trigger] from(x) == from_b(x),
        forall|x: Scope| #[trigger] to(x) == to_b(x),
        both_read(time, time_b),
    ensures
        #[trigger] nodes::path(t, from, to, min, max, time, start, end, names, at)
            == #[trigger] nodes::path(t, from_b, to_b, min, max, time_b, start, end, names, at),
{
    assert(from =~= from_b);
    assert(to =~= to_b);
    if let (Some(f), Some(g)) = (time, time_b) {
        assert(f =~= g);
    }
}

/// Whether two of the keys of a side read the same.
pub open spec fn keys_read(a: KeyedBy, b: KeyedBy) -> bool {
    &&& a.missing == b.missing
    &&& a.list == b.list
    &&& a.terms.len() == b.terms.len()
    &&& forall|i: int, x: Scope|
        0 <= i < a.terms.len() ==> #[trigger] (a.terms[i])(x) == (b.terms[i])(x)
}

broadcast proof fn join_same(
    kind: JoinKind,
    s: Table,
    t: Table,
    left: KeyedBy,
    right: KeyedBy,
    left_b: KeyedBy,
    right_b: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
)
    requires
        keys_read(left, left_b),
        keys_read(right, right_b),
    ensures
        #[trigger] nodes::join(kind, s, t, left, right, condition, names, clash, at)
            == #[trigger] nodes::join(kind, s, t, left_b, right_b, condition, names, clash, at),
{
    assert forall|i: int| 0 <= i < left.terms.len() implies left.terms[i] == left_b.terms[i] by {
        assert(left.terms[i] =~= left_b.terms[i]);
    }
    assert(left.terms =~= left_b.terms);
    assert forall|i: int| 0 <= i < right.terms.len() implies right.terms[i] == right_b.terms[i] by {
        assert(right.terms[i] =~= right_b.terms[i]);
    }
    assert(right.terms =~= right_b.terms);
}

broadcast proof fn apply_same(
    e: Env,
    t: Table,
    params: Sets,
    f: spec_fn(Scope) -> Fate<Table>,
    g: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
)
    requires
        forall|x: Scope| #[trigger] f(x) == g(x),
    ensures
        #[trigger] nodes::apply(e, t, params, f, left, max, past, at) == #[trigger] nodes::apply(
            e,
            t,
            params,
            g,
            left,
            max,
            past,
            at,
        ),
{
    assert(f =~= g);
}

/// The table of a filter: the rows of its input that the condition holds for; an input that
/// stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn filter_is(w: World, p: Plan, at: Scope)
    requires
        p is Filter,
    ensures
        p matches Plan::Filter { input, condition } ==> table(w, p, at) == (match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::filter(rows, saying(w, condition), at.part(9)),
        }),
{
    reveal(table);
    reveal(pred);
    broadcast use filter_same;

}

/// The table of a map: the rows of its input, each with the columns that stay and those it sets;
/// an input that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn map_is(w: World, p: Plan, at: Scope)
    requires
        p is Map,
    ensures
        p matches Plan::Map { input, set, keep, drop } ==> table(w, p, at) == (match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::map(rows, sets(w, set), keep, drop, at.part(9)),
        }),
{
    reveal(table);
    reveal(sets);
}

/// The table of a hop: the rows of its input set in the windows that hold their times. An input or
/// origin that stops, stops it, and an origin that is no time gives no rows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn hop_is(w: World, p: Plan, at: Scope)
    requires
        p is Hop,
    ensures
        p matches Plan::Hop { input, time, size, step, origin, partial, start, end } ==> table(
            w,
            p,
            at,
        ) == (match both(
            table(w, *input, at.part(0)),
            match origin {
                Some(origin) => term(w, origin, at.part(9).part(0)),
                None => Ok(Value::Time(0)),
            },
        ) {
            Err(stop) => Err(stop),
            Ok((rows, origin)) => match one(origin) {
                Value::Time(origin) => nodes::hop(
                    rows,
                    reading(w, time),
                    taken(w.env, size),
                    taken(w.env, step),
                    origin,
                    taken(w.env, partial),
                    w.run.times(),
                    (start, end),
                    at.part(9).part(1),
                ),
                _ => Ok(Seq::empty()),
            },
        }),
{
    reveal(table);
    reveal(term);
    broadcast use hop_same;

}

/// The table of a group: the keys and aggregates of each group of its input's rows; an input
/// that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn group_is(w: World, p: Plan, at: Scope)
    requires
        p is Group,
    ensures
        p matches Plan::Group { input, names, keys, aggs: of, max_groups, past, on_empty }
            ==> table(w, p, at) == (match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::group(
                w.env,
                rows,
                names,
                keyed(w, keys),
                aggs(w, of),
                taken_if(w.env, max_groups),
                taken_if(w.env, past),
                taken_if(w.env, on_empty),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(keyed);
    reveal(aggs);
}

/// The table of a window: the rows of its input with aggregates over their frames; an input
/// that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn window_is(w: World, p: Plan, at: Scope)
    requires
        p is Window,
    ensures
        p matches Plan::Window { input, partition, order, frame: rows_of, before, after, aggs: of }
            ==> table(w, p, at) == (match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::window(
                w.env,
                rows,
                keyed(w, partition),
                ordering(w, order),
                frame(w, rows_of),
                says(w, before),
                says(w, after),
                aggs(w, of),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(keyed);
    reveal(ordering);
    reveal(frame);
    reveal(says);
    reveal(aggs);
}

/// The table of a session: the rows of its input placed in sessions; an input that stops,
/// stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn session_is(w: World, p: Plan, at: Scope)
    requires
        p is Session,
    ensures
        p matches Plan::Session {
            input,
            partition,
            order,
            time,
            first,
            starts,
            ends,
            max_gap,
            max_span,
            max_rows,
            edge,
            name,
        } ==> table(w, p, at) == (match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::session(
                w.env,
                rows,
                keyed(w, partition),
                ordering(w, order),
                Sessions {
                    starts: says(w, starts),
                    ends: says(w, ends),
                    max_gap: taken_if(w.env, max_gap),
                    max_span: taken_if(w.env, max_span),
                    max_rows: taken_if(w.env, max_rows),
                    edge: taken_if(w.env, edge),
                    time: reading(w, time),
                },
                name,
                first,
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(keyed);
    reveal(ordering);
    reveal(says);
    reveal(term);
    broadcast use session_same;

}

/// The table of a scan: what its steps make of the rows of its input, which stops it if it
/// stops; where a row stopped the input, a state that stops comes first.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn scan_is(w: World, p: Plan, at: Scope)
    requires
        p is Scan,
    ensures
        p matches Plan::Scan { input, partition, order, state, steps: of, emit } ==> table(w, p, at)
            == (match table(w, *input, at.part(0)) {
            Err(Stop::Row) => match set(Seq::empty(), sets(w, state), at.part(9).part(1)) {
                Err(stop) => Err(stop),
                Ok(_) => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
            Ok(rows) => nodes::scan(
                w.env,
                rows,
                keyed(w, partition),
                ordering(w, order),
                sets(w, state),
                moves(w, of),
                saying(w, emit),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(keyed);
    reveal(ordering);
    reveal(sets);
    reveal(moves);
    reveal(pred);
    broadcast use scan_same;

}

/// The table of a fill: the rows of its input, and one for each point that a combination of its
/// keys has no row for; an input, `from` or `to` that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn fill_is(w: World, p: Plan, at: Scope)
    requires
        p is Fill,
    ensures
        p matches Plan::Fill { input, keys, axis, from, to, step, set, on_empty } ==> table(
            w,
            p,
            at,
        ) == (match both(
            table(w, *input, at.part(0)),
            both(term(w, from, at.part(9).part(0)), term(w, to, at.part(9).part(1))),
        ) {
            Err(stop) => Err(stop),
            Ok((rows, (from, to))) => nodes::fill(
                rows,
                keys,
                axis,
                from,
                to,
                taken(w.env, step),
                sets(w, set),
                taken_if(w.env, on_empty),
                at.part(9).part(2),
            ),
        }),
{
    reveal(table);
    reveal(term);
    reveal(sets);
}

/// The table of a keep: the first rows of each group of its input; `past` says what more rows than
/// that do. An input that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn keep_is(w: World, p: Plan, at: Scope)
    requires
        p is Keep,
    ensures
        p matches Plan::Keep { input, n, per, order, ties, past } ==> table(w, p, at) == (
        match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::keep(
                w.env,
                rows,
                taken(w.env, n),
                keyed(w, per),
                ordering(w, order),
                taken(w.env, ties),
                taken(w.env, past),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(keyed);
    reveal(ordering);
}

/// The table of a path: the chains that the rows of its link make; a link that stops, stops
/// it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn path_is(w: World, p: Plan, at: Scope)
    requires
        p is Path,
    ensures
        p matches Plan::Path { link, from, to, min, max, time, start, end, first, last, hops }
            ==> table(w, p, at) == (match table(w, *link, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::path(
                rows,
                reading(w, from),
                reading(w, to),
                taken(w.env, min),
                taken_if(w.env, max),
                match time {
                    Some(time) => Some(reading(w, time)),
                    None => None,
                },
                says(w, start),
                says(w, end),
                (first, last, hops),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(says);
    reveal(term);
    broadcast use path_same;

}

/// The table of an apply: the rows of its inner plan for each row of its input, joined to that
/// row; an input that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn apply_is(w: World, p: Plan, at: Scope)
    requires
        p is Apply,
    ensures
        p matches Plan::Apply { input, params, plan, left, max, past } ==> table(w, p, at) == (
        match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::apply(
                w.env,
                rows,
                sets(w, params),
                giving(w, *plan),
                left,
                taken_if(w.env, max),
                taken_if(w.env, past),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(sets);
    broadcast use apply_same;

}

/// The table of an expand: the rows that each row of its input opens into; an input that
/// stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn expand_is(w: World, p: Plan, at: Scope)
    requires
        p is Expand,
    ensures
        p matches Plan::Expand { input, columns, index, missing, empty, maps } ==> table(w, p, at)
            == (match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(
                rows.map_values(
                    |t: Tuple|
                        nodes::expanded(
                            t,
                            columns,
                            index,
                            taken(w.env, missing),
                            taken(w.env, empty),
                            taken(w.env, maps),
                        ),
                ).flatten(),
            ),
        }),
{
    reveal(table);
    if let Plan::Expand { input, columns, index, missing, empty, maps } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let opened = |t: Tuple|
                nodes::expanded(
                    t,
                    columns,
                    index,
                    taken(w.env, missing),
                    taken(w.env, empty),
                    taken(w.env, maps),
                );
            assert(table(w, p, at)->Ok_0 == rows.map_values(opened).flatten());
        }
    }
}

/// The table of a union: the rows of all its inputs; an input that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn union_is(w: World, p: Plan, at: Scope)
    requires
        p is Union,
    ensures
        p matches Plan::Union { inputs, tag } ==> table(w, p, at) == (match tables(w, inputs, at) {
            Err(stop) => Err(stop),
            Ok(found) => Ok(nodes::union(found, tag)),
        }),
{
    reveal(table);
    reveal(tables);
}

/// The table of a join: what its two sides give when joined on their keys and condition; a
/// side that stops, stops it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn join_is(w: World, p: Plan, at: Scope)
    requires
        p is Join,
    ensures
        p matches Plan::Join { kind, left, right, on, missing, list, condition, names, clash }
            ==> table(w, p, at) == (match both(
            table(w, *left, at.part(0)),
            table(w, *right, at.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((a, b)) => nodes::join(
                kind,
                a,
                b,
                side_of(w, on, missing, list, true),
                side_of(w, on, missing, list, false),
                says(w, condition),
                names,
                taken(w.env, clash),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(says);
    reveal(term);
    broadcast use join_same;

}

/// The table of `values`: the rows written in it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn values_is(w: World, p: Plan, at: Scope)
    requires
        p is Values,
    ensures
        p matches Plan::Values { columns, rows } ==> table(w, p, at) == written(
            w,
            columns,
            rows,
            at.part(9),
        ),
{
    reveal(table);
    reveal(written);
}

/// The table of a source: the events of its names that its clock and window reach.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn source_is(w: World, p: Plan, at: Scope)
    requires
        p is Source,
    ensures
        p matches Plan::Source { names, clock, window } ==> table(w, p, at) == reached(
            w,
            names,
            clock,
            window,
            at.part(9),
        ),
{
    reveal(table);
    reveal(reached);
}

/// The table of alerts: what a source named `alerts:` and the rule reaches.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn alerts_is(w: World, p: Plan, at: Scope)
    requires
        p is Alerts,
    ensures
        p matches Plan::Alerts { rule, clock, window } ==> table(w, p, at) == reached(
            w,
            seq!["alerts:"@ + rule],
            clock,
            window,
            at.part(9),
        ),
{
    reveal(table);
    reveal(reached);
}

/// The table of a reference: the rows the environment holds under its name, with no event
/// behind them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn reference_is(w: World, p: Plan, at: Scope)
    requires
        p is Reference,
    ensures
        p matches Plan::Reference { name, .. } ==> table(w, p, at) == Ok(
            nodes::unbacked((w.env.references)(name).map_values(|row: Record| nodes::stored(row))),
        ),
{
    reveal(table);
}

/// The table of a ref: that of the plan it names, read from a scope of its own where it is
/// read once; no rows where no depth is left or the module has no such plan.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn ref_is(w: World, p: Plan, at: Scope)
    requires
        p is Ref,
    ensures
        p matches Plan::Ref { plan } ==> table(w, p, at) == (if w.left == 0
            || !w.module.plans.contains_key(plan) {
            Ok(Seq::empty())
        } else if w.module.once.contains(plan) {
            table(
                w.deeper(),
                w.module.plans[plan],
                Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(plan)] }),
            )
        } else {
            table(
                w.deeper(),
                w.module.plans[plan],
                Scope { site: at.site.at(Crumb::Plan(plan)), ..at },
            )
        }),
{
    reveal(table);
}

/// The table of a sequence: the occurrences of its steps; steps or an `until` that stop, stop
/// it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn sequence_is(w: World, p: Plan, at: Scope)
    requires
        p is Sequence,
    ensures
        p matches Plan::Sequence { steps: of, order, until, missing, .. } ==> table(w, p, at) == (
        match both(steps(w, of, at.part(0)), ending(w, until, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((found, until)) => sequence(
                w.env,
                sequence_of(w.env, p, found, ordering(w, order), until, missing_key(w, missing)),
                w.run.times(),
                at.part(9),
            ),
        }),
{
    reveal(table);
    reveal(steps);
    reveal(reads);
    reveal(ordering);
}

/// The table of a box: what its call answers over the tables of its inputs. An input that stops,
/// stops it; with `rows: any`, where a row stopped the input, arguments that stop come first.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn box_is(w: World, p: Plan, at: Scope)
    requires
        p is Opaque,
    ensures
        p matches Plan::Opaque { call, inputs, rows, sets } ==> table(w, p, at) == (match tables(
            w,
            inputs,
            at,
        ) {
            Err(Stop::Row) if rows is Any => match arguments(w, call.args, at.part(9)) {
                Err(stop) => Err(stop),
                Ok(_) => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
            Ok(found) => answered(w, call, found, rows, sets, at.part(9)),
        }),
{
    reveal(table);
    reveal(tables);
    reveal(answered);
}

/// The table of a write is that of its input.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn write_is(w: World, p: Plan, at: Scope)
    requires
        p is Write,
    ensures
        p matches Plan::Write { input, .. } ==> table(w, p, at) == table(w, *input, at),
{
    reveal(table);
}

} // verus!
