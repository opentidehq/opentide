//! `window`: "every input row, with aggregates over its frame" (specs/mir.md,
//! "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_plan, lemma_window_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::plan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Site, Table, Tuple, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::window_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Placed, grouped_by, ordered as formal_ordered};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, agg, aggs, frame, keyed, ordering, says, table as formal_table,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, parts, windowed as formal_windowed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, over};

#[cfg(verus_keep_ghost)]
use crate::aggregates::agg_names;
use crate::aggregates::columns_of_aggs;
#[cfg(verus_keep_ghost)]
use crate::by_key::to_groups;
use crate::by_key::{grouped, how_keyed};
#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
use crate::by_order::ways;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops,
};
use crate::given::{Ended, Lacks};
use crate::grouping::{Gathered, Grouping};
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, are_rows, group_of, grouping_of, groups_of, ints_of};
use crate::keyed::map_again;
use crate::module::Plan;
use crate::ordered::{Stood, rows_ordered};
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of, to_stood};
use crate::parted;
#[cfg(verus_keep_ghost)]
use crate::parted::{all_parts, parts_stand, test_if, tests_of, to_parts};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes};
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
use crate::scope::{Here, Scope};
use crate::size::hold_line;
#[cfg(verus_keep_ghost)]
use crate::some_groups::plain_of;
use crate::standing::Way;
use crate::table::{Line, lay};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of, paired};
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{
    aggregate_of, aggregates_of, frame_of, keyed_of, module_of, names_of, ordering_of, plan_of,
};
use crate::windowed::nth_value;
#[cfg(verus_keep_ghost)]
use crate::windowed::window_value;

verus! {

/// The names of a `window`'s columns.
pub open(crate) spec fn window_names(p: Plan) -> Seq<opentide_semantics::value::Text> {
    match p {
        Plan::Window { aggs, .. } => agg_names(aggs@),
        _ => Seq::empty(),
    }
}

/// What the aggregate with this number gives row `i` of a part.
#[verifier::opaque]
pub open(crate) spec fn of_window(p: Plan, table: Table, part: Seq<Placed>, i: int) -> Family<
    Means,
> {
    |f: World, s: Sees|
        |a: int|
            match p {
                Plan::Window { aggs, .. } => window_value(
                    f,
                    aggs@[a],
                    p,
                    table,
                    part,
                    i,
                    s.part(1).site,
                    s.part(3).part(part[i].row as nat),
                ),
                _ => arbitrary(),
            }
}

/// Row `i` of a part with its columns.
pub open(crate) spec fn of_part(p: Plan, table: Table, part: Seq<Placed>) -> Family<Table> {
    |f: World, s: Sees|
        |i: int|
            match each(window_names(p).len(), of_window(p, table, part, i)(f, s)) {
                Err(stop) => Err(stop),
                Ok(values) => Ok(
                    seq![
                        Tuple {
                            row: over(table[part[i].row].row, paired(window_names(p), values)),
                            ..table[part[i].row]
                        },
                    ],
                ),
            }
}

/// The rows of a part.
pub open(crate) spec fn of_parts(p: Plan, table: Table, parts: Seq<Seq<Placed>>) -> Family<Table> {
    |f: World, s: Sees| |k: int| each_row(parts[k].len(), of_part(p, table, parts[k])(f, s))
}

/// The rows of a partition.
pub open(crate) spec fn of_groups(p: Plan, table: Table, groups: Seq<Group>) -> Family<Table> {
    |f: World, s: Sees| |g: int| partition(f, p, table, groups[g].rows, s)
}

/// The rows of a partition, in order.
pub open(crate) spec fn partition(f: World, p: Plan, table: Table, rows: Seq<int>, s: Sees) -> Fate<
    Table,
> {
    match p {
        Plan::Window { order, .. } => match formal_ordered(
            f.env,
            ordering(f, ordering_of(order)),
            table,
            rows,
            s.part(1),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => match parts(
                table,
                rows,
                says(f, tests_of(p).0),
                says(f, tests_of(p).1),
                s.part(2),
            ) {
                Err(stop) => Err(stop),
                Ok(parts) => each_row(parts.len(), of_parts(p, table, parts)(f, s)),
            },
        },
        _ => arbitrary(),
    }
}

/// The rows that stand alone: their aggregates are missing.
pub open(crate) spec fn lonely(p: Plan, table: Table, alone: Seq<int>) -> Table {
    alone.map_values(
        |i: int|
            Tuple {
                row: over(
                    table[i].row,
                    paired(
                        window_names(p),
                        Seq::new(window_names(p).len(), |a: int| Means::Missing),
                    ),
                ),
                ..table[i]
            },
    )
}

/// `window`.
pub open(crate) spec fn window_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Window { partition, order, frame: of, aggs: all, .. } => nodes::window(
                    f.env,
                    rows,
                    keyed(f, keyed_of(partition)),
                    ordering(f, ordering_of(order)),
                    frame(f, frame_of(of)),
                    says(f, tests_of(p).0),
                    says(f, tests_of(p).1),
                    aggs(f, aggregates_of(all)),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_window_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Window { input, .. } ==> is_node(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            window_node(p),
        ),
{
    if let Plan::Window { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => window_node(p)(rows)(f, s),
        } by {
            window_is(f, plan_of(p), s);
        }
    }
}

/// The aggregates of a `window`, one by one.
proof fn lemma_aggs(f: World, p: Plan)
    ensures
        p matches Plan::Window { aggs: all, .. } ==> {
            let own = aggs(f, aggregates_of(all));
            own.len() == window_names(p).len() && forall|a: int|
                0 <= a < own.len() ==> (#[trigger] own[a]) == agg(f, aggregate_of(all@[a]))
                    && own[a].agg.name == window_names(p)[a]
        },
{
    reveal(aggs);
    reveal(agg);
}

/// What the definition gives row `i` of a part.
spec fn direct_row(
    f: World,
    all: Seq<AggregateOf>,
    of: nodes::FrameOf,
    order: Seq<opentide_semantics::keys::By>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    s: Sees,
) -> Fate<Table> {
    match each(
        all.len(),
        |a: int|
            formal_windowed(
                f.env,
                all[a],
                of,
                order,
                table,
                part,
                i,
                s.part(1).site,
                s.part(3).part(part[i].row as nat),
            ),
    ) {
        Err(stop) => Err(stop),
        Ok(values) => {
            let t = table[part[i].row];
            Ok(
                seq![
                    Tuple {
                        row: over(
                            t.row,
                            Seq::new(all.len(), |a: int| (all[a].agg.name, values[a])),
                        ),
                        ..t
                    },
                ],
            )
        },
    }
}

/// That is its row.
#[verifier::spinoff_prover]
proof fn lemma_direct_row(f: World, p: Plan, table: Table, part: Seq<Placed>, i: int, s: Sees)
    ensures
        p matches Plan::Window { order, frame: of, aggs: all, .. } ==> direct_row(
            f,
            aggs(f, aggregates_of(all)),
            frame(f, frame_of(of)),
            ordering(f, ordering_of(order)),
            table,
            part,
            i,
            s,
        ) == of_part(p, table, part)(f, s)(i),
{
    reveal(of_window);
    broadcast use each_same;

    if let Plan::Window { order, frame: of, aggs: all, .. } = p {
        lemma_aggs(f, p);
        let own = aggs(f, aggregates_of(all));
        assert forall|values: Seq<Means>|
            Seq::new(own.len(), |a: int| (own[a].agg.name, values[a])) == #[trigger] paired(
                window_names(p),
                values,
            ) by {
            assert(Seq::new(own.len(), |a: int| (own[a].agg.name, values[a])) =~= paired(
                window_names(p),
                values,
            ));
        }
        let theirs = |a: int|
            formal_windowed(
                f.env,
                own[a],
                frame(f, frame_of(of)),
                ordering(f, ordering_of(order)),
                table,
                part,
                i,
                s.part(1).site,
                s.part(3).part(part[i].row as nat),
            );
        let ours = of_window(p, table, part, i)(f, s);
        assert forall|a: int| 0 <= a < own.len() implies #[trigger] theirs(a) == ours(a) by {}
        assert(each(own.len(), theirs) == each(own.len(), ours));
    }
}

/// The rows of a partition, as the definition has them.
#[verifier::spinoff_prover]
proof fn lemma_partition(f: World, p: Plan, table: Table, rows: Seq<int>, s: Sees)
    ensures
        p matches Plan::Window { order, frame: of, aggs: all, .. } ==> {
            let (own, of, by) = (
                aggs(f, aggregates_of(all)),
                frame(f, frame_of(of)),
                ordering(f, ordering_of(order)),
            );
            (match formal_ordered(f.env, by, table, rows, s.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => match parts(
                    table,
                    rows,
                    says(f, tests_of(p).0),
                    says(f, tests_of(p).1),
                    s.part(2),
                ) {
                    Err(stop) => Err(stop),
                    Ok(parts) => each_row(
                        parts.len(),
                        |k: int|
                            each_row(
                                parts[k].len(),
                                |i: int|
                                    match each(
                                        own.len(),
                                        |a: int|
                                            formal_windowed(
                                                f.env,
                                                own[a],
                                                of,
                                                by,
                                                table,
                                                parts[k],
                                                i,
                                                s.part(1).site,
                                                s.part(3).part(parts[k][i].row as nat),
                                            ),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(values) => {
                                            let t = table[parts[k][i].row];
                                            Ok(
                                                seq![
                                                    Tuple {
                                                        row: over(
                                                            t.row,
                                                            Seq::new(
                                                                own.len(),
                                                                |a: int|
                                                                    (own[a].agg.name, values[a]),
                                                            ),
                                                        ),
                                                        ..t
                                                    },
                                                ],
                                            )
                                        },
                                    },
                            ),
                    ),
                },
            }) == partition(f, p, table, rows, s)
        },
{
    broadcast use each_row_same;

    if let Plan::Window { order, frame: of, aggs: all, .. } = p {
        let (own, of, by) = (
            aggs(f, aggregates_of(all)),
            frame(f, frame_of(of)),
            ordering(f, ordering_of(order)),
        );
        assert forall|part: Seq<Placed>| #[trigger]
            each_row(part.len(), of_part(p, table, part)(f, s)) == each_row(
                part.len(),
                |i: int|
                    match each(
                        own.len(),
                        |a: int|
                            formal_windowed(
                                f.env,
                                own[a],
                                of,
                                by,
                                table,
                                part,
                                i,
                                s.part(1).site,
                                s.part(3).part(part[i].row as nat),
                            ),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(values) => {
                            let t = table[part[i].row];
                            Ok(
                                seq![
                                    Tuple {
                                        row: over(
                                            t.row,
                                            Seq::new(
                                                own.len(),
                                                |a: int| (own[a].agg.name, values[a]),
                                            ),
                                        ),
                                        ..t
                                    },
                                ],
                            )
                        },
                    },
            ) by {
            let theirs = |i: int|
                match each(
                    own.len(),
                    |a: int|
                        formal_windowed(
                            f.env,
                            own[a],
                            of,
                            by,
                            table,
                            part,
                            i,
                            s.part(1).site,
                            s.part(3).part(part[i].row as nat),
                        ),
                ) {
                    Err(stop) => Err(stop),
                    Ok(values) => {
                        let t = table[part[i].row];
                        Ok(
                            seq![
                                Tuple {
                                    row: over(
                                        t.row,
                                        Seq::new(own.len(), |a: int| (own[a].agg.name, values[a])),
                                    ),
                                    ..t
                                },
                            ],
                        )
                    },
                };
            assert forall|i: int| 0 <= i < part.len() implies #[trigger] theirs(i) == of_part(
                p,
                table,
                part,
            )(f, s)(i) by {
                lemma_direct_row(f, p, table, part, i, s);
            }
        }
    }
}

/// `window`, partition by partition.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_window(f: World, p: Plan, table: Table, s0: Sees)
    ensures
        p matches Plan::Window { partition, .. } ==> window_node(p)(table)(f, s0)
            == match grouped_by(
            keyed(f, keyed_of(partition)),
            table,
            s0.part(9).part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => match each_row(
                found.groups.len(),
                of_groups(p, table, found.groups)(f, s0.part(9)),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(lonely(p, table, found.alone) + rows),
            },
        },
{
    reveal(nodes::window);
    broadcast use each_row_same;

    if let Plan::Window { partition: by_key, order, frame: of, aggs: all, .. } = p {
        let s = s0.part(9);
        let (own, of, by) = (
            aggs(f, aggregates_of(all)),
            frame(f, frame_of(of)),
            ordering(f, ordering_of(order)),
        );
        lemma_aggs(f, p);
        if let Ok(found) = grouped_by(keyed(f, keyed_of(by_key)), table, s.part(0), table.len()) {
            let missing = own.map_values(|a: AggregateOf| (a.agg.name, Means::Missing));
            assert(missing =~= paired(
                window_names(p),
                Seq::new(window_names(p).len(), |a: int| Means::Missing),
            ));
            assert(found.alone.map_values(
                |i: int| Tuple { row: over(table[i].row, missing), ..table[i] },
            ) =~= lonely(p, table, found.alone));
            let theirs = |g: int|
                match formal_ordered(f.env, by, table, found.groups[g].rows, s.part(1)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => match parts(
                        table,
                        rows,
                        says(f, tests_of(p).0),
                        says(f, tests_of(p).1),
                        s.part(2),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(parts) => each_row(
                            parts.len(),
                            |k: int|
                                each_row(
                                    parts[k].len(),
                                    |i: int|
                                        match each(
                                            own.len(),
                                            |a: int|
                                                formal_windowed(
                                                    f.env,
                                                    own[a],
                                                    of,
                                                    by,
                                                    table,
                                                    parts[k],
                                                    i,
                                                    s.part(1).site,
                                                    s.part(3).part(parts[k][i].row as nat),
                                                ),
                                        ) {
                                            Err(stop) => Err(stop),
                                            Ok(values) => {
                                                let t = table[parts[k][i].row];
                                                Ok(
                                                    seq![
                                                        Tuple {
                                                            row: over(
                                                                t.row,
                                                                Seq::new(
                                                                    own.len(),
                                                                    |a: int|
                                                                        (
                                                                            own[a].agg.name,
                                                                            values[a],
                                                                        ),
                                                                ),
                                                            ),
                                                            ..t
                                                        },
                                                    ],
                                                )
                                            },
                                        },
                                ),
                        ),
                    },
                };
            let ours = of_groups(p, table, found.groups)(f, s);
            assert forall|g: int| 0 <= g < found.groups.len() implies #[trigger] theirs(g) == ours(
                g,
            ) by {
                lemma_partition(f, p, table, found.groups[g].rows, s);
            }
            assert(each_row(found.groups.len(), theirs) == each_row(found.groups.len(), ours));
        }
    }
}

} // verus!

verus! {

/// What an aggregate gives a row, at the row's own site.
proof fn lemma_nth(
    w: Here,
    at: Scope,
    p: Plan,
    table: Table,
    part: Seq<Placed>,
    i: int,
    k: int,
    r: Result<Means, Ended>,
)
    requires
        p matches Plan::Window { aggs, .. } && forall|f: World, s: Sees, turn: Site|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                #[trigger] window_value(f, aggs@[k], p, table, part, i, turn, s),
            ),
    ensures
        gives(w, at, of_window(p, table, part, i), k, r),
{
    reveal(of_window);
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        r,
        #[trigger] of_window(p, table, part, i)(f, s)(k),
    ) by {
        let own = s.part(3).part(part[i].row as nat);
        assert(is_here(w, at, f, own));
        let turn = s.part(1).site;
        let one = match p {
            Plan::Window { aggs, .. } => aggs@[k],
            _ => arbitrary(),
        };
        assert(agrees(w, r, window_value(f, one, p, table, part, i, turn, own)));
    }
}

} // verus!

verus! {

/// Whether these are the ways of a `window`'s order.
#[verifier::opaque]
pub open(crate) spec fn runs_by(w: Here, p: Plan, ways: Seq<Way>) -> bool {
    p matches Plan::Window { order, .. } && all_run(w, ordering_of(order), ways)
}

} // verus!

/// What the aggregate with this number gives a row of a part.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        runs_by(*w, *p, ways@),
        nth < window_names(*p).len(),
        i < part@.len(),
        all_stand(part@, table@.len() as int, ways@.len()),
    ensures
        gives(
            *w,
            at,
            of_window(*p, lines_of(table@), all_stood(part@), i as int),
            nth as int,
            to_value(r),
        ),
    decreases w.left, *p, 5nat,
)]
fn value_here(
    w: &Here<'_>,
    p: &Plan,
    nth: usize,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    (part, i): (&Vec<Stood>, usize),
    at: Scope<'_>,
) -> Result<Value, Ended> {
    proof! { reveal(runs_by); }
    let made = nth_value(w, p, nth, ways, table, (part, i), at);
    proof! {
        lemma_nth(
            *w,
            at,
            *p,
            lines_of(table@),
            all_stood(part@),
            i as int,
            nth as int,
            to_value(made),
        );
    }
    made
}

/// What the aggregates of a `window` give a row of a part.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        runs_by(*w, *p, ways@),
        many == window_names(*p).len(),
        here.1 < here.0@.len(),
        all_stand(here.0@, table@.len() as int, ways@.len()),
    ensures
        all_give(
            *w,
            at,
            of_window(*p, lines_of(table@), all_stood(here.0@), here.1 as int),
            window_names(*p).len(),
            to_values(r),
        ),
        r matches Ok(r) ==> r@.len() == window_names(*p).len(),
    decreases w.left, *p, 6nat,
)]
fn row_values(
    w: &Here<'_>,
    p: &Plan,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    here: (&Vec<Stood>, usize),
    many: usize,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(many);
    let mut gone = false;
    let mut k: usize = 0;
    proof_decl! {
        let ghost each_one = of_window(*p, lines_of(table@), all_stood(here.0@), here.1 as int);
    }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            k <= many,
            !gone ==> out@.len() == k,
            here.1 < here.0@.len(),
            all_stand(here.0@, table@.len() as int, ways@.len()),
            runs_by(*w, *p, ways@),
            many == window_names(*p).len(),
            each_one == of_window(*p, lines_of(table@), all_stood(here.0@), here.1 as int),
            all_give(*w, at, each_one, k as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases many - k,
    ))]
    while k < many {
        let made = value_here(w, p, k, ways, table, here, at);
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, k as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, k as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, k as nat, many as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why);
                }
                return Err(why);
            }
        }
        k += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// A row of a part with its columns.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, .. } && all_run(*w, ordering_of(*order), ways@),
        i < part@.len(),
        all_stand(part@, table@.len() as int, ways@.len()),
        names_of(*names) == window_names(*p),
    ensures
        gives(
            *w,
            at,
            of_part(*p, lines_of(table@), all_stood(part@)),
            i as int,
            to_table(r),
        ),
    decreases w.left, *p, 7nat,
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn one_row(
    w: &Here<'_>,
    p: &Plan,
    (ways, names): (&Vec<Way>, &Vec<String>),
    table: &Vec<Line>,
    (part, i): (&Vec<Stood>, usize),
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    // Each aggregate finds the frame, and reads the number of each row of it.
    w.budget
        .spend((part.len() as u64 / 512 + 1).saturating_mul(names.len() as u64))?;
    proof! {
        reveal(runs_by);
        assert(names_of(*names).len() == names@.len());
    }
    let found = row_values(w, p, ways, table, (part, i), names.len(), at);
    proof_decl! {
        let ghost given = to_values(found);
        let ghost lines = lines_of(table@);
        let ghost stand = all_stood(part@);
        let ghost n = part@[i as int].row as int;
    }
    proof! {
        assert(stand[i as int] == stood_of(part@[i as int]));
        assert(lines[n] == line_of(table@[n]));
        assert(names_of(*names).len() == names@.len());
    }
    let r = match found {
        Err(why) => Err(why),
        Ok(values) => {
            let line = &table[part[i].row];
            hold_line(w.budget, line, 1)?;
            let mut row = map_again(&line.row);
            lay(&mut row, names, &values);
            let mut out: Vec<Line> = Vec::new();
            out.push(Line::new(row, line.behind.again()));
            proof! { assert(lines_of(out@) =~= seq![line_of(out@[0])]); }
            Ok(out)
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] of_part(*p, lines, stand)(f, s)(i as int),
        ) by {
            assert(agrees(
                *w,
                given,
                each(window_names(*p).len(), of_window(*p, lines, stand, i as int)(f, s)),
            ));
        }
    }
    r
}

/// The rows of a part.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        all_stand(part@, table@.len() as int, how.0@.len()),
        names_of(*how.1) == window_names(*p),
    ensures
        rows_give(
            *w,
            at,
            of_part(*p, lines_of(table@), all_stood(part@)),
            part@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 8nat,
)]
fn part_rows(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Vec<String>),
    table: &Vec<Line>,
    part: &Vec<Stood>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_part(*p, lines_of(table@), all_stood(part@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= part@.len(),
            *p matches Plan::Window { order, .. } && all_run(*w, ordering_of(order), how.0@),
            all_stand(part@, table@.len() as int, how.0@.len()),
            names_of(*how.1) == window_names(*p),
            each_one == of_part(*p, lines_of(table@), all_stood(part@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases part@.len() - i,
    ))]
    while i < part.len() {
        let made = one_row(w, p, how, table, (part, i), at);
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(part@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The rows of some parts.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        parts_stand(parts@, table@.len() as int, how.0@.len()),
        names_of(*how.1) == window_names(*p),
    ensures
        rows_give(
            *w,
            at,
            of_parts(*p, lines_of(table@), all_parts(parts@)),
            parts@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 9nat,
)]
fn parts_rows(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Vec<String>),
    table: &Vec<Line>,
    parts: &Vec<Vec<Stood>>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_parts(*p, lines_of(table@), all_parts(parts@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= parts@.len(),
            *p matches Plan::Window { order, .. } && all_run(*w, ordering_of(order), how.0@),
            parts_stand(parts@, table@.len() as int, how.0@.len()),
            names_of(*how.1) == window_names(*p),
            each_one == of_parts(*p, lines_of(table@), all_parts(parts@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let made = part_rows(w, p, how, table, &parts[i], at);
        proof! {
            let part = all_stood(parts@[i as int]@);
            assert(all_parts(parts@)[i as int] == part);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(agrees(
                    *w,
                    to_table(made),
                    each_row(part.len(), of_part(*p, lines_of(table@), part)(f, s)),
                ));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(parts@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The rows of a partition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        are_rows(rows@, table@.len() as int),
        names_of(*how.1) == window_names(*p),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] partition(f, *p, lines_of(table@), ints_of(rows@), s),
        ),
    decreases w.left, *p, 10nat,
)]
fn partition_rows(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Vec<String>),
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Window { order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_window_opens(*w, *p);
    }
    let found = rows_ordered(w, order, how.0, table, rows, at);
    proof_decl! {
        let ghost given = to_stood(found);
        let ghost lines = lines_of(table@);
        let ghost of = ints_of(rows@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_ordered(f.env, ordering(f, ordering_of(*order)), lines, of, s.part(1)),
        ) by {
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    let found = found?;
    proof_with! { Ghost(how.0@.len()) }
    let fallen = parted::fallen(w, p, table, &found, at);
    proof_decl! { let ghost then = to_parts(fallen); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            parts(
                lines,
                all_stood(found@),
                says(f, tests_of(*p).0),
                says(f, tests_of(*p).1),
                s.part(2),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(2)));
        }
    }
    let fallen = fallen?;
    let r = parts_rows(w, p, how, table, &fallen, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] partition(f, *p, lines, of, s),
        ) by {
            assert(agrees(
                *w,
                to_table(r),
                each_row(fallen@.len(), of_parts(*p, lines, all_parts(fallen@))(f, s)),
            ));
        }
    }
    r
}

/// The rows of every partition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        all_within(groups@, table@.len() as int),
        names_of(*how.1) == window_names(*p),
    ensures
        rows_give(
            *w,
            at,
            of_groups(*p, lines_of(table@), plain_of(groups@)),
            groups@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 11nat,
)]
fn all_partitions(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Vec<String>),
    table: &Vec<Line>,
    groups: &Vec<Gathered>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_groups(*p, lines_of(table@), plain_of(groups@)); }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= groups@.len(),
            *p matches Plan::Window { order, .. } && all_run(*w, ordering_of(order), how.0@),
            all_within(groups@, table@.len() as int),
            names_of(*how.1) == window_names(*p),
            each_one == of_groups(*p, lines_of(table@), plain_of(groups@)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases groups@.len() - i,
    ))]
    while i < groups.len() {
        let made = partition_rows(w, p, how, table, &groups[i].rows, at);
        proof! {
            assert(plain_of(groups@)[i as int] == group_of(groups@[i as int]));
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(groups@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The groups in the order the definition has them: the last one first.
#[verus_spec(r =>
    ensures
        plain_of(r@) == groups_of(groups@),
        forall|n: int| all_within(groups@, n) ==> #[trigger] all_within(r@, n),
)]
pub(crate) fn last_first(groups: Vec<Gathered>) -> Vec<Gathered> {
    let mut groups = groups;
    let mut out: Vec<Gathered> = Vec::with_capacity(groups.len());
    proof_decl! { let ghost all = groups@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            groups@.len() <= all.len(),
            groups@ == all.take(groups@.len() as int),
            out@.len() == all.len() - groups@.len(),
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == all[all.len() - 1 - k],
        ensures
            groups@.len() == 0,
        decreases groups@.len(),
    ))]
    while let Some(last) = groups.pop() {
        out.push(last);
        proof! { assert(groups@ =~= all.take(groups@.len() as int)); }
    }
    proof! { assert(plain_of(out@) =~= groups_of(all)); }
    out
}

/// As many missing values as there are names.
#[verus_spec(r =>
    ensures
        values_of(r) == Seq::new(n as nat, |a: int| Means::Missing),
        r@.len() == n,
)]
fn nothing(n: usize) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= n,
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]) is Missing,
        decreases n - out@.len(),
    ))]
    while out.len() < n {
        out.push(Value::Missing);
    }
    proof! { assert(values_of(out) =~= Seq::new(n as nat, |a: int| Means::Missing)); }
    out
}

/// The rows that stand alone, their aggregates missing.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(p): Ghost<Plan>,
    requires
        are_rows(alone@, table@.len() as int),
        names_of(*names) == window_names(p),
    ensures
        lines_of(r@) == lonely(p, lines_of(table@), ints_of(alone@)),
)]
fn lonely_rows(names: &Vec<String>, table: &Vec<Line>, alone: &Vec<usize>) -> Vec<Line> {
    let values = nothing(names.len());
    let mut out: Vec<Line> = Vec::with_capacity(alone.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = lonely(p, lines_of(table@), ints_of(alone@)); }
    proof! { assert(names_of(*names).len() == names@.len()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= alone@.len(),
            out@.len() == i,
            are_rows(alone@, table@.len() as int),
            names_of(*names) == window_names(p),
            names@.len() == window_names(p).len(),
            values@.len() == names@.len(),
            values_of(values) == Seq::new(names@.len(), |a: int| Means::Missing),
            all == lonely(p, lines_of(table@), ints_of(alone@)),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == all[k],
        decreases alone@.len() - i,
    ))]
    while i < alone.len() {
        let line = &table[alone[i]];
        let mut row = map_again(&line.row);
        lay(&mut row, names, &values);
        proof! {
            assert(lines_of(table@)[alone@[i as int] as int] == line_of(
                table@[alone@[i as int] as int],
            ));
            assert(ints_of(alone@)[i as int] == alone@[i as int]);
        }
        out.push(Line::new(row, line.behind.again()));
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= all); }
    out
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Window,
    ensures
        makes(*w, at, window_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 12nat,
)]
fn window_made(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Window {
        partition,
        order,
        aggs,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_window_opens(*w, *p);
    }
    let how = how_keyed(w, partition)?;
    let ways = ways(w, order)?;
    let names = columns_of_aggs(aggs);
    let found = grouped(w, partition, how, rows, at);
    proof_decl! {
        let ghost given = to_groups(found);
        let ghost table = lines_of(rows@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            grouped_by(keyed(f, keyed_of(*partition)), table, s.part(9).part(0), table.len()),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
        }
    }
    let found = match found {
        Ok(found) => found,
        Err(why) => {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    Err(why),
                    #[trigger] window_node(*p)(table)(f, s),
                ) by {
                    lemma_window(f, *p, table, s);
                }
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost parted = grouping_of(found); }
    let Grouping { groups, alone, .. } = found;
    let groups = last_first(groups);
    let r = all_partitions(w, p, (&ways, &names), rows, &groups, at);
    proof_decl! { let ghost then = to_table(r); }
    proof! {
        assert(plain_of(groups@).len() == groups@.len());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            each_row(groups@.len(), of_groups(*p, table, parted.groups)(f, s.part(9))),
        ) by {
            assert(is_here(*w, at, f, s.part(9)));
        }
    }
    let r = match r {
        Err(why) => Err(why),
        Ok(mut more) => {
            proof_with! { Ghost(*p) }
            let mut out = lonely_rows(&names, rows, &alone);
            proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
            out.append(&mut more);
            Ok(out)
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] window_node(*p)(table)(f, s),
        ) by {
            lemma_window(f, *p, table, s);
        }
    }
    r
}

/// "Every input row, with aggregates over its frame."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Window,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 13nat,
)]
pub(crate) fn window(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Window { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_window_node(*w, at, *p);
    }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**input), window_node(*p), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = window_made(w, p, &rows, at);
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**input), window_node(*p), Ok(rows), r);
    }
    r
}
