//! `scan`: "for each partition, rows in `order` update a state that starts at
//! `state`" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{saying, scan_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, grouped_by, ordered as formal_ordered, set as formal_set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed, moves, ordering, sets, table as formal_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, partitions, scanned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;

#[cfg(verus_keep_ghost)]
use crate::by_key::to_groups;
use crate::by_key::{grouped, how_keyed};
#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
use crate::by_order::ways;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
#[cfg(verus_keep_ghost)]
use crate::given::lemma_open_both;
use crate::given::{Ended, Lacks, Row};
use crate::grouping::Gathered;
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, are_rows, grouping_of, ints_of};
use crate::module::Plan;
use crate::ordered::rows_ordered;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stood, to_stood};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, after_dropped, is_beside, is_table, lemma_beside, makes};
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::session::rows_of_each;
use crate::some_groups::all_groups;
#[cfg(verus_keep_ghost)]
use crate::some_groups::{every_group, plain_of};
use crate::standing::Way;
use crate::stirred;
#[cfg(verus_keep_ghost)]
use crate::stirred::{moves_of, put_out, to_row};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{columns_of, keyed_of, module_of, ordering_of, plan_of};

verus! {

/// The rows output for a partition.
spec fn scanned_in(f: World, p: Plan, table: Table, rows: Seq<int>, state: Record, s: Sees) -> Fate<
    Table,
> {
    match p {
        Plan::Scan { order, .. } => match formal_ordered(
            f.env,
            ordering(f, ordering_of(order)),
            table,
            rows,
            s.part(2),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => put_out(f, moves_of(p), table, rows, state, s.part(3)),
        },
        _ => arbitrary(),
    }
}

/// Those of the partition with this number.
spec fn of_scanned(p: Plan, table: Table, of: Seq<Seq<int>>, state: Record) -> Family<Table> {
    |f: World, s: Sees| |g: int| scanned_in(f, p, table, of[g], state, s)
}

/// What stands beside the input of a `scan`: the state it begins with.
spec fn scan_beside(p: Plan) -> spec_fn(World, Sees) -> Fate<Record> {
    |f: World, s: Sees|
        match p {
            Plan::Scan { state, .. } => formal_set(
                Seq::empty(),
                sets(f, columns_of(state)),
                s.part(9).part(1),
            ),
            _ => arbitrary(),
        }
}

/// `scan`.
spec fn scan_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Scan { partition, order, state, .. } => nodes::scan(
                    f.env,
                    rows,
                    keyed(f, keyed_of(partition)),
                    ordering(f, ordering_of(order)),
                    sets(f, columns_of(state)),
                    moves(f, moves_of(p).steps),
                    saying(f, moves_of(p).emit),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_scan_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Scan { input, .. } ==> is_beside(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            scan_beside(p),
            scan_node(p),
        ),
{
    if let Plan::Scan { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(Stop::Row) => after_dropped(scan_beside(p)(f, s)),
            Err(stop) => Err(stop),
            Ok(rows) => scan_node(p)(rows)(f, s),
        } by {
            scan_is(f, plan_of(p), s);
        }
    }
}

/// Its rows, partition by partition.
#[verifier::spinoff_prover]
proof fn lemma_scan(f: World, p: Plan, table: Table, s0: Sees)
    ensures
        p matches Plan::Scan { partition, state, .. } ==> scan_node(p)(table)(f, s0)
            == match grouped_by(
            keyed(f, keyed_of(partition)),
            table,
            s0.part(9).part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => match formal_set(
                Seq::empty(),
                sets(f, columns_of(state)),
                s0.part(9).part(1),
            ) {
                Err(stop) => Err(stop),
                Ok(state) => each_row(
                    every_group(found).len(),
                    of_scanned(p, table, rows_of_each(every_group(found)), state)(f, s0.part(9)),
                ),
            },
        },
{
    reveal(nodes::scan);
    broadcast use each_row_same;

    if let Plan::Scan { partition, order, state, .. } = p {
        let s = s0.part(9);
        let e = f.env;
        let by = ordering(f, ordering_of(order));
        let steps = moves(f, moves_of(p).steps);
        let emit = saying(f, moves_of(p).emit);
        if let Ok(found) = grouped_by(
            keyed(f, keyed_of(partition)),
            table,
            s.part(0),
            table.len(),
        ) {
            if let Ok(state) = formal_set(Seq::empty(), sets(f, columns_of(state)), s.part(1)) {
                let of = partitions(found);
                assert(of =~= rows_of_each(every_group(found)));
                let theirs = |p: int|
                    match formal_ordered(e, by, table, of[p], s.part(2)) {
                        Err(stop) => Err(stop),
                        Ok(rows) => match scanned(table, rows, state, steps, emit, s.part(3)) {
                            Err(stop) => Err(stop),
                            Ok((_, _, out)) => Ok(out),
                        },
                    };
                let ours = of_scanned(p, table, of, state)(f, s);
                assert forall|g: int| 0 <= g < of.len() implies #[trigger] theirs(g) == ours(
                    g,
                ) by {}
                assert(each_row(of.len(), theirs) == each_row(of.len(), ours));
            }
        }
    }
}

} // verus!

/// The rows output for a partition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Scan { order, .. } && all_run(*w, ordering_of(*order), ways@),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] scanned_in(
                f,
                *p,
                lines_of(table@),
                ints_of(rows@),
                record_of(*state),
                s,
            ),
        ),
    decreases w.left, *p, 4nat,
)]
fn of_partition(
    w: &Here<'_>,
    p: &Plan,
    (ways, state): (&Vec<Way>, &Row),
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Scan { order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let found = rows_ordered(w, order, ways, table, rows, at);
    proof_decl! {
        let ghost given = to_stood(found);
        let ghost lines = lines_of(table@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_ordered(
                f.env,
                ordering(f, ordering_of(*order)),
                lines,
                ints_of(rows@),
                s.part(2),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(2)));
        }
    }
    let found = found?;
    proof_with! { Ghost(ways@.len()) }
    let r = stirred::scan_rows(w, p, table, &found, state, at);
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            put_out(f, moves_of(*p), lines, all_stood(found@), record_of(*state), s.part(3)),
        ) by {
            assert(is_here(*w, at, f, s.part(3)));
        }
    }
    r
}

/// The rows output for every partition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Scan { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        all_within(groups@, table@.len() as int),
    ensures
        rows_give(
            *w,
            at,
            of_scanned(
                *p,
                lines_of(table@),
                rows_of_each(plain_of(groups@)),
                record_of(*how.1),
            ),
            groups@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 5nat,
)]
fn of_partitions(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Row),
    table: &Vec<Line>,
    groups: &Vec<Gathered>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = rows_of_each(plain_of(groups@));
        let ghost each_one = of_scanned(*p, lines_of(table@), of, record_of(*how.1));
        let ghost n = groups@.len();
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= groups@.len(),
            n == groups@.len(),
            *p matches Plan::Scan { order, .. } && all_run(*w, ordering_of(order), how.0@),
            all_within(groups@, table@.len() as int),
            of == rows_of_each(plain_of(groups@)),
            each_one == of_scanned(*p, lines_of(table@), of, record_of(*how.1)),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases groups@.len() - i,
    ))]
    while i < groups.len() {
        let made = of_partition(w, p, how, table, &groups[i].rows, at);
        proof! {
            assert(of[i as int] == ints_of(groups@[i as int].rows@));
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(n) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// Why a `scan` whose input drops the row ends.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            Err::<Table, Ended>(r),
            #[trigger] after_dropped(scan_beside(*p)(f, s)),
        ),
    decreases w.left, *p, 5nat,
)]
fn scan_dropped(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Ended {
    let Plan::Scan { state, .. } = p else {
        return Ended::Lacks(Lacks::Module);
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let empty: Row = Vec::new();
    let start = stirred::row_set(w, &empty, state, at);
    proof_decl! { let ghost first = to_row(start); }
    proof! {
        assert(record_of(empty) =~= Seq::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            first,
            scan_beside(*p)(f, s),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(1)));
        }
    }
    match start {
        Ok(_) => Ended::Row,
        Err(why) => why,
    }
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        makes(*w, at, scan_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 6nat,
)]
fn scan_made(w: &Here<'_>, p: &Plan, rows: &Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Scan {
        partition,
        order,
        state,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let how = how_keyed(w, partition)?;
    let ways = ways(w, order)?;
    let found = grouped(w, partition, how, rows, at);
    let empty: Row = Vec::new();
    let start = stirred::row_set(w, &empty, state, at);
    proof_decl! {
        let ghost given = to_groups(found);
        let ghost first = to_row(start);
        let ghost table = lines_of(rows@);
    }
    proof! {
        assert(record_of(empty) =~= Seq::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            grouped_by(keyed(f, keyed_of(*partition)), table, s.part(9).part(0), table.len()),
        ) && agrees(
            *w,
            first,
            formal_set(Seq::empty(), sets(f, columns_of(*state)), s.part(9).part(1)),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
            assert(is_here(*w, at, f, s.part(9).part(1)));
        }
    }
    let (found, start) = match (found, start) {
        (Ok(found), Ok(start)) => (found, start),
        (Err(why), _) | (_, Err(why)) => {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    Err(why),
                    #[trigger] scan_node(*p)(table)(f, s),
                ) by {
                    lemma_scan(f, *p, table, s);
                }
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost parted = grouping_of(found); }
    let all = all_groups(found);
    let r = of_partitions(w, p, (&ways, &start), rows, &all, at);
    proof! {
        assert(plain_of(all@).len() == all@.len());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] scan_node(*p)(table)(f, s),
        ) by {
            assert(is_here(*w, at, f, s.part(9)));
            lemma_scan(f, *p, table, s);
            let each_one = of_scanned(
                *p, table, rows_of_each(every_group(parted)), record_of(start));
            assert(agrees(*w, to_table(r), each_row(all@.len(), each_one(f, s.part(9)))));
        }
    }
    r
}

/// "For each partition, rows in `order` update a state."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 7nat,
)]
pub(crate) fn scan(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Scan { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_scan_node(*w, at, *p); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(dropped) => {
            proof_decl! { let ghost found = Err::<Vec<Line>, Ended>(dropped); }
            let why = if matches!(dropped, Ended::Row) {
                scan_dropped(w, p, at)
            } else {
                dropped
            };
            proof! {
                lemma_beside(
                    *w, at, plan_of(*p), plan_of(**input), scan_beside(*p), scan_node(*p),
                    found, Err(why));
            }
            return Err(why);
        }
    };
    let r = scan_made(w, p, &rows, at);
    proof! {
        lemma_beside(
            *w, at, plan_of(*p), plan_of(**input), scan_beside(*p), scan_node(*p), Ok(rows), r);
    }
    r
}
