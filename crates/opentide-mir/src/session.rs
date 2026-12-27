//! `session`: "every input row with the number of its session, and in `first`
//! the `time` of the session's first row" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Fate, Scope as Sees, Site, Table, Tuple, picked, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::session_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Groups, grouped_by, ordered as formal_ordered};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed, ordering, says, table as formal_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, all_sessions, partitions};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, with};

use crate::aggregated::how_many;
#[cfg(verus_keep_ghost)]
use crate::by_key::to_groups;
use crate::by_key::{grouped, how_keyed};
#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
use crate::by_order::ways;
use crate::constant::set;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
use crate::grouping::Gathered;
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, group_of, grouping_of, ints_of};
use crate::keyed::{again, map_again};
use crate::module::Plan;
use crate::option::{amount_if, limit_if, word_if};
use crate::ordered::rows_ordered;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stood, to_stood};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes};
#[cfg(verus_keep_ghost)]
use crate::rows::to_table;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::sessions::{self, Breaks, Seated};
#[cfg(verus_keep_ghost)]
use crate::sessions::{
    all_seated, breaks_by, most_if, seat_of, seated, seats_of, sessions_of, to_seats,
};
use crate::some_groups::{all_groups, picked_groups};
#[cfg(verus_keep_ghost)]
use crate::some_groups::{every_group, plain_of};
use crate::standing::Way;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of, tag_of};
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
#[cfg(verus_keep_ghost)]
use crate::view::{keyed_of, module_of, ordering_of, plan_of};

verus! {

/// The rows of some groups.
pub open(crate) spec fn rows_of_each(of: Seq<Group>) -> Seq<Seq<int>> {
    of.map_values(|g: Group| g.rows)
}

/// The partitions in the engine's order are the groups in it.
pub(crate) proof fn lemma_shuffled(e: Env, site: Site, found: Groups)
    ensures
        shuffled(e, site, partitions(found)) == rows_of_each(shuffled(e, site, every_group(found))),
{
    let all = every_group(found);
    assert(partitions(found) =~= rows_of_each(all));
    assert(shuffled(e, site, partitions(found)) =~= rows_of_each(shuffled(e, site, all)));
}

/// The sessions of the first `n` partitions.
pub open(crate) spec fn numbered(
    f: World,
    p: Plan,
    table: Table,
    of: Seq<Seq<int>>,
    n: nat,
    s: Sees,
) -> Fate<(nat, Seq<(int, nat, Means)>)> {
    match p {
        Plan::Session { order, .. } => all_sessions(
            f.env,
            sessions_of(f, p),
            table,
            of,
            ordering(f, ordering_of(order)),
            s,
            n,
        ),
        _ => arbitrary(),
    }
}

/// Where the first partitions stop, all of them do.
proof fn lemma_numbered_stop(
    f: World,
    p: Plan,
    table: Table,
    of: Seq<Seq<int>>,
    k: nat,
    n: nat,
    s: Sees,
)
    requires
        p is Session,
        k <= n,
        numbered(f, p, table, of, k, s) is Err,
    ensures
        numbered(f, p, table, of, n, s) == numbered(f, p, table, of, k, s),
    decreases n,
{
    if k < n {
        lemma_numbered_stop(f, p, table, of, k, (n - 1) as nat, s);
    }
}

/// A row with the number of its session, and the time of its first row.
pub open(crate) spec fn told_row(
    row: Record,
    name: Text,
    first: Option<Text>,
    seat: (int, nat, Means),
) -> Record {
    let row = with(row, name, Means::Int(seat.1 as int));
    match first {
        Some(first) => with(row, first, seat.2),
        None => row,
    }
}

/// The rows of a table with their sessions.
pub open(crate) spec fn told_rows(p: Plan, table: Table, seats: Seq<(int, nat, Means)>) -> Table {
    match p {
        Plan::Session { name, first, .. } => seats.map_values(
            |r: (int, nat, Means)|
                Tuple { row: told_row(table[r.0].row, name@, tag_of(first), r), ..table[r.0] },
        ),
        _ => arbitrary(),
    }
}

/// `session`.
pub open(crate) spec fn session_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Session { partition, order, name, first, .. } => nodes::session(
                    f.env,
                    rows,
                    keyed(f, keyed_of(partition)),
                    ordering(f, ordering_of(order)),
                    sessions_of(f, p),
                    name@,
                    tag_of(first),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_session_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Session { input, .. } ==> is_node(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            session_node(p),
        ),
{
    if let Plan::Session { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => session_node(p)(rows)(f, s),
        } by {
            session_is(f, plan_of(p), s);
        }
    }
}

/// Its rows, from its sessions.
#[verifier::spinoff_prover]
proof fn lemma_session(f: World, p: Plan, table: Table, s: Sees)
    ensures
        p matches Plan::Session { partition, .. } ==> session_node(p)(table)(f, s)
            == match grouped_by(
            keyed(f, keyed_of(partition)),
            table,
            s.part(9).part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => {
                let of = rows_of_each(
                    shuffled(f.env, s.part(9).site.at(Crumb::Part(1)), every_group(found)),
                );
                match numbered(f, p, table, of, of.len(), s.part(9).part(2)) {
                    Err(stop) => Err(stop),
                    Ok((_, rows)) => Ok(told_rows(p, table, rows)),
                }
            },
        },
{
    reveal(nodes::session);
    if let Plan::Session { partition, order, name, first, .. } = p {
        if let Ok(found) = grouped_by(
            keyed(f, keyed_of(partition)),
            table,
            s.part(9).part(0),
            table.len(),
        ) {
            let site = s.part(9).site.at(Crumb::Part(1));
            lemma_shuffled(f.env, site, found);
            let of = shuffled(f.env, site, partitions(found));
            if let Ok((_, rows)) = numbered(f, p, table, of, of.len(), s.part(9).part(2)) {
                assert(session_node(p)(table)(f, s)->Ok_0 =~= told_rows(p, table, rows));
            }
        }
    }
}

} // verus!

/// The sessions of a partition, counted from those before it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Session { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        breaks_by(*w, *p, *how.1),
        crate::grouping::are_rows(rows@, table@.len() as int),
    ensures
        p matches Plan::Session { order, .. } ==> forall|f: World, s: Sees| #[trigger]
            is_here(*w, at, f, s) ==> agrees(
            *w,
            to_seats(r),
            match formal_ordered(
                f.env,
                ordering(f, ordering_of(*order)),
                lines_of(table@),
                ints_of(rows@),
                s.part(0),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => seated(
                    sessions_of(f, *p),
                    lines_of(table@),
                    rows,
                    start as nat,
                    s.part(1),
                ),
            },
        ),
        r matches Ok(r) ==> all_seated(r.1@, table@.len() as int),
    decreases w.left, *p, 3nat,
)]
fn one_partition(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Breaks),
    table: &Vec<Line>,
    rows: &Vec<usize>,
    start: usize,
    at: Scope<'_>,
) -> Result<(usize, Vec<Seated>), Ended> {
    let Plan::Session { order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let found = rows_ordered(w, order, how.0, table, rows, at);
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
                s.part(0),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
        }
    }
    let found = found?;
    proof_with! { Ghost(how.0@.len()) }
    let r = sessions::sessions(w, p, how.1, table, &found, start, at);
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_seats(r),
            seated(sessions_of(f, *p), lines, all_stood(found@), start as nat, s.part(1)),
        ) by {
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    r
}

/// The sessions of all partitions, numbered through.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Session { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        breaks_by(*w, *p, *how.1),
        all_within(groups@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_seats(r),
            #[trigger] numbered(
                f,
                *p,
                lines_of(table@),
                rows_of_each(plain_of(groups@)),
                groups@.len(),
                s,
            ),
        ),
        r matches Ok(r) ==> all_seated(r.1@, table@.len() as int),
    decreases w.left, *p, 4nat,
)]
fn every_partition(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, &Breaks),
    table: &Vec<Line>,
    groups: &Vec<Gathered>,
    at: Scope<'_>,
) -> Result<(usize, Vec<Seated>), Ended> {
    let mut out: Vec<Seated> = Vec::new();
    let mut many: usize = 0;
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost of = rows_of_each(plain_of(groups@));
    }
    proof! { assert(seats_of(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= groups@.len(),
            *p matches Plan::Session { order, .. } && all_run(*w, ordering_of(order), how.0@),
            breaks_by(*w, *p, *how.1),
            all_within(groups@, table@.len() as int),
            lines == lines_of(table@),
            of == rows_of_each(plain_of(groups@)),
            all_seated(out@, table@.len() as int),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                Ok((many as nat, seats_of(out@))),
                numbered(f, *p, lines, of, i as nat, s),
            ),
        decreases groups@.len() - i,
    ))]
    while i < groups.len() {
        let found = one_partition(w, p, how, table, &groups[i].rows, many, at);
        proof_decl! {
            let ghost given = to_seats(found);
            let ghost was = seats_of(out@);
        }
        proof! { assert(of[i as int] == ints_of(groups@[i as int].rows@)); }
        let (last, mut more) = match found {
            Ok(found) => found,
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err(why),
                        #[trigger] numbered(f, *p, lines, of, groups@.len(), s),
                    ) by {
                        if numbered(f, *p, lines, of, i as nat + 1, s) is Err {
                            lemma_numbered_stop(
                                f, *p, lines, of, i as nat + 1, groups@.len(), s);
                        }
                    }
                }
                return Err(why);
            }
        };
        proof! { assert(seats_of(out@ + more@) =~= was + seats_of(more@)); }
        out.append(&mut more);
        many = last;
        i += 1;
    }
    Ok((many, out))
}

/// The rows of a table with their sessions.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p is Session,
        all_seated(seats@, table@.len() as int),
    ensures
        match r {
            Ok(r) => lines_of(r@) == told_rows(*p, lines_of(table@), seats_of(seats@)),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
fn tell(p: &Plan, table: &Vec<Line>, seats: &Vec<Seated>) -> Result<Vec<Line>, Ended> {
    let Plan::Session { name, first, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let mut out: Vec<Line> = Vec::with_capacity(seats.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = told_rows(*p, lines_of(table@), seats_of(seats@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= seats@.len(),
            out@.len() == i,
            all_seated(seats@, table@.len() as int),
            *p matches Plan::Session { name: a, first: b, .. } && a == *name && b == *first,
            all == told_rows(*p, lines_of(table@), seats_of(seats@)),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == all[k],
        decreases seats@.len() - i,
    ))]
    while i < seats.len() {
        let seat = &seats[i];
        let line = &table[seat.row];
        let mut row = map_again(&line.row);
        let nth = how_many(seat.nth)?;
        set(&mut row, name.clone(), nth);
        if let Some(first) = first {
            set(&mut row, first.clone(), again(&seat.first));
        }
        proof! {
            assert(lines_of(table@)[seat.row as int] == line_of(table@[seat.row as int]));
            assert(seats_of(seats@)[i as int] == seat_of(*seat));
        }
        out.push(Line::new(row, line.behind.again()));
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= all); }
    Ok(out)
}

/// What closes the sessions of a node.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Session,
    ensures
        match r {
            Ok(r) => breaks_by(*w, *p, r),
            Err(Ended::Lacks(what)) => crate::given::lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn breaks(w: &Here<'_>, p: &Plan) -> Result<Breaks, Ended> {
    let Plan::Session {
        max_gap,
        max_span,
        max_rows,
        edge,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let r = Breaks {
        max_gap: amount_if(w.env, max_gap)?,
        max_span: amount_if(w.env, max_span)?,
        max_rows: limit_if(w.env, max_rows)?,
        edge: word_if(w.env, edge)?,
    };
    proof! {
        reveal(breaks_by);
        assert forall|f: World| #[trigger] suits(*w, f) implies extends(f.env, given_by(*w.env)) by {}
    }
    Ok(r)
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Session,
    ensures
        makes(*w, at, session_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 5nat,
)]
fn session_made(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Session {
        partition, order, ..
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
    let breaks = breaks(w, p)?;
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
                    #[trigger] session_node(*p)(table)(f, s),
                ) by {
                    lemma_session(f, *p, table, s);
                }
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost parted = grouping_of(found); }
    let all = all_groups(found);
    // Which partition is counted first is the engine's to pick.
    let turns = picked_groups(w.env, &all, all.len())?;
    let seats = every_partition(w, p, (&ways, &breaks), rows, &turns, at);
    proof_decl! {
        let ghost then = to_seats(seats);
        let ghost of = rows_of_each(plain_of(turns@));
    }
    proof! {
        assert(plain_of(all@).len() == all@.len());
        assert(of.len() == turns@.len());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            numbered(f, *p, table, of, of.len(), s.part(9).part(2)),
        ) && of == rows_of_each(
            shuffled(f.env, s.part(9).site.at(Crumb::Part(1)), every_group(parted)),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(2)));
            let turned = shuffled(f.env, s.part(9).site.at(Crumb::Part(1)), plain_of(all@));
            assert(extends(f.env, given_by(*w.env)));
            assert(turned.len() == all@.len());
            assert(turned.take(all@.len() as int) =~= turned);
        }
    }
    let r = match seats {
        Err(why) => Err(why),
        Ok((_, seats)) => tell(p, rows, &seats),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] session_node(*p)(table)(f, s),
        ) by {
            lemma_session(f, *p, table, s);
        }
    }
    r
}

/// "Every input row with the number of its session."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Session,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 6nat,
)]
pub(crate) fn session(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Session { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_session_node(*w, at, *p); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**input), session_node(*p), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = session_made(w, p, &rows, at);
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**input), session_node(*p), Ok(rows), r);
    }
    r
}
