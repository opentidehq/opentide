//! `keep`: "the first n rows of each `per` group in `order`" (specs/mir.md,
//! "Plans").

use std::cmp::Ordering;

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each_row, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::keep_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Placed, grouped_by, ordered as formal_ordered, places, those,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, keyed, ordering, table as formal_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order};
use opentide_semantics::words::{KeepTies, PastKeep};

#[cfg(verus_keep_ghost)]
use crate::by_key::to_groups;
use crate::by_key::{grouped, how_keyed};
#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
use crate::by_order::ways;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
use crate::grouping::{Gathered, Grouping};
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, are_rows, group_of, grouping_of, groups_of, ints_of};
use crate::module::Plan;
use crate::option::{limit, word};
use crate::ordered::{Stood, rows_ordered, stood_again};
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of, to_stood};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes};
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give, to_table};
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::some_groups::plain_of;
use crate::standing::{Way, stand_places};
#[cfg(verus_keep_ghost)]
use crate::standing::{lemma_stands, runs, stands};
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, keyed_of, limit_of, module_of, ordering_of, plan_of};
use crate::window::last_first;

/// How a `keep` cuts, as every environment takes it.
#[verus_verify]
#[derive(Clone, Copy)]
struct Cut {
    /// The most rows of a group.
    most: u64,
    /// Whether those tied with the last one stay.
    ties: KeepTies,
    /// What the rest does.
    past: PastKeep,
}

verus! {

/// Whether every world cuts by this.
#[verifier::opaque]
spec fn cuts_by(w: Here, p: Plan, of: Cut) -> bool {
    p matches Plan::Keep { n, ties, past, .. } && forall|f: World| #[trigger]
        suits(w, f) ==> taken(f.env, limit_of(n)) == of.most as nat && taken(f.env, chosen(ties))
            == of.ties && taken(f.env, chosen(past)) == of.past
}

/// Whether a row does not come after a place.
spec fn not_after(ways: Seq<Way>, place: Seq<Key>) -> spec_fn(Placed) -> bool {
    |p: Placed| !(stands(ways, p.place, place, ways.len()) is After)
}

/// The rows of a group in order that stay.
spec fn first_of(rows: Seq<Placed>, ways: Seq<Way>, of: Cut) -> Fate<Seq<Placed>> {
    if rows.len() <= of.most {
        Ok(rows)
    } else {
        match of.past {
            PastKeep::Fail => Err(Stop::Run),
            PastKeep::Off => Err(Stop::Off),
            PastKeep::Cut => if of.ties is All && of.most > 0 {
                Ok(rows.filter(not_after(ways, rows[of.most - 1].place)))
            } else {
                Ok(rows.take(of.most as int))
            },
        }
    }
}

/// The rows of a group that stay.
spec fn kept(
    f: World,
    p: Plan,
    table: Table,
    rows: Seq<int>,
    ways: Seq<Way>,
    of: Cut,
    s: Sees,
) -> Fate<Seq<Placed>> {
    match p {
        Plan::Keep { order, .. } => match formal_ordered(
            f.env,
            ordering(f, ordering_of(order)),
            table,
            rows,
            s.part(1),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => first_of(rows, ways, of),
        },
        _ => arbitrary(),
    }
}

/// The rows of the group with this number that stay.
spec fn of_kept(p: Plan, table: Table, groups: Seq<Group>, ways: Seq<Way>, of: Cut) -> Family<
    Seq<Placed>,
> {
    |f: World, s: Sees| |g: int| kept(f, p, table, groups[g].rows, ways, of, s)
}

/// `keep`.
spec fn keep_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Keep { n, per, order, ties, past, .. } => nodes::keep(
                    f.env,
                    rows,
                    taken(f.env, limit_of(n)),
                    keyed(f, keyed_of(per)),
                    ordering(f, ordering_of(order)),
                    taken(f.env, chosen(ties)),
                    taken(f.env, chosen(past)),
                    s.part(9),
                ),
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_keep_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Keep { input, .. } ==> is_node(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            keep_node(p),
        ),
{
    if let Plan::Keep { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => keep_node(p)(rows)(f, s),
        } by {
            keep_is(f, plan_of(p), s);
        }
    }
}

/// Its rows, group by group.
#[verifier::spinoff_prover]
proof fn lemma_keep(w: Here, f: World, p: Plan, table: Table, ways: Seq<Way>, of: Cut, s0: Sees)
    requires
        p matches Plan::Keep { order, .. } && all_run(w, ordering_of(order), ways),
        suits(w, f),
        cuts_by(w, p, of),
    ensures
        p matches Plan::Keep { per, .. } ==> keep_node(p)(table)(f, s0) == match grouped_by(
            keyed(f, keyed_of(per)),
            table,
            s0.part(9).part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => match each_row(
                found.groups.len(),
                of_kept(p, table, found.groups, ways, of)(f, s0.part(9)),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(
                    those(table, found.alone) + those(table, rows.map_values(|p: Placed| p.row)),
                ),
            },
        },
{
    reveal(nodes::keep);
    reveal(cuts_by);
    broadcast use each_row_same;

    if let Plan::Keep { per, order, .. } = p {
        let s = s0.part(9);
        let by = ordering(f, ordering_of(order));
        let (n, ties, past) = (of.most as nat, of.ties, of.past);
        assert(runs(by, ways));
        if let Ok(found) = grouped_by(keyed(f, keyed_of(per)), table, s.part(0), table.len()) {
            let theirs = |g: int|
                match formal_ordered(f.env, by, table, found.groups[g].rows, s.part(1)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => if rows.len() <= n {
                        Ok(rows)
                    } else {
                        match past {
                            PastKeep::Fail => Err(Stop::Run),
                            PastKeep::Off => Err(Stop::Off),
                            PastKeep::Cut => if ties is All && n > 0 {
                                Ok(
                                    rows.filter(
                                        |p: Placed|
                                            !(places(
                                                by,
                                                p.place,
                                                rows[n - 1].place,
                                                by.len(),
                                            ) is After),
                                    ),
                                )
                            } else {
                                Ok(rows.take(n as int))
                            },
                        }
                    },
                };
            let ours = of_kept(p, table, found.groups, ways, of)(f, s);
            assert forall|g: int| 0 <= g < found.groups.len() implies #[trigger] theirs(g) == ours(
                g,
            ) by {
                if let Ok(rows) = formal_ordered(
                    f.env,
                    by,
                    table,
                    found.groups[g].rows,
                    s.part(1),
                ) {
                    lemma_not_after(by, ways, rows, n - 1);
                }
            }
            assert(each_row(found.groups.len(), theirs) == each_row(found.groups.len(), ours));
        }
    }
}

/// Both say alike which rows do not come after one.
proof fn lemma_not_after(by: Seq<By>, ways: Seq<Way>, rows: Seq<Placed>, k: int)
    requires
        runs(by, ways),
    ensures
        rows.filter(|p: Placed| !(places(by, p.place, rows[k].place, by.len()) is After))
            == rows.filter(not_after(ways, rows[k].place)),
{
    let direct = |p: Placed| !(places(by, p.place, rows[k].place, by.len()) is After);
    assert forall|p: Placed| #[trigger] direct(p) == not_after(ways, rows[k].place)(p) by {
        lemma_stands(by, ways, p.place, rows[k].place, by.len());
    }
    assert(direct =~= not_after(ways, rows[k].place));
}

} // verus!

/// The rows that do not come after the one with this number.
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
    requires
        last < rows@.len(),
        all_stand(rows@, n, ways@.len()),
    ensures
        all_stood(r@) == all_stood(rows@).filter(
            not_after(ways@, all_stood(rows@)[last as int].place)),
        all_stand(r@, n, ways@.len()),
)]
fn up_to(ways: &Vec<Way>, rows: &Vec<Stood>, last: usize) -> Vec<Stood> {
    let mut out: Vec<Stood> = Vec::new();
    let mut k: usize = 0;
    proof_decl! {
        let ghost all = all_stood(rows@);
        let ghost is = not_after(ways@, all[last as int].place);
    }
    proof! {
        reveal(Seq::filter);
        assert(all_stood(out@) =~= all.take(0).filter(is));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last < rows@.len(),
            all_stand(rows@, n, ways@.len()),
            all_stand(out@, n, ways@.len()),
            k <= rows@.len(),
            all == all_stood(rows@),
            is == not_after(ways@, all[last as int].place),
            all_stood(out@) == all.take(k as int).filter(is),
        decreases rows@.len() - k,
    ))]
    while k < rows.len() {
        let here = stand_places(ways, &rows[k].place, &rows[last].place);
        proof_decl! { let ghost was = all_stood(out@); }
        proof! {
            reveal(Seq::filter);
            assert(all.take(k + 1).drop_last() =~= all.take(k as int));
            assert(all.take(k + 1).last() == stood_of(rows@[k as int]));
            assert(all[last as int] == stood_of(rows@[last as int]));
        }
        if !matches!(here, Ordering::Greater) {
            out.push(stood_again(&rows[k]));
            proof! { assert(all_stood(out@) =~= was.push(stood_of(rows@[k as int]))); }
        }
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    out
}

/// The rows of a group in order that stay.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
    requires
        all_stand(rows@, n, ways@.len()),
    ensures
        match r {
            Ok(r) => first_of(all_stood(rows@), ways@, of) == Ok::<Seq<Placed>, Stop>(all_stood(r@))
                && all_stand(r@, n, ways@.len()),
            Err(why) => (why == Ended::Run && first_of(all_stood(rows@), ways@, of) == Err::<
                Seq<Placed>,
                Stop,
            >(Stop::Run)) || (why == Ended::Off && first_of(all_stood(rows@), ways@, of) == Err::<
                Seq<Placed>,
                Stop,
            >(Stop::Off)),
        },
)]
fn first_rows(ways: &Vec<Way>, rows: Vec<Stood>, of: Cut) -> Result<Vec<Stood>, Ended> {
    if rows.len() as u64 <= of.most {
        return Ok(rows);
    }
    match of.past {
        PastKeep::Fail => Err(Ended::Run),
        PastKeep::Off => Err(Ended::Off),
        PastKeep::Cut => {
            #[expect(clippy::cast_possible_truncation, reason = "it is below a length")]
            let most = of.most as usize;
            if matches!(of.ties, KeepTies::All) && most > 0 {
                proof_with! { Ghost(n) }
                let r = up_to(ways, &rows, most - 1);
                return Ok(r);
            }
            let mut rows = rows;
            proof_decl! { let ghost was = rows@; }
            rows.truncate(most);
            proof! { assert(all_stood(rows@) =~= all_stood(was).take(most as int)); }
            Ok(rows)
        }
    }
}

/// The rows of a group that stay.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Keep { order, .. } && all_run(*w, ordering_of(*order), ways@),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_stood(r),
            #[trigger] kept(f, *p, lines_of(table@), ints_of(rows@), ways@, of, s),
        ),
        r matches Ok(r) ==> all_stand(r@, table@.len() as int, ways@.len()),
    decreases w.left, *p, 1nat,
)]
fn of_group(
    w: &Here<'_>,
    p: &Plan,
    (ways, of): (&Vec<Way>, Cut),
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let Plan::Keep { order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let found = rows_ordered(w, order, ways, table, rows, at);
    proof_decl! { let ghost given = to_stood(found); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_ordered(
                f.env,
                ordering(f, ordering_of(*order)),
                lines_of(table@),
                ints_of(rows@),
                s.part(1),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    let found = found?;
    proof_with! { Ghost(table@.len() as int) }
    first_rows(ways, found, of)
}

/// The rows of every group that stay.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Keep { order, .. } && all_run(*w, ordering_of(*order), how.0@),
        all_within(groups@, table@.len() as int),
    ensures
        rows_give(
            *w,
            at,
            of_kept(*p, lines_of(table@), plain_of(groups@), how.0@, how.1),
            groups@.len(),
            to_stood(r),
        ),
        r matches Ok(r) ==> all_stand(r@, table@.len() as int, how.0@.len()),
    decreases w.left, *p, 2nat,
)]
fn of_groups(
    w: &Here<'_>,
    p: &Plan,
    how: (&Vec<Way>, Cut),
    table: &Vec<Line>,
    groups: &Vec<Gathered>,
    at: Scope<'_>,
) -> Result<Vec<Stood>, Ended> {
    let mut out: Vec<Stood> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_kept(
            *p, lines_of(table@), plain_of(groups@), how.0@, how.1);
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(all_stood(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= groups@.len(),
            *p matches Plan::Keep { order, .. } && all_run(*w, ordering_of(order), how.0@),
            all_within(groups@, table@.len() as int),
            all_stand(out@, table@.len() as int, how.0@.len()),
            each_one == of_kept(*p, lines_of(table@), plain_of(groups@), how.0@, how.1),
            rows_give(*w, at, each_one, i as nat, Ok(all_stood(out@))),
        decreases groups@.len() - i,
    ))]
    while i < groups.len() {
        let made = of_group(w, p, how, table, &groups[i].rows, at);
        proof_decl! {
            let ghost given = to_stood(made);
            let ghost was = all_stood(out@);
        }
        proof! {
            assert(plain_of(groups@)[i as int] == group_of(groups@[i as int]));
            assert(gives(*w, at, each_one, i as int, given));
            lemma_more_rows(*w, at, each_one, i as nat, groups@.len(), was, given);
        }
        match made {
            Ok(mut more) => {
                proof! { assert(all_stood(out@ + more@) =~= was + all_stood(more@)); }
                out.append(&mut more);
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}

/// The rows with these numbers.
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        are_rows(alone@, table@.len() as int),
        all_stand(rows@, table@.len() as int, many),
    ensures
        lines_of(r@) == those(lines_of(table@), ints_of(alone@)) + those(
            lines_of(table@),
            all_stood(rows@).map_values(|p: Placed| p.row),
        ),
)]
fn both(table: &Vec<Line>, alone: &Vec<usize>, rows: &Vec<Stood>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= alone@.len(),
            out@.len() == i,
            are_rows(alone@, table@.len() as int),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == line_of(
                table@[alone@[k] as int],
            ),
        decreases alone@.len() - i,
    ))]
    while i < alone.len() {
        out.push(same_line(&table[alone[i]]));
        i += 1;
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= rows@.len(),
            out@.len() == alone@.len() + j,
            all_stand(rows@, table@.len() as int, many),
            are_rows(alone@, table@.len() as int),
            forall|k: int| 0 <= k < alone@.len() ==> line_of(#[trigger] out@[k]) == line_of(
                table@[alone@[k] as int],
            ),
            forall|k: int| alone@.len() <= k < out@.len() ==> line_of(#[trigger] out@[k])
                == line_of(table@[rows@[k - alone@.len()].row as int]),
        decreases rows@.len() - j,
    ))]
    while j < rows.len() {
        out.push(same_line(&table[rows[j].row]));
        j += 1;
    }
    proof! {
        assert(lines_of(out@) =~= those(lines_of(table@), ints_of(alone@)) + those(
            lines_of(table@),
            all_stood(rows@).map_values(|p: Placed| p.row),
        ));
    }
    out
}

/// How a `keep` cuts.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Keep,
    ensures
        match r {
            Ok(r) => cuts_by(*w, *p, r),
            Err(Ended::Lacks(what)) => crate::given::lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn cut(w: &Here<'_>, p: &Plan) -> Result<Cut, Ended> {
    let Plan::Keep { n, ties, past, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let r = Cut {
        most: limit(w.env, n)?,
        ties: word(w.env, ties)?,
        past: word(w.env, past)?,
    };
    proof! {
        reveal(cuts_by);
        assert forall|f: World| #[trigger] suits(*w, f) implies extends(f.env, given_by(*w.env)) by {}
    }
    Ok(r)
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Keep,
    ensures
        makes(*w, at, keep_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 3nat,
)]
fn keep_made(w: &Here<'_>, p: &Plan, rows: &Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Keep { per, order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let how = how_keyed(w, per)?;
    let ways = ways(w, order)?;
    let of = cut(w, p)?;
    let found = grouped(w, per, how, rows, at);
    proof_decl! {
        let ghost given = to_groups(found);
        let ghost table = lines_of(rows@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            grouped_by(keyed(f, keyed_of(*per)), table, s.part(9).part(0), table.len()),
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
                    #[trigger] keep_node(*p)(table)(f, s),
                ) by {
                    lemma_keep(*w, f, *p, table, ways@, of, s);
                }
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost parted = grouping_of(found); }
    let Grouping { groups, alone, .. } = found;
    let groups = last_first(groups);
    let stay = of_groups(w, p, (&ways, of), rows, &groups, at);
    proof_decl! { let ghost then = to_stood(stay); }
    proof! {
        assert(plain_of(groups@).len() == groups@.len());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            each_row(groups@.len(), of_kept(*p, table, parted.groups, ways@, of)(f, s.part(9))),
        ) by {
            assert(is_here(*w, at, f, s.part(9)));
        }
    }
    let r = match stay {
        Err(why) => Err(why),
        Ok(stay) => {
            proof_with! { Ghost(ways@.len()) }
            let out = both(rows, &alone, &stay);
            Ok(out)
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] keep_node(*p)(table)(f, s),
        ) by {
            lemma_keep(*w, f, *p, table, ways@, of, s);
        }
    }
    r
}

/// "The first n rows of each `per` group in `order`."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Keep,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 4nat,
)]
pub(crate) fn keep(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Keep { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_keep_node(*w, at, *p); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(
                    *w, at, plan_of(*p), plan_of(**input), keep_node(*p), Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = keep_made(w, p, &rows, at);
    proof! {
        lemma_node(*w, at, plan_of(*p), plan_of(**input), keep_node(*p), Ok(rows), r);
    }
    r
}
