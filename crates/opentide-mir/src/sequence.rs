//! `sequence`: "one row per occurrence of the steps" (specs/mir.md,
//! "Sequences").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_plan, lemma_sequence_opens, lemma_step_opened};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{plan, some_steps};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Crumb;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Run, Scope as Sees, Site, Table, both as formal_both, each, each_row, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{ending, sequence_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, ordering, reads, says, sequence_of, step as formal_step, steps as formal_steps,
    table as formal_table,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Entry, Found, Search, SequenceOf, entries};
use opentide_semantics::words::PickKind;

#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
use crate::by_order::ways;
use crate::entered::{Entered, entered};
#[cfg(verus_keep_ghost)]
use crate::entered::{all_placed, entries_of, lemma_entries, of_entered, read_by, to_entries};
use crate::every::every;
#[cfg(verus_keep_ghost)]
use crate::every::{all_whole, founds_of, to_founds};
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, joined, lemma_joined, lemma_next, lemma_none,
    lemma_stops,
};
#[cfg(verus_keep_ghost)]
use crate::fits::{is_hunt, is_ready, search, sequence_over, step_over, steps_over, until_over};
use crate::given::{Ended, Given, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lacking};
use crate::hunt::{Hunt, Met};
#[cfg(verus_keep_ghost)]
use crate::hunt::{
    alike, all_met, found_of, has_turn, is_sound, lemma_alike_turns, plain, slots_of,
    steps_of as met_steps, turns_of,
};
use crate::module::{Plan, Step};
use crate::occurred::{self, one_per_key};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{is_table, tables_of, to_tables};
#[cfg(verus_keep_ghost)]
use crate::rows::to_table;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::scope::{lemma_some_world, suits};
use crate::size::hold_found;
use crate::standing::Way;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;
use crate::told::{Told, slots, told, wanted};
#[cfg(verus_keep_ghost)]
use crate::told::{has_told, is_told, not_forbidden};
use crate::turns::{self, broken, read_once};
#[cfg(verus_keep_ghost)]
use crate::turns::{all_entries, entry_order, one_order};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, ordering_of, plan_of, step_of, steps_of, until_of};
#[cfg(verus_keep_ghost)]
use crate::waiting::output_of;
use crate::waiting::pending;
use crate::work::search_rows;

verus! {

/// The tables of the steps.
spec fn of_inputs(steps: Seq<Step>) -> Family<Table> {
    |f: World, s: Sees| |i: int| formal_table(f, plan_of(*steps[i].input), s.part(i as nat))
}

/// Each step, by what it reads.
spec fn of_steps(steps: Seq<Step>) -> Family<formal::StepOf> {
    |f: World, s: Sees| |i: int| formal_step(f, step_of(steps[i]), s.part(i as nat))
}

/// Steps over these tables.
spec fn over_tables(steps: Seq<Step>, tables: Seq<Table>, f: World, n: nat) -> Seq<formal::StepOf> {
    Seq::new(n, |i: int| step_over(f, step_of(steps[i]), tables[i]))
}

/// The steps are the tables, with what each step says.
proof fn lemma_steps_over(steps: Seq<Step>, f: World, s: Sees, n: nat)
    requires
        n <= steps.len(),
    ensures
        each(n, of_steps(steps)(f, s)) == match each(n, of_inputs(steps)(f, s)) {
            Ok(tables) => Ok(over_tables(steps, tables, f, n)),
            Err(stop) => Err(stop),
        },
        each(n, of_inputs(steps)(f, s)) matches Ok(tables) ==> tables.len() == n,
    decreases n,
{
    if n == 0 {
        assert(over_tables(steps, Seq::empty(), f, 0) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_steps_over(steps, f, s, m);
        reveal(formal_step);
        if let Ok(tables) = each(m, of_inputs(steps)(f, s)) {
            if let Ok(more) = of_inputs(steps)(f, s)(m as int) {
                assert(over_tables(steps, tables.push(more), f, n) =~= over_tables(
                    steps,
                    tables,
                    f,
                    m,
                ).push(step_over(f, step_of(steps[m as int]), more)));
            }
        }
    }
}

/// Steps in the definition's own form, by what each reads.
spec fn of_formal(of: Seq<means::Step>, f: World, s: Sees) -> spec_fn(int) -> Fate<formal::StepOf> {
    |i: int| formal_step(f, of[i], s.part(i as nat))
}

/// The steps, one by one.
#[verifier::spinoff_prover]
proof fn lemma_formal_steps(of: Seq<means::Step>, f: World, s: Sees)
    ensures
        formal_steps(f, of, s) == each(of.len(), of_formal(of, f, s)),
{
    reveal(formal_steps);
    let theirs = |i: int|
        if 0 <= i < of.len() {
            formal_step(f, of[i], s.part(i as nat))
        } else {
            Err(opentide_semantics::env::Stop::Run)
        };
    each_same(of.len(), theirs, of_formal(of, f, s));
}

/// The steps as the definition has them.
#[verifier::spinoff_prover]
proof fn lemma_steps(steps: Vec<Step>, f: World, s: Sees)
    ensures
        formal_steps(f, steps_of(steps), s) == each(steps@.len(), of_steps(steps@)(f, s)),
{
    let of = steps_of(steps);
    lemma_formal_steps(of, f, s);
    assert(of.len() == steps@.len());
    let (theirs, ours) = (of_formal(of, f, s), of_steps(steps@)(f, s));
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] theirs(i) == ours(i) by {
        assert(of[i] == step_of(steps@[i]));
    }
    each_same(of.len(), theirs, ours);
}

} // verus!

/// The tables of the steps.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, some_steps(steps_of(*steps))),
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Sequence { steps: own, .. } && *own == *steps,
    ensures
        all_give(*w, at, of_inputs(steps@), steps@.len(), to_tables(r)),
        r matches Ok(r) ==> r@.len() == steps@.len(),
    decreases w.left, *p, 0nat,
)]
fn step_tables(
    w: &Here<'_>,
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads it")
    )]
    p: &Plan,
    steps: &Vec<Step>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Line>>, Ended> {
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(steps.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_inputs(steps@); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(tables_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, some_steps(steps_of(*steps))),
            all_held(*w, plan(plan_of(*p))),
            i <= steps@.len(),
            !gone ==> out@.len() == i,
            p matches Plan::Sequence { steps: own, .. } && *own == *steps,
            each_one == of_inputs(steps@),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof! { lemma_step_opened(module_of(*w.module), *steps, i as int); }
        let made = table(w, &steps[i].input, at);
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, Ok(lines_of(v@))); }
                proof_decl! { let ghost before = out@; }
                out.push(v);
                proof! { assert(tables_of(out@) =~= tables_of(before).push(lines_of(v@))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, steps@.len(), if gone { Err(Ended::Row) } else { Ok(tables_of(out@)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

verus! {

/// The rows of each step, under their keys.
spec fn of_all_entered(
    p: Plan,
    how: (opentide_semantics::words::MissingKey, opentide_semantics::words::ListKey),
    lines: Seq<Vec<Line>>,
) -> Family<Seq<Entry>> {
    |f: World, s: Sees|
        |i: int|
            each_row(
                lines[i]@.len(),
                of_entered(read_by(p, i, how), lines_of(lines[i]@))(f, s.part(i as nat)),
            )
}

/// All rows, or why there are none.
spec fn to_all(r: Result<Vec<Vec<Entered>>, Ended>) -> Result<Seq<Seq<Entry>>, Ended> {
    match r {
        Ok(of) => Ok(all_entries(of@)),
        Err(why) => Err(why),
    }
}

/// Whether all have places of so many values.
spec fn tables_placed(of: Seq<Vec<Entered>>, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> all_placed((#[trigger] of[i])@, many)
}

/// What ends the steps, under its keys.
spec fn until_entered(
    p: Plan,
    how: (opentide_semantics::words::MissingKey, opentide_semantics::words::ListKey),
    last: Seq<Line>,
    f: World,
    s: Sees,
) -> Fate<Seq<Entry>> {
    match p {
        Plan::Sequence { steps, until: Some(_), .. } => each_row(
            last.len(),
            of_entered(read_by(p, steps@.len() as int, how), lines_of(last))(f, s),
        ),
        _ => Ok(Seq::empty()),
    }
}

} // verus!

/// The rows of each step, under their keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Sequence { steps, order, .. } && lines@.len() == steps@.len() && all_run(
            *w,
            ordering_of(*order),
            ways@,
        ),
    ensures
        all_give(*w, at, of_all_entered(*p, how, lines@), lines@.len(), to_all(r)),
        r matches Ok(r) ==> r@.len() == lines@.len() && tables_placed(r@, ways@.len()),
    decreases w.left, *p, 2nat,
)]
fn all_entered(
    w: &Here<'_>,
    p: &Plan,
    how: (
        opentide_semantics::words::MissingKey,
        opentide_semantics::words::ListKey,
    ),
    ways: &Vec<Way>,
    lines: &Vec<Vec<Line>>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Entered>>, Ended> {
    let mut out: Vec<Vec<Entered>> = Vec::with_capacity(lines.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_all_entered(*p, how, lines@); }
    proof! {
        lemma_none(*w, at, each_one);
        assert(all_entries(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= lines@.len(),
            !gone ==> out@.len() == i,
            p matches Plan::Sequence { steps, order, .. } && lines@.len() == steps@.len() && all_run(
                *w,
                ordering_of(*order),
                ways@,
            ),
            each_one == of_all_entered(*p, how, lines@),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_entries(out@)) }),
            tables_placed(out@, ways@.len()),
        decreases lines@.len() - i,
    ))]
    while i < lines.len() {
        let made = entered(w, p, i, how, ways, &lines[i], at);
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_entries(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_entries(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_entries(out@)) }, Ok(entries_of(v@))); }
                proof_decl! { let ghost before = out@; }
                out.push(v);
                proof! { assert(all_entries(out@) =~= all_entries(before).push(entries_of(v@))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_entries(out@)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, lines@.len(), if gone { Err(Ended::Row) } else { Ok(all_entries(out@)) }, why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// Rows with their turns, table by table.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        tables_placed(tables@, many),
        forall|i: int| 0 <= i < tables@.len() ==> turns::rows_among(one@, (#[trigger] tables@[i])@),
    ensures
        match r {
            Ok(r) => met_steps(r@) == all_entries(tables@) && r@.len() == tables@.len() && forall|
                i: int,
                k: int,
            | #![trigger r@[i]@[k]]
                0 <= i < r@.len() && 0 <= k < r@[i]@.len() ==> has_turn(one@, many, r@[i]@[k]),
            Err(_) => false,
        },
)]
fn all_with_turns<'a>(
    one: &Vec<&'a Entered>,
    tables: &'a Vec<Vec<Entered>>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let mut out: Vec<Vec<Met<'a>>> = Vec::with_capacity(tables.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            out@.len() == i,
            tables_placed(tables@, many),
            forall|i: int| 0 <= i < tables@.len() ==> turns::rows_among(one@, (#[trigger] tables@[i])@),
            forall|j: int| 0 <= j < i ==> found_of((#[trigger] out@[j])@) == entries_of(tables@[j]@),
            forall|j: int, k: int| #![trigger out@[j]@[k]]
                0 <= j < i && 0 <= k < out@[j]@.len() ==> has_turn(one@, many, out@[j]@[k]),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        proof_with! { Ghost(many) }
        let made = turns::with_turns(one, &tables[i]);
        out.push(made?);
        i += 1;
    }
    proof! { assert(met_steps(out@) =~= all_entries(tables@)); }
    Ok(out)
}

/// The rows of each step in the order in which the engine reads its copies of
/// one, where the `sequence` reads one of them.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(broken): Ghost<Seq<&Entered>>,
        Ghost(many): Ghost<nat>,
    requires
        forall|i: int, k: int| #![trigger tables@[i]@[k]]
            0 <= i < tables@.len() && 0 <= k < tables@[i]@.len() ==> has_turn(broken, many, tables@[i]@[k]),
    ensures
        match r {
            Ok(r) => r@.len() == tables@.len() && (forall|i: int, k: int| #![trigger r@[i]@[k]]
                0 <= i < r@.len() && 0 <= k < r@[i]@.len() ==> has_turn(broken, many, r@[i]@[k]))
                && forall|e: Env, s: Sees| extends(e, given_by(*g)) ==> #[trigger] as_read(
                    e,
                    pick,
                    met_steps(tables@),
                    s,
                ) == met_steps(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn all_as_picked<'a>(
    g: &Given<'_>,
    pick: PickKind,
    tables: Vec<Vec<Met<'a>>>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    if !matches!(pick, PickKind::Pending) {
        return Ok(tables);
    }
    let mut out: Vec<Vec<Met<'a>>> = Vec::with_capacity(tables.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            out@.len() == i,
            forall|i: int, k: int| #![trigger tables@[i]@[k]]
                0 <= i < tables@.len() && 0 <= k < tables@[i]@.len() ==> has_turn(broken, many, tables@[i]@[k]),
            forall|j: int, k: int| #![trigger out@[j]@[k]]
                0 <= j < i && 0 <= k < out@[j]@.len() ==> has_turn(broken, many, out@[j]@[k]),
            forall|j: int, e: Env, site: Site|
                0 <= j < i && extends(e, given_by(*g)) ==> #[trigger] shuffled(
                    e,
                    site,
                    found_of(tables@[j]@),
                ) == found_of(out@[j]@),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        proof_with! { Ghost(broken), Ghost(many) }
        let made = turns::as_picked(g, &tables[i]);
        out.push(made?);
        i += 1;
    }
    proof! {
        let all = met_steps(tables@);
        assert forall|e: Env, s: Sees| extends(e, given_by(*g)) implies #[trigger] as_read(
            e,
            pick,
            all,
            s,
        ) == met_steps(out@) by {
            let site = s.site.at(Crumb::Part(5));
            assert forall|j: int| 0 <= j < all.len() implies #[trigger] formal::copies(e, site, all)[j]
                == met_steps(out@)[j] by {
                assert(all[j] == found_of(tables@[j]@));
                assert(shuffled(e, site.at(Crumb::Part(j as nat)), all[j]) == found_of(out@[j]@));
            }
            assert(formal::copies(e, site, all) =~= met_steps(out@));
        }
    }
    Ok(out)
}

verus! {

/// The rows of the steps as a search has them: for `pending`, each step's in
/// the order in which the engine reads its copies of one.
spec fn as_read(e: Env, pick: PickKind, tables: Seq<Seq<Entry>>, s: Sees) -> Seq<Seq<Entry>> {
    if pick is Pending {
        formal::copies(e, s.site.at(Crumb::Part(5)), tables)
    } else {
        tables
    }
}

/// Whether a search is over these rows, in the orders that the engine picks.
#[verifier::opaque]
spec fn is_over(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    pick: PickKind,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
) -> bool {
    forall|f: World, s: Sees| #[trigger]
        is_here(w, at, f, s) ==> {
            &&& p matches Plan::Sequence { order, .. } && one_order(
                f.env,
                s.site.at(Crumb::Part(2)),
                formal::once_each(tables.flatten() + until),
                ordering(f, ordering_of(order)),
            ) == turns_of(h.broken@)
            &&& met_steps(h.tables@) == as_read(f.env, pick, tables, s)
        }
}

/// The search over the rows of the steps and of `until`.
spec fn searched(
    e: Env,
    q: SequenceOf,
    run: Run,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
    s: Sees,
) -> Search {
    Search {
        seq: q,
        slots: formal::slots(q, q.steps.len()),
        wanted: not_forbidden(formal::slots(q, q.steps.len())),
        tables: as_read(e, q.pick, tables, s),
        until,
        broken: one_order(
            e,
            s.site.at(Crumb::Part(2)),
            formal::once_each(tables.flatten() + until),
            q.order,
        ),
        run,
        at: s.part(3),
    }
}

/// The occurrences that are output.
spec fn looked(e: Env, x: Search, s: Sees) -> Fate<Seq<Found>> {
    if x.seq.pick is Pending {
        output_of(
            formal::pending(x, sorted(formal::once_by_key(x.tables.flatten()), formal::in_turn(x))),
        )
    } else {
        match formal::every(x, Seq::empty()) {
            Err(stop) => Err(stop),
            Ok(found) => if x.seq.pick is One {
                Ok(formal::one_per_key(shuffled(e, s.site.at(Crumb::Part(4)), found)))
            } else {
                Ok(found)
            },
        }
    }
}

/// The rows of a `sequence`, from the rows of its steps.
spec fn after(e: Env, x: Search, s: Sees) -> Fate<Table> {
    match looked(e, x, s) {
        Err(stop) => Err(stop),
        Ok(found) => Ok(formal::rows_of(x, found, x.seq.steps.len())),
    }
}

/// The rows of the steps under their keys, as the definition reads them.
spec fn read_tables(q: SequenceOf, s: Sees) -> spec_fn(int) -> Fate<Seq<Entry>> {
    |i: int| entries(q, q.steps[i].table, q.steps[i].by, s.part(0).part(i as nat))
}

/// Those of `until`.
spec fn read_until(q: SequenceOf, s: Sees) -> Fate<Seq<Entry>> {
    match q.until {
        Some((table, by, _)) => entries(q, table, by, s.part(1)),
        None => Ok(Seq::empty()),
    }
}

/// The search as the definition writes it.
#[verifier::spinoff_prover]
proof fn lemma_searched(
    e: Env,
    q: SequenceOf,
    run: Run,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
    s: Sees,
)
    ensures
        ({
            let slots = formal::slots(q, q.steps.len());
            let by_place = |a: Entry, b: Entry|
                opentide_semantics::keys::places(q.order, a.place, b.place, q.order.len());
            searched(e, q, run, tables, until, s) == Search {
                seq: q,
                slots,
                wanted: Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid),
                tables: if q.pick is Pending {
                    formal::copies(e, s.site.at(Crumb::Part(5)), tables)
                } else {
                    tables
                },
                until,
                broken: sorted(
                    shuffled(
                        e,
                        s.site.at(Crumb::Part(2)),
                        sorted(
                            formal::once_each(tables.flatten() + until),
                            formal::by_event(e.came),
                        ),
                    ),
                    by_place,
                ),
                run,
                at: s.part(3),
            }
        }),
{
    let by_place = |a: Entry, b: Entry|
        opentide_semantics::keys::places(q.order, a.place, b.place, q.order.len());
    assert(by_place =~= entry_order(q.order));
}

/// The occurrences as the definition writes them.
#[verifier::spinoff_prover]
proof fn lemma_looked(e: Env, x: Search, s: Sees)
    ensures
        looked(e, x, s) == if x.seq.pick is Pending {
            let read = sorted(formal::once_by_key(x.tables.flatten()), formal::in_turn(x));
            match formal::pending(x, read) {
                Err(stop) => Err(stop),
                Ok((_, found)) => Ok(found),
            }
        } else {
            match formal::every(x, Seq::empty()) {
                Err(stop) => Err(stop),
                Ok(found) => if x.seq.pick is One {
                    Ok(formal::one_per_key(shuffled(e, s.site.at(Crumb::Part(4)), found)))
                } else {
                    Ok(found)
                },
            }
        },
{
}

/// A `sequence` as it is computed here.
#[verifier::spinoff_prover]
proof fn lemma_after(e: Env, q: SequenceOf, run: Run, s: Sees)
    ensures
        formal::sequence(e, q, run, s) == match (
            each(q.steps.len(), read_tables(q, s)),
            read_until(q, s),
        ) {
            (Err(stop), _) => Err(stop),
            (_, Err(stop)) => Err(stop),
            (Ok(tables), Ok(until)) => after(e, searched(e, q, run, tables, until, s), s),
        },
{
    reveal(formal::sequence);
    let theirs = |i: int| entries(q, q.steps[i].table, q.steps[i].by, s.part(0).part(i as nat));
    assert(theirs =~= read_tables(q, s));
    if let (Ok(tables), Ok(until)) = (each(q.steps.len(), read_tables(q, s)), read_until(q, s)) {
        lemma_searched(e, q, run, tables, until, s);
        lemma_looked(e, searched(e, q, run, tables, until, s), s);
    }
}

/// The rows are read as here.
#[verifier::spinoff_prover]
proof fn lemma_read(
    w: Here,
    p: Plan,
    t: Told,
    lines: Seq<Vec<Line>>,
    last: Seq<Line>,
    f: World,
    s: Sees,
)
    requires
        p matches Plan::Sequence { steps, .. } && lines.len() == steps@.len(),
        is_told(w, p, t),
        suits(w, f),
    ensures
        ({
            let q = sequence_over(lines, last, p, f);
            &&& q.steps.len() == lines.len()
            &&& each(lines.len(), read_tables(q, s)) == each(
                lines.len(),
                of_all_entered(p, t.how, lines)(f, s.part(0)),
            )
            &&& read_until(q, s) == until_entered(p, t.how, last, f, s.part(1))
        }),
{
    reveal(is_told);
    reveal(sequence_of);
    broadcast use each_same;

    let q = sequence_over(lines, last, p, f);
    assert(has_told(q, p, t));
    assert forall|i: int| 0 <= i < lines.len() implies #[trigger] read_tables(q, s)(i)
        == of_all_entered(p, t.how, lines)(f, s.part(0))(i) by {
        lemma_entries(f, q, read_by(p, i, t.how), lines_of(lines[i]@), s.part(0).part(i as nat));
    }
    if let Plan::Sequence { steps, until: Some(_), .. } = p {
        lemma_entries(f, q, read_by(p, steps@.len() as int, t.how), lines_of(last), s.part(1));
    }
}

/// A state machine reads the rows in the order the definition says.
proof fn lemma_ready_turns(w: Here, h: Hunt, p: Plan, f: World, s: Sees)
    requires
        is_ready(w, h, p),
        suits(w, f),
    ensures
        formal::in_turn(search(h, p, f, s)) == formal::in_turn(plain(h)),
{
    reveal(is_hunt);
    lemma_alike_turns(search(h, p, f, s), plain(h));
}

/// What a state machine finds is what is looked for, where that is pending.
#[verifier::spinoff_prover]
proof fn lemma_waits(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    read: Seq<Met>,
    r: Result<Seq<Found>, Ended>,
)
    requires
        is_ready(w, h, p),
        found_of(read) == sorted(
            formal::once_by_key(crate::hunt::steps_of(h.tables@).flatten()),
            formal::in_turn(plain(h)),
        ),
        forall|f: World, s: Sees|
            suits(w, f) ==> (#[trigger] search(h, p, f, s)).seq.pick is Pending,
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                output_of(#[trigger] formal::pending(search(h, p, f, s), found_of(read))),
            ),
    ensures
        forall|f: World, s: Sees| #[trigger]
            is_here(w, at, f, s) ==> agrees(w, r, looked(f.env, search(h, p, f, s.part(3)), s)),
{
    assert forall|f: World, s: Sees| #[trigger] is_here(w, at, f, s) implies agrees(
        w,
        r,
        looked(f.env, search(h, p, f, s.part(3)), s),
    ) by {
        assert(is_here(w, at, f, s.part(3)));
        let x = search(h, p, f, s.part(3));
        lemma_ready_turns(w, h, p, f, s.part(3));
        assert(agrees(w, r, output_of(formal::pending(x, found_of(read)))));
    }
}

} // verus!

/// The occurrences that are output.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        forall|f: World, s: Sees| suits(*w, f) ==> (#[trigger] search(*h, *p, f, s)).seq.pick == pick,
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            looked(f.env, search(*h, *p, f, s.part(3)), s),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 10nat + 2 * h.wanted@.len(),
)]
fn look<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    pick: PickKind,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    if matches!(pick, PickKind::Pending) {
        let read = read_once(h);
        let r = pending(w, h, p, &read, at);
        proof! { lemma_waits(*w, *h, *p, at, read@, to_founds(r)); }
        return r;
    }
    let none: Vec<Met<'a>> = Vec::new();
    let all = every(w, h, p, &none, at);
    proof_decl! { let ghost given = to_founds(all); }
    proof! {
        assert(found_of(none@) =~= Seq::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal::every(search(*h, *p, f, s.part(3)), Seq::empty()),
        ) by {
            assert(is_here(*w, at, f, s.part(3)));
        }
    }
    let all = all?;
    if matches!(pick, PickKind::One) {
        return one_per_key(w.env, h, &all);
    }
    Ok(all)
}

verus! {

/// What is looked for is what the definition looks for.
#[verifier::spinoff_prover]
proof fn lemma_hunt(w: Here, h: Hunt, p: Plan, t: Told, f: World, s: Sees)
    requires
        p matches Plan::Sequence { steps, order, .. } && h.lines@.len() == steps@.len() && all_run(
            w,
            ordering_of(order),
            h.ways@,
        ),
        is_told(w, p, t),
        suits(w, f),
        is_hunting(w, h, t),
        forall|q: SequenceOf| #[trigger]
            crate::told::has_times(q, p, t.times@) ==> formal::slots(q, t.limits@.len()) == plain(
                h,
            ).slots,
        plain(h).wanted == not_forbidden(plain(h).slots),
    ensures
        alike(search(h, p, f, s), plain(h)),
        search(h, p, f, s).seq.pick == t.pick,
        ({
            let q = sequence_over(h.lines@, h.last@, p, f);
            &&& q.steps.len() == t.limits@.len()
            &&& formal::slots(q, q.steps.len()) == plain(h).slots
            &&& p matches Plan::Sequence { order, .. } && q.order == ordering(f, ordering_of(order))
        }),
{
    reveal(is_told);
    reveal(sequence_of);
    let q = sequence_over(h.lines@, h.last@, p, f);
    assert(has_told(q, p, t));
    assert(crate::told::has_times(q, p, t.times@));
    let (x, y) = (search(h, p, f, s), plain(h));
    assert forall|i: int| 0 <= i < x.seq.steps.len() implies {
        let (a, b) = (#[trigger] x.seq.steps[i], y.seq.steps[i]);
        a.within == b.within && a.edge == b.edge && a.ties == b.ties
    } by {}
}

/// Whether a hunt has these options, and the run's end.
spec fn is_hunting(w: Here, h: Hunt, t: Told) -> bool {
    &&& h.limits@ == t.limits@
    &&& h.in_order == t.in_order
    &&& h.reuse == t.reuse
    &&& h.ties == t.ties
    &&& h.within == t.within
    &&& h.edge == t.edge
    &&& h.edges == t.edges
    &&& h.settled == t.settled
    &&& h.end == match w.times.end {
        Some(end) => end,
        None => w.times.now,
    }
}

} // verus!

verus! {

/// Whether each row of each table has its turn.
spec fn all_turned(h: Hunt, many: nat) -> bool {
    &&& forall|i: int, k: int|
        #![trigger h.tables@[i]@[k]]
        0 <= i < h.tables@.len() && 0 <= k < h.tables@[i]@.len() ==> has_turn(
            h.broken@,
            many,
            h.tables@[i]@[k],
        )
    &&& forall|k: int| 0 <= k < h.until@.len() ==> has_turn(h.broken@, many, #[trigger] h.until@[k])
}

/// Whether a hunt has the slots of the `sequence`.
spec fn has_slots(h: Hunt, p: Plan, t: Told) -> bool {
    &&& forall|q: SequenceOf| #[trigger]
        crate::told::has_times(q, p, t.times@) ==> formal::slots(q, t.limits@.len()) == plain(
            h,
        ).slots
    &&& plain(h).wanted == not_forbidden(plain(h).slots)
}

/// All is there to look.
#[verifier::spinoff_prover]
proof fn lemma_ready(w: Here, h: Hunt, p: Plan, t: Told)
    requires
        p matches Plan::Sequence { steps, order, .. } && h.lines@.len() == steps@.len() && all_run(
            w,
            ordering_of(order),
            h.ways@,
        ) && steps@.len() == h.limits@.len(),
        is_told(w, p, t),
        is_hunting(w, h, t),
        has_slots(h, p, t),
        all_turned(h, h.ways@.len()),
        h.tables@.len() == h.limits@.len(),
        forall|i: int| 0 <= i < h.slots@.len() ==> (#[trigger] h.slots@[i]).step < h.limits@.len(),
        forall|i: int| 0 <= i < h.wanted@.len() ==> #[trigger] h.wanted@[i] < h.slots@.len(),
    ensures
        is_ready(w, h, p),
        forall|f: World, s: Sees|
            suits(w, f) ==> (#[trigger] search(h, p, f, s)).seq.pick == t.pick,
{
    assert forall|f: World, s: Sees| suits(w, f) implies alike(
        #[trigger] search(h, p, f, s),
        plain(h),
    ) && search(h, p, f, s).seq.pick == t.pick by {
        lemma_hunt(w, h, p, t, f, s);
    }
    reveal(is_hunt);
    assert(is_hunt(w, h, p));
    assert forall|i: int| 0 <= i < h.tables@.len() implies all_met(
        h,
        (#[trigger] h.tables@[i])@,
    ) by {
        assert forall|k: int| 0 <= k < h.tables@[i]@.len() implies crate::hunt::is_met(
            h,
            #[trigger] h.tables@[i]@[k],
        ) by {
            assert(has_turn(h.broken@, h.ways@.len(), h.tables@[i]@[k]));
        }
    }
    assert(all_met(h, h.until@));
}

/// The search is the one the definition makes.
#[verifier::spinoff_prover]
proof fn lemma_same_search(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    t: Told,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
    f: World,
    s: Sees,
)
    requires
        p matches Plan::Sequence { steps, order, .. } && h.lines@.len() == steps@.len() && all_run(
            w,
            ordering_of(order),
            h.ways@,
        ),
        is_over(w, at, h, p, t.pick, tables, until),
        is_told(w, p, t),
        is_here(w, at, f, s),
        is_hunting(w, h, t),
        has_slots(h, p, t),
        found_of(h.until@) == until,
    ensures
        searched(f.env, sequence_over(h.lines@, h.last@, p, f), f.run.times(), tables, until, s)
            == search(h, p, f, s.part(3)),
        sequence_over(h.lines@, h.last@, p, f).steps.len() == t.limits@.len(),
{
    reveal(is_over);
    lemma_hunt(w, h, p, t, f, s.part(3));
}

/// Whether these are the rows of a `sequence`, from the rows of its steps.
#[verifier::opaque]
spec fn is_after(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
    r: Result<Table, Ended>,
) -> bool {
    forall|f: World, s: Sees| #[trigger]
        is_here(w, at, f, s) ==> agrees(
            w,
            r,
            after(
                f.env,
                searched(
                    f.env,
                    sequence_over(h.lines@, h.last@, p, f),
                    f.run.times(),
                    tables,
                    until,
                    s,
                ),
                s,
            ),
        )
}

/// The rows of what was found are those of the `sequence`.
#[verifier::spinoff_prover]
proof fn lemma_is_after(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    t: Told,
    tables: Seq<Seq<Entry>>,
    until: Seq<Entry>,
    found: Result<Seq<Found>, Ended>,
    r: Result<Table, Ended>,
)
    requires
        p matches Plan::Sequence { steps, order, .. } && h.lines@.len() == steps@.len() && all_run(
            w,
            ordering_of(order),
            h.ways@,
        ),
        is_over(w, at, h, p, t.pick, tables, until),
        is_told(w, p, t),
        is_hunting(w, h, t),
        has_slots(h, p, t),
        found_of(h.until@) == until,
        forall|f: World, s: Sees| #[trigger]
            is_here(w, at, f, s) ==> agrees(w, found, looked(f.env, search(h, p, f, s.part(3)), s)),
        match found {
            Ok(found) => match r {
                Ok(r) => forall|f: World, s: Sees|
                    suits(w, f) ==> #[trigger] formal::rows_of(
                        search(h, p, f, s),
                        found,
                        h.limits@.len(),
                    ) == r,
                Err(why) => why == Ended::Lacks(Lacks::Budget),
            },
            Err(why) => r == Err::<Table, _>(why),
        },
    ensures
        is_after(w, at, h, p, tables, until, r),
{
    reveal(is_after);
    assert forall|f: World, s: Sees| #[trigger] is_here(w, at, f, s) implies agrees(
        w,
        r,
        after(
            f.env,
            searched(
                f.env,
                sequence_over(h.lines@, h.last@, p, f),
                f.run.times(),
                tables,
                until,
                s,
            ),
            s,
        ),
    ) by {
        lemma_same_search(w, at, h, p, t, tables, until, f, s);
        let x = search(h, p, f, s.part(3));
        assert(agrees(w, found, looked(f.env, x, s)));
        assert(x.seq.steps.len() == h.limits@.len());
    }
}

} // verus!

/// The same, their rows held before they are made.
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        forall|f: World, s: Sees| suits(*w, f) ==> (#[trigger] search(*h, *p, f, s)).seq.pick == pick,
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            looked(f.env, search(*h, *p, f, s.part(3)), s),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 11nat + 2 * h.wanted@.len(),
)]
fn look_and_hold<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    pick: PickKind,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let found = look(w, h, p, pick, at)?;
    hold_found(w.budget, &found)?;
    Ok(found)
}

/// The rows of a `sequence`, once all is there to look.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(t): Ghost<Told>,
        Ghost(tables): Ghost<Seq<Seq<Entry>>>,
        Ghost(until): Ghost<Seq<Entry>>,
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Sequence { steps, order, .. } && h.lines@.len() == steps@.len() && all_run(
            *w,
            ordering_of(*order),
            h.ways@,
        ),
        is_over(*w, at, *h, *p, t.pick, tables, until),
        is_told(*w, *p, t),
        is_hunting(*w, *h, t),
        has_slots(*h, *p, t),
        found_of(h.until@) == until,
        is_ready(*w, *h, *p),
        forall|f: World, s: Sees| suits(*w, f) ==> (#[trigger] search(*h, *p, f, s)).seq.pick == pick,
    ensures
        is_after(*w, at, *h, *p, tables, until, to_table(r)),
    decreases w.left, *p, 2 * usize::MAX as nat + 12,
)]
fn hunted(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    pick: PickKind,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    proof! { assert(h.wanted.len() == h.wanted@.len()); }
    let found = look_and_hold(w, h, p, pick, at);
    proof_decl! { let ghost given = to_founds(found); }
    let r = match found {
        Ok(found) => {
            proof_with! { Ghost(*w) }
            let rows = occurred::rows_of(h, p, &found, w.budget);
            rows
        }
        Err(why) => Err(why),
    };
    proof! { lemma_is_after(*w, at, *h, *p, t, tables, until, given, to_table(r)); }
    r
}

/// A `sequence` from the rows of its steps under their keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Sequence { steps, order, .. } && lines@.len() == steps@.len() && all_run(
            *w,
            ordering_of(*order),
            ways@,
        ),
        is_told(*w, *p, t),
        t.limits@.len() == lines@.len(),
        t.times@.len() == lines@.len(),
        tables@.len() == lines@.len(),
        tables_placed(tables@, ways@.len()),
        all_placed(until@, ways@.len()),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            after(
                f.env,
                searched(
                    f.env,
                    sequence_over(lines@, last@, *p, f),
                    f.run.times(),
                    all_entries(tables@),
                    entries_of(until@),
                    s,
                ),
                s,
            ),
        ),
    decreases w.left, *p, 2 * usize::MAX as nat + 13,
)]
#[expect(
    clippy::too_many_arguments,
    reason = "each is a part of the search, and the contract names them all"
)]
fn from_rows(
    w: &Here<'_>,
    p: &Plan,
    t: Told,
    ways: &Vec<Way>,
    lines: &Vec<Vec<Line>>,
    last: &Vec<Line>,
    tables: &Vec<Vec<Entered>>,
    until: &Vec<Entered>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Sequence { steps, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof_decl! { let ghost options = t; }
    let slots = slots(p, steps, &t.times, w.budget)?;
    let wanted = wanted(&slots);
    search_rows(w.budget, tables, until)?;
    let one = broken(w.env, ways, tables, until)?;
    proof_with! { Ghost(ways@.len()) }
    let met = all_with_turns(&one, tables);
    let met = met?;
    proof_with! { Ghost(one@), Ghost(ways@.len()) }
    let met = all_as_picked(w.env, t.pick, met)?;
    proof_with! { Ghost(ways@.len()) }
    let ends = turns::with_turns(&one, until);
    let ends = ends?;
    let h = Hunt {
        limits: &t.limits,
        in_order: t.in_order,
        reuse: t.reuse,
        ties: t.ties,
        within: t.within,
        edge: t.edge,
        edges: t.edges,
        settled: t.settled,
        ways,
        slots: &slots,
        wanted: &wanted,
        tables: &met,
        until: &ends,
        broken: &one,
        end: match w.times.end {
            Some(end) => end,
            None => w.times.now,
        },
        lines,
        last,
    };
    proof_decl! {
        let ghost (steps_read, until_read) = (all_entries(tables@), entries_of(until@));
    }
    proof! {
        assert(h.slots@.len() == slots@.len());
        lemma_ready(*w, h, *p, options);
    }
    proof! {
        reveal(is_over);
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies {
            &&& *p matches Plan::Sequence { order, .. } && one_order(
                f.env,
                s.site.at(Crumb::Part(2)),
                formal::once_each(steps_read.flatten() + until_read),
                ordering(f, ordering_of(order)),
            ) == turns_of(h.broken@)
            &&& met_steps(h.tables@) == as_read(f.env, options.pick, steps_read, s)
        } by {
            assert(extends(f.env, given_by(*w.env)));
        }
    }
    proof_with! { Ghost(options), Ghost(steps_read), Ghost(until_read) }
    let made = hunted(w, &h, p, t.pick, at);
    proof! { reveal(is_after); }
    made
}

verus! {

/// What ends the steps, or why there is nothing.
spec fn to_ending(p: Plan, r: Result<Vec<Line>, Ended>, f: World) -> Result<
    Option<(Table, Seq<opentide_semantics::keys::Reads>, opentide_semantics::words::Edges)>,
    Ended,
> {
    match r {
        Ok(last) => Ok(until_over(last@, p, f)),
        Err(why) => Err(why),
    }
}

/// `until`, to the definition.
spec fn until_if(p: Plan) -> Option<means::Until> {
    match p {
        Plan::Sequence { until: Some(until), .. } => Some(until_of(until)),
        _ => None,
    }
}

} // verus!

/// The rows of `until`; none where there is none.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ending(*p, r, f),
            #[trigger] ending(f, until_if(*p), s),
        ),
    decreases w.left, *p, 0nat,
)]
fn until_rows(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    proof! { lemma_plan(module_of(*w.module), *p); }
    match p {
        Plan::Sequence {
            until: Some(until), ..
        } => table(w, &until.input, at),
        _ => Ok(Vec::new()),
    }
}

/// A `sequence` from the tables of its steps and of `until`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Sequence { steps, order, .. } && lines@.len() == steps@.len() && all_run(
            *w,
            ordering_of(*order),
            ways@,
        ),
        is_told(*w, *p, t),
        t.limits@.len() == lines@.len(),
        t.times@.len() == lines@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            formal::sequence(
                f.env,
                sequence_over(lines@, last@, *p, f),
                f.run.times(),
                s,
            ),
        ),
    decreases w.left, *p, 2 * usize::MAX as nat + 14,
)]
fn from_tables(
    w: &Here<'_>,
    p: &Plan,
    t: Told,
    ways: &Vec<Way>,
    lines: &Vec<Vec<Line>>,
    last: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Sequence { steps, until, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let how = t.how;
    proof_decl! { let ghost options = t; }
    let one = all_entered(w, p, how, ways, lines, at);
    let two = match until {
        Some(_) => entered(w, p, steps.len(), how, ways, last, at),
        None => Ok(Vec::new()),
    };
    proof_decl! {
        let ghost a = to_all(one);
        let ghost b = to_entries(two);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            a,
            each(lines@.len(), read_tables(sequence_over(lines@, last@, *p, f), s)),
        ) && agrees(*w, b, read_until(sequence_over(lines@, last@, *p, f), s))
            && sequence_over(lines@, last@, *p, f).steps.len() == lines@.len() by {
            lemma_read(*w, *p, options, lines@, last@, f, s);
            assert(is_here(*w, at, f, s.part(0)));
            assert(is_here(*w, at, f, s.part(1)));
            assert(agrees(
                *w,
                a,
                each(lines@.len(), of_all_entered(*p, how, lines@)(f, s.part(0))),
            ));
            if until is None {
                assert(b->Ok_0 =~= Seq::empty());
            }
        }
    }
    let r = match (one, two) {
        (Ok(one), Ok(two)) => from_rows(w, p, t, ways, lines, last, &one, &two, at),
        (Err(why), _) | (_, Err(why)) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            formal::sequence(
                f.env,
                sequence_over(lines@, last@, *p, f),
                f.run.times(),
                s,
            ),
        ) by {
            lemma_after(f.env, sequence_over(lines@, last@, *p, f), f.run.times(), s);
        }
    }
    r
}

verus! {

/// The definition of a `sequence`, over the tables that its steps give.
#[verifier::spinoff_prover]
proof fn lemma_sequence(f: World, p: Plan, lines: Seq<Vec<Line>>, last: Seq<Line>, s: Sees)
    requires
        p matches Plan::Sequence { steps, .. } && lines.len() == steps@.len() && each(
            steps@.len(),
            of_inputs(steps@)(f, s.part(0)),
        ) == Ok::<_, opentide_semantics::env::Stop>(tables_of(lines)),
        ending(f, until_if(p), s.part(1)) == Ok::<_, opentide_semantics::env::Stop>(
            until_over(last, p, f),
        ),
    ensures
        formal_table(f, plan_of(p), s) == formal::sequence(
            f.env,
            sequence_over(lines, last, p, f),
            f.run.times(),
            s.part(9),
        ),
{
    sequence_is(f, plan_of(p), s);
    if let Plan::Sequence { steps, .. } = p {
        lemma_steps(steps, f, s.part(0));
        lemma_steps_over(steps@, f, s.part(0), steps@.len());
        assert(over_tables(steps@, tables_of(lines), f, steps@.len()) =~= steps_over(lines, p, f));
    }
}

/// Where one of its tables stops, so does it.
#[verifier::spinoff_prover]
proof fn lemma_no_sequence(f: World, p: Plan, s: Sees)
    requires
        p is Sequence,
    ensures
        p matches Plan::Sequence { steps, .. } ==> match formal_both(
            each(steps@.len(), of_inputs(steps@)(f, s.part(0))),
            ending(f, until_if(p), s.part(1)),
        ) {
            Err(stop) => formal_table(f, plan_of(p), s) == Err::<Table, _>(stop),
            _ => true,
        },
{
    sequence_is(f, plan_of(p), s);
    if let Plan::Sequence { steps, .. } = p {
        lemma_steps(steps, f, s.part(0));
        lemma_steps_over(steps@, f, s.part(0), steps@.len());
    }
}

} // verus!

verus! {

/// A `sequence` is what its steps' tables and `until` make of it.
#[verifier::spinoff_prover]
proof fn lemma_is_table(
    w: Here,
    at: Scope,
    p: Plan,
    lines: Seq<Vec<Line>>,
    last: Vec<Line>,
    r: Result<Vec<Line>, Ended>,
)
    requires
        p matches Plan::Sequence { steps, .. } && lines.len() == steps@.len() && all_give(
            w,
            at,
            of_inputs(steps@),
            steps@.len(),
            Ok(tables_of(lines)),
        ),
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                to_ending(p, Ok(last), f),
                #[trigger] ending(f, until_if(p), s),
            ),
        forall|f: World, s: Sees| #[trigger]
            is_here(w, at, f, s) ==> agrees(
                w,
                to_table(r),
                formal::sequence(f.env, sequence_over(lines, last@, p, f), f.run.times(), s),
            ),
    ensures
        is_table(w, at, plan_of(p), r),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        to_table(r),
        #[trigger] formal_table(f, plan_of(p), s),
    ) by {
        assert(is_here(w, at, f, s.part(0)));
        assert(is_here(w, at, f, s.part(1)));
        assert(is_here(w, at, f, s.part(9)));
        assert(agrees(w, to_ending(p, Ok(last), f), ending(f, until_if(p), s.part(1))));
        lemma_sequence(f, p, lines, last@, s);
    }
}

/// Where its steps' tables or `until` end, so does a `sequence`.
#[verifier::spinoff_prover]
proof fn lemma_ended(
    w: Here,
    at: Scope,
    p: Plan,
    one: Result<Seq<Table>, Ended>,
    two: Result<Vec<Line>, Ended>,
    why: Ended,
)
    requires
        p matches Plan::Sequence { steps, .. } && all_give(
            w,
            at,
            of_inputs(steps@),
            steps@.len(),
            one,
        ),
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                to_ending(p, two, f),
                #[trigger] ending(f, until_if(p), s),
            ),
        joined(one, two) == Err::<(Seq<Table>, Vec<Line>), Ended>(why),
    ensures
        is_table(w, at, plan_of(p), Err(why)),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        to_table(Err(why)),
        #[trigger] formal_table(f, plan_of(p), s),
    ) by {
        assert(is_here(w, at, f, s.part(0)));
        assert(is_here(w, at, f, s.part(1)));
        assert(agrees(w, to_ending(p, two, f), ending(f, until_if(p), s.part(1))));
        lemma_no_sequence(f, p, s);
        if let Plan::Sequence { steps, .. } = p {
            let x = each(steps@.len(), of_inputs(steps@)(f, s.part(0)));
            assert(agrees(w, one, x));
            lemma_joined(w, one, to_ending(p, two, f), x, ending(f, until_if(p), s.part(1)));
        }
    }
}

} // verus!

/// "One row per occurrence of the steps."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Sequence,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 2 * usize::MAX as nat + 15,
)]
pub(crate) fn sequence(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Sequence { steps, order, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_sequence_opens(*w, *p);
    }
    let options = told(w, p)?;
    let ways = ways(w, order)?;
    let one = step_tables(w, p, steps, at);
    let two = until_rows(w, p, at);
    proof_decl! { let ghost (a, b) = (to_tables(one), two); }
    match crate::family::both(one, two) {
        Ok((lines, last)) => {
            if options.limits.len() != lines.len() || options.times.len() != lines.len() {
                proof! {
                    let f = lemma_some_world(*w);
                    assert(suits(*w, f));
                    let q = sequence_over(lines@, last@, *p, f);
                    reveal(is_told);
                    assert(has_told(q, *p, options));
                    assert(q.steps.len() == steps@.len());
                }
                return Err(Ended::Lacks(Lacks::Module));
            }
            let r = from_tables(w, p, options, &ways, &lines, &last, at);
            proof! { lemma_is_table(*w, at, *p, lines@, last, r); }
            r
        }
        Err(why) => {
            proof! { lemma_ended(*w, at, *p, a, b, why); }
            Err(why)
        }
    }
}
