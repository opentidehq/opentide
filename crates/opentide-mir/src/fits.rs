//! Whether a row passes its step's `where` beside the rows of other steps,
//! and whether anything rules a whole occurrence out (specs/mir.md,
//! "Sequences").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_plan, lemma_step_opened};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{one_predicate, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Table, each_row, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Reads;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, missing_key, ordering, pred as formal_pred, reads, says, sequence_of,
    step as formal_step,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Found, Search, SequenceOf, StepOf};
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Edges;

#[cfg(verus_keep_ghost)]
use crate::by_key::missing_if;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Lacks};
use crate::hunt::{Hunt, Met, cut_off, has_settled, in_the_way, wanted_to};
#[cfg(verus_keep_ghost)]
use crate::hunt::{
    alike, all_met, found_of, is_met, is_sound, lemma_alike_rules, lemma_alike_wanted, met_of,
    plain,
};
use crate::module::{Plan, Predicate};
#[cfg(verus_keep_ghost)]
use crate::parted::test_if;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope, Sides};
#[cfg(verus_keep_ghost)]
use crate::scope::{bound_of, sides_of, suits};
#[cfg(verus_keep_ghost)]
use crate::table::{Line, lines_of};
use crate::terms::pred;
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, module_of, ordering_of, plan_of, predicate_of, step_of, terms_of};

verus! {

/// The steps of a `sequence` over these rows.
pub open(crate) spec fn steps_over(lines: Seq<Vec<Line>>, p: Plan, f: World) -> Seq<StepOf> {
    match p {
        Plan::Sequence { steps, .. } => Seq::new(
            steps@.len(),
            |i: int| step_over(f, step_of(steps@[i]), lines_of(lines[i]@)),
        ),
        _ => arbitrary(),
    }
}

/// A step over its rows.
pub open(crate) spec fn step_over(
    f: World,
    s: opentide_semantics::module::Step,
    rows: Table,
) -> StepOf {
    StepOf {
        name: s.name,
        table: rows,
        by: reads(f, s.by),
        condition: says(f, s.condition),
        within: match s.within {
            Some(within) => Some(Means::Duration(taken(f.env, within))),
            None => None,
        },
        edge: opentide_semantics::env::taken_if(f.env, s.edge),
        forbid: s.forbid,
        ties: opentide_semantics::env::taken_if(f.env, s.ties),
    }
}

/// What ends all steps, over its rows.
pub open(crate) spec fn until_over(last: Seq<Line>, p: Plan, f: World) -> Option<
    (Table, Seq<Reads>, Edges),
> {
    match p {
        Plan::Sequence { until: Some(until), .. } => Some(
            (lines_of(last), reads(f, terms_of(until.by)), taken(f.env, chosen(until.edges))),
        ),
        _ => None,
    }
}

/// The `sequence` over these rows.
pub open(crate) spec fn sequence_over(
    lines: Seq<Vec<Line>>,
    last: Seq<Line>,
    p: Plan,
    f: World,
) -> SequenceOf {
    match p {
        Plan::Sequence { order, missing, .. } => sequence_of(
            f.env,
            plan_of(p),
            steps_over(lines, p, f),
            ordering(f, ordering_of(order)),
            until_over(last, p, f),
            missing_key(f, missing_if(missing)),
        ),
        _ => arbitrary(),
    }
}

/// The search, with its terms and predicates.
pub open(crate) spec fn search(h: Hunt, p: Plan, f: World, s: Sees) -> Search {
    Search { seq: sequence_over(h.lines@, h.last@, p, f), run: f.run.times(), at: s, ..plain(h) }
}

/// Whether a hunt is one for this `sequence` in every world.
#[verifier::opaque]
pub open(crate) spec fn is_hunt(w: Here, h: Hunt, p: Plan) -> bool {
    forall|f: World, s: Sees| suits(w, f) ==> alike(#[trigger] search(h, p, f, s), plain(h))
}

/// Whether all is there to look.
pub open(crate) spec fn is_ready(w: Here, h: Hunt, p: Plan) -> bool {
    &&& is_hunt(w, h, p)
    &&& is_sound(h)
    &&& p matches Plan::Sequence { steps, .. } && steps@.len() == h.limits@.len()
}

/// What a search has of each step.
pub(crate) proof fn lemma_step(w: Here, h: Hunt, p: Plan, f: World, s: Sees, i: int)
    requires
        is_ready(w, h, p),
        0 <= i < h.limits@.len(),
    ensures
        p matches Plan::Sequence { steps, .. } ==> {
            let of = search(h, p, f, s).seq.steps[i];
            of.name == steps@[i].name@ && of.condition == says(f, test_if(steps@[i].condition))
        },
{
    reveal(sequence_of);
}

/// It differs from the plain one only in its terms and predicates.
pub(crate) proof fn lemma_search(w: Here, h: Hunt, p: Plan, f: World, s: Sees)
    requires
        is_ready(w, h, p),
        suits(w, f),
    ensures
        alike(search(h, p, f, s), plain(h)),
{
    reveal(is_hunt);
}

/// The names of the steps that were found, and their rows, beside others.
pub open(crate) spec fn besides(
    h: Hunt,
    p: Plan,
    base: Map<Text, Record>,
    found: Found,
    n: nat,
) -> Map<Text, Record>
    decreases n,
{
    match p {
        Plan::Sequence { steps, .. } if n > 0 => besides(h, p, base, found, (n - 1) as nat).insert(
            steps@[h.slots@[h.wanted@[n - 1] as int].step as int].name@,
            found[n - 1].tuple.row,
        ),
        _ => base,
    }
}

/// That is what the definition puts beside a scope.
proof fn lemma_besides(
    w: Here,
    h: Hunt,
    p: Plan,
    f: World,
    s: Sees,
    own: Sees,
    found: Found,
    n: nat,
)
    requires
        is_ready(w, h, p),
        n <= found.len() <= h.wanted@.len(),
    ensures
        formal::beside(search(h, p, f, s), own, found.take(n as int)) == (Sees {
            of: besides(h, p, own.of, found, n),
            ..own
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_besides(w, h, p, f, s, own, found, m);
        assert(found.take(n as int).drop_last() =~= found.take(m as int));
        let x = search(h, p, f, s);
        assert(x.wanted[m as int] == h.wanted@[m as int]);
        let slot = h.wanted@[m as int] as int;
        assert(x.slots[slot].step == h.slots@[slot].step);
        lemma_step(w, h, p, f, s, h.slots@[slot].step as int);
    }
}

/// Whether a scope has a row, with these found beside it.
spec fn is_beside(
    w: Here,
    h: Hunt,
    p: Plan,
    at: Scope,
    row: Met,
    found: Found,
    f: World,
    s: Sees,
) -> bool {
    &&& suits(w, f)
    &&& s.row == record_of(*row.of.line.row)
    &&& s.of == besides(h, p, sides_of(*at.of), found, found.len())
    &&& s.params == bound_of(*at.params)
    &&& s.elements == bound_of(*at.elements)
}

} // verus!

/// What a predicate says of a row beside the rows found, the first `i` of
/// which are among the sides already.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, one_predicate(predicate_of(*says))),
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        i <= found@.len() <= h.wanted@.len(),
        sides_of(*sides) == besides(*h, *p, sides_of(*at.of), found_of(found@), i as nat),
    ensures
        forall|f: World, s: Sees| is_beside(*w, *h, *p, at, row, found_of(found@), f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal_pred(f, predicate_of(*says), s),
        ),
    decreases w.left, *says, 10nat + (found@.len() - i) as nat,
)]
#[expect(
    clippy::too_many_arguments,
    reason = "each is a part of the search, and the contract names them all"
)]
fn said_beside(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    says: &Predicate,
    row: Met<'_>,
    found: &Vec<Met<'_>>,
    i: usize,
    sides: &Sides<'_>,
    at: Scope<'_>,
) -> Result<Truth, Ended> {
    if i >= found.len() {
        let on = Scope {
            row: &row.of.line.row,
            of: sides,
            ..at
        };
        proof! {
            assert forall|f: World, s: Sees| is_beside(*w, *h, *p, at, row, found_of(found@), f, s)
                implies #[trigger] is_here(*w, on, f, s) by {}
        }
        return pred(w, says, on);
    }
    let Plan::Sequence { steps, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let one = found[i].of;
    let more = Sides::One(
        sides,
        steps[h.slots[h.wanted[i]].step].name.as_str(),
        &one.line.row,
    );
    proof! {
        assert(found_of(found@)[i as int] == met_of(found@[i as int]));
    }
    said_beside(w, h, p, says, row, found, i + 1, &more, at)
}

/// Whether a row passes its step's `where` beside some rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        step < h.limits@.len(),
        found@.len() <= h.wanted@.len(),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::fits(
                search(*h, *p, f, s),
                step as int,
                met_of(row),
                found_of(found@),
            ),
        ),
        r matches Err(why) ==> why != Ended::Row,
    decreases w.left, *p, 0nat,
)]
pub(crate) fn fits(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    step: usize,
    row: Met<'_>,
    found: &Vec<Met<'_>>,
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let Plan::Sequence { steps, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        reveal(says);
        lemma_plan(module_of(*w.module), *p);
        lemma_step_opened(module_of(*w.module), *steps, step as int);
    }
    let Some(condition) = &steps[step].condition else {
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                Ok(true),
                #[trigger] formal::fits(
                    search(*h, *p, f, s),
                    step as int,
                    met_of(row),
                    found_of(found@),
                ),
            ) by {
                lemma_step(*w, *h, *p, f, s, step as int);
            }
        }
        return Ok(true);
    };
    let said = said_beside(w, h, p, condition, row, found, 0, at.of, at);
    let r = match said {
        Ok(said) => Ok(matches!(said, Truth::True)),
        Err(Ended::Row) => Ok(false),
        Err(why) => Err(why),
    };
    proof! {
        let all = found_of(found@);
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            r,
            #[trigger] formal::fits(search(*h, *p, f, s), step as int, met_of(row), all),
        ) by {
            lemma_step(*w, *h, *p, f, s, step as int);
            let one = met_of(row);
            let own = s.part(step as nat).on(one.nth, one.tuple.row);
            lemma_besides(*w, *h, *p, f, s, own, all, all.len());
            assert(all.take(all.len() as int) =~= all);
            let beside = formal::beside(search(*h, *p, f, s), own, all);
            assert(is_beside(*w, *h, *p, at, row, all, f, beside));
            assert(agrees(*w, said, formal_pred(f, predicate_of(*condition), beside)));
        }
    }
    r
}

verus! {

/// The row with this number where it is in the way of what was found.
spec fn of_blocking(h: Hunt, p: Plan, found: Found, slot: int) -> Family<Seq<int>> {
    |f: World, s: Sees|
        |i: int|
            {
                let x = search(h, p, f, s);
                let step = x.slots[slot].step;
                if !formal::in_the_way(x, slot, found, x.tables[step][i]) {
                    Ok(Seq::empty())
                } else {
                    match formal::fits(x, step, x.tables[step][i], found) {
                        Err(stop) => Err(stop),
                        Ok(true) => Ok(seq![i]),
                        Ok(false) => Ok(Seq::empty()),
                    }
                }
            }
}

/// The number of a row that is there, or none.
spec fn to_there(r: Result<bool, Ended>, i: int) -> Result<Seq<int>, Ended> {
    match r {
        Ok(true) => Ok(seq![i]),
        Ok(false) => Ok(Seq::empty()),
        Err(why) => Err(why),
    }
}

/// Whether nothing of one slot is there.
spec fn is_clear(x: Search, found: Found, slot: int) -> Fate<bool> {
    let step = x.slots[slot].step;
    let left = formal::wanted_before(x, slot, x.wanted.len());
    let done = found.len() == x.wanted.len();
    let at_an_end = left < 0 || left + 1 >= x.wanted.len();
    if !x.slots[slot].forbid || (at_an_end && !done) || (!at_an_end && left + 1 >= found.len()) {
        Ok(true)
    } else {
        let rows = x.tables[step];
        match each_row(
            rows.len(),
            |i: int|
                if !formal::in_the_way(x, slot, found, rows[i]) {
                    Ok(Seq::empty())
                } else {
                    match formal::fits(x, step, rows[i], found) {
                        Err(stop) => Err(stop),
                        Ok(true) => Ok(seq![i]),
                        Ok(false) => Ok(Seq::empty()),
                    }
                },
        ) {
            Err(stop) => Err(stop),
            Ok(there) => Ok(there.len() == 0),
        }
    }
}

/// One slot after the other.
#[verifier::spinoff_prover]
proof fn lemma_clear(x: Search, found: Found, n: nat)
    ensures
        n > 0 ==> formal::none_forbidden(x, found, n) == match formal::none_forbidden(
            x,
            found,
            (n - 1) as nat,
        ) {
            Ok(true) => is_clear(x, found, n - 1),
            out => out,
        },
{
    broadcast use each_row_same;

}

/// Where a slot is not clear, later ones change nothing.
proof fn lemma_blocked(x: Search, found: Found, k: nat, n: nat)
    requires
        k <= n,
        formal::none_forbidden(x, found, k) != Ok::<bool, opentide_semantics::env::Stop>(true),
    ensures
        formal::none_forbidden(x, found, n) == formal::none_forbidden(x, found, k),
    decreases n,
{
    if k < n {
        lemma_blocked(x, found, k, (n - 1) as nat);
        lemma_clear(x, found, n);
    }
}

/// The rows in the way, by their numbers.
#[verifier::spinoff_prover]
proof fn lemma_blocking(h: Hunt, p: Plan, found: Found, slot: int, f: World, s: Sees)
    ensures
        ({
            let x = search(h, p, f, s);
            let rows = x.tables[x.slots[slot].step];
            each_row(
                rows.len(),
                |i: int|
                    if !formal::in_the_way(x, slot, found, rows[i]) {
                        Ok(Seq::empty())
                    } else {
                        match formal::fits(x, x.slots[slot].step, rows[i], found) {
                            Err(stop) => Err(stop),
                            Ok(true) => Ok(seq![i]),
                            Ok(false) => Ok(Seq::empty()),
                        }
                    },
            ) == each_row(rows.len(), of_blocking(h, p, found, slot)(f, s))
        }),
{
    broadcast use each_row_same;

}

} // verus!

/// Whether no row of a forbidden slot is in the way.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        slot < h.slots@.len(),
        0 < found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
        formal::wanted_before(plain(*h), slot as int, h.wanted@.len()) + 1 < found@.len()
            || found@.len() == h.wanted@.len(),
    ensures
        ({
            let step = h.slots@[slot as int].step as int;
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                r,
                match each_row(
                    h.tables@[step]@.len(),
                    of_blocking(*h, *p, found_of(found@), slot as int)(f, s),
                ) {
                    Err(stop) => Err(stop),
                    Ok(there) => Ok(there.len() == 0),
                },
            )
        }),
    decreases w.left, *p, 1nat,
)]
fn none_blocking(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    slot: usize,
    found: &Vec<Met<'_>>,
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let step = h.slots[slot].step;
    let rows = &h.tables[step];
    let mut any = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = found_of(found@);
        let ghost each_one = of_blocking(*h, *p, all, slot as int);
        let ghost mut there = Seq::<int>::empty();
    }
    proof! { lemma_no_rows(*w, at, each_one); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            is_ready(*w, *h, *p),
            slot < h.slots@.len(),
            step == h.slots@[slot as int].step,
            step < h.limits@.len(),
            *rows == h.tables@[step as int],
            0 < found@.len() <= h.wanted@.len(),
            all_met(*h, found@),
            all_met(*h, rows@),
            formal::wanted_before(plain(*h), slot as int, h.wanted@.len()) + 1 < found@.len()
                || found@.len() == h.wanted@.len(),
            all == found_of(found@),
            each_one == of_blocking(*h, *p, all, slot as int),
            rows_give(*w, at, each_one, i as nat, Ok(there)),
            any == (there.len() > 0),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = rows[i];
        let is_there = if in_the_way(h, slot, found, one) {
            fits(w, h, p, step, one, found, at)
        } else {
            Ok(false)
        };
        proof_decl! {
            let ghost made = to_there(is_there, i as int);
        }
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let x = search(*h, *p, f, s);
                lemma_search(*w, *h, *p, f, s);
                lemma_alike_rules(x, plain(*h), all);
                assert(x.tables[step as int][i as int] == met_of(one));
                assert(x.slots[slot as int].step == step);
                assert(formal::in_the_way(x, slot as int, all, met_of(one)) == formal::in_the_way(
                    plain(*h),
                    slot as int,
                    all,
                    met_of(one),
                ));
            }
            assert(gives(*w, at, each_one, i as int, made));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), there, made);
        }
        if is_there? {
            any = true;
        }
        proof! { there = there + made->Ok_0; }
        i += 1;
    }
    Ok(!any)
}

/// Whether nothing forbidden is there.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        0 < found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::none_forbidden(
                search(*h, *p, f, s),
                found_of(found@),
                h.slots@.len(),
            ),
        ),
    decreases w.left, *p, 2nat,
)]
fn none_forbidden(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    found: &Vec<Met<'_>>,
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let mut i: usize = 0;
    proof_decl! { let ghost all = found_of(found@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= h.slots@.len(),
            is_ready(*w, *h, *p),
            0 < found@.len() <= h.wanted@.len(),
            all_met(*h, found@),
            all == found_of(found@),
            forall|f: World, s: Sees| is_here(*w, at, f, s) ==> #[trigger] formal::none_forbidden(
                search(*h, *p, f, s),
                all,
                i as nat,
            ) == Ok::<bool, opentide_semantics::env::Stop>(true),
        decreases h.slots@.len() - i,
    ))]
    while i < h.slots.len() {
        let right = wanted_to(h, i);
        let at_an_end = right == 0 || right >= h.wanted.len();
        let done = found.len() == h.wanted.len();
        let says_nothing =
            !h.slots[i].forbid || (at_an_end && !done) || (!at_an_end && right >= found.len());
        let clear = if says_nothing {
            Ok(true)
        } else {
            none_blocking(w, h, p, i, found, at)
        };
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                clear,
                #[trigger] formal::none_forbidden(search(*h, *p, f, s), all, (i + 1) as nat),
            ) by {
                let x = search(*h, *p, f, s);
                assert(formal::none_forbidden(x, all, i as nat) == Ok::<bool, opentide_semantics::env::Stop>(true));
                lemma_clear(x, all, (i + 1) as nat);
                lemma_blocking(*h, *p, all, i as int, f, s);
                lemma_alike_wanted(x, plain(*h), i as int, h.wanted@.len());
                assert(x.slots[i as int].step == h.slots@[i as int].step);
                assert(x.slots[i as int].forbid == h.slots@[i as int].forbid);
                assert(x.tables[h.slots@[i as int].step as int].len() == h.tables@[h.slots@[i as int].step as int]@.len());
            }
        }
        if !matches!(clear, Ok(true)) {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    clear,
                    #[trigger] formal::none_forbidden(search(*h, *p, f, s), all, h.slots@.len()),
                ) by {
                    let x = search(*h, *p, f, s);
                    assert(agrees(*w, clear, formal::none_forbidden(x, all, (i + 1) as nat)));
                    if formal::none_forbidden(x, all, (i + 1) as nat) != Ok::<bool, opentide_semantics::env::Stop>(true) {
                        lemma_blocked(x, all, (i + 1) as nat, h.slots@.len());
                    }
                }
            }
            return clear;
        }
        i += 1;
    }
    Ok(true)
}

/// Whether nothing rules out a whole occurrence.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        0 < found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] formal::allowed(search(*h, *p, f, s), found_of(found@)),
        ),
    decreases w.left, *p, 3nat,
)]
pub(crate) fn allowed(
    w: &Here<'_>,
    h: &Hunt<'_>,
    p: &Plan,
    found: &Vec<Met<'_>>,
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let r = if cut_off(h, found) || !has_settled(h, found) {
        Ok(false)
    } else {
        none_forbidden(w, h, p, found, at)
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            r,
            #[trigger] formal::allowed(search(*h, *p, f, s), found_of(found@)),
        ) by {
            let x = search(*h, *p, f, s);
            lemma_search(*w, *h, *p, f, s);
            lemma_alike_rules(x, plain(*h), found_of(found@));
            assert(x.slots.len() == h.slots@.len());
        }
    }
    r
}
