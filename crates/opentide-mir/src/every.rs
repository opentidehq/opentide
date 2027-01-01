//! All occurrences of a `sequence` (specs/mir.md, "Sequences").

#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::plan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope as Sees, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Found};

use crate::budget::deeper;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::fits::{allowed, fits};
#[cfg(verus_keep_ghost)]
use crate::fits::{is_ready, lemma_search, search};
use crate::given::Ended;
use crate::hunt::{Hunt, Met, extends, may_follow};
#[cfg(verus_keep_ghost)]
use crate::hunt::{all_met, found_of, is_met, lemma_alike_extends, met_of, plain};
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::view::plan_of;
use crate::work::compare_with;

verus! {

/// Some occurrences, to the definition.
pub open(crate) spec fn founds_of(of: Seq<Vec<Met>>) -> Seq<Found> {
    of.map_values(|found: Vec<Met>| found_of(found@))
}

/// Some, or why there are none.
pub open(crate) spec fn to_founds(r: Result<Vec<Vec<Met>>, Ended>) -> Result<Seq<Found>, Ended> {
    match r {
        Ok(of) => Ok(founds_of(of@)),
        Err(why) => Err(why),
    }
}

/// Whether each is whole: a row for each wanted slot.
pub open(crate) spec fn all_whole(h: Hunt, of: Seq<Vec<Met>>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> {
            let found = (#[trigger] of[i])@;
            found.len() == h.wanted@.len() && found.len() > 0 && all_met(h, found)
        }
}

/// The occurrences that begin with these rows and the one with this number.
pub open(crate) spec fn of_next(h: Hunt, p: Plan, found: Found) -> Family<Seq<Found>> {
    |f: World, s: Sees|
        |i: int|
            {
                let x = search(h, p, f, s);
                let step = x.slots[x.wanted[found.len() as int]].step;
                let row = x.tables[step][i];
                if !formal::extends(x, found, row) {
                    Ok(Seq::empty())
                } else {
                    match formal::fits(x, step, row, found) {
                        Err(stop) => Err(stop),
                        Ok(false) => Ok(Seq::empty()),
                        Ok(true) => formal::every(x, found.push(row)),
                    }
                }
            }
}

/// They are all that begin with these rows.
#[verifier::spinoff_prover]
proof fn lemma_every(h: Hunt, p: Plan, found: Found, f: World, s: Sees)
    requires
        found.len() < h.wanted@.len(),
    ensures
        ({
            let x = search(h, p, f, s);
            let rows = x.tables[x.slots[x.wanted[found.len() as int]].step];
            formal::every(x, found) == each_row(rows.len(), of_next(h, p, found)(f, s))
        }),
{
    broadcast use each_row_same;

    let x = search(h, p, f, s);
    assert(x.wanted.len() == h.wanted@.len());
}

/// The same row can fill the next slot in every world.
pub(crate) proof fn lemma_extending(
    w: Here,
    h: Hunt,
    p: Plan,
    found: Found,
    row: Met,
    f: World,
    s: Sees,
)
    requires
        is_ready(w, h, p),
        crate::scope::suits(w, f),
        found.len() < h.wanted@.len(),
    ensures
        formal::extends(search(h, p, f, s), found, met_of(row)) == formal::extends(
            plain(h),
            found,
            met_of(row),
        ),
{
    let x = search(h, p, f, s);
    lemma_search(w, h, p, f, s);
    assert forall|i: int| 0 <= i < x.wanted.len() implies 0 <= x.slots[#[trigger] x.wanted[i]].step
        < x.seq.steps.len() by {
        assert(x.wanted[i] == h.wanted@[i]);
        let slot = h.wanted@[i] as int;
        assert(x.slots[slot].step == h.slots@[slot].step);
    }
    lemma_alike_extends(x, plain(h), found, met_of(row));
}

} // verus!

/// Some rows again.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(crate) fn copied<'a>(of: &Vec<Met<'a>>) -> Vec<Met<'a>> {
    let mut out: Vec<Met<'a>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i]);
        proof! { assert(out@ =~= of@.take(i + 1)); }
        i += 1;
    }
    proof! { assert(out@ =~= of@); }
    out
}

/// Some rows and one more.
#[verus_spec(r =>
    requires
        all_met(*h, found@),
        is_met(*h, row),
    ensures
        found_of(r@) == found_of(found@).push(met_of(row)),
        r@.len() == found@.len() + 1,
        all_met(*h, r@),
)]
pub(crate) fn with_one<'a>(
    #[expect(unused_variables, reason = "the contract speaks of it")] h: &Hunt<'a>,
    found: &Vec<Met<'a>>,
    row: Met<'a>,
) -> Vec<Met<'a>> {
    let mut out: Vec<Met<'a>> = Vec::with_capacity(found.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            out@ == found@.take(i as int),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        out.push(found[i]);
        proof! { assert(out@ =~= found@.take(i + 1)); }
        i += 1;
    }
    out.push(row);
    proof! {
        assert(out@ =~= found@.push(row));
        assert(found_of(out@) =~= found_of(found@).push(met_of(row)));
    }
    out
}

/// Some occurrences and more.
#[verus_spec(r =>
    requires
        all_whole(*h, first@),
        all_whole(*h, more@),
    ensures
        founds_of(r@) == founds_of(first@) + founds_of(more@),
        all_whole(*h, r@),
)]
fn put_together<'a>(
    #[expect(unused_variables, reason = "the contract speaks of it")] h: &Hunt<'a>,
    first: Vec<Vec<Met<'a>>>,
    more: Vec<Vec<Met<'a>>>,
) -> Vec<Vec<Met<'a>>> {
    let (mut out, mut more) = (first, more);
    proof! {
        let both = out@ + more@;
        assert(founds_of(both) =~= founds_of(out@) + founds_of(more@));
        assert forall|k: int| 0 <= k < both.len() implies {
            let found = (#[trigger] both[k])@;
            found.len() == h.wanted@.len() && found.len() > 0 && all_met(*h, found)
        } by {
            if k < out@.len() {
                assert(both[k] == out@[k]);
            } else {
                assert(both[k] == more@[k - out@.len()]);
            }
        }
    }
    out.append(&mut more);
    out
}

/// "`every`: all occurrences" that begin with these rows.
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            #[trigger] formal::every(search(*h, *p, f, s), found_of(found@)),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 5nat + 2 * (h.wanted@.len() - found@.len()) as nat, 2nat,
)]
pub(crate) fn every<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    found: &Vec<Met<'a>>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let on = deeper(w, at)?;
    w.budget.spend(found.len() as u64)?;
    if found.len() < h.wanted.len() {
        let step = h.slots[h.wanted[found.len()]].step;
        w.budget.compare(h.tables[step].len())?;
        if !found.is_empty() {
            compare_with(w.budget, &found[0].of.key, h.tables[step].len())?;
        }
    }
    every_here(w, h, p, found, on)
}

/// Rows for every wanted slot: they are an occurrence, if they are allowed.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        found@.len() == h.wanted@.len(),
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            #[trigger] formal::every(search(*h, *p, f, s), found_of(found@)),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 5nat, 0nat,
)]
fn whole_here<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    found: &Vec<Met<'a>>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let mut out: Vec<Vec<Met<'a>>> = Vec::new();
    proof_decl! { let ghost all = found_of(found@); }
    proof! {
        assert(founds_of(out@) =~= Seq::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies search(
            *h,
            *p,
            f,
            s,
        ).wanted.len() == h.wanted@.len() by {}
    }
    if !found.is_empty() && allowed(w, h, p, found, at)? {
        out.push(copied(found));
        proof! { assert(founds_of(out@) =~= seq![all]); }
    }
    Ok(out)
}

/// The same, where it is counted.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            #[trigger] formal::every(search(*h, *p, f, s), found_of(found@)),
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 5nat + 2 * (h.wanted@.len() - found@.len()) as nat, 1nat,
)]
fn every_here<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    found: &Vec<Met<'a>>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    if found.len() >= h.wanted.len() {
        return whole_here(w, h, p, found, at);
    }
    let mut out: Vec<Vec<Met<'a>>> = Vec::new();
    proof_decl! { let ghost all = found_of(found@); }
    proof! {
        assert(founds_of(out@) =~= Seq::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies search(
            *h,
            *p,
            f,
            s,
        ).wanted.len() == h.wanted@.len() by {}
    }
    let step = h.slots[h.wanted[found.len()]].step;
    let rows = &h.tables[step];
    let mut i: usize = 0;
    proof_decl! { let ghost each_one = of_next(*h, *p, all); }
    proof! { lemma_no_rows(*w, at, each_one); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            is_ready(*w, *h, *p),
            found@.len() < h.wanted@.len(),
            all_met(*h, found@),
            step == h.slots@[h.wanted@[found@.len() as int] as int].step,
            step < h.limits@.len(),
            *rows == h.tables@[step as int],
            all_met(*h, rows@),
            all == found_of(found@),
            each_one == of_next(*h, *p, all),
            rows_give(*w, at, each_one, i as nat, Ok(founds_of(out@))),
            all_whole(*h, out@),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let row = rows[i];
        proof_decl! { let ghost was = founds_of(out@); }
        // Most rows are of another key, or too far: nothing is made of them.
        if !found.is_empty() && !may_follow(h, found, row) {
            proof! {
                let none = Ok::<Seq<Found>, Ended>(Seq::empty());
                lemma_made(*w, at, *h, *p, all, step as int, i as int, row, none);
                lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, none);
                assert(was + Seq::<Found>::empty() =~= was);
            }
            i += 1;
            continue;
        }
        let made = next(w, h, p, found, step, row, at);
        proof! {
            lemma_made(*w, at, *h, *p, all, step as int, i as int, row, to_founds(made));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, to_founds(made));
        }
        match made {
            Ok(more) => out = put_together(h, out, more),
            Err(Ended::Row) => {}
            Err(why) => {
                proof! { lemma_all_made(*w, at, *h, *p, all, step as int, Err(why)); }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! { lemma_all_made(*w, at, *h, *p, all, step as int, Ok(founds_of(out@))); }
    Ok(out)
}

verus! {

/// What was made of a row is what the definition makes of it.
#[verifier::spinoff_prover]
proof fn lemma_made(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    found: Found,
    step: int,
    i: int,
    row: Met,
    made: Result<Seq<Found>, Ended>,
)
    requires
        is_ready(w, h, p),
        found.len() < h.wanted@.len(),
        step == h.slots@[h.wanted@[found.len() as int] as int].step,
        0 <= step < h.limits@.len(),
        0 <= i < h.tables@[step]@.len(),
        row == h.tables@[step]@[i],
        forall|f: World, s: Sees| #[trigger]
            is_here(w, at, f, s) ==> agrees(
                w,
                made,
                if !formal::extends(plain(h), found, met_of(row)) {
                    Ok(Seq::empty())
                } else {
                    match formal::fits(search(h, p, f, s), step, met_of(row), found) {
                        Err(stop) => Err(stop),
                        Ok(false) => Ok(Seq::empty()),
                        Ok(true) => formal::every(search(h, p, f, s), found.push(met_of(row))),
                    }
                },
            ),
    ensures
        gives(w, at, of_next(h, p, found), i, made),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        made,
        #[trigger] of_next(h, p, found)(f, s)(i),
    ) by {
        let x = search(h, p, f, s);
        lemma_extending(w, h, p, found, row, f, s);
        assert(x.wanted[found.len() as int] == h.wanted@[found.len() as int]);
        assert(x.slots[h.wanted@[found.len() as int] as int].step == step);
        assert(x.tables[step][i] == met_of(row));
    }
}

/// What all rows give together is what the definition gives.
#[verifier::spinoff_prover]
proof fn lemma_all_made(
    w: Here,
    at: Scope,
    h: Hunt,
    p: Plan,
    found: Found,
    step: int,
    r: Result<Seq<Found>, Ended>,
)
    requires
        crate::hunt::is_sound(h),
        found.len() < h.wanted@.len(),
        step == h.slots@[h.wanted@[found.len() as int] as int].step,
        rows_give(w, at, of_next(h, p, found), h.tables@[step]@.len(), r),
    ensures
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                #[trigger] formal::every(search(h, p, f, s), found),
            ),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        r,
        #[trigger] formal::every(search(h, p, f, s), found),
    ) by {
        lemma_rows_here(h, p, found, step, f, s);
    }
}

/// The rows of the next slot's step are these.
proof fn lemma_rows_here(h: Hunt, p: Plan, found: Found, step: int, f: World, s: Sees)
    requires
        crate::hunt::is_sound(h),
        found.len() < h.wanted@.len(),
        step == h.slots@[h.wanted@[found.len() as int] as int].step,
    ensures
        formal::every(search(h, p, f, s), found) == each_row(
            h.tables@[step]@.len(),
            of_next(h, p, found)(f, s),
        ),
{
    lemma_every(h, p, found, f, s);
    let x = search(h, p, f, s);
    assert(x.wanted[found.len() as int] == h.wanted@[found.len() as int]);
    assert(x.slots[h.wanted@[found.len() as int] as int].step == step);
    assert(x.tables[step].len() == h.tables@[step]@.len());
}

} // verus!

/// The occurrences that begin with some rows and this one, if it can be the
/// next.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        is_ready(*w, *h, *p),
        found@.len() < h.wanted@.len(),
        all_met(*h, found@),
        is_met(*h, row),
        step < h.limits@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_founds(r),
            if !formal::extends(plain(*h), found_of(found@), met_of(row)) {
                Ok(Seq::empty())
            } else {
                match formal::fits(search(*h, *p, f, s), step as int, met_of(row), found_of(found@)) {
                    Err(stop) => Err(stop),
                    Ok(false) => Ok(Seq::empty()),
                    Ok(true) => formal::every(
                        search(*h, *p, f, s),
                        found_of(found@).push(met_of(row)),
                    ),
                }
            },
        ),
        r matches Ok(r) ==> all_whole(*h, r@),
    decreases w.left, *p, 4nat + 2 * (h.wanted@.len() - found@.len()) as nat,
)]
fn next<'a>(
    w: &Here<'_>,
    h: &Hunt<'a>,
    p: &Plan,
    found: &Vec<Met<'a>>,
    step: usize,
    row: Met<'a>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    if extends(h, found, row) && fits(w, h, p, step, row, found, at)? {
        return every(w, h, p, &with_one(h, found, row), at);
    }
    let none = Vec::new();
    proof! { assert(founds_of(none@) =~= Seq::empty()); }
    Ok(none)
}
