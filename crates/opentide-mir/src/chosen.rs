//! Some rows of a table, by their numbers: those of which a predicate is true,
//! and those the engine picks, in its order (specs/mir.md, "Keys, order and
//! frames").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope as Sees, Site, Table, each_row, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred as formal_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
use opentide_semantics::truth::Truth;

#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Environment};
#[cfg(verus_keep_ghost)]
use crate::given::{given_of, lacking};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::module::Predicate;
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::pred;
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::predicate_of;

verus! {

/// Some numbers, to the definition.
pub open(crate) spec fn to_ints(r: Result<Vec<usize>, Ended>) -> Result<Seq<int>, Ended> {
    match r {
        Ok(of) => Ok(ints_of(of@)),
        Err(why) => Err(why),
    }
}

/// The row with this number among some, where a predicate is true of it.
pub open(crate) spec fn of_passing(p: means::Predicate, table: Table, rows: Seq<int>) -> Family<
    Seq<int>,
> {
    |f: World, s: Sees|
        |k: int|
            match formal_pred(f, p, s.on(rows[k] as nat, table[rows[k]].row)) {
                Ok(Truth::True) => Ok(seq![rows[k]]),
                Ok(_) => Ok(Seq::empty()),
                Err(stop) => Err(stop),
            }
}

/// The rows a predicate keeps.
#[verifier::spinoff_prover]
proof fn lemma_passing(f: World, p: means::Predicate, table: Table, rows: Seq<int>, s: Sees)
    ensures
        formal::passing(saying(f, p), table, rows, s) == each_row(
            rows.len(),
            of_passing(p, table, rows)(f, s),
        ),
{
    broadcast use each_row_same;

}

} // verus!

/// The rows of which a predicate is true.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ints(r),
            #[trigger] formal::passing(saying(f, predicate_of(*p)), lines_of(table@), ints_of(rows@), s),
        ),
        r matches Ok(r) ==> are_rows(r@, table@.len() as int),
    decreases w.left, *p, 5nat,
)]
pub(crate) fn passing(
    w: &Here<'_>,
    p: &Predicate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<usize>, Ended> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_passing(predicate_of(*p), lines_of(table@), ints_of(rows@));
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(ints_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            are_rows(rows@, table@.len() as int),
            are_rows(out@, table@.len() as int),
            each_one == of_passing(predicate_of(*p), lines_of(table@), ints_of(rows@)),
            rows_give(*w, at, each_one, i as nat, Ok(ints_of(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let n = rows[i];
        let on = Scope {
            row: &table[n].row,
            ..at
        };
        let said = pred(w, p, on);
        proof_decl! {
            let ghost given = said;
            let ghost was = ints_of(out@);
            let ghost made = match given {
                Ok(Truth::True) => Ok(seq![n as int]),
                Ok(_) => Ok(Seq::<int>::empty()),
                Err(why) => Err(why),
            };
        }
        proof! {
            assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
            assert(ints_of(rows@)[i as int] == n);
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                made,
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(n as nat, record_of(table@[n as int].row));
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, given, formal_pred(f, predicate_of(*p), own)));
            }
            assert(gives(*w, at, each_one, i as int, made));
            lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, made);
        }
        match said {
            Ok(Truth::True) => {
                out.push(n);
                proof! { assert(ints_of(out@) =~= was + seq![n as int]); }
            }
            Ok(_) => {
                proof! { assert(was + Seq::<int>::empty() =~= was); }
            }
            Err(Ended::Row) => {}
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err::<Seq<int>, Ended>(why),
                        #[trigger] formal::passing(
                            saying(f, predicate_of(*p)),
                            lines_of(table@),
                            ints_of(rows@),
                            s,
                        ),
                    ) by {
                        lemma_passing(f, predicate_of(*p), lines_of(table@), ints_of(rows@), s);
                    }
                }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            Ok::<Seq<int>, Ended>(ints_of(out@)),
            #[trigger] formal::passing(saying(f, predicate_of(*p)), lines_of(table@), ints_of(rows@), s),
        ) by {
            lemma_passing(f, predicate_of(*p), lines_of(table@), ints_of(rows@), s);
        }
    }
    Ok(out)
}

/// Which numbers below `n` are among some.
#[verus_spec(r =>
    requires
        are_rows(rows@, n as int),
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i] == ints_of(rows@).contains(i),
)]
fn marks(rows: &Vec<usize>, n: usize) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= n,
            forall|i: int| 0 <= i < out@.len() ==> !(#[trigger] out@[i]),
        decreases n - out@.len(),
    ))]
    while out.len() < n {
        out.push(false);
    }
    let mut k: usize = 0;
    proof_decl! { let ghost all = ints_of(rows@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= rows@.len(),
            out@.len() == n,
            all == ints_of(rows@),
            are_rows(rows@, n as int),
            forall|i: int| 0 <= i < n ==> #[trigger] out@[i] == all.take(k as int).contains(i),
        decreases rows@.len() - k,
    ))]
    while k < rows.len() {
        out.set(rows[k], true);
        proof! {
            let (some, more) = (all.take(k as int), all.take(k + 1));
            assert(more =~= some.push(rows@[k as int] as int));
            assert forall|i: int| 0 <= i < n implies #[trigger] out@[i] == more.contains(i) by {
                if some.contains(i) {
                    let j = choose|j: int| 0 <= j < some.len() && some[j] == i;
                    assert(more[j] == i);
                }
                if more.contains(i) && i != rows@[k as int] {
                    let j = choose|j: int| 0 <= j < more.len() && more[j] == i;
                    assert(some[j] == i);
                }
                assert(more[k as int] == rows@[k as int]);
            }
        }
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    out
}

/// Some of a table's `n` rows in the order the engine picks.
#[verus_spec(r =>
    requires
        are_rows(rows@, n as int),
    ensures
        match r {
            Ok(r) => are_rows(r@, n as int) && forall|e: Env, site: Site|
                extends(e, given_of(*g)) ==> (#[trigger] picked(e, site, n as nat)).filter(
                    |i: int| ints_of(rows@).contains(i),
                ) == ints_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn as_picked(g: &Environment, rows: &Vec<usize>, n: usize) -> Result<Vec<usize>, Ended> {
    let all = order(g, n)?;
    let marked = marks(rows, n);
    let mut out: Vec<usize> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost is = |i: int| ints_of(rows@).contains(i);
        let ghost every = numbers_of(all@);
    }
    proof! {
        reveal(Seq::filter);
        assert(ints_of(out@) =~= every.take(0).filter(is));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len() == n,
            marked@.len() == n,
            forall|i: int| 0 <= i < n ==> #[trigger] all@[i] < n,
            forall|i: int| 0 <= i < n ==> #[trigger] marked@[i] == ints_of(rows@).contains(i),
            is == (|i: int| ints_of(rows@).contains(i)),
            every == numbers_of(all@),
            are_rows(out@, n as int),
            ints_of(out@) == every.take(i as int).filter(is),
        decreases n - i,
    ))]
    while i < n {
        proof_decl! { let ghost was = ints_of(out@); }
        proof! {
            reveal(Seq::filter);
            assert(every.take(i + 1).drop_last() =~= every.take(i as int));
            assert(every.take(i + 1).last() == all@[i as int]);
        }
        if marked[all[i]] {
            out.push(all[i]);
            proof! { assert(ints_of(out@) =~= was.push(all@[i as int] as int)); }
        }
        i += 1;
    }
    proof! { assert(every.take(i as int) =~= every); }
    Ok(out)
}
