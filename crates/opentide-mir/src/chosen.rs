//! Some rows of a table, by their numbers: those of which a predicate is true,
//! and those the engine picks, in its order (specs/mir.md, "Keys, order and
//! frames").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, held_parts, lemma_opened};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::one_predicate;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope as Sees, Site, Table, each_row, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self as formal, as_ordered, times_in};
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
        all_held(*w, one_predicate(predicate_of(*p))),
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
            all_held(*w, one_predicate(predicate_of(*p))),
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

verus! {

/// No row stands among some more often than there are rows, and a row more is
/// one more of its own.
proof fn lemma_times(rows: Seq<int>, k: int)
    requires
        0 <= k < rows.len(),
    ensures
        forall|i: int| #[trigger]
            times_in(rows.take(k + 1), i) == times_in(rows.take(k), i) + if rows[k] == i {
                1nat
            } else {
                0
            },
{
    assert(rows.take(k + 1).drop_last() =~= rows.take(k));
}

/// No row stands among some more often than there are rows.
proof fn lemma_at_most(rows: Seq<int>, i: int)
    ensures
        times_in(rows, i) <= rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_at_most(rows.drop_last(), i);
    }
}

} // verus!

/// How often each number below `n` stands among some.
#[verus_spec(r =>
    requires
        are_rows(rows@, n as int),
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i] == times_in(ints_of(rows@), i),
)]
fn times(rows: &Vec<usize>, n: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= n,
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == 0,
        decreases n - out@.len(),
    ))]
    while out.len() < n {
        out.push(0);
    }
    let mut k: usize = 0;
    let many = rows.len();
    proof_decl! { let ghost all = ints_of(rows@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= many,
            many == rows@.len(),
            out@.len() == n,
            all == ints_of(rows@),
            are_rows(rows@, n as int),
            forall|i: int| 0 <= i < n ==> #[trigger] out@[i] == times_in(all.take(k as int), i),
        decreases many - k,
    ))]
    while k < many {
        let row = rows[k];
        proof! {
            lemma_times(all, k as int);
            lemma_at_most(all.take(k as int), row as int);
        }
        let before = out[row];
        out.set(row, before + 1);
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
                extends(e, given_of(*g)) ==> as_ordered(
                    #[trigger] picked(e, site, n as nat),
                    ints_of(rows@),
                ) == ints_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn as_picked(g: &Environment, rows: &Vec<usize>, n: usize) -> Result<Vec<usize>, Ended> {
    let all = order(g, n)?;
    let often = times(rows, n);
    let mut out: Vec<usize> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = ints_of(rows@);
        let ghost every = numbers_of(all@);
    }
    proof! {
        assert(ints_of(out@) =~= as_ordered(every.take(0), of));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len() == n,
            often@.len() == n,
            forall|i: int| 0 <= i < n ==> #[trigger] all@[i] < n,
            forall|i: int| 0 <= i < n ==> #[trigger] often@[i] == times_in(of, i),
            every == numbers_of(all@),
            are_rows(out@, n as int),
            ints_of(out@) == as_ordered(every.take(i as int), of),
        decreases n - i,
    ))]
    while i < n {
        let row = all[i];
        proof_decl! { let ghost was = ints_of(out@); }
        proof! {
            assert(every.take(i + 1).drop_last() =~= every.take(i as int));
            assert(every.take(i + 1).last() == row as int);
        }
        let mut left = often[row];
        proof! { assert(was + Seq::new(0, |k: int| row as int) =~= was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                row < n,
                often@.len() == n,
                left <= often@[row as int],
                are_rows(out@, n as int),
                ints_of(out@) == was + Seq::new((often@[row as int] - left) as nat, |k: int| row as int),
            decreases left,
        ))]
        while left > 0 {
            proof_decl! { let ghost held = ints_of(out@); }
            out.push(row);
            left -= 1;
            proof! {
                assert(ints_of(out@) =~= held.push(row as int));
                assert(ints_of(out@) =~= was + Seq::new(
                    (often@[row as int] - left) as nat, |k: int| row as int));
            }
        }
        i += 1;
    }
    proof! { assert(every.take(i as int) =~= every); }
    Ok(out)
}
