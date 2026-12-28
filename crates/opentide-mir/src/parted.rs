//! The parts a partition of a `window` falls into: it "starts again before a
//! row for which `before` is true, and after one for which `after` is"
//! (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_both, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{maybe_predicate, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, both as formal_both};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Placed, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred as formal_pred, says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{holds_on, parts};
use opentide_semantics::truth::Truth;

use crate::family::both;
#[cfg(verus_keep_ghost)]
use crate::family::lemma_joined;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::{Ended, Lacks};
use crate::module::{Plan, Predicate};
use crate::ordered::{Stood, stood_again};
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of};
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::pred;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, plan_of, predicate_of};

verus! {

/// A predicate that may be left out, to the definition.
pub open(crate) spec fn test_if(p: Option<Predicate>) -> Option<means::Predicate> {
    match p {
        Some(p) => Some(predicate_of(p)),
        None => None,
    }
}

/// The parts, to the definition.
pub open(crate) spec fn all_parts(of: Seq<Vec<Stood>>) -> Seq<Seq<Placed>> {
    of.map_values(|x: Vec<Stood>| all_stood(x@))
}

/// The same, or why there are none.
pub open(crate) spec fn to_parts(r: Result<Vec<Vec<Stood>>, Ended>) -> Result<
    Seq<Seq<Placed>>,
    Ended,
> {
    match r {
        Ok(of) => Ok(all_parts(of@)),
        Err(why) => Err(why),
    }
}

/// Whether every part holds rows of a table with `n`.
pub open(crate) spec fn parts_stand(of: Seq<Vec<Stood>>, n: int, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> all_stand((#[trigger] of[i])@, n, many)
}

/// The tests of a `window`.
pub open(crate) spec fn tests_of(p: Plan) -> (Option<means::Predicate>, Option<means::Predicate>) {
    match p {
        Plan::Window { before, after, .. } => (test_if(before), test_if(after)),
        _ => (None, None),
    }
}

/// The parts of the first `n` rows.
pub open(crate) spec fn first_parts(
    f: World,
    tests: (Option<means::Predicate>, Option<means::Predicate>),
    table: Table,
    rows: Seq<Placed>,
    n: int,
    s: Sees,
) -> Fate<Seq<Seq<Placed>>> {
    parts(table, rows.take(n), says(f, tests.0), says(f, tests.1), s)
}

/// Whether a row starts a part, and whether it ends one.
pub open(crate) spec fn bounds(
    f: World,
    tests: (Option<means::Predicate>, Option<means::Predicate>),
    table: Table,
    row: int,
    s: Sees,
) -> Fate<(bool, bool)> {
    formal_both(
        holds_on(says(f, tests.0), table, row, s.part(0)),
        holds_on(says(f, tests.1), table, row, s.part(1)),
    )
}

/// Where the first rows stop, all of them do.
proof fn lemma_parts_stop(
    table: Table,
    rows: Seq<Placed>,
    before: Option<Says>,
    after: Option<Says>,
    s: Sees,
    k: int,
)
    requires
        0 <= k <= rows.len(),
        parts(table, rows.take(k), before, after, s) is Err,
    ensures
        parts(table, rows, before, after, s) == parts(table, rows.take(k), before, after, s),
    decreases rows.len(),
{
    if k < rows.len() {
        assert(rows.drop_last().take(k) =~= rows.take(k));
        lemma_parts_stop(table, rows.drop_last(), before, after, s, k);
    } else {
        assert(rows.take(k) =~= rows);
    }
}

} // verus!

/// Whether a predicate is true of a row; one that is left out is not.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, maybe_predicate(match *p { Some(p) => Some(predicate_of(p)), None => None })),
        row < table@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            holds_on(says(f, test_if(*p)), lines_of(table@), row as int, s),
        ),
    decreases w.left, *p, 1nat,
)]
pub(crate) fn holds(
    w: &Here<'_>,
    p: &Option<Predicate>,
    table: &Vec<Line>,
    row: usize,
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let Some(p) = p else {
        proof! { reveal(says); }
        return Ok(false);
    };
    let on = Scope {
        row: &table[row].row,
        ..at
    };
    let said = pred(w, p, on);
    proof! {
        reveal(says);
        assert(lines_of(table@)[row as int] == line_of(table@[row as int]));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            said,
            formal_pred(f, predicate_of(*p), s.on(row as nat, record_of(*table@[row as int].row))),
        ) by {
            assert(is_here(*w, on, f, s.on(row as nat, record_of(*table@[row as int].row))));
        }
    }
    match said {
        Ok(said) => Ok(matches!(said, Truth::True)),
        Err(why) => Err(why),
    }
}

/// Whether a row starts a part, and whether it ends one.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Window,
        row < table@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            bounds(f, tests_of(*p), lines_of(table@), row as int, s),
        ),
    decreases w.left, *p, 2nat,
)]
fn borders(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    row: usize,
    at: Scope<'_>,
) -> Result<(bool, bool), Ended> {
    let Plan::Window { before, after, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        // A test that is left out has no parts, which are held as any.
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        assert(plan(plan_of(*p)) + Seq::empty() =~= plan(plan_of(*p)));
        lemma_both(m, plan(plan_of(*p)), Seq::empty());
    }
    let starts = holds(w, before, table, row, at);
    let ends = holds(w, after, table, row, at);
    proof_decl! {
        let ghost (first, second) = (starts, ends);
    }
    let r = both(starts, ends);
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            r,
            bounds(f, tests_of(*p), lines_of(table@), row as int, s),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
            assert(is_here(*w, at, f, s.part(1)));
            lemma_joined(
                *w,
                first,
                second,
                holds_on(says(f, tests_of(*p).0), lines_of(table@), row as int, s.part(0)),
                holds_on(says(f, tests_of(*p).1), lines_of(table@), row as int, s.part(1)),
            );
        }
    }
    r
}

/// One row more, in the last part or in one of its own.
#[verus_spec(
    with
        Ghost(n): Ghost<int>,
        Ghost(many): Ghost<nat>,
    requires
        old(out)@.len() > 0,
        parts_stand(old(out)@, n, many),
        one.row < n,
        one.place@.len() == many,
    ensures
        all_parts(final(out)@) == ({
            let was = all_parts(old(out)@);
            let open = if starts {
                was.push(seq![stood_of(one)])
            } else {
                was.drop_last().push(was.last().push(stood_of(one)))
            };
            if ends {
                open.push(Seq::empty())
            } else {
                open
            }
        }),
        final(out)@.len() > 0,
        parts_stand(final(out)@, n, many),
)]
fn put(out: &mut Vec<Vec<Stood>>, one: Stood, starts: bool, ends: bool) {
    proof_decl! {
        let ghost was = all_parts(out@);
        let ghost open = if starts {
            was.push(seq![stood_of(one)])
        } else {
            was.drop_last().push(was.last().push(stood_of(one)))
        };
    }
    let mut last: Vec<Stood> = Vec::new();
    proof! { assert(all_stood(last@) =~= Seq::empty()); }
    if !starts {
        proof! { assert(was.last() == all_stood(out@.last()@)); }
        if let Some(open) = out.pop() {
            last = open;
        }
        proof! { assert(all_parts(out@) =~= was.drop_last()); }
    }
    proof_decl! {
        let ghost before = all_stood(last@);
        let ghost rest = all_parts(out@);
    }
    last.push(one);
    proof! { assert(all_stood(last@) =~= before.push(stood_of(one))); }
    out.push(last);
    proof! {
        assert(all_parts(out@) =~= rest.push(before.push(stood_of(one))));
        assert(Seq::empty().push(stood_of(one)) =~= seq![stood_of(one)]);
        assert(all_parts(out@) == open);
    }
    if ends {
        let none: Vec<Stood> = Vec::new();
        proof! { assert(all_stood(none@) =~= Seq::empty()); }
        out.push(none);
        proof! { assert(all_parts(out@) =~= open.push(Seq::empty())); }
    }
}

/// The parts some rows in order fall into.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Window,
        all_stand(rows@, table@.len() as int, many),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_parts(r),
            #[trigger] parts(
                lines_of(table@),
                all_stood(rows@),
                says(f, tests_of(*p).0),
                says(f, tests_of(*p).1),
                s,
            ),
        ),
        r matches Ok(r) ==> parts_stand(r@, table@.len() as int, many),
    decreases w.left, *p, 3nat,
)]
pub(crate) fn fallen(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    rows: &Vec<Stood>,
    at: Scope<'_>,
) -> Result<Vec<Vec<Stood>>, Ended> {
    let mut out: Vec<Vec<Stood>> = Vec::new();
    out.push(Vec::new());
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost all = all_stood(rows@);
        let ghost tests = tests_of(*p);
    }
    proof! {
        assert(all_stood(out@[0]@) =~= Seq::empty());
        assert(all_parts(out@) =~= seq![Seq::empty()]);
        assert(all.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            out@.len() > 0,
            lines == lines_of(table@),
            all == all_stood(rows@),
            tests == tests_of(*p),
            all_stand(rows@, table@.len() as int, many),
            parts_stand(out@, table@.len() as int, many),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                Ok(all_parts(out@)),
                first_parts(f, tests, lines, all, i as int, s),
            ),
            p is Window,
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = stood_again(&rows[i]);
        let found = borders(w, p, table, one.row, at);
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == stood_of(rows@[i as int]));
        }
        match found {
            Ok((starts, ends)) => {
                proof_with! { Ghost(table@.len() as int), Ghost(many) }
                put(&mut out, one, starts, ends);
            }
            Err(Ended::Row) => {
                proof! {
                    assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                        *w,
                        Ok(all_parts(out@)),
                        first_parts(f, tests, lines, all, i + 1, s),
                    ) by {
                        assert(agrees(*w, found, bounds(f, tests, lines, one.row as int, s)));
                        assert(agrees(
                            *w,
                            Ok(all_parts(out@)),
                            first_parts(f, tests, lines, all, i as int, s),
                        ));
                    }
                }
            }
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err::<Seq<Seq<Placed>>, Ended>(why),
                        #[trigger] parts(lines, all, says(f, tests.0), says(f, tests.1), s),
                    ) by {
                        assert(agrees(*w, found, bounds(f, tests, lines, one.row as int, s)));
                        assert(agrees(
                            *w,
                            Ok(all_parts(out@)),
                            first_parts(f, tests, lines, all, i as int, s),
                        ));
                        let own = bounds(f, tests, lines, one.row as int, s);
                        if own is Err && own != Err::<(bool, bool), Stop>(Stop::Row) {
                            assert(first_parts(f, tests, lines, all, i + 1, s) is Err);
                            lemma_parts_stop(
                                lines, all, says(f, tests.0), says(f, tests.1), s, i + 1);
                        }
                    }
                }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}
