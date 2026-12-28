//! Which rows of the two sides of a `join` match: "pairs of rows equal on
//! every `on` pair for which `where` is true" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_each_pair, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{each_pair, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::side_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self as formal, KeyedBy, RowKey, as_keys, read_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred as formal_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{share, side_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use opentide_semantics::words::{ListKey, MissingKey};

#[cfg(verus_keep_ghost)]
use crate::by_key::{missing_if, to_keys};
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops,
};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::keyed::{keys_of, same_keys};
#[cfg(verus_keep_ghost)]
use crate::keyed::{row_key_of, row_keys_of};
use crate::module::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::parted::test_if;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope, Sides};
#[cfg(verus_keep_ghost)]
use crate::scope::{sides_of, suits};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_value, to_values};
use crate::terms::{pred, term};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, ends_of, module_of, plan_of, predicate_of, term_of};
use crate::work::compare_keys;

/// The keys of a row, those that stand alone among them.
pub(crate) type Keys = Vec<Option<Vec<Value>>>;

verus! {

/// The terms of a side.
pub open(crate) spec fn side_terms(p: Plan, first: bool) -> Seq<means::Term> {
    match p {
        Plan::Join { on, .. } => Seq::new(
            ends_of(on).len(),
            |i: int|
                if first {
                    ends_of(on)[i].0
                } else {
                    ends_of(on)[i].1
                },
        ),
        _ => arbitrary(),
    }
}

/// How the rows of a side are keyed.
pub open(crate) spec fn side_by(f: World, p: Plan, first: bool) -> KeyedBy {
    match p {
        Plan::Join { on, missing, list, .. } => side_of(
            f,
            ends_of(on),
            missing_if(missing),
            chosen(list),
            first,
        ),
        _ => arbitrary(),
    }
}

/// The key options that every world takes.
#[verifier::opaque]
pub open(crate) spec fn sides_by(w: Here, p: Plan, how: (MissingKey, ListKey)) -> bool {
    forall|f: World| #[trigger]
        suits(w, f) ==> side_by(f, p, true).missing == how.0 && side_by(f, p, true).list == how.1
}

/// The values of the key terms of a row.
proof fn lemma_side(f: World, p: Plan, first: bool, s: Sees)
    requires
        p is Join,
    ensures
        read_all(side_by(f, p, first).terms, s) == each(
            side_terms(p, first).len(),
            nth_term(f, side_terms(p, first), s),
        ),
        side_by(f, p, first).missing == side_by(f, p, true).missing,
        side_by(f, p, first).list == side_by(f, p, true).list,
{
    broadcast use each_same;

    let of = side_by(f, p, first).terms;
    let xs = side_terms(p, first);
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] nth_term(f, xs, s)(k) == (of[k])(
        s.part(k as nat),
    ) by {}
}

/// The keys of the row with this number; none for a row that goes.
pub open(crate) spec fn of_side(p: Plan, first: bool, table: Table) -> Family<Seq<RowKey>> {
    |f: World, s: Sees|
        |i: int|
            match formal::row_keys(side_by(f, p, first), s.on(i as nat, table[i].row)) {
                Err(Stop::Row) => Ok(Seq::empty()),
                out => out,
            }
}

/// They are what the definition reads.
pub(crate) proof fn lemma_side_keys(f: World, p: Plan, first: bool, table: Table, s: Sees)
    ensures
        side_keys(side_by(f, p, first), table, s) == each(
            table.len(),
            of_side(p, first, table)(f, s),
        ),
{
    broadcast use each_same;

    let by = side_by(f, p, first);
    let theirs = |i: int|
        match formal::row_keys(by, s.on(i as nat, table[i].row)) {
            Err(Stop::Row) => Ok(Seq::empty()),
            out => out,
        };
    let ours = of_side(p, first, table)(f, s);
    assert forall|i: int| 0 <= i < table.len() implies #[trigger] theirs(i) == ours(i) by {}
    assert(each(table.len(), theirs) == each(table.len(), ours));
}

/// The keys of some rows, to the definition.
pub open(crate) spec fn all_keys(of: Seq<Keys>) -> Seq<Seq<RowKey>> {
    of.map_values(|k: Keys| row_keys_of(k@))
}

/// The same, or why there are none.
pub open(crate) spec fn to_all_keys(r: Result<Vec<Keys>, Ended>) -> Result<
    Seq<Seq<RowKey>>,
    Ended,
> {
    match r {
        Ok(of) => Ok(all_keys(of@)),
        Err(why) => Err(why),
    }
}

} // verus!

/// The values of the key terms of a side.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, each_pair(ends_of(*on)).flatten()),
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Join { on: own, .. } && *own == *on,
    ensures
        all_give(
            *w,
            at,
            of_terms(side_terms(*p, first)),
            side_terms(*p, first).len(),
            to_values(r),
        ),
    decreases w.left, *on, 0nat,
)]
fn side_values(
    w: &Here<'_>,
    #[expect(unused_variables, reason = "the contract speaks of it")] p: &Plan,
    on: &Vec<(Term, Term)>,
    first: bool,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(on.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost xs = side_terms(*p, first);
        let ghost each_one = of_terms(xs);
    }
    proof! {
        lemma_none(*w, at, each_one);
        assert(values_of(out) =~= Seq::empty());
        assert forall|k: int| 0 <= k < on@.len() implies #[trigger] xs[k] == if first {
            term_of(on@[k].0)
        } else {
            term_of(on@[k].1)
        } by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, each_pair(ends_of(*on)).flatten()),
            all_held(*w, plan(plan_of(*p))),
            i <= on@.len(),
            xs.len() == on@.len(),
            xs == side_terms(*p, first),
            forall|k: int| 0 <= k < on@.len() ==> #[trigger] xs[k] == if first {
                term_of(on@[k].0)
            } else {
                term_of(on@[k].1)
            },
            each_one == of_terms(xs),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }),
        decreases on@.len() - i,
    ))]
    while i < on.len() {
        proof! { broadcast use lemma_each_pair; }
        let made = if first {
            term(w, &on[i].0, at)
        } else {
            term(w, &on[i].1, at)
        };
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_value(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(xs[i as int] == xs[i as int]);
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_value(made)));
        }
        match made {
            Ok(v) => {
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Ok(value_of(v))); }
                proof_decl! { let ghost before = values_of(out); }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! { lemma_stops(*w, at, each_one, i as nat, on@.len(), if gone { Err(Ended::Row) } else { Ok(values_of(out)) }, why); }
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

/// The keys of a row of a side.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
        sides_by(*w, *p, how),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_keys(r),
            #[trigger] formal::row_keys(side_by(f, *p, first), s),
        ),
    decreases w.left, *p, 1nat,
)]
fn keys_of_row(
    w: &Here<'_>,
    p: &Plan,
    how: (MissingKey, ListKey),
    first: bool,
    at: Scope<'_>,
) -> Result<Keys, Ended> {
    let Plan::Join { on, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let found = side_values(w, p, on, first, at);
    proof_decl! { let ghost given = to_values(found); }
    let r = match found {
        Ok(values) => Ok(keys_of(&values, how.0, how.1)),
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_keys(r),
            #[trigger] formal::row_keys(side_by(f, *p, first), s),
        ) by {
            reveal(sides_by);
            lemma_side(f, *p, first, s);
            assert(suits(*w, f));
            let xs = side_terms(*p, first);
            assert(agrees(*w, given, each(xs.len(), of_terms(xs)(f, s))));
        }
    }
    r
}

/// The keys of every row of a side.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
        sides_by(*w, *p, how),
    ensures
        all_give(
            *w,
            at,
            of_side(*p, first, lines_of(rows@)),
            rows@.len(),
            to_all_keys(r),
        ),
        r matches Ok(r) ==> r@.len() == rows@.len(),
    decreases w.left, *p, 2nat,
)]
pub(crate) fn keys_of_side(
    w: &Here<'_>,
    p: &Plan,
    how: (MissingKey, ListKey),
    first: bool,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Keys>, Ended> {
    let mut out: Vec<Keys> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(rows@);
        let ghost each_one = of_side(*p, first, lines);
    }
    proof! {
        lemma_none(*w, at, each_one);
        assert(all_keys(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            out@.len() == i,
            p is Join,
            sides_by(*w, *p, how),
            lines == lines_of(rows@),
            each_one == of_side(*p, first, lines),
            all_give(*w, at, each_one, i as nat, Ok(all_keys(out@))),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let on = Scope {
            row: &rows[i].row,
            ..at
        };
        let found = keys_of_row(w, p, how, first, on);
        proof_decl! { let ghost given = to_keys(found); }
        let made = match found {
            Err(Ended::Row) => Ok(Vec::new()),
            found => found,
        };
        proof! {
            if given == Err::<Seq<RowKey>, Ended>(Ended::Row) {
                assert(to_keys(made)->Ok_0 =~= Seq::empty());
            }
            assert(lines[i as int] == line_of(rows@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_keys(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                let own = s.on(i as nat, record_of(*rows@[i as int].row));
                assert(is_here(*w, on, f, own));
                assert(agrees(*w, given, formal::row_keys(side_by(f, *p, first), own)));
            }
            assert(gives(*w, at, each_one, i as int, to_keys(made)));
        }
        match made {
            Ok(keys) => {
                proof_decl! { let ghost before = all_keys(out@); }
                proof! { lemma_next(*w, at, each_one, i as nat, Ok(before), Ok(row_keys_of(keys@))); }
                out.push(keys);
                proof! { assert(all_keys(out@) =~= before.push(row_keys_of(out@[i as int]@))); }
            }
            Err(why) => {
                proof! {
                    lemma_stops(*w, at, each_one, i as nat, rows@.len(), Ok(all_keys(out@)), why);
                }
                return Err(why);
            }
        }
        i += 1;
    }
    Ok(out)
}

/// Whether a key is one of a row's.
#[verus_spec(r =>
    ensures
        r == exists|j: int| 0 <= j < all@.len() && (#[trigger] row_keys_of(all@)[j]) is Some
            && as_keys(values_of(*one)) == as_keys(row_keys_of(all@)[j]->0),
)]
fn among(one: &Vec<Value>, all: &Keys) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] row_keys_of(all@)[j]) is Some
                && as_keys(values_of(*one)) == as_keys(row_keys_of(all@)[j]->0)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(row_keys_of(all@)[i as int] == row_key_of(all@[i as int])); }
        if let Some(key) = &all[i] {
            if same_keys(one, key) {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether two rows share a key.
#[verus_spec(r =>
    ensures
        r == share(row_keys_of(a@), row_keys_of(b@)),
)]
pub(crate) fn shared(a: &Keys, b: &Keys) -> bool {
    let mut i: usize = 0;
    proof_decl! { let ghost (x, y) = (row_keys_of(a@), row_keys_of(b@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            x == row_keys_of(a@),
            y == row_keys_of(b@),
            forall|k: int, j: int| 0 <= k < i && 0 <= j < y.len() && (#[trigger] x[k]) is Some && (
            #[trigger] y[j]) is Some ==> as_keys(x[k]->0) != as_keys(y[j]->0),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        proof! { assert(x[i as int] == row_key_of(a@[i as int])); }
        if let Some(key) = &a[i] {
            if among(key, b) {
                return true;
            }
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a pair meets the condition.
pub open(crate) spec fn met_by(
    f: World,
    p: Plan,
    left: Record,
    right: Record,
    j: int,
    s: Sees,
) -> Fate<bool> {
    match p {
        Plan::Join { condition: Some(says), .. } => match formal_pred(
            f,
            predicate_of(says),
            s.on(j as nat, Seq::empty()).beside("left"@, left).beside("right"@, right),
        ) {
            Ok(Truth::True) => Ok(true),
            Ok(_) => Ok(false),
            Err(stop) => Err(stop),
        },
        _ => Ok(true),
    }
}

/// The two sides with their keys.
#[cfg(verus_keep_ghost)]
pub ghost struct Both {
    /// The left rows.
    pub left: Table,
    /// The right rows.
    pub right: Table,
    /// The keys of the left rows.
    pub left_keys: Seq<Seq<RowKey>>,
    /// The keys of the right rows.
    pub right_keys: Seq<Seq<RowKey>>,
}

/// The right row with this number, where the left one matches it.
pub open(crate) spec fn of_match(p: Plan, of: Both, i: int) -> Family<Seq<int>> {
    |f: World, s: Sees|
        |j: int|
            if !share(of.left_keys[i], of.right_keys[j]) {
                Ok(Seq::empty())
            } else {
                match met_by(f, p, of.left[i].row, of.right[j].row, j, s) {
                    Ok(true) => Ok(seq![j]),
                    Ok(false) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                }
            }
}

/// The right rows that the left row with this number matches.
pub open(crate) spec fn of_matches(p: Plan, of: Both) -> Family<Seq<int>> {
    |f: World, s: Sees| |i: int| each_row(of.right.len(), of_match(p, of, i)(f, s.part(i as nat)))
}

/// The matches of some rows, to the definition.
pub open(crate) spec fn all_matches(of: Seq<Vec<usize>>) -> Seq<Seq<int>> {
    of.map_values(|rows: Vec<usize>| ints_of(rows@))
}

/// The same, or why there are none.
pub open(crate) spec fn to_matches(r: Result<Vec<Vec<usize>>, Ended>) -> Result<
    Seq<Seq<int>>,
    Ended,
> {
    match r {
        Ok(of) => Ok(all_matches(of@)),
        Err(why) => Err(why),
    }
}

/// Some numbers of rows, or why there are none.
pub open(crate) spec fn to_ints(r: Result<Vec<usize>, Ended>) -> Result<Seq<int>, Ended> {
    match r {
        Ok(of) => Ok(ints_of(of@)),
        Err(why) => Err(why),
    }
}

/// What meeting the condition makes of the row with this number.
spec fn to_match(met: Result<bool, Ended>, j: int) -> Result<Seq<int>, Ended> {
    match met {
        Ok(true) => Ok(seq![j]),
        Ok(false) => Ok(Seq::empty()),
        Err(why) => Err(why),
    }
}

/// Whether all of these are numbers of rows of a table with `n`.
pub open(crate) spec fn all_rows_of(of: Seq<Vec<usize>>, n: int) -> bool {
    forall|i: int| 0 <= i < of.len() ==> are_rows((#[trigger] of[i])@, n)
}

/// Both sides, of what was read.
pub open(crate) spec fn both_of(of: Pairing) -> Both {
    Both {
        left: lines_of(of.left@),
        right: lines_of(of.right@),
        left_keys: all_keys(of.left_keys@),
        right_keys: all_keys(of.right_keys@),
    }
}

/// Whether every row has its keys.
pub open(crate) spec fn is_paired(of: Pairing) -> bool {
    of.left_keys@.len() == of.left@.len() && of.right_keys@.len() == of.right@.len()
}

} // verus!

/// The two sides with their keys.
#[verus_verify]
pub(crate) struct Pairing<'a> {
    /// The left rows.
    pub(crate) left: &'a Vec<Line>,
    /// The right rows.
    pub(crate) right: &'a Vec<Line>,
    /// The keys of the left rows.
    pub(crate) left_keys: Vec<Keys>,
    /// The keys of the right rows.
    pub(crate) right_keys: Vec<Keys>,
}

/// Whether a pair meets the condition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
    ensures
        forall|f: World, s: Sees, j: int| is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            #[trigger] met_by(f, *p, record_of(*left), record_of(*right), j, s),
        ),
    decreases w.left, *p, 0nat,
)]
fn meets(w: &Here<'_>, p: &Plan, left: &Row, right: &Row, at: Scope<'_>) -> Result<bool, Ended> {
    let Plan::Join {
        condition: Some(says),
        ..
    } = p
    else {
        return Ok(true);
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let row: Row = Vec::new();
    let one = Sides::One(at.of, "left", left);
    let two = Sides::One(&one, "right", right);
    let on = Scope {
        row: &row,
        of: &two,
        ..at
    };
    let said = pred(w, says, on);
    proof! {
        assert(record_of(row) =~= Seq::empty());
        assert(sides_of(one) == sides_of(*at.of).insert("left"@, record_of(*left)));
        assert(sides_of(two) == sides_of(one).insert("right"@, record_of(*right)));
        assert forall|f: World, s: Sees, j: int| is_here(*w, at, f, s) implies agrees(
            *w,
            said,
            #[trigger] formal_pred(
                f,
                predicate_of(*says),
                s.on(j as nat, Seq::empty()).beside("left"@, record_of(*left)).beside(
                    "right"@,
                    record_of(*right),
                ),
            ),
        ) by {
            assert(is_here(
                *w,
                on,
                f,
                s.on(j as nat, Seq::empty()).beside("left"@, record_of(*left)).beside(
                    "right"@,
                    record_of(*right),
                ),
            ));
        }
    }
    Ok(matches!(said?, Truth::True))
}

/// The right rows that a left one matches.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
        is_paired(*of),
        i < of.left@.len(),
    ensures
        rows_give(*w, at, of_match(*p, both_of(*of), i as int), of.right@.len(), to_ints(r)),
        r matches Ok(r) ==> are_rows(r@, of.right@.len() as int),
    decreases w.left, *p, 1nat,
)]
fn matches_of(
    w: &Here<'_>,
    p: &Plan,
    of: &Pairing<'_>,
    i: usize,
    at: Scope<'_>,
) -> Result<Vec<usize>, Ended> {
    compare_keys(w.budget, &of.left_keys[i], &of.right_keys)?;
    let mut out: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    proof_decl! {
        let ghost both = both_of(*of);
        let ghost each_one = of_match(*p, both, i as int);
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(ints_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            j <= of.right@.len(),
            is_paired(*of),
            i < of.left@.len(),
            both == both_of(*of),
            each_one == of_match(*p, both, i as int),
            are_rows(out@, of.right@.len() as int),
            rows_give(*w, at, each_one, j as nat, Ok(ints_of(out@))),
        decreases of.right@.len() - j,
    ))]
    while j < of.right.len() {
        let same = shared(&of.left_keys[i], &of.right_keys[j]);
        let met = if same {
            meets(w, p, &of.left[i].row, &of.right[j].row, at)
        } else {
            Ok(false)
        };
        proof_decl! {
            let ghost was = ints_of(out@);
            let ghost given = to_match(met, j as int);
        }
        proof! {
            assert(both.left[i as int] == line_of(of.left@[i as int]));
            assert(both.right[j as int] == line_of(of.right@[j as int]));
            assert(both.left_keys[i as int] == row_keys_of(of.left_keys@[i as int]@));
            assert(both.right_keys[j as int] == row_keys_of(of.right_keys@[j as int]@));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                given,
                #[trigger] each_one(f, s)(j as int),
            ) by {
                if same {
                    assert(agrees(
                        *w,
                        met,
                        met_by(
                            f,
                            *p,
                            both.left[i as int].row,
                            both.right[j as int].row,
                            j as int,
                            s,
                        ),
                    ));
                }
            }
            assert(gives(*w, at, each_one, j as int, given));
            lemma_more_rows(*w, at, each_one, j as nat, of.right@.len(), was, given);
            assert(was + Seq::<int>::empty() =~= was);
        }
        match met {
            Ok(true) => {
                out.push(j);
                proof! { assert(ints_of(out@) =~= was + seq![j as int]); }
            }
            Ok(false) | Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        j += 1;
    }
    w.budget.make(out.len())?;
    Ok(out)
}

/// The right rows that each left one matches.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
        is_paired(*of),
    ensures
        all_give(*w, at, of_matches(*p, both_of(*of)), of.left@.len(), to_matches(r)),
        r matches Ok(r) ==> r@.len() == of.left@.len() && all_rows_of(
            r@,
            of.right@.len() as int,
        ),
    decreases w.left, *p, 2nat,
)]
pub(crate) fn every_match(
    w: &Here<'_>,
    p: &Plan,
    of: &Pairing<'_>,
    at: Scope<'_>,
) -> Result<Vec<Vec<usize>>, Ended> {
    let mut out: Vec<Vec<usize>> = Vec::with_capacity(of.left.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost both = both_of(*of);
        let ghost each_one = of_matches(*p, both);
    }
    proof! {
        lemma_none(*w, at, each_one);
        assert(all_matches(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= of.left@.len(),
            !gone ==> out@.len() == i,
            p is Join,
            is_paired(*of),
            both == both_of(*of),
            each_one == of_matches(*p, both),
            all_rows_of(out@, of.right@.len() as int),
            all_give(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_matches(out@)) }),
        decreases of.left@.len() - i,
    ))]
    while i < of.left.len() {
        let made = matches_of(w, p, of, i, at);
        proof! {
            assert(both.right.len() == of.right@.len());
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_ints(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_ints(made)));
        }
        match made {
            Ok(rows) => {
                proof_decl! { let ghost before = all_matches(out@); }
                proof! { lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_matches(out@)) }, Ok(ints_of(rows@))); }
                out.push(rows);
                proof! { assert(all_matches(out@) =~= before.push(ints_of(out@[out@.len() - 1]@))); }
            }
            Err(Ended::Row) => {
                proof! {
                    lemma_next(*w, at, each_one, i as nat, if gone { Err(Ended::Row) } else { Ok(all_matches(out@)) }, Err(Ended::Row));
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    lemma_stops(
                        *w, at, each_one, i as nat, of.left@.len(), if gone { Err(Ended::Row) } else { Ok(all_matches(out@)) }, why);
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
