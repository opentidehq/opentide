//! "One row per occurrence" of a `sequence`: each step's columns under its
//! name, and the times of its first and last row (specs/mir.md, "Sequences").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope as Sees, Site, behind, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::under;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Entry, Found};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over, value_at};

use crate::behind::{Behind, Union};
use crate::budget::Budget;
use crate::columns::own_value;
use crate::constant::set;
use crate::entered::Entered;
use crate::every::copied;
#[cfg(verus_keep_ghost)]
use crate::every::{all_whole, founds_of};
#[cfg(verus_keep_ghost)]
use crate::fits::{is_hunt, is_ready, lemma_step, search};
use crate::given::{Ended, Given, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{Lacks, given_by, lacking};
use crate::hunt::{Hunt, Met, end_of, one_key};
#[cfg(verus_keep_ghost)]
use crate::hunt::{all_met, found_of, lemma_alike_ends, met_of, plain};
use crate::keyed::again;
use crate::module::Plan;
use crate::path::{name_under, row_under};
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
#[cfg(verus_keep_ghost)]
use crate::scope::{Here, suits};
use crate::stirred::row_over;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

verus! {

/// Some rows, to the definition.
pub open(crate) spec fn records_of(of: Seq<&Row>) -> Seq<Record> {
    of.map_values(|row: &Row| record_of(*row))
}

/// The columns of one row, without their values.
spec fn unset(row: Record) -> Record {
    row.map_values(|c: (Text, Means)| (c.0, Means::Missing))
}

} // verus!

/// The names of all columns of some rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == formal::all_names(records_of(rows@)),
)]
fn all_names(rows: &Vec<&Row>) -> Row {
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = records_of(rows@); }
    proof! { assert(record_of(out) =~= formal::all_names(all.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            all == records_of(rows@),
            record_of(out) == formal::all_names(all.take(i as int)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let row = rows[i];
        proof_decl! {
            let ghost was = record_of(out);
            let ghost more = unset(record_of(*row));
        }
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == record_of(*row));
            assert(over(was, more.take(0)) == was);
        }
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= row@.len(),
                more == unset(record_of(*row)),
                more.len() == row@.len(),
                record_of(out) == over(was, more.take(k as int)),
            decreases row@.len() - k,
        ))]
        while k < row.len() {
            proof! {
                assert(more.take(k + 1).drop_last() =~= more.take(k as int));
                assert(record_of(*row)[k as int] == (row@[k as int].0@, value_of(row@[k as int].1)));
                assert(more.take(k + 1).last() == (row@[k as int].0@, Means::Missing));
            }
            set(&mut out, row[k].0.clone(), Value::Missing);
            k += 1;
        }
        proof! { assert(more.take(k as int) =~= more); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// One column of some rows.
#[verus_spec(r =>
    ensures
        values_of(r) == records_of(rows@).map_values(|row: Record| value_at(row, name@)),
)]
fn column_of(rows: &Vec<&Row>, name: &str) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == value_at(record_of(*rows@[k]), name@),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        out.push(own_value(rows[i], name));
        i += 1;
    }
    proof! {
        assert(values_of(out) =~= records_of(rows@).map_values(|row: Record| value_at(row, name@)));
    }
    out
}

/// "Each step's columns as `name.column`, lists in order when `times` is
/// above 1."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == formal::step_columns(name@, records_of(rows@)),
)]
fn step_columns(name: &str, rows: &Vec<&Row>) -> Row {
    if rows.len() == 1 {
        proof! { assert(records_of(rows@)[0] == record_of(*rows@[0])); }
        return row_under(name, rows[0]);
    }
    let names = all_names(rows);
    let mut out: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = records_of(rows@);
        let ghost columns = record_of(names).map_values(
            |c: (Text, Means)|
                (under(name@, c.0), Means::List(all.map_values(|r: Record| value_at(r, c.0)))));
    }
    proof! {
        assert(record_of(out) =~= Seq::empty());
        assert(columns.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == records_of(rows@),
            columns == record_of(names).map_values(
                |c: (Text, Means)|
                    (under(name@, c.0), Means::List(all.map_values(|r: Record| value_at(r, c.0))))),
            columns.len() == names@.len(),
            record_of(out) == over(Seq::empty(), columns.take(i as int)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let own = names[i].0.as_str();
        let values = column_of(rows, own);
        proof! {
            assert(columns.take(i + 1).drop_last() =~= columns.take(i as int));
            assert(record_of(names)[i as int] == (names@[i as int].0@, value_of(names@[i as int].1)));
            assert(columns.take(i + 1).last() == (under(name@, own@), Means::List(values_of(values))));
        }
        set(&mut out, name_under(name, own), Value::List(values));
        i += 1;
    }
    proof! { assert(columns.take(i as int) =~= columns); }
    out
}

verus! {

/// The numbers of the rows found for a step.
spec fn of_step(h: Hunt, step: int) -> spec_fn(int) -> bool {
    |i: int| h.slots@[h.wanted@[i] as int].step == step
}

/// The first `n` numbers.
spec fn up_to(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// The rows found for a step.
spec fn step_rows(h: Hunt, found: Found, step: int, n: nat) -> Seq<Record> {
    up_to(n).filter(of_step(h, step)).map_values(|i: int| found[i].tuple.row)
}

} // verus!

/// The rows found for a step.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        crate::hunt::is_sound(*h),
        found@.len() == h.wanted@.len(),
    ensures
        records_of(r@) == step_rows(*h, found_of(found@), step as int, found@.len()),
)]
fn rows_of_step<'a>(h: &Hunt<'a>, found: &Vec<Met<'a>>, step: usize) -> Vec<&'a Row> {
    let mut out: Vec<&'a Row> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = found_of(found@); }
    proof! {
        reveal(Seq::filter);
        assert(records_of(out@) =~= step_rows(*h, all, step as int, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            crate::hunt::is_sound(*h),
            found@.len() == h.wanted@.len(),
            all == found_of(found@),
            records_of(out@) == step_rows(*h, all, step as int, i as nat),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof_decl! {
            let ghost was = records_of(out@);
            let ghost some = up_to(i as nat).filter(of_step(*h, step as int));
        }
        proof! {
            reveal(Seq::filter);
            assert(up_to((i + 1) as nat).drop_last() =~= up_to(i as nat));
            assert(up_to((i + 1) as nat).last() == i);
            assert(all[i as int] == met_of(found@[i as int]));
            let row = |i: int| all[i].tuple.row;
            assert(some.push(i as int).map_values(row) =~= some.map_values(row).push(row(i as int)));
        }
        if h.slots[h.wanted[i]].step == step {
            let of: &'a Entered = found[i].of;
            out.push(&of.line.row);
            proof! { assert(records_of(out@) =~= was.push(record_of(*of.line.row))); }
        }
        i += 1;
    }
    out
}

/// The time of the first of some rows, or of the last.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(p): Ghost<Plan>,
    requires
        is_ready(w, *h, p),
        found@.len() > 0,
        all_met(*h, found@),
    ensures
        forall|f: World, s: Sees| suits(w, f) ==> value_of(r) == formal::end_of(
            #[trigger] search(*h, p, f, s),
            h.ties,
            found_of(found@),
            latest,
        ).at,
)]
fn time_of(h: &Hunt<'_>, found: &Vec<Met<'_>>, latest: bool) -> Value {
    let end = end_of(h, h.ties, found, latest);
    proof! {
        reveal(is_hunt);
        assert forall|f: World, s: Sees| suits(w, f) implies value_of(end.of.at) == formal::end_of(
            #[trigger] search(*h, p, f, s),
            h.ties,
            found_of(found@),
            latest,
        ).at by {
            lemma_alike_ends(search(*h, p, f, s), plain(*h), h.ties, found_of(found@), latest);
        }
    }
    again(&end.of.at)
}

/// The events behind some rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r.ids() == behind(found_of(found@).map_values(|r: Entry| r.tuple)),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn events(found: &Vec<Met<'_>>, budget: &Budget) -> Result<Behind, Ended> {
    let mut out = Union::none();
    let mut i: usize = 0;
    proof_decl! { let ghost all = found_of(found@).map_values(|r: Entry| r.tuple); }
    proof! { assert(all.take(0).len() == 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            all == found_of(found@).map_values(|r: Entry| r.tuple),
            all.len() == found@.len(),
            out.ids() == behind(all.take(i as int)),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == line_of(found@[i as int].of.line));
        }
        out = out.and(&found[i].of.line.behind);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out.all(budget)
}

/// The columns of all steps.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
    requires
        is_ready(w, *h, *p),
        found@.len() == h.wanted@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] formal::output(
            search(*h, *p, f, s),
            found_of(found@),
            h.limits@.len(),
        ) == record_of(r),
)]
fn output(h: &Hunt<'_>, p: &Plan, found: &Vec<Met<'_>>) -> Row {
    let mut out: Row = Vec::new();
    let Plan::Sequence { steps, .. } = p else {
        return out;
    };
    let mut n: usize = 0;
    proof_decl! { let ghost all = found_of(found@); }
    proof! { assert(record_of(out) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= steps@.len(),
            steps@.len() == h.limits@.len(),
            is_ready(w, *h, *p),
            p matches Plan::Sequence { steps: own, .. } && *own == *steps,
            found@.len() == h.wanted@.len(),
            all == found_of(found@),
            forall|f: World, s: Sees| #[trigger] formal::output(search(*h, *p, f, s), all, n as nat)
                == record_of(out),
        decreases steps@.len() - n,
    ))]
    while n < steps.len() {
        let rows = rows_of_step(h, found, n);
        proof_decl! {
            let ghost was = record_of(out);
            let ghost records = records_of(rows@);
        }
        if !rows.is_empty() {
            out = row_over(&out, &step_columns(steps[n].name.as_str(), &rows));
        }
        proof! {
            assert(records.len() == rows@.len());
            assert forall|f: World, s: Sees| #[trigger] formal::output(
                search(*h, *p, f, s),
                all,
                (n + 1) as nat,
            ) == record_of(out) by {
                let x = search(*h, *p, f, s);
                lemma_step(w, *h, *p, f, s, n as int);
                assert(formal::output(x, all, n as nat) == was);
                lemma_step_rows(*h, *p, all, n as int, f, s);
            }
        }
        n += 1;
    }
    out
}

verus! {

/// The definition picks the same rows for a step.
#[verifier::spinoff_prover]
proof fn lemma_step_rows(h: Hunt, p: Plan, found: Found, step: int, f: World, s: Sees)
    requires
        found.len() == h.wanted@.len(),
        crate::hunt::is_sound(h),
    ensures
        ({
            let x = search(h, p, f, s);
            Seq::new(found.len(), |i: int| i).filter(
                |i: int| x.slots[x.wanted[i]].step == step,
            ).map_values(|i: int| found[i].tuple.row) == step_rows(h, found, step, found.len())
        }),
{
    let x = search(h, p, f, s);
    let theirs = |i: int| x.slots[x.wanted[i]].step == step;
    let all = up_to(found.len());
    assert forall|i: int| 0 <= i < all.len() implies theirs(#[trigger] all[i]) == of_step(h, step)(
        all[i],
    ) by {
        assert(x.wanted[i] == h.wanted@[i]);
        let slot = h.wanted@[i] as int;
        assert(x.slots[slot].step == h.slots@[slot].step);
    }
    crate::occurred::lemma_filtered_same(all, theirs, of_step(h, step));
}

/// Two tests that say the same of each item keep the same ones.
pub(crate) proof fn lemma_filtered_same<T>(of: Seq<T>, a: spec_fn(T) -> bool, b: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> a(#[trigger] of[i]) == b(of[i]),
    ensures
        of.filter(a) == of.filter(b),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert forall|i: int| 0 <= i < of.drop_last().len() implies a(#[trigger] of.drop_last()[i])
            == b(of.drop_last()[i]) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_filtered_same(of.drop_last(), a, b);
        assert(a(of[of.len() - 1]) == b(of[of.len() - 1]));
    }
}

} // verus!

verus! {

/// The row of one occurrence.
spec fn one_row(x: formal::Search, f: Found, n: nat) -> opentide_semantics::env::Tuple {
    formal::rows_of(x, seq![f], n)[0]
}

} // verus!

/// The row of one occurrence.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
    requires
        is_ready(w, *h, *p),
        found@.len() == h.wanted@.len(),
        found@.len() > 0,
        all_met(*h, found@),
    ensures
        match r {
            Ok(r) => forall|f: World, s: Sees| suits(w, f) ==> line_of(r) == one_row(
                #[trigger] search(*h, *p, f, s),
                found_of(found@),
                h.limits@.len(),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn row_of(h: &Hunt<'_>, p: &Plan, found: &Vec<Met<'_>>, budget: &Budget) -> Result<Line, Ended> {
    proof_with! { Ghost(w) }
    let made = output(h, p, found);
    let mut row = made;
    proof_with! { Ghost(w), Ghost(*p) }
    let first = time_of(h, found, false);
    proof_with! { Ghost(w), Ghost(*p) }
    let last = time_of(h, found, true);
    set(&mut row, "first".to_string(), first);
    set(&mut row, "last".to_string(), last);
    let behind = events(found, budget)?;
    proof! {
        reveal(is_hunt);
        assert forall|f: World, s: Sees| suits(w, f) implies
            (#[trigger] search(*h, *p, f, s)).seq.ties == h.ties by {}
    }
    Ok(Line::new(row, behind))
}

/// The rows of some occurrences.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
    requires
        is_ready(w, *h, *p),
        all_whole(*h, all@),
    ensures
        match r {
            Ok(r) => forall|f: World, s: Sees| suits(w, f) ==> #[trigger] formal::rows_of(
                search(*h, *p, f, s),
                founds_of(all@),
                h.limits@.len(),
            ) == lines_of(r@),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
pub(crate) fn rows_of(
    h: &Hunt<'_>,
    p: &Plan,
    all: &Vec<Vec<Met<'_>>>,
    budget: &Budget,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::with_capacity(all.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            out@.len() == i,
            is_ready(w, *h, *p),
            all_whole(*h, all@),
            forall|f: World, s: Sees, k: int| #![trigger search(*h, *p, f, s), out@[k]]
                suits(w, f) && 0 <= k < i ==> line_of(out@[k]) == one_row(
                    search(*h, *p, f, s),
                    founds_of(all@)[k],
                    h.limits@.len(),
                ),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(founds_of(all@)[i as int] == found_of(all@[i as int]@)); }
        proof_with! { Ghost(w) }
        let made = row_of(h, p, &all[i], budget);
        out.push(made?);
        i += 1;
    }
    proof! {
        assert forall|f: World, s: Sees| suits(w, f) implies #[trigger] formal::rows_of(
            search(*h, *p, f, s),
            founds_of(all@),
            h.limits@.len(),
        ) == lines_of(out@) by {
            assert(formal::rows_of(search(*h, *p, f, s), founds_of(all@), h.limits@.len()) =~= lines_of(out@));
        }
    }
    Ok(out)
}

/// Whether one of some occurrences has another's key.
#[verus_spec(r =>
    requires
        all_whole(*h, all@),
        one@.len() > 0,
        all_met(*h, one@),
    ensures
        r == exists|i: int|
            0 <= i < all@.len() && (#[trigger] founds_of(all@)[i])[0].key == found_of(one@)[0].key,
)]
fn has_key(h: &Hunt<'_>, all: &Vec<Vec<Met<'_>>>, one: &Vec<Met<'_>>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_whole(*h, all@),
            one@.len() > 0,
            all_met(*h, one@),
            forall|k: int| 0 <= k < i ==> (#[trigger] founds_of(all@)[k])[0].key != found_of(one@)[0].key,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            assert(founds_of(all@)[i as int] == found_of(all@[i as int]@));
            assert(found_of(all@[i as int]@)[0] == met_of(all@[i as int]@[0]));
            assert(found_of(one@)[0] == met_of(one@[0]));
        }
        if one_key(h, all[i][0], one[0]) {
            return true;
        }
        i += 1;
    }
    false
}

/// "`one`: per key, one that the engine picks if there is any."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_whole(*h, all@),
    ensures
        match r {
            Ok(r) => all_whole(*h, r@) && forall|e: Env, site: Site|
                extends(e, given_by(*g)) ==> formal::one_per_key(
                    #[trigger] shuffled(e, site, founds_of(all@)),
                ) == founds_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn one_per_key<'a>(
    g: &Given<'_>,
    h: &Hunt<'a>,
    all: &Vec<Vec<Met<'a>>>,
) -> Result<Vec<Vec<Met<'a>>>, Ended> {
    let picks = order(g, all.len())?;
    let mut out: Vec<Vec<Met<'a>>> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = founds_of(all@);
        let ghost items = numbers_of(picks@).map_values(|i: int| of[i]);
    }
    proof! { assert(founds_of(out@) =~= formal::one_per_key(items.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len(),
            picks@.len() == all@.len(),
            forall|k: int| 0 <= k < picks@.len() ==> #[trigger] picks@[k] < all@.len(),
            all_whole(*h, all@),
            all_whole(*h, out@),
            of == founds_of(all@),
            items == numbers_of(picks@).map_values(|i: int| of[i]),
            items.len() == picks@.len(),
            founds_of(out@) == formal::one_per_key(items.take(i as int)),
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        let one = &all[picks[i]];
        proof_decl! { let ghost was = founds_of(out@); }
        proof! {
            assert(items.take(i + 1).drop_last() =~= items.take(i as int));
            assert(numbers_of(picks@)[i as int] == picks@[i as int]);
            assert(items.take(i + 1).last() == found_of(one@));
        }
        if !has_key(h, &out, one) {
            out.push(copied(one));
            proof! { assert(founds_of(out@) =~= was.push(found_of(one@))); }
        }
        i += 1;
    }
    proof! {
        assert(items.take(i as int) =~= items);
        assert forall|e: Env, site: Site| extends(e, given_by(*g)) implies formal::one_per_key(
            #[trigger] shuffled(e, site, of),
        ) == founds_of(out@) by {
            assert(picked(e, site, all@.len()) == numbers_of(picks@));
            assert(shuffled(e, site, of) =~= items);
        }
    }
    Ok(out)
}
