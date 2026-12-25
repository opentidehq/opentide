//! The rows of a step of a `sequence`, each once under each of its keys
//! (specs/mir.md, "Sequences").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Table, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{KeyedBy, RowKey, as_keys, place_of, read_all, row_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, ordering, reads};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{Entry, SequenceOf, Shared, Who, entries, who};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, one as formal_one};
use opentide_semantics::words::{ListKey, MissingKey};

use crate::asked::has_name;
#[cfg(verus_keep_ghost)]
use crate::asked::lists;
#[cfg(verus_keep_ghost)]
use crate::by_key::to_keys;
#[cfg(verus_keep_ghost)]
use crate::by_order::{all_run, lead, to_place};
use crate::by_order::{first_value, place};
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Lacks};
use crate::keyed::{again, all_again, keys_of, one};
#[cfg(verus_keep_ghost)]
use crate::keyed::{row_key_of, row_keys_of};
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope};
use crate::size::hold_ways;
use crate::stand::same_row;
use crate::standing::Way;
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::terms::terms;
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{ordering_of, terms_of};

/// A row of a step, under one of its keys.
#[verus_verify]
pub(crate) struct Entered {
    /// The row.
    pub(crate) line: Line,
    /// Its number in its step's table.
    pub(crate) nth: usize,
    /// Its key; none where it stands alone.
    pub(crate) key: Option<Vec<Value>>,
    /// Its time.
    pub(crate) at: Value,
    /// Its place in the order.
    pub(crate) place: Vec<Value>,
}

verus! {

/// The key of a row, to the definition.
pub open(crate) spec fn shared_of(key: RowKey, own: Who) -> Shared {
    match key {
        Some(values) => Shared::Is(as_keys(values)),
        None => Shared::Alone(own),
    }
}

/// One, to the definition.
pub open(crate) spec fn entry_of(of: Entered) -> Entry {
    Entry {
        tuple: line_of(of.line),
        nth: of.nth as nat,
        who: who(line_of(of.line)),
        key: shared_of(row_key_of(of.key), who(line_of(of.line))),
        at: value_of(of.at),
        place: as_keys(values_of(of.place)),
    }
}

/// Some, to the definition.
pub open(crate) spec fn entries_of(of: Seq<Entered>) -> Seq<Entry> {
    of.map_values(|x: Entered| entry_of(x))
}

/// Some, or why there are none.
pub open(crate) spec fn to_entries(r: Result<Vec<Entered>, Ended>) -> Result<Seq<Entry>, Ended> {
    match r {
        Ok(of) => Ok(entries_of(of@)),
        Err(why) => Err(why),
    }
}

/// Whether each has a place of so many values.
pub open(crate) spec fn all_placed(of: Seq<Entered>, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).place@.len() == many
}

#[cfg(verus_keep_ghost)]
/// What the rows of a step are read by: the terms of its key, what the
/// options of that say, and the order.
pub ghost struct ReadBy {
    /// The terms of the key.
    pub by: Seq<means::Term>,
    /// What a missing key does, and a key of several values.
    pub how: (MissingKey, ListKey),
    /// The order.
    pub order: means::Choice<Seq<means::OrderKey>>,
}

/// The key of the step with this number, or of what ends all of them.
pub open(crate) spec fn key_terms(p: Plan, step: int) -> Seq<means::Term> {
    match p {
        Plan::Sequence { steps, until, .. } => if step < steps@.len() {
            terms_of(steps@[step].by)
        } else {
            match until {
                Some(until) => terms_of(until.by),
                None => Seq::empty(),
            }
        },
        _ => arbitrary(),
    }
}

/// What the rows of a step of this `sequence` are read by.
pub open(crate) spec fn read_by(p: Plan, step: int, how: (MissingKey, ListKey)) -> ReadBy {
    ReadBy {
        by: key_terms(p, step),
        how,
        order: match p {
            Plan::Sequence { order, .. } => ordering_of(order),
            _ => arbitrary(),
        },
    }
}

/// The row with this number under its keys, once these are known.
pub open(crate) spec fn under_keys(
    table: Table,
    i: int,
    keys: Seq<RowKey>,
    time: Means,
    place: Seq<opentide_semantics::value::Key>,
) -> Seq<Entry> {
    keys.map_values(
        |k: RowKey|
            Entry {
                tuple: table[i],
                nth: i as nat,
                who: who(table[i]),
                key: shared_of(k, who(table[i])),
                at: formal_one(time),
                place,
            },
    )
}

/// The row with this number, once under each of its keys.
pub open(crate) spec fn of_entered(by: ReadBy, table: Table) -> Family<Seq<Entry>> {
    |f: World, s: Sees|
        |i: int|
            {
                let here = |n: nat| s.part(n).on(i as nat, table[i].row);
                match (
                    row_keys(
                        KeyedBy { terms: reads(f, by.by), missing: by.how.0, list: by.how.1 },
                        here(0),
                    ),
                    place_of(ordering(f, by.order), here(1)),
                    lead(ordering(f, by.order), here(2)),
                ) {
                    (Err(stop), _, _) => Err(stop),
                    (_, Err(stop), _) => Err(stop),
                    (_, _, Err(stop)) => Err(stop),
                    (Ok(keys), Ok(place), Ok(time)) => Ok(under_keys(table, i, keys, time, place)),
                }
            }
}

/// They are the rows of a step.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_entries(f: World, q: SequenceOf, by: ReadBy, table: Table, s: Sees)
    requires
        q.missing == by.how.0,
        q.list == by.how.1,
        q.order == ordering(f, by.order),
    ensures
        entries(q, table, reads(f, by.by), s) == each_row(table.len(), of_entered(by, table)(f, s)),
{
    broadcast use each_row_same;

    let ours = of_entered(by, table)(f, s);
    let theirs = |i: int|
        {
            let t = table[i];
            let here = |n: nat| s.part(n).on(i as nat, t.row);
            match (
                row_keys(
                    KeyedBy { terms: reads(f, by.by), missing: q.missing, list: q.list },
                    here(0),
                ),
                place_of(q.order, here(1)),
                if q.order.len() > 0 {
                    (q.order[0].term)(here(2))
                } else {
                    Ok(Means::Missing)
                },
            ) {
                (Err(stop), _, _) => Err(stop),
                (_, Err(stop), _) => Err(stop),
                (_, _, Err(stop)) => Err(stop),
                (Ok(keys), Ok(place), Ok(time)) => Ok(
                    keys.map_values(
                        |k: RowKey|
                            Entry {
                                tuple: t,
                                nth: i as nat,
                                who: who(t),
                                key: match k {
                                    Some(values) => Shared::Is(as_keys(values)),
                                    None => Shared::Alone(who(t)),
                                },
                                at: formal_one(time),
                                place,
                            },
                    ),
                ),
            }
        };
    assert forall|i: int| 0 <= i < table.len() implies #[trigger] theirs(i) == ours(i) by {
        if let Ok(all) = theirs(i) {
            assert(all =~= ours(i)->Ok_0);
        }
    }
    assert(entries(q, table, reads(f, by.by), s) == each_row(table.len(), theirs));
}

/// The values of the key terms of a row.
#[verifier::spinoff_prover]
proof fn lemma_reads(f: World, by: Seq<means::Term>, s: Sees)
    ensures
        read_all(reads(f, by), s) == each(by.len(), nth_term(f, by, s)),
{
    reveal(reads);
    broadcast use each_same;

}

/// An identity is one of some.
pub(crate) proof fn lemma_ids(of: Seq<String>, x: Seq<char>)
    ensures
        ids_of(of).contains(x) == lists(of, x),
    decreases of.len(),
{
    if of.len() > 0 {
        let front = of.drop_last();
        lemma_ids(front, x);
        if lists(front, x) {
            let i = choose|i: int| 0 <= i < front.len() && (#[trigger] front[i])@ == x;
            assert(of[i]@ == x);
        }
        if lists(of, x) && !lists(front, x) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == x;
            if i < front.len() {
                assert(front[i]@ == x);
            }
        }
        if of.last()@ == x {
            assert(of[of.len() - 1]@ == x);
        }
    }
}

} // verus!

/// Whether all of some identities are among others.
#[verus_spec(r =>
    ensures
        r == ids_of(a@).subset_of(ids_of(b@)),
)]
fn all_among(a: &Vec<String>, b: &Vec<String>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> ids_of(b@).contains((#[trigger] a@[k])@),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        proof! {
            lemma_ids(b@, a@[i as int]@);
            lemma_ids(a@, a@[i as int]@);
        }
        if !has_name(b, a[i].as_str()) {
            return false;
        }
        i += 1;
    }
    proof! {
        assert forall|x: Seq<char>| ids_of(a@).contains(x) implies ids_of(b@).contains(x) by {
            lemma_ids(a@, x);
        }
    }
    true
}

/// Whether both are the same identities.
#[verus_spec(r =>
    ensures
        r == (ids_of(a@) == ids_of(b@)),
)]
pub(crate) fn same_behind(a: &Vec<String>, b: &Vec<String>) -> bool {
    let r = all_among(a, b) && all_among(b, a);
    proof! {
        if r {
            assert(ids_of(a@) =~= ids_of(b@));
        }
    }
    r
}

/// Whether two are "the same row": "when the same events stand behind them",
/// or with none behind them, the same values.
#[verus_spec(r =>
    ensures
        r == (who(line_of(*a)) == who(line_of(*b))),
)]
pub(crate) fn same_who(a: &Line, b: &Line) -> bool {
    proof! {
        if a.behind@.len() > 0 {
            assert(ids_of(a.behind@).contains(a.behind@.last()@));
        }
        if b.behind@.len() > 0 {
            assert(ids_of(b.behind@).contains(b.behind@.last()@));
        }
    }
    if a.behind.is_empty() && b.behind.is_empty() {
        return same_row(&a.row, &b.row);
    }
    let r = all_among(&a.behind, &b.behind) && all_among(&b.behind, &a.behind);
    proof! {
        if r {
            assert(ids_of(a.behind@) =~= ids_of(b.behind@));
        }
    }
    r
}

/// A row under each of its keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        i < rows@.len(),
    ensures
        entries_of(r@) == under_keys(
            lines_of(rows@),
            i as int,
            row_keys_of(keys@),
            value_of(*time),
            as_keys(values_of(*place)),
        ),
        all_placed(r@, place@.len()),
)]
fn under_each(
    rows: &Vec<Line>,
    i: usize,
    keys: &Vec<Option<Vec<Value>>>,
    time: &Value,
    place: &Vec<Value>,
) -> Vec<Entered> {
    let mut out: Vec<Entered> = Vec::with_capacity(keys.len());
    let mut k: usize = 0;
    proof_decl! {
        let ghost all = under_keys(
            lines_of(rows@),
            i as int,
            row_keys_of(keys@),
            value_of(*time),
            as_keys(values_of(*place)),
        );
    }
    proof! { assert(entries_of(out@) =~= all.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= keys@.len(),
            i < rows@.len(),
            all == under_keys(
                lines_of(rows@),
                i as int,
                row_keys_of(keys@),
                value_of(*time),
                as_keys(values_of(*place)),
            ),
            all.len() == keys@.len(),
            entries_of(out@) == all.take(k as int),
            all_placed(out@, place@.len()),
        decreases keys@.len() - k,
    ))]
    while k < keys.len() {
        proof_decl! { let ghost was = entries_of(out@); }
        let key = match &keys[k] {
            Some(values) => Some(all_again(values)),
            None => None,
        };
        let own = all_again(place);
        proof! {
            assert(values_of(own).len() == own@.len() && values_of(*place).len() == place@.len());
            assert(row_keys_of(keys@)[k as int] == row_key_of(keys@[k as int]));
            assert(lines_of(rows@)[i as int] == line_of(rows@[i as int]));
        }
        out.push(Entered {
            line: same_line(&rows[i]),
            nth: i,
            key,
            at: again(one(time)),
            place: own,
        });
        proof! {
            assert(entries_of(out@) =~= was.push(entry_of(out@[k as int])));
            assert(all.take(k + 1) =~= all.take(k as int).push(all[k as int]));
        }
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    out
}

/// The row with this number, once under each of its keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p matches Plan::Sequence { order, .. } && all_run(*w, ordering_of(*order), ways@),
        i < rows@.len(),
    ensures
        gives(
            *w,
            at,
            of_entered(
                read_by(*p, step as int, how),
                lines_of(rows@),
            ),
            i as int,
            to_entries(r),
        ),
        r matches Ok(r) ==> all_placed(r@, ways@.len()),
    decreases w.left, *p, 0nat,
)]
#[expect(
    clippy::too_many_arguments,
    reason = "each is a part of the search, and the contract names them all"
)]
fn entered_row(
    w: &Here<'_>,
    p: &Plan,
    step: usize,
    how: (MissingKey, ListKey),
    ways: &Vec<Way>,
    rows: &Vec<Line>,
    i: usize,
    at: Scope<'_>,
) -> Result<Vec<Entered>, Ended> {
    let Plan::Sequence {
        steps,
        order,
        until,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let by = if step < steps.len() {
        &steps[step].by
    } else {
        match until {
            Some(until) => &until.by,
            None => return Err(Ended::Lacks(Lacks::Module)),
        }
    };
    let on = Scope {
        row: &rows[i].row,
        ..at
    };
    proof! {
        let lines = lines_of(rows@);
        assert(lines[i as int] == line_of(rows@[i as int]));
        assert forall|f: World, s: Sees, n: nat|
            #![trigger is_here(*w, at, f, s), s.part(n)]
            is_here(*w, at, f, s) implies is_here(
            *w,
            on,
            f,
            s.part(n).on(i as nat, lines[i as int].row),
        ) by {}
    }
    let found = terms(w, by, on);
    proof_decl! { let ghost given = to_values(found); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, on, f, s) implies agrees(
            *w,
            given,
            read_all(reads(f, terms_of(*by)), s),
        ) by {
            lemma_reads(f, terms_of(*by), s);
            assert(agrees(*w, given, each(by@.len(), of_terms(terms_of(*by))(f, s))));
        }
    }
    let values = found?;
    hold_ways(w.budget, &values, how.1)?;
    let keys = keys_of(&values, how.0, how.1);
    let stands = place(w, order, ways, on)?;
    let time = first_value(w, order, on)?;
    Ok(under_each(rows, i, &keys, &time, &stands))
}

/// The rows of a table, each once under each of its keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p matches Plan::Sequence { order, .. } && all_run(*w, ordering_of(*order), ways@),
    ensures
        rows_give(
            *w,
            at,
            of_entered(
                read_by(*p, step as int, how),
                lines_of(rows@),
            ),
            rows@.len(),
            to_entries(r),
        ),
        r matches Ok(r) ==> all_placed(r@, ways@.len()),
    decreases w.left, *p, 1nat,
)]
pub(crate) fn entered(
    w: &Here<'_>,
    p: &Plan,
    step: usize,
    how: (MissingKey, ListKey),
    ways: &Vec<Way>,
    rows: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Entered>, Ended> {
    let mut out: Vec<Entered> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_entered(
            read_by(*p, step as int, how),
            lines_of(rows@),
        );
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(entries_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            p matches Plan::Sequence { order, .. } && all_run(*w, ordering_of(*order), ways@),
            each_one == of_entered(
                read_by(*p, step as int, how),
                lines_of(rows@),
            ),
            rows_give(*w, at, each_one, i as nat, Ok(entries_of(out@))),
            all_placed(out@, ways@.len()),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let made = entered_row(w, p, step, how, ways, rows, i, at);
        proof_decl! { let ghost was = entries_of(out@); }
        proof! { lemma_more_rows(*w, at, each_one, i as nat, rows@.len(), was, to_entries(made)); }
        match made {
            Ok(mut more) => {
                proof! {
                    assert(entries_of(out@ + more@) =~= was + entries_of(more@));
                    let both = out@ + more@;
                    assert forall|k: int| 0 <= k < both.len() implies (#[trigger] both[k]).place@.len()
                        == ways@.len() by {
                        if k < out@.len() {
                            assert(both[k] == out@[k]);
                        } else {
                            assert(both[k] == more@[k - out@.len()]);
                        }
                    }
                }
                out.append(&mut more);
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}
