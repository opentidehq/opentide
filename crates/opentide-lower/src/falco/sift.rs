//! Which events the module of a rule gives: those of its source for which the
//! rule may alert.
//!
//! What is proved: a filter, or one on top of another, gives the rows for which
//! what its predicates came to was true, where each may come only to true or not.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::host::out;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, heard, lemma_filter_comes, sifted};

verus! {

/// What something may come to for a row: true, false, or either.
pub type Either = spec_fn(Record) -> spec_fn(bool) -> bool;

/// The rows that something holds for, in their order.
pub open spec fn held(rows: Table, holds: Seq<bool>) -> Table
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let before = held(rows.drop_last(), holds.drop_last());
        if holds.last() {
            before.push(rows.last())
        } else {
            before
        }
    }
}

/// Whether each row has an answer that it may have.
pub open spec fn may_hold(rows: Table, may: Either, holds: Seq<bool>) -> bool {
    &&& holds.len() == rows.len()
    &&& forall|k: int| 0 <= k < rows.len() ==> may(rows[k].row)(#[trigger] holds[k])
}

/// Whether a table is the rows of another that it may be: those that something
/// may hold for, without those that it may not. It stops only where that does.
pub open spec fn sifts(r: Result<Table, Stop>, of: Result<Table, Stop>, may: Either) -> bool {
    match of {
        Err(stop) => r == Err::<Table, Stop>(stop),
        Ok(rows) => exists|holds: Seq<bool>| #[trigger]
            may_hold(rows, may, holds) && r == Ok::<Table, Stop>(held(rows, holds)),
    }
}

/// What two may come to together: both have to hold.
pub open spec fn both(first: Either, second: Either) -> Either {
    |row: Record|
        |b: bool|
            if b {
                first(row)(true) && second(row)(true)
            } else {
                first(row)(false) || second(row)(false)
            }
}

/// A filter gives the rows of its input that its predicate may hold for.
pub proof fn lemma_one_filter(w: World, p: means::Plan, at: Scope, may: Either)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope| #[trigger]
            comes_to(w, condition, here, out(may(here.row))),
    ensures
        p matches means::Plan::Filter { input, .. } && sifts(
            table(w, p, at),
            table(w, *input, at.part(0)),
            may,
        ),
{
    let row_may = |row: Record| out(may(row));
    assert forall|here: Scope| #[trigger]
        comes_to(w, p->Filter_condition, here, row_may(here.row)) by {
        assert(comes_to(w, p->Filter_condition, here, out(may(here.row))));
    }
    lemma_filter_comes(w, p, at, row_may);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let said = heard(w, condition, at.part(9), rows);
            let holds = Seq::new(rows.len(), |k: int| said[k]->Ok_0 is True);
            assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] said[k] matches Ok(t)
                && may(rows[k].row)(t is True)) by {
                assert(row_may(rows[k].row)(said[k]));
            }
            assert forall|k: int| 0 <= k < rows.len() implies may(rows[k].row)(
                #[trigger] holds[k],
            ) by {
                assert(said[k] is Ok);
            }
            assert(may_hold(rows, may, holds));
            assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] said[k] is Ok && holds[k]
                == (said[k]->Ok_0 is True)) by {}
            lemma_held_sifted(rows, said, holds);
        }
    }
}

/// Where every row has an answer, a filter keeps those it is true of.
proof fn lemma_held_sifted(rows: Table, said: Seq<Fate<Truth>>, holds: Seq<bool>)
    requires
        said.len() == rows.len(),
        holds.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] said[k] is Ok && holds[k] == (said[k]->Ok_0 is True),
    ensures
        sifted(rows, said) == Ok::<Table, Stop>(held(rows, holds)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (before, short, less) = (rows.drop_last(), said.drop_last(), holds.drop_last());
        assert forall|k: int| 0 <= k < before.len() implies #[trigger] short[k] is Ok && less[k]
            == (short[k]->Ok_0 is True) by {
            assert(said[k] is Ok);
        }
        lemma_held_sifted(before, short, less);
        assert(said[rows.len() - 1] is Ok);
    }
}

/// The rows that two filters keep, one after the other, as the rows that one
/// keeps: an answer of the second is that of the next row the first kept.
spec fn merged(first: Seq<bool>, second: Seq<bool>) -> Seq<bool>
    decreases first.len(),
{
    if first.len() == 0 {
        Seq::empty()
    } else if first.last() {
        merged(first.drop_last(), second.drop_last()).push(second.last())
    } else {
        merged(first.drop_last(), second).push(false)
    }
}

proof fn lemma_merged(rows: Table, first: Either, second: Either, a: Seq<bool>, b: Seq<bool>)
    requires
        may_hold(rows, first, a),
        may_hold(held(rows, a), second, b),
    ensures
        may_hold(rows, both(first, second), merged(a, b)),
        held(rows, merged(a, b)) == held(held(rows, a), b),
    decreases rows.len(),
{
    if rows.len() == 0 {
    } else {
        let n = rows.len() - 1;
        let (before, less) = (rows.drop_last(), a.drop_last());
        let kept = held(before, less);
        assert forall|k: int| 0 <= k < before.len() implies first(before[k].row)(
            #[trigger] less[k],
        ) by {
            assert(first(rows[k].row)(a[k]));
        }
        assert(may_hold(before, first, less));
        let rest = if a.last() {
            b.drop_last()
        } else {
            b
        };
        assert(a.last() == a[n]);
        if a.last() {
            assert(held(rows, a) == kept.push(rows.last()));
            assert(held(rows, a).drop_last() =~= kept);
        } else {
            assert(held(rows, a) == kept);
        }
        assert forall|k: int| 0 <= k < kept.len() implies second(kept[k].row)(
            #[trigger] rest[k],
        ) by {
            assert(second(held(rows, a)[k].row)(b[k]));
        }
        assert(may_hold(kept, second, rest));
        lemma_merged(before, first, second, less, rest);
        let one = merged(less, rest);
        let last = a.last() && b.last();
        let all = merged(a, b);
        assert(all == one.push(
            if a.last() {
                b.last()
            } else {
                false
            },
        ));
        assert(all.drop_last() =~= one);
        assert(all.last() == last);
        assert forall|k: int| 0 <= k < rows.len() implies both(first, second)(rows[k].row)(
            #[trigger] all[k],
        ) by {
            if k < n {
                assert(all[k] == one[k]);
                assert(both(first, second)(before[k].row)(one[k]));
            } else {
                assert(first(rows[n].row)(a[n]));
                if a.last() {
                    let m = kept.len() as int;
                    assert(second(held(rows, a)[m].row)(b[m]));
                }
            }
        }
        if a.last() {
            assert(held(rows, a).last() == rows.last());
            if b.last() {
                assert(held(held(rows, a), b) == held(kept, rest).push(rows.last()));
            } else {
                assert(held(held(rows, a), b) == held(kept, rest));
            }
        }
    }
}

/// Two of them, one after the other, are one.
pub proof fn lemma_sifts_twice(
    r: Result<Table, Stop>,
    mid: Result<Table, Stop>,
    of: Result<Table, Stop>,
    first: Either,
    second: Either,
)
    requires
        sifts(mid, of, first),
        sifts(r, mid, second),
    ensures
        sifts(r, of, both(first, second)),
{
    if let Ok(rows) = of {
        let a = choose|a: Seq<bool>| #[trigger]
            may_hold(rows, first, a) && mid == Ok::<Table, Stop>(held(rows, a));
        let b = choose|b: Seq<bool>| #[trigger]
            may_hold(held(rows, a), second, b) && r == Ok::<Table, Stop>(held(held(rows, a), b));
        lemma_merged(rows, first, second, a, b);
        assert(may_hold(rows, both(first, second), merged(a, b)));
    }
}

/// What may be less may be more.
pub proof fn lemma_sifts_wider(
    r: Result<Table, Stop>,
    of: Result<Table, Stop>,
    may: Either,
    more: Either,
)
    requires
        sifts(r, of, may),
        forall|row: Record, b: bool| #[trigger] may(row)(b) ==> more(row)(b),
    ensures
        sifts(r, of, more),
{
    if let Ok(rows) = of {
        let holds = choose|holds: Seq<bool>| #[trigger]
            may_hold(rows, may, holds) && r == Ok::<Table, Stop>(held(rows, holds));
        assert forall|k: int| 0 <= k < rows.len() implies more(rows[k].row)(
            #[trigger] holds[k],
        ) by {
            assert(may(rows[k].row)(holds[k]));
        }
        assert(may_hold(rows, more, holds));
    }
}

} // verus!
