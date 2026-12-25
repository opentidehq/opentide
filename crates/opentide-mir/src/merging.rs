//! Two rows of a `join` as one, and the new names of the right one's columns
//! (specs/mir.md, "Plans").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self as formal, moved};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, holds, over, value_at};
use opentide_semantics::words::Clash;

use crate::columns::{find, own_value};
use crate::constant::set;
#[cfg(verus_keep_ghost)]
use crate::given::lemma_place;
use crate::given::{Row, place_of};
use crate::keyed::{again, map_again};
use crate::read::characters;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::{named, renames_of};

verus! {

/// Which columns keep their names.
spec fn stays(names: Map<Text, Text>) -> spec_fn((Text, Means)) -> bool {
    |c: (Text, Means)| !names.contains_key(c.0)
}

/// Which columns get one.
spec fn moves(names: Map<Text, Text>) -> spec_fn((Text, Means)) -> bool {
    |c: (Text, Means)| names.contains_key(c.0)
}

/// Which columns of the row that wins count.
spec fn wanted(row: Record, wins: Record) -> spec_fn((Text, Means)) -> bool {
    |c: (Text, Means)| !(value_at(wins, c.0) is Missing) || !holds(row, c.0)
}

/// Both, as the definition has them.
proof fn lemma_as_one(row: Record, wins: Record, names: Map<Text, Text>)
    ensures
        formal::merged(row, wins) == over(row, wins.filter(wanted(row, wins))),
        formal::renamed(row, names) == formal::merged(row.filter(stays(names)), moved(row, names)),
{
    let theirs = |c: (Text, Means)| !(value_at(wins, c.0) is Missing) || !holds(row, c.0);
    assert(theirs =~= wanted(row, wins));
    let theirs = |c: (Text, Means)| !names.contains_key(c.0);
    assert(theirs =~= stays(names));
}

/// One column more, that gets a new name or keeps its own.
proof fn lemma_moved(row: Record, names: Map<Text, Text>, i: int)
    requires
        0 <= i < row.len(),
    ensures
        moved(row.take(i + 1), names) == if names.contains_key(row[i].0) {
            moved(row.take(i), names).push((names[row[i].0], row[i].1))
        } else {
            moved(row.take(i), names)
        },
        row.take(i + 1).filter(stays(names)) == if names.contains_key(row[i].0) {
            row.take(i).filter(stays(names))
        } else {
            row.take(i).filter(stays(names)).push(row[i])
        },
{
    reveal(Seq::filter);
    let upto = row.take(i + 1);
    assert(upto.drop_last() =~= row.take(i));
    assert(upto.last() == row[i]);
    let is = |c: (Text, Means)| names.contains_key(c.0);
    assert(is =~= moves(names));
    let to = |c: (Text, Means)| (names[c.0], c.1);
    let was = row.take(i).filter(moves(names));
    assert(moved(row.take(i), names) =~= was.map_values(to));
    assert(was.push(row[i]).map_values(to) =~= was.map_values(to).push(to(row[i])));
    assert(moved(upto, names) =~= upto.filter(moves(names)).map_values(to));
}

} // verus!

/// Two rows as one: where both have a column, the value of the one that wins
/// stays, unless it is missing.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == formal::merged(record_of(*row), record_of(*wins)),
)]
pub(crate) fn merged(row: &Row, wins: &Row) -> Row {
    let mut out = map_again(row);
    let mut i: usize = 0;
    proof_decl! {
        let ghost was = record_of(*row);
        let ghost all = record_of(*wins);
        let ghost is = wanted(was, all);
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).filter(is).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= wins@.len(),
            was == record_of(*row),
            all == record_of(*wins),
            all.len() == wins@.len(),
            is == wanted(was, all),
            record_of(out) == over(was, all.take(i as int).filter(is)),
        decreases wins@.len() - i,
    ))]
    while i < wins.len() {
        let name = characters(wins[i].0.as_str());
        let missing = matches!(own_value(wins, wins[i].0.as_str()), Value::Missing);
        proof! {
            reveal(Seq::filter);
            let some = all.take(i as int).filter(is);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (wins@[i as int].0@, value_of(wins@[i as int].1)));
            assert(some.push(all[i as int]).drop_last() =~= some);
            assert(some.push(all[i as int]).last() == all[i as int]);
        }
        if !missing || find(row, &name).is_none() {
            set(&mut out, wins[i].0.clone(), again(&wins[i].1));
        }
        i += 1;
    }
    proof! {
        assert(all.take(i as int) =~= all);
        lemma_as_one(was, all, Map::empty());
    }
    out
}

/// A right row with its columns' new names.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        record_of(r) == formal::renamed(record_of(*row), named(renames_of(*names))),
)]
pub(crate) fn renamed(row: &Row, names: &Vec<(String, String)>) -> Row {
    let mut stay: Row = Vec::new();
    let mut go: Row = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row);
        let ghost to = named(renames_of(*names));
    }
    proof! {
        reveal(Seq::filter);
        assert(record_of(stay) =~= all.take(0).filter(stays(to)));
        assert(record_of(go) =~= moved(all.take(0), to));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row),
            all.len() == row@.len(),
            to == named(renames_of(*names)),
            record_of(stay) == all.take(i as int).filter(stays(to)),
            record_of(go) == moved(all.take(i as int), to),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        let at = place_of(names, row[i].0.as_str());
        proof_decl! { let ghost (was, went) = (record_of(stay), record_of(go)); }
        proof! {
            let own = renames_of(*names);
            assert(own.len() == names@.len());
            assert forall|k: int| 0 <= k < own.len() implies (#[trigger] own[k]) == (
                names@[k].0@, names@[k].1@) by {}
            lemma_place(own, row@[i as int].0@, match at {
                Some(at) => Some(at as int),
                None => None,
            });
            lemma_moved(all, to, i as int);
            assert(all[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
        }
        match at {
            Some(at) => {
                go.push((names[at].1.clone(), again(&row[i].1)));
                proof! { assert(record_of(go) =~= went.push((to[all[i as int].0], all[i as int].1))); }
            }
            None => {
                stay.push((row[i].0.clone(), again(&row[i].1)));
                proof! { assert(record_of(stay) =~= was.push(all[i as int])); }
            }
        }
        i += 1;
    }
    proof! {
        assert(all.take(i as int) =~= all);
        lemma_as_one(all, all, to);
    }
    merged(&stay, &go)
}

/// Both rows as one: "`clash` says whose value stays".
#[verus_spec(r =>
    ensures
        record_of(r) == formal::paired(record_of(*left), record_of(*right), clash),
)]
pub(crate) fn both(left: &Row, right: &Row, clash: Clash) -> Row {
    match clash {
        Clash::Right => merged(left, right),
        Clash::Left => merged(right, left),
    }
}
