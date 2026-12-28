//! The rows behind an occurrence of a sequence are rows of its wanted steps:
//! never one of a forbidden step, nor of `until`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backed::*;
#[cfg(verus_keep_ghost)]
use crate::each::below;
use crate::each::*;
use crate::env::*;
use crate::keys::*;
use crate::sequence::*;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether only some events stand behind a row of a step.
pub open spec fn entry_of(ids: ISet<Text>) -> spec_fn(Entry) -> bool {
    |r: Entry| within(r.tuple, ids)
}

/// Whether they do behind the rows of an occurrence.
pub open spec fn found_of(ids: ISet<Text>) -> spec_fn(Found) -> bool {
    |f: Found| all(f, entry_of(ids))
}

/// Whether they do behind the rows of each wanted slot's step.
#[verifier::opaque]
pub open spec fn filled_by(x: Search, ids: ISet<Text>) -> bool {
    forall|c: int|
        0 <= c < x.wanted.len() ==> all(
            x.tables[x.slots[#[trigger] x.wanted[c]].step],
            entry_of(ids),
        )
}

/// Whether a search has the rows of these tables: as they are, or each table in
/// an order that the engine picks.
pub open spec fn are_rows(e: Env, x: Search, tables: Seq<Seq<Entry>>) -> bool {
    x.tables == tables || exists|site: Site| x.tables == #[trigger] copies(e, site, tables)
}

/// The rows of a step are those of its table.
pub proof fn lemma_entries(s: SequenceOf, table: Table, by: Seq<Reads>, at: Scope, ids: ISet<Text>)
    requires
        backed(table, ids),
    ensures
        all_of(entries(s, table, by, at), entry_of(ids)),
{
    let f = |i: int|
        {
            let t = table[i];
            let here = |n: nat| at.part(n).on(i as nat, t.row);
            match (
                row_keys(KeyedBy { terms: by, missing: s.missing, list: s.list }, here(0)),
                place_of(s.order, here(1)),
                if s.order.len() > 0 {
                    (s.order[0].term)(here(2))
                } else {
                    Ok(Value::Missing)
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
                                at: one(time),
                                place,
                            },
                    ),
                ),
            }
        };
    assert forall|i: int| 0 <= i < table.len() implies all_of(#[trigger] f(i), entry_of(ids)) by {
        lemma_row(table, ids, i);
        reveal(all);
    }
    all_each_row(table.len(), f, entry_of(ids));
}

/// All occurrences that begin with some rows.
proof fn lemma_every(x: Search, found: Found, ids: ISet<Text>)
    requires
        filled_by(x, ids),
        all(found, entry_of(ids)),
    ensures
        all_of(every(x, found), found_of(ids)),
    decreases x.wanted.len() - found.len(),
{
    broadcast use {all_none, all_single};

    if found.len() < x.wanted.len() {
        let rows = x.tables[x.slots[x.wanted[found.len() as int]].step];
        assert(all(rows, entry_of(ids))) by {
            reveal(filled_by);
        }
        assert forall|i: int| 0 <= i < rows.len() implies all_of(
            every(x, found.push(#[trigger] rows[i])),
            found_of(ids),
        ) by {
            lemma_one(rows, entry_of(ids), i);
            all_push(found, rows[i], entry_of(ids));
            lemma_every(x, found.push(rows[i]), ids);
        }
        broadcast use found_each_row;

    }
}

/// What each number gives, as occurrences.
broadcast proof fn found_each_row(n: nat, f: spec_fn(int) -> Fate<Seq<Found>>, ids: ISet<Text>)
    requires
        forall|i: int| 0 <= i < n ==> all_of(#[trigger] f(i), found_of(ids)),
    ensures
        #[trigger] all_of(each_row(n, f), found_of(ids)),
{
    all_each_row(n, f, found_of(ids));
}

/// Whether only some events stand behind the occurrences that wait.
spec fn wait_for(waiting: Waiting, ids: ISet<Text>) -> bool {
    forall|at: (Shared, int)| #[trigger]
        waiting.contains_key(at) ==> all(waiting[at], entry_of(ids))
}

/// What one row does.
proof fn lemma_fed(x: Search, waiting: Waiting, row: Entry, n: nat, ids: ISet<Text>)
    requires
        filled_by(x, ids),
        wait_for(waiting, ids),
        n <= x.wanted.len(),
    ensures
        fed(x, waiting, row, n) matches Ok((after, done)) ==> wait_for(after, ids) && all(
            done,
            found_of(ids),
        ),
    decreases n,
{
    broadcast use {all_none, all_single, all_both};

    if n > 0 {
        let i = n - 1;
        let from = (row.key, i - 1);
        lemma_fed(x, waiting, row, i as nat, ids);
        let found = if i == 0 {
            Some(Seq::empty())
        } else if waiting.contains_key(from) {
            Some(waiting[from])
        } else {
            None
        };
        if let (Some(other), Some(found)) = (at_slot(x, row, i), found) {
            let rows = x.tables[x.slots[x.wanted[i]].step];
            lemma_first_of(rows, row);
            assert(within(other.tuple, ids)) by {
                reveal(filled_by);
                let k = choose|k: int| 0 <= k < rows.len() && #[trigger] rows[k] == other;
                lemma_one(rows, entry_of(ids), k);
            }
            let grown = found.push(other);
            all_push(found, other, entry_of(ids));
            assert(found_of(ids)(grown));
            lemma_fed(x, waiting, other, i as nat, ids);
            let gone = waiting.remove((other.key, i - 1));
            lemma_fed(x, gone, other, i as nat, ids);
            lemma_fed(x, gone.insert((other.key, i), grown), other, i as nat, ids);
        }
    }
}

/// What a state machine finds.
proof fn lemma_pending(x: Search, rows: Seq<Entry>, ids: ISet<Text>)
    requires
        filled_by(x, ids),
    ensures
        pending(x, rows) matches Ok((after, done)) ==> wait_for(after, ids) && all(
            done,
            found_of(ids),
        ),
    decreases rows.len(),
{
    broadcast use {all_none, all_both};

    if rows.len() > 0 {
        lemma_pending(x, rows.drop_last(), ids);
        if let Ok((waiting, _)) = pending(x, rows.drop_last()) {
            lemma_fed(x, waiting, rows.last(), x.wanted.len(), ids);
        }
    }
}

/// One of each key.
proof fn lemma_one_per_key(of: Seq<Found>, ids: ISet<Text>)
    requires
        all(of, found_of(ids)),
    ensures
        all(one_per_key(of), found_of(ids)),
    decreases of.len(),
{
    broadcast use all_push;

    if of.len() > 0 {
        assert(of.take(of.len() - 1) =~= of.drop_last());
        all_take(of, of.len() - 1, found_of(ids));
        lemma_one(of, found_of(ids), of.len() - 1);
        lemma_one_per_key(of.drop_last(), ids);
    }
}

/// A slot is of a step, and forbidden as that is.
proof fn lemma_slots(s: SequenceOf, n: nat, i: int)
    requires
        0 <= i < slots(s, n).len(),
    ensures
        0 <= slots(s, n)[i].step < s.steps.len(),
        slots(s, n)[i].forbid == s.steps[slots(s, n)[i].step].forbid,
    decreases n,
{
    let before = slots(s, (n - 1) as nat);
    if i < before.len() {
        lemma_slots(s, (n - 1) as nat, i);
    }
}

/// The rows a sequence gives for its occurrences.
proof fn lemma_outputs(x: Search, found: Seq<Found>, n: nat, ids: ISet<Text>)
    requires
        all(found, found_of(ids)),
    ensures
        backed(rows_of(x, found, n), ids),
{
    let rows = rows_of(x, found, n);
    assert forall|i: int| 0 <= i < rows.len() implies within(#[trigger] rows[i], ids) by {
        lemma_one(found, found_of(ids), i);
        let of = found[i].map_values(|r: Entry| r.tuple);
        assert(backed(of, ids)) by {
            reveal(all);
        }
        lemma_behind(of, ids);
    }
    reveal(all);
}

/// `sequence`.
#[verifier::spinoff_prover]
pub proof fn sequence_backed(e: Env, s: SequenceOf, run: Run, at: Scope, ids: ISet<Text>)
    requires
        forall|k: int|
            0 <= k < s.steps.len() && !(#[trigger] s.steps[k]).forbid ==> backed(
                s.steps[k].table,
                ids,
            ),
    ensures
        backed_if(sequence(e, s, run, at), ids),
{
    hide(every);
    hide(pending);
    hide(slots);
    hide(output);
    hide(once_each);
    hide(once_by_key);
    hide(entries);
    hide(rows_of);
    hide(one_per_key);
    hide(copies);
    reveal(sequence);
    broadcast use crate::spent::each_is_there;

    let f = |i: int| entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat));
    if let Ok(tables) = each(s.steps.len(), f) {
        let of = slots(s, s.steps.len());
        let want = |i: int| !of[i].forbid;
        let numbers = Seq::new(of.len(), |i: int| i);
        let wanted = numbers.filter(want);
        assert forall|x: Search|
            x.slots == of && x.wanted == wanted && are_rows(
                e,
                x,
                tables,
            ) implies #[trigger] filled_by(x, ids) by {
            assert forall|c: int| 0 <= c < wanted.len() implies all(
                x.tables[of[#[trigger] wanted[c]].step],
                entry_of(ids),
            ) by {
                numbers.lemma_filter_pred(want, c);
                let i = wanted[c];
                assert(all(numbers, below(of.len()))) by {
                    reveal(all);
                }
                all_kept(numbers, want, below(of.len()));
                lemma_one(wanted, below(of.len()), c);
                lemma_slots(s, s.steps.len(), i);
                let k = of[i].step;
                assert(f(k) == Ok::<_, Stop>(tables[k]));
                lemma_entries(s, s.steps[k].table, s.steps[k].by, at.part(0).part(k as nat), ids);
                if x.tables != tables {
                    let site = choose|site: Site| x.tables == #[trigger] copies(e, site, tables);
                    reveal(copies);
                    all_shuffled(e, site.at(Crumb::Part(k as nat)), tables[k], entry_of(ids));
                }
            }
            reveal(filled_by);
        }
        assert forall|x: Search|
            x.slots == of && x.wanted == wanted && are_rows(e, x, tables) implies all_of(
            #[trigger] every(x, Seq::empty()),
            found_of(ids),
        ) by {
            assert(filled_by(x, ids));
            all_none(entry_of(ids));
            lemma_every(x, Seq::empty(), ids);
        }
        assert forall|x: Search, rows: Seq<Entry>|
            x.slots == of && x.wanted == wanted && are_rows(e, x, tables) implies (
        #[trigger] pending(x, rows) matches Ok((_, done)) ==> all(done, found_of(ids))) by {
            assert(filled_by(x, ids));
            lemma_pending(x, rows, ids);
        }
        assert forall|site: Site, found: Seq<Found>| all(found, found_of(ids)) implies all(
            #[trigger] one_per_key(shuffled(e, site, found)),
            found_of(ids),
        ) by {
            all_shuffled(e, site, found, found_of(ids));
            lemma_one_per_key(shuffled(e, site, found), ids);
        }
        assert forall|x: Search, found: Seq<Found>| all(found, found_of(ids)) implies backed(
            #[trigger] rows_of(x, found, s.steps.len()),
            ids,
        ) by {
            lemma_outputs(x, found, s.steps.len(), ids);
        }
    }
}

} // verus!
