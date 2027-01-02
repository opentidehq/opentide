//! Values written into a list column that has elements, where those past the written ones
//! stay: the list is the written values with the rest of the old list behind them
//! ([`merged`]). [`lemma_merged_written`] is that this is what the page writes, and
//! [`lemma_into_list`] that a row with such a column shows it.

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_element_name, lemma_parts_set, list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::list_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{alike, asked, event_of, sound};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, list_column};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{but_for_the_name, unnumbered};
#[cfg(verus_keep_ghost)]
use super::super::super::steps::calls::array_filter::{
    elements_of, flat_items, lemma_element_read, lemma_reads_column,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::written;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth};

verus! {

/// The written values, with what the old list holds past them behind them.
pub(in crate::cql) open spec fn merged(new: Seq<Value>, old: Seq<Value>) -> Seq<Value> {
    new + old.skip(
        if new.len() < old.len() {
            new.len() as int
        } else {
            old.len() as int
        },
    )
}

/// Writing [`merged`] with nothing past it is writing the new values with the rest staying,
/// on an event whose elements are the old list.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_merged_written(
    x: Event,
    to: Text,
    new: Seq<Value>,
    old: Seq<Value>,
)
    requires
        new.len() <= i64::MAX,
        old.len() <= i64::MAX,
        forall|i: nat| #[trigger]
            x(nth(to, i)) == if i < old.len() {
                old[i as int]
            } else {
                Value::Missing
            },
    ensures
        forall|name: Text|
            #![trigger written(x, to, 0, merged(new, old), false)(name)]
            written(x, to, 0, merged(new, old), false)(name) == written(x, to, 0, new, true)(name),
{
    let all = merged(new, old);
    assert(all.len() == if new.len() < old.len() {
        old.len()
    } else {
        new.len()
    });
    assert forall|name: Text|
        #![trigger written(x, to, 0, all, false)(name)]
        written(x, to, 0, all, false)(name) == written(x, to, 0, new, true)(name) by {
        if exists|i: nat| i < all.len() && name == #[trigger] nth(to, 0 + i) {
            let i = choose|i: nat| i < all.len() && name == #[trigger] nth(to, 0 + i);
            lemma_one_place(to, i, name, all.len());
            if i < new.len() {
                lemma_one_place(to, i, name, new.len());
                assert(all[i as int] == new[i as int]);
            } else {
                assert(all[i as int] == old[i as int]);
                assert(x(nth(to, i)) == old[i as int]);
                lemma_no_place(to, i, name, new.len());
            }
        } else {
            assert forall|i: nat| i < new.len() implies name != #[trigger] nth(to, 0 + i) by {
                assert(i < all.len());
            }
            if exists|i: nat| i >= all.len() && name == #[trigger] nth(to, i) {
                let i = choose|i: nat| i >= all.len() && name == #[trigger] nth(to, i);
                assert(x(nth(to, i)) is Missing);
            }
        }
    }
}

/// Of the places that an index reaches, a name is that of one.
proof fn lemma_one_place(to: Text, i: nat, name: Text, len: nat)
    requires
        i < len <= i64::MAX,
        name == nth(to, i),
    ensures
        exists|k: nat| k < len && name == #[trigger] nth(to, 0 + k),
        (choose|k: nat| k < len && name == #[trigger] nth(to, 0 + k)) == i,
{
    assert(name == nth(to, 0 + i));
    let k = choose|k: nat| k < len && name == #[trigger] nth(to, 0 + k);
    lemma_element_name(to, i);
    lemma_element_name(to, k);
}

/// A place at or past some count is none of those below it.
proof fn lemma_no_place(to: Text, i: nat, name: Text, len: nat)
    requires
        len <= i <= i64::MAX,
        name == nth(to, i),
    ensures
        forall|k: nat| k < len ==> name != #[trigger] nth(to, 0 + k),
{
    assert forall|k: nat| k < len implies name != #[trigger] nth(to, 0 + k) by {
        lemma_element_name(to, i);
        lemma_element_name(to, k);
    }
}

/// A row whose list column `to` is set to the values written, with the rest of the list
/// where it stays, shows the event that the page writes.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_into_list(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    to: Text,
    kept: Seq<Value>,
    stays: bool,
)
    requires
        sound(g, query, cols, row),
        flat_items(kept),
        kept.len() <= i64::MAX,
        stays ==> cols.lists.contains(list_column(to)) && !unnumbered(
            event_of(g, query, cols, row),
            to,
        ),
        list_set(
            row,
            new,
            to,
            Value::List(
                if stays {
                    merged(kept, elements_of(asked(g, query, cols, row), to))
                } else {
                    kept
                },
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            but_for_the_name(written(event_of(g, query, cols, row), to, 0, kept, stays), made, to)
                && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let old = elements_of(q, to);
    let all = if stays {
        merged(kept, old)
    } else {
        kept
    };
    if stays {
        lemma_reads_column(g, query, cols, row, to);
        assert forall|i: nat| #[trigger]
            x(nth(to, i)) == if i < old.len() {
                old[i as int]
            } else {
                Value::Missing
            } by {
            lemma_element_read(g, query, cols, row, to, i);
        }
        lemma_merged_written(x, to, kept, old);
    }
    assert(flat_items(all)) by {
        assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
        all[i] is List) && !(all[i] is Missing) by {
            if stays && i >= kept.len() {
                assert(all[i] == old[i]);
            } else {
                assert(all[i] == kept[i]);
            }
        }
    }
    assert(all.len() <= i64::MAX);
    assert(holds_parts(Value::List(all), all));
    lemma_parts_set(g, query, cols, row, new, to, Value::List(all), all);
    let wrote = written(x, to, 0, kept, stays);
    let made = |name: Text|
        if name.len() == 0 {
            x(name)
        } else {
            y(name)
        };
    assert forall|name: Text| name != to + seq!['[', ']'] implies #[trigger] made(name) == wrote(
        name,
    ) by {
        if name.len() == 0 {
            assert forall|i: nat| name != #[trigger] nth(to, i) by {
                lemma_element_name(to, i);
            }
        } else {
            assert(y(name) == written(x, to, 0, all, false)(name));
        }
    }
    assert(but_for_the_name(wrote, made, to));
    assert(alike(made, y));
}

} // verus!
