//! The keys that `order_by` makes of the fields of a sort are keyed as the page of
//! `sort()` asks, on the rows of the flow.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field, is_number, last_open, millis, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{all_compared, compared_by, plain};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, by_field, by_fields, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::steps::sorts::keys_said;
#[cfg(verus_keep_ghost)]
use super::super::transform::By as Named;
#[cfg(verus_keep_ghost)]
use super::Says;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_reads;
#[cfg(verus_keep_ghost)]
use super::sort_keys::{key_of, keys_of, timed, timed_key};
#[cfg(verus_keep_ghost)]
use super::sort_page::*;
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, all_of, all_parts, lemma_as_many, parts, values_of};
#[cfg(verus_keep_ghost)]
use super::{Before, Shape, asked, event_of, firsts, fit, stands_as};
#[cfg(verus_keep_ghost)]
use super::{a_time, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, keys, then};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_millis;
#[cfg(verus_keep_ghost)]
use super::sort_rows::sorts_said;
verus! {

// ---- From the keys of `order_by`
/// A column that is known to hold numbers holds one, or nothing.
#[verifier::spinoff_prover]
proof fn lemma_numeral(g: Ground, query: Text, cols: Layout, row: Record, name: Text)
    requires
        sound(g, query, cols, row),
        is_number(asked(g, query, cols, row), name),
    ensures
        ({
            let v = field(asked(g, query, cols, row), name);
            numeral(v) || v is Missing
        }),
{
    hide(millis);
    let q = asked(g, query, cols, row);
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    lemma_reads(g, query, cols, row, "$time"@);
    lemma_reads(g, query, cols, row, "$arrived"@);
    assert(a_time(read(q, "$time"@)));
    assert(a_time(read(q, "$arrived"@)));
    lemma_millis(read(q, "$time"@));
    lemma_millis(read(q, "$arrived"@));
    assert(laid_out(q));
}

/// A field that the time stands in is the time in milliseconds, or nothing where the row has
/// no time.
#[verifier::spinoff_prover]
proof fn lemma_milliseconds(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        sound(g, query, cols, row),
        timed(cols, "@timestamp"@),
    ensures
        a_time(read(asked(g, query, cols, row), "$time"@)),
        field(asked(g, query, cols, row), "@timestamp"@) == millis(
            read(asked(g, query, cols, row), "$time"@),
        ),
{
    reveal_strlit("@timestamp");
    reveal_strlit("$time");
    reveal_with_fuel(last_open, 11);
    lemma_reads(g, query, cols, row, "$time"@);
    assert(last_open("@timestamp"@) == -1);
    assert(column_of("@timestamp"@) == "@timestamp"@);
}

/// The keys that `order_by` makes of the fields of a sort are keyed as the page
/// asks, on the rows of the flow.
pub(in crate::cql) proof fn lemma_keyed(
    s: Shape,
    present: Set<Text>,
    by: Seq<Named>,
    ways: Seq<Way>,
    sources: Seq<Says>,
)
    requires
        keys_of(s.cols, present, by, ways, sources),
        forall|k: int| 0 <= k < by.len() ==> (#[trigger] by[k]).field@.len() > 0,
    ensures
        ways.len() == by.len(),
        sources.len() == by.len(),
        sorts_said(
            s,
            keys_said(by),
            ways,
            sources,
            by.len() > 0 && timed_key(s.cols, by.last(), true),
        ),
{
    let page = keys_said(by);
    let timed_last = by.len() > 0 && timed_key(s.cols, by.last(), true);
    assert(timed_last ==> page.last().field == "@timestamp"@);
    assert forall|g: Ground, row: Record, k: int|
        #![trigger sources[k](asked(g, s.query, s.cols, row)), fit(g, s, row), page[k]]
        fit(g, s, row) && 0 <= k < page.len() && compared_by(
            page,
            event_of(g, s.query, s.cols, row),
        ) implies ({
        let has = sources[k](asked(g, s.query, s.cols, row));
        let x = event_of(g, s.query, s.cols, row)(page[k].field);
        if timed_last && k == page.len() - 1 {
            keyed_by_time(page[k], ways[k], has, x)
        } else {
            keyed(page[k], ways[k], has, x)
        }
    }) by {
        let q = asked(g, s.query, s.cols, row);
        let one = by[k];
        let last = k == by.len() - 1;
        assert(key_of(s.cols, present, one, ways[k], sources[k], last));
        assert(one.field@.len() > 0);
        assert(page[k].field == one.field@);
        let x = event_of(g, s.query, s.cols, row)(page[k].field);
        assert(x == field(q, one.field@));
        assert(plain(x));
        if timed_key(s.cols, one, last) {
            assert(last);
            assert(page.last().field == "@timestamp"@);
            lemma_milliseconds(g, s.query, s.cols, row);
        } else {
            assert(sources[k](q) == field(q, one.field@));
            if ways[k].2 is AsTheyAre {
                assert(is_number(q, one.field@));
                lemma_numeral(g, s.query, s.cols, row, one.field@);
            }
        }
    }
}

} // verus!
