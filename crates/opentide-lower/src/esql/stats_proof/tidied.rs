//! The rows that a `STATS` gives are what the commands after it ask of theirs
//! ([`tidy`](super::super::columns_proof::tidy)): no value is a map or a list of lists, and
//! no row has a column that the query does not know.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Field, Stats};
use opentide_semantics::json::Json;
use opentide_semantics::value::{Record, Text, Value, over, value_at, with};
use vstd::prelude::*;

use super::super::chained_proof::{lemma_tidy_given, tidy_flow};
use super::super::columns_proof::{
    apart, flat, flat_row, known_to, lemma_doubled_one, lemma_over_flat, lemma_unmarked_names,
    tidy, tidy_row, unmarked,
};
use super::super::meaning::{Columns, stored};
use super::super::staged::{How, gives, then};
use super::super::stages::{Flow, Told, closed, given_columns, key_columns, title};
use super::super::value::doubled;
use super::{lemma_given_columns, lemma_key_columns, rows_cols, stats_cols, stats_step};

verus! {

/// Whether the columns of a query are those of their names alone.
pub(in crate::esql) open spec fn named_apart(cols: Columns) -> bool {
    &&& !cols.clock && !cols.open
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) ==> cols.known[name].stored == doubled(name)
}

/// Such columns are apart.
pub(in crate::esql) proof fn lemma_named_apart(cols: Columns)
    requires
        named_apart(cols),
    ensures
        apart(cols),
        forall|name: Text| #[trigger] stored(cols, name) == doubled(name),
{
    assert forall|a: Text, b: Text| #[trigger]
        stored(cols, a) == #[trigger] stored(cols, b) implies a == b by {
        lemma_doubled_one(a, b);
    }
}

/// Columns set one after the other leave what stands under the other names.
proof fn lemma_over_other(r: Record, set: Record, s: Text)
    requires
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 != s,
    ensures
        value_at(over(r, set), s) == value_at(r, s),
    decreases set.len(),
{
    if set.len() > 0 {
        let less = set.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).0 != s by {
            assert(less[i] == set[i]);
        }
        lemma_over_other(r, less, s);
        let last = set[set.len() - 1];
        opentide_semantics::kept_columns::lemma_with(over(r, less), last.0, last.1, s);
    }
}

/// The keys are among the columns.
proof fn lemma_keys_known(t: Told, cols: Columns, by: Seq<Field>, to: Columns)
    ensures
        forall|k: int, name: Text|
            0 <= k < by.len() && title(t, #[trigger] by[k]) == Some(name)
                ==> #[trigger] key_columns(t, cols, by, true, to).known.contains_key(name),
    decreases by.len(),
{
    if by.len() > 0 {
        let less = by.drop_last();
        lemma_keys_known(t, cols, less, to);
        assert forall|k: int, name: Text|
            0 <= k < by.len() && title(t, #[trigger] by[k]) == Some(
                name,
            ) implies #[trigger] key_columns(t, cols, by, true, to).known.contains_key(name) by {
            if k < less.len() {
                assert(less[k] == by[k]);
                assert(key_columns(t, cols, less, true, to).known.contains_key(name));
            }
        }
    }
}

/// The aggregates are among the columns, and so is what was there.
proof fn lemma_given_known(t: Told, cols: Columns, gives: Seq<Field>, to: Columns)
    ensures
        forall|k: int, name: Text|
            0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(name)
                ==> #[trigger] given_columns(t, cols, gives, true, to).known.contains_key(name),
        forall|name: Text|
            to.known.contains_key(name) ==> #[trigger] given_columns(
                t,
                cols,
                gives,
                true,
                to,
            ).known.contains_key(name),
    decreases gives.len(),
{
    if gives.len() > 0 {
        let less = gives.drop_last();
        lemma_given_known(t, cols, less, to);
        let before = given_columns(t, cols, less, true, to);
        assert forall|k: int, name: Text|
            0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(
                name,
            ) implies #[trigger] given_columns(t, cols, gives, true, to).known.contains_key(
            name,
        ) by {
            if k < less.len() {
                assert(less[k] == gives[k]);
                assert(before.known.contains_key(name));
            }
        }
        assert forall|name: Text| to.known.contains_key(name) implies #[trigger] given_columns(
            t,
            cols,
            gives,
            true,
            to,
        ).known.contains_key(name) by {
            assert(before.known.contains_key(name));
        }
    }
}

/// The columns of a `STATS` are its keys and its aggregates, each under its own name.
pub(in crate::esql) proof fn lemma_stats_apart(t: Told, cols: Columns, of: Stats)
    ensures
        named_apart(stats_cols(t, cols, of)),
        forall|k: int, name: Text|
            0 <= k < of.by@.len() && title(t, #[trigger] of.by@[k]) == Some(name)
                ==> #[trigger] stats_cols(t, cols, of).known.contains_key(name),
        forall|i: int, name: Text|
            0 <= i < of.gives@.len() && title(t, #[trigger] of.gives@[i]) == Some(name)
                ==> #[trigger] stats_cols(t, cols, of).known.contains_key(name),
{
    let none = closed(Map::empty());
    let keys = key_columns(t, cols, of.by@, true, none);
    lemma_key_columns(t, cols, of.by@, none);
    lemma_given_columns(t, rows_cols(t, cols, of), of.gives@, keys);
    lemma_keys_known(t, cols, of.by@, none);
    lemma_given_known(t, rows_cols(t, cols, of), of.gives@, keys);
}

/// A row of the keys and then the aggregates of a `STATS` is tidy.
pub(super) proof fn lemma_tidy_group(t: Told, cols: Columns, of: Stats, keys: Record, more: Record)
    requires
        flat_row(keys),
        flat_row(more),
        keys.len() == of.by@.len(),
        more.len() == of.gives@.len(),
        forall|k: int|
            0 <= k < keys.len() ==> title(t, of.by@[k]) is Some && (#[trigger] keys[k]).0
                == doubled(title(t, of.by@[k])->Some_0),
        forall|i: int|
            0 <= i < more.len() ==> title(t, of.gives@[i]) is Some && (#[trigger] more[i]).0
                == doubled(title(t, of.gives@[i])->Some_0),
    ensures
        tidy_row(stats_cols(t, cols, of), over(over(Seq::empty(), keys), more)),
{
    hide(stats_cols);
    let none: Record = Seq::empty();
    let after = stats_cols(t, cols, of);
    let row = over(over(none, keys), more);
    lemma_over_flat(none, keys);
    lemma_over_flat(over(none, keys), more);
    lemma_stats_apart(t, cols, of);
    lemma_named_apart(after);
    assert(unmarked(row)) by {
        lemma_unmarked_names();
        assert forall|c: Text| "$lookup."@.is_prefix_of(c) implies #[trigger] value_at(
            row,
            c,
        ) is Missing by {
            assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] keys[k]).0 != c by {}
            assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i]).0 != c by {}
            lemma_over_other(none, keys, c);
            lemma_over_other(over(none, keys), more, c);
        }
    }
    assert forall|name: Text|
        !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
        row,
        #[trigger] doubled(name),
    ) is Missing by {
        assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] keys[k]).0 != doubled(
            name,
        ) by {
            lemma_doubled_one(title(t, of.by@[k])->Some_0, name);
        }
        assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i]).0 != doubled(
            name,
        ) by {
            lemma_doubled_one(title(t, of.gives@[i])->Some_0, name);
        }
        lemma_over_other(none, keys, doubled(name));
        lemma_over_other(over(none, keys), more, doubled(name));
    }
}

/// What gives the rows of a `STATS` is tidy.
pub(in crate::esql) proof fn lemma_stats_tidy(
    j: Json,
    h: How,
    cols: Columns,
    of: Stats,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, stats_cols(h.t, cols, of), false, then(may, stats_step(h.t, of))),
    ensures
        tidy(j, h, stats_cols(h.t, cols, of)),
{
    hide(stats_cols);
    let after = stats_cols(h.t, cols, of);
    lemma_stats_apart(h.t, cols, of);
    lemma_named_apart(after);
    let all = then(may, stats_step(h.t, of));
    assert forall|f: Flow| #[trigger] all(f) && f.cols == after implies tidy_flow(f) by {
        let before = choose|before: Flow| #[trigger] may(before) && stats_step(h.t, of)(before, f);
        assert(stats_step(h.t, of)(before, f));
    }
    lemma_tidy_given(j, h, after, false, all);
}

} // verus!
