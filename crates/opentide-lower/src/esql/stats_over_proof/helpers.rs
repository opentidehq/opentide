//! The columns that the lowering adds to a `STATS` for the aggregates that stand beside
//! another in one field: once they are dropped, the rows are those of the `STATS` of the query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Expr, Field, Pattern, Says, Stats};
use opentide_semantics::env::{Table, Tuple};
use opentide_semantics::json::Json;
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::module as means;
use opentide_semantics::nodes::names_it;
use opentide_semantics::value::{Record, Text, Value, in_order, one, own, value_at};
use vstd::prelude::*;

use super::super::chained_proof::{lemma_tidy_given, tidy_flow};
use super::super::columns_proof::{
    apart, dropped_step, drops, flat_row, lemma_doubled_one, lemma_drop_row, lemma_dropped_apart,
    lemma_moved_at, lemma_sort_own, moved_row, named_turns, remade_tuple, row_maker, tidy,
    tidy_row,
};
use super::super::meaning::{self, Columns};
use super::super::staged::{How, gives, gives_so, then};
use super::super::stages::{
    Flow, Told, all_titled, closed, empties, field_is, given_columns, group_values, key_columns,
    keyed_row, matched_by, may_empty, maybe_over_constant, over_constant, piece_texts,
    projected_columns, put_all, stats_command, stats_groups, title, titles, within,
};
use super::super::stats_proof::tidied::{lemma_named_apart, lemma_stats_apart};
use super::super::stats_proof::{rendered, rows_cols, stats_cols, stats_ready};
use super::super::value::doubled;
use super::{
    alike_cols, alike_column, groups_said, is_helper, lemma_command_groups, lemma_given_at,
    lemma_groups_command, lemma_put_all_at, lemma_put_all_order, lemma_put_at, lemma_rendered_at,
    named, over_alike, over_step, reads_alike, singles_bounded, split_so, widened,
};

verus! {

/// Whether the patterns are the names of the added columns.
pub(in crate::esql) open spec fn names_helpers(
    text: Text,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
) -> bool {
    let n = of.gives@.len();
    &&& gone.len() == wide.gives@.len() - n
    &&& forall|j: int|
        0 <= j < gone.len() ==> {
            &&& (#[trigger] gone[j]).pieces@.len() == 1
            &&& named(text, wide.gives@[n + j]) == Some(gone[j].pieces@[0]@)
        }
}

/// Whether a name is that of an added column.
pub(in crate::esql) open spec fn is_added(t: Told, of: Stats, wide: Stats, name: Text) -> bool {
    exists|j: int|
        of.gives@.len() <= j < wide.gives@.len() && title(t, #[trigger] wide.gives@[j]) == Some(
            name,
        )
}

/// The patterns take those names alone.
proof fn lemma_matched(t: Told, of: Stats, wide: Stats, gone: Seq<Pattern>, name: Text)
    requires
        names_helpers(t.text, of, wide, gone),
    ensures
        matched_by(piece_texts(gone), name) == is_added(t, of, wide, name),
{
    let pieces = piece_texts(gone);
    let n = of.gives@.len() as int;
    reveal_with_fuel(super::super::stages::fits_pieces, 2);
    assert forall|j: int| 0 <= j < gone.len() implies (#[trigger] pieces[j]).len() == 1 && title(
        t,
        wide.gives@[n + j],
    ) == Some(pieces[j][0]) by {
        assert(gone[j].pieces@.len() == 1);
        assert(title(t, wide.gives@[n + j]) == named(t.text, wide.gives@[n + j]));
    }
    if matched_by(pieces, name) {
        let j = choose|j: int|
            0 <= j < pieces.len() && super::super::stages::fits_pieces(#[trigger] pieces[j], name);
        assert(title(t, wide.gives@[n + j]) == Some(name));
    }
    if is_added(t, of, wide, name) {
        let j = choose|j: int|
            n <= j < wide.gives@.len() && title(t, #[trigger] wide.gives@[j]) == Some(name);
        assert(super::super::stages::fits_pieces(pieces[j - n], name));
    }
}

/// What the proof asks of the two: each field of the query has a name, and of all with the
/// added ones no two one.
pub(in crate::esql) open spec fn named_fields(t: Told, of: Stats, wide: Stats) -> bool {
    &&& widened(t.text, of, wide)
    &&& all_titled(t, of.by@)
    &&& forall|i: int| 0 <= i < wide.gives@.len() ==> title(t, #[trigger] wide.gives@[i]) is Some
    &&& forall|i: int, j: int|
        0 <= i < j < wide.gives@.len() ==> title(t, #[trigger] wide.gives@[i]) != title(
            t,
            #[trigger] wide.gives@[j],
        )
}

/// A name is the module's own or that of a column of the query's.
proof fn lemma_own_or_doubled(s: Text)
    ensures
        own(s) || exists|name: Text| s == #[trigger] doubled(name),
{
    if s.len() > 0 && s[0] == '$' {
        if s.len() > 1 && s[1] == '$' {
            let name = s.skip(1);
            assert(doubled(name) =~= s);
        }
    } else {
        assert(doubled(s) == s);
    }
}

/// What the theorem takes of the `STATS` with each aggregate alone names the fields apart.
pub(in crate::esql) proof fn lemma_named_left(
    t: Told,
    cols: Columns,
    of: Stats,
    wide: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        widened(t.text, of, wide),
        split_so(t.text, wide, inner, after, places),
        stats_ready(t, cols, inner),
    ensures
        named_fields(t, of, wide),
{
    reveal(split_so);
    assert forall|i: int| 0 <= i < wide.gives@.len() implies title(t, #[trigger] wide.gives@[i])
        == title(t, inner.gives@[i]) && title(t, wide.gives@[i]) is Some by {
        assert(named(t.text, inner.gives@[i]) == named(t.text, wide.gives@[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < wide.gives@.len() implies title(
        t,
        #[trigger] wide.gives@[i],
    ) != title(t, #[trigger] wide.gives@[j]) by {
        assert(title(t, inner.gives@[i]) != title(t, inner.gives@[j]));
    }
}

/// A row of a group without the added columns.
#[verifier::spinoff_prover]
proof fn lemma_row_left(
    t: Told,
    of: Stats,
    wide: Stats,
    cols: Columns,
    gone: Seq<Pattern>,
    drop: means::Naming,
    row: Record,
    key_row: Record,
    values: Seq<Value>,
)
    requires
        named_fields(t, of, wide),
        names_helpers(t.text, of, wide, gone),
        drops(cols, piece_texts(gone), drop),
        forall|name: Text|
            is_added(t, of, wide, name) ==> #[trigger] cols.known.contains_key(name)
                && meaning::stored(cols, name) == doubled(name),
        flat_row(row),
        in_order(key_row),
        forall|name: Text|
            is_added(t, of, wide, name) ==> value_at(key_row, #[trigger] doubled(name)) is Missing,
        values.len() == wide.gives@.len(),
        reads_alike(row, put_all(key_row, titles(t, wide.gives@), values), titles(t, of.by@)),
    ensures
        reads_alike(
            row_maker(Seq::empty(), None, drop)(row),
            put_all(key_row, titles(t, of.gives@), values.take(of.gives@.len() as int)),
            titles(t, of.by@),
        ),
{
    let n = of.gives@.len() as int;
    let by = titles(t, of.by@);
    let (all, some) = (titles(t, wide.gives@), titles(t, of.gives@));
    let (full, less) = (put_all(key_row, all, values), put_all(key_row, some, values.take(n)));
    let made = row_maker(Seq::empty(), None, drop)(row);
    assert forall|i: int| 0 <= i < all.len() implies title(t, wide.gives@[i]) == Some(
        #[trigger] all[i],
    ) by {
        assert(title(t, wide.gives@[i]) is Some);
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        assert(title(t, wide.gives@[i]) != title(t, wide.gives@[j]));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] some[i] == all[i] by {
        assert(wide.gives@[i] == of.gives@[i]);
    }
    assert forall|s: Text| #[trigger]
        one(value_at(made, s)) == one(value_at(rendered(less, by), s)) by {
        lemma_moved_at(Seq::empty(), None, drop, row, s);
        lemma_rendered_at(full, by, s);
        lemma_rendered_at(less, by, s);
        lemma_put_all_at(key_row, all, values, s);
        lemma_put_all_at(key_row, some, values.take(n), s);
        assert(one(value_at(row, s)) == one(value_at(rendered(full, by), s)));
        assert(with_ints(Value::Missing) is Missing);
        if exists|name: Text| is_added(t, of, wide, name) && s == #[trigger] doubled(name) {
            let name = choose|name: Text|
                is_added(t, of, wide, name) && s == #[trigger] doubled(name);
            lemma_matched(t, of, wide, gone, name);
            assert(names_it(drop, s));
            let j = choose|j: int|
                n <= j < wide.gives@.len() && title(t, #[trigger] wide.gives@[j]) == Some(name);
            assert(all[j] == name);
            assert forall|i: int| 0 <= i < some.len() implies doubled(#[trigger] some[i]) != s by {
                assert(all[i] != all[j]);
                lemma_doubled_one(all[i], all[j]);
            }
            assert(value_at(less, s) is Missing);
        } else {
            assert(!names_it(drop, s)) by {
                lemma_own_or_doubled(s);
                if !own(s) {
                    let name = choose|name: Text| s == #[trigger] doubled(name);
                    lemma_matched(t, of, wide, gone, name);
                }
            }
            if exists|i: int| 0 <= i < all.len() && doubled(#[trigger] all[i]) == s {
                let i = choose|i: int| 0 <= i < all.len() && doubled(#[trigger] all[i]) == s;
                if i >= n {
                    assert(title(t, wide.gives@[i]) == Some(all[i]));
                    assert(is_added(t, of, wide, all[i]));
                }
                assert(some[i] == all[i]);
                assert(value_at(less, s) == value_at(full, s));
            } else {
                assert forall|i: int| 0 <= i < some.len() implies doubled(#[trigger] some[i])
                    != s by {
                    assert(some[i] == all[i]);
                }
            }
        }
    }
}

/// The columns once the added ones are dropped.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_cols_left(
    t: Told,
    cols: Columns,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
    end: Columns,
)
    requires
        named_fields(t, of, wide),
        names_helpers(t.text, of, wide, gone),
        alike_cols(end, stats_cols(t, cols, wide)),
    ensures
        forall|name: Text|
            is_added(t, of, wide, name) ==> #[trigger] end.known.contains_key(name)
                && meaning::stored(end, name) == doubled(name),
        alike_cols(projected_columns(end, piece_texts(gone), false), stats_cols(t, cols, of)),
        forall|name: Text| #[trigger]
            projected_columns(end, piece_texts(gone), false).known.contains_key(name) ==> !is_added(
                t,
                of,
                wide,
                name,
            ) && end.known.contains_key(name) && projected_columns(
                end,
                piece_texts(gone),
                false,
            ).known[name] == end.known[name] && stats_cols(t, cols, of).known[name] == stats_cols(
                t,
                cols,
                wide,
            ).known[name],
{
    hide(stats_cols);
    hide(projected_columns);
    hide(named_fields);
    hide(names_helpers);
    hide(is_added);
    hide(doubled);
    let left = projected_columns(end, piece_texts(gone), false);
    let (b, o) = (stats_cols(t, cols, wide), stats_cols(t, cols, of));
    assert forall|name: Text|
        #![trigger end.known.contains_key(name)]
        #![trigger left.known.contains_key(name)]
        #![trigger o.known.contains_key(name)]
        column_left(end, left, b, o, is_added(t, of, wide, name), name) by {
        lemma_column_left(t, cols, of, wide, name);
        lemma_matched(t, of, wide, gone, name);
        assert(end.known.contains_key(name) == b.known.contains_key(name));
        assert(end.known.contains_key(name) ==> alike_column(end.known[name], b.known[name]));
        assert(left.known.contains_key(name) == (end.known.contains_key(name) && !matched_by(
            piece_texts(gone),
            name,
        )) && (left.known.contains_key(name) ==> left.known[name] == end.known[name])) by {
            reveal(projected_columns);
        }
    }
    assert(b.clock == o.clock && b.open == o.open && b.ecs == o.ecs && !b.clock && !b.open) by {
        reveal(stats_cols);
        let kc = rows_cols(t, cols, of);
        let to = key_columns(t, cols, of.by@, true, closed(Map::empty()));
        reveal(named_fields);
        assert(rows_cols(t, cols, wide) == kc);
        lemma_names_few(t, of, wide);
        lemma_given_at(t, kc, wide.gives@, to, Seq::empty());
        lemma_given_at(t, kc, of.gives@, to, Seq::empty());
        lemma_key_open(t, cols, of.by@, closed(Map::empty()));
    }
    assert(left.clock == end.clock && left.open == end.open && left.ecs == end.ecs) by {
        reveal(projected_columns);
    }
    assert forall|name: Text| #[trigger] left.known.contains_key(name) implies alike_column(
        left.known[name],
        o.known[name],
    ) by {
        assert(alike_column(end.known[name], b.known[name]));
    }
}

/// What is so of one name.
spec fn column_left(
    end: Columns,
    left: Columns,
    b: Columns,
    o: Columns,
    added: bool,
    name: Text,
) -> bool {
    &&& added ==> end.known.contains_key(name) && end.known[name].stored == doubled(name)
        && !left.known.contains_key(name) && !o.known.contains_key(name)
    &&& !added ==> left.known.contains_key(name) == end.known.contains_key(name)
        && o.known.contains_key(name) == b.known.contains_key(name) && o.known[name]
        == b.known[name] && (left.known.contains_key(name) ==> left.known[name] == end.known[name])
}

/// The first fields have the names that they have among all.
proof fn lemma_names_few(t: Told, of: Stats, wide: Stats)
    requires
        named_fields(t, of, wide),
    ensures
        forall|i: int| 0 <= i < of.gives@.len() ==> title(t, #[trigger] of.gives@[i]) is Some,
        forall|i: int, j: int|
            0 <= i < j < of.gives@.len() ==> title(t, #[trigger] of.gives@[i]) != title(
                t,
                #[trigger] of.gives@[j],
            ),
{
    assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
        == title(t, wide.gives@[i]) && title(t, of.gives@[i]) is Some by {
        assert(wide.gives@[i] == of.gives@[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < of.gives@.len() implies title(
        t,
        #[trigger] of.gives@[i],
    ) != title(t, #[trigger] of.gives@[j]) by {
        assert(title(t, wide.gives@[i]) != title(t, wide.gives@[j]));
    }
}

/// A column of the `STATS` with the added fields is one of them or one of the query's.
#[verifier::spinoff_prover]
proof fn lemma_column_left(t: Told, cols: Columns, of: Stats, wide: Stats, name: Text)
    requires
        named_fields(t, of, wide),
    ensures
        ({
            let (b, o) = (stats_cols(t, cols, wide), stats_cols(t, cols, of));
            &&& is_added(t, of, wide, name) ==> b.known.contains_key(name) && b.known[name].stored
                == doubled(name) && !o.known.contains_key(name)
            &&& !is_added(t, of, wide, name) ==> o.known.contains_key(name) == b.known.contains_key(
                name,
            ) && o.known[name] == b.known[name]
        }),
{
    hide(key_columns);
    hide(given_columns);
    let n = of.gives@.len() as int;
    let kc = rows_cols(t, cols, of);
    let none = closed(Map::empty());
    let to = key_columns(t, cols, of.by@, true, none);
    assert(rows_cols(t, cols, wide) == kc);
    lemma_names_few(t, of, wide);
    lemma_given_at(t, kc, wide.gives@, to, name);
    lemma_given_at(t, kc, of.gives@, to, name);
    if is_added(t, of, wide, name) {
        let j = choose|j: int|
            n <= j < wide.gives@.len() && title(t, #[trigger] wide.gives@[j]) == Some(name);
        assert(is_helper(t.text, of, wide.gives@, j));
        assert(title(t, wide.gives@[j]) == named(t.text, wide.gives@[j]));
        assert forall|k: int| 0 <= k < of.by@.len() implies title(t, #[trigger] of.by@[k]) != Some(
            name,
        ) by {
            assert(named(t.text, of.by@[k]) != named(t.text, wide.gives@[j]));
            assert(title(t, of.by@[k]) == named(t.text, of.by@[k]));
        }
        lemma_key_known(t, cols, of.by@, none, name);
        assert forall|i: int| 0 <= i < n implies title(t, #[trigger] of.gives@[i]) != Some(
            name,
        ) by {
            assert(wide.gives@[i] == of.gives@[i]);
            assert(title(t, wide.gives@[i]) != title(t, wide.gives@[j]));
        }
    } else {
        lemma_given_less(t, kc, of.gives@, wide.gives@, to, name);
    }
}

/// What is left is one value only where the query's field may be.
proof fn lemma_singles_left(
    t: Told,
    cols: Columns,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
    end: Columns,
)
    requires
        named_fields(t, of, wide),
        names_helpers(t.text, of, wide, gone),
        alike_cols(end, stats_cols(t, cols, wide)),
        singles_bounded(t, cols, wide, end),
    ensures
        singles_bounded(t, cols, of, projected_columns(end, piece_texts(gone), false)),
{
    hide(projected_columns);
    hide(stats_cols);
    lemma_cols_left(t, cols, of, wide, gone, end);
    let n = of.gives@.len() as int;
    let left = projected_columns(end, piece_texts(gone), false);
    let kc = rows_cols(t, cols, of);
    assert(rows_cols(t, cols, wide) == kc);
    let (b, o) = (stats_cols(t, cols, wide), stats_cols(t, cols, of));
    assert forall|name: Text| #[trigger]
        left.known.contains_key(name) && left.known[name].single implies o.known[name].single
        || exists|i: int|
        0 <= i < of.gives@.len() && title(t, #[trigger] of.gives@[i]) == Some(name)
            && super::may_be_single(kc, of.gives@[i].value) by {
        assert(end.known.contains_key(name) && end.known[name].single);
        if !b.known[name].single {
            let i = choose|i: int|
                0 <= i < wide.gives@.len() && title(t, #[trigger] wide.gives@[i]) == Some(name)
                    && super::may_be_single(kc, wide.gives@[i].value);
            if i >= n {
                assert(is_added(t, of, wide, name));
            }
            assert(of.gives@[i] == wide.gives@[i]);
        }
    }
}

/// A key has a name of its own, and no other column is known after the keys alone.
proof fn lemma_key_known(t: Told, cols: Columns, by: Seq<Field>, to: Columns, name: Text)
    requires
        forall|k: int| 0 <= k < by.len() ==> title(t, #[trigger] by[k]) != Some(name),
    ensures
        key_columns(t, cols, by, true, to).known.contains_key(name) == to.known.contains_key(name),
    decreases by.len(),
{
    if by.len() > 0 {
        let less = by.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies title(t, #[trigger] less[k]) != Some(
            name,
        ) by {
            assert(less[k] == by[k]);
        }
        assert(title(t, by[by.len() - 1]) != Some(name));
        lemma_key_known(t, cols, less, to, name);
    }
}

/// What is said of other names after the keys.
proof fn lemma_key_open(t: Told, cols: Columns, by: Seq<Field>, to: Columns)
    ensures
        ({
            let c = key_columns(t, cols, by, true, to);
            c.open == to.open && c.clock == to.clock && c.ecs == to.ecs
        }),
    decreases by.len(),
{
    if by.len() > 0 {
        lemma_key_open(t, cols, by.drop_last(), to);
    }
}

/// A column that no field after the first ones makes is what those give.
proof fn lemma_given_less(
    t: Told,
    kc: Columns,
    some: Seq<Field>,
    all: Seq<Field>,
    to: Columns,
    name: Text,
)
    requires
        some.len() <= all.len(),
        forall|i: int| 0 <= i < some.len() ==> #[trigger] all[i] == some[i],
        forall|i: int| some.len() <= i < all.len() ==> title(t, #[trigger] all[i]) != Some(name),
    ensures
        ({
            let (a, b) = (
                given_columns(t, kc, some, true, to),
                given_columns(t, kc, all, true, to),
            );
            a.known.contains_key(name) == b.known.contains_key(name) && a.known[name]
                == b.known[name]
        }),
    decreases all.len(),
{
    if some.len() == all.len() {
        assert(some =~= all);
    } else {
        let less = all.drop_last();
        assert forall|i: int| 0 <= i < some.len() implies #[trigger] less[i] == some[i] by {
            assert(all[i] == some[i]);
        }
        assert forall|i: int| some.len() <= i < less.len() implies title(t, #[trigger] less[i])
            != Some(name) by {
            assert(less[i] == all[i]);
        }
        lemma_given_less(t, kc, some, less, to, name);
        assert(title(t, all[all.len() - 1]) != Some(name));
    }
}

/// The values of a group without those of the added fields.
proof fn lemma_values_left(
    t: Told,
    cols: Columns,
    before: Table,
    of: Stats,
    wide: Stats,
    group: Group,
    values: Seq<Value>,
)
    requires
        widened(t.text, of, wide),
        group_values(t, cols, before, of.by@, wide.gives@, group, values),
    ensures
        group_values(
            t,
            cols,
            before,
            of.by@,
            of.gives@,
            group,
            values.take(of.gives@.len() as int),
        ),
{
    hide(field_is);
    let n = of.gives@.len() as int;
    let few = values.take(n);
    let members = group.rows.map_values(|i: int| keyed_row(t, cols, before, of.by@, before[i].row));
    let keyed = key_columns(t, cols, of.by@, false, cols);
    let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
    assert forall|i: int| 0 <= i < n implies field_is(
        t,
        keyed,
        of.by@,
        of.gives@[i],
        members,
        key_row,
        #[trigger] few[i],
    ) by {
        assert(wide.gives@[i] == of.gives@[i]);
        assert(field_is(t, keyed, of.by@, wide.gives@[i], members, key_row, values[i]));
    }
}

/// The row of a group's keys has none of the added columns.
proof fn lemma_key_row(t: Told, of: Stats, wide: Stats, values: Seq<Value>, name: Text)
    requires
        named_fields(t, of, wide),
        is_added(t, of, wide, name),
    ensures
        value_at(put_all(Seq::empty(), titles(t, of.by@), values), doubled(name)) is Missing,
{
    let j = choose|j: int|
        of.gives@.len() <= j < wide.gives@.len() && title(t, #[trigger] wide.gives@[j]) == Some(
            name,
        );
    assert(is_helper(t.text, of, wide.gives@, j));
    assert(title(t, wide.gives@[j]) == named(t.text, wide.gives@[j]));
    let by = titles(t, of.by@);
    assert forall|k: int| 0 <= k < by.len() implies #[trigger] by[k] != name by {
        assert(named(t.text, of.by@[k]) != named(t.text, wide.gives@[j]));
        assert(title(t, of.by@[k]) is Some);
        assert(title(t, of.by@[k]) == named(t.text, of.by@[k]));
    }
    lemma_not_put(by, values, name);
}

/// A column that is not written is not there.
proof fn lemma_not_put(names: Seq<Text>, values: Seq<Value>, name: Text)
    requires
        forall|k: int| 0 <= k < names.len() ==> #[trigger] names[k] != name,
    ensures
        value_at(put_all(Seq::empty(), names, values), doubled(name)) is Missing,
    decreases names.len(),
{
    if names.len() > 0 && values.len() > 0 {
        let (few, less) = (names.drop_last(), values.drop_last());
        assert forall|k: int| 0 <= k < few.len() implies #[trigger] few[k] != name by {
            assert(few[k] == names[k]);
        }
        lemma_not_put(few, less, name);
        assert(names[names.len() - 1] != name);
        lemma_doubled_one(names.last(), name);
        lemma_put_all_order(Seq::empty(), few, less);
        lemma_put_at(
            put_all(Seq::empty(), few, less),
            doubled(names.last()),
            values.last(),
            doubled(name),
        );
    }
}

/// What stands in a part of an expression stands in it.
proof fn lemma_within_more(a: Expr, b: Expr, e: Expr)
    requires
        within(a, b),
        within(b, e),
    ensures
        within(a, e),
    decreases e,
{
    if b != e {
        match e.says {
            Says::Minus(x) => lemma_within_more(a, b, *x),
            Says::Cast(x, _) => lemma_within_more(a, b, *x),
            Says::Not(x) => lemma_within_more(a, b, *x),
            Says::IsNull(x, _) => lemma_within_more(a, b, *x),
            Says::Chain(first, rest) => if within(b, *first) {
                lemma_within_more(a, b, *first);
            } else {
                let i = choose|i: int| 0 <= i < rest@.len() && within(b, (#[trigger] rest@[i]).1);
                lemma_within_more(a, b, rest@[i].1);
            },
            Says::Call(c) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && within(b, #[trigger] c.args@[i]);
                lemma_within_more(a, b, c.args@[i]);
            },
            Says::All(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && within(b, #[trigger] parts@[i]);
                lemma_within_more(a, b, parts@[i]);
            },
            Says::Any(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && within(b, #[trigger] parts@[i]);
                lemma_within_more(a, b, parts@[i]);
            },
            Says::Compare(_, left, right) => if within(b, *left) {
                lemma_within_more(a, b, *left);
            } else {
                lemma_within_more(a, b, *right);
            },
            Says::In(x, _, values) => if within(b, *x) {
                lemma_within_more(a, b, *x);
            } else {
                let i = choose|i: int| 0 <= i < values@.len() && within(b, #[trigger] values@[i]);
                lemma_within_more(a, b, values@[i]);
            },
            Says::List(items) => {
                let i = choose|i: int| 0 <= i < items@.len() && within(b, (#[trigger] items@[i]).1);
                lemma_within_more(a, b, items@[i].1);
            },
            Says::InTuples(operands, _) => {
                let i = choose|i: int|
                    0 <= i < operands@.len() && within(b, #[trigger] operands@[i]);
                lemma_within_more(a, b, operands@[i]);
            },
            Says::Like(like) => lemma_within_more(a, b, *like.of),
            Says::Match(field, asked) => if within(b, *field) {
                lemma_within_more(a, b, *field);
            } else {
                lemma_within_more(a, b, *asked);
            },
            _ => {},
        }
    }
}

/// An aggregate of an added field is one of a field of the query.
proof fn lemma_added_within(t: Told, of: Stats, wide: Stats, i: int, a: Expr) -> (p: int)
    requires
        widened(t.text, of, wide),
        0 <= i < wide.gives@.len(),
        within(a, wide.gives@[i].value),
    ensures
        0 <= p < of.gives@.len(),
        within(a, of.gives@[p].value),
{
    if i < of.gives@.len() {
        assert(wide.gives@[i] == of.gives@[i]);
        i
    } else {
        assert(is_helper(t.text, of, wide.gives@, i));
        let p = choose|p: int|
            0 <= p < of.gives@.len() && within(
                wide.gives@[i].value,
                (#[trigger] of.gives@[p]).value,
            );
        lemma_within_more(a, wide.gives@[i].value, of.gives@[p].value);
        p
    }
}

/// The groups are the same.
proof fn lemma_groups_left(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    wide: Stats,
    groups: Seq<Group>,
)
    requires
        widened(t.text, of, wide),
        stats_groups(t, cols, rows, wide.by@, wide.gives@, groups),
    ensures
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
{
    assert(over_constant(t, wide.gives@) == over_constant(t, of.gives@)) by {
        if over_constant(t, wide.gives@) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < wide.gives@.len() && within(a, (#[trigger] wide.gives@[i]).value)
                    && #[trigger] empties(t, a);
            let p = lemma_added_within(t, of, wide, i, a);
            assert(within(a, of.gives@[p].value) && empties(t, a));
        }
        if over_constant(t, of.gives@) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < of.gives@.len() && within(a, (#[trigger] of.gives@[i]).value)
                    && #[trigger] empties(t, a);
            assert(wide.gives@[i] == of.gives@[i]);
        }
    }
    assert(maybe_over_constant(t, wide.gives@) == maybe_over_constant(t, of.gives@)) by {
        if maybe_over_constant(t, wide.gives@) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < wide.gives@.len() && within(a, (#[trigger] wide.gives@[i]).value)
                    && #[trigger] may_empty(t, a);
            let p = lemma_added_within(t, of, wide, i, a);
            assert(within(a, of.gives@[p].value) && may_empty(t, a));
        }
        if maybe_over_constant(t, of.gives@) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < of.gives@.len() && within(a, (#[trigger] of.gives@[i]).value)
                    && #[trigger] may_empty(t, a);
            assert(wide.gives@[i] == of.gives@[i]);
        }
    }
}

/// The row of a group and the values of its fields.
spec fn row_said(
    t: Told,
    cols: Columns,
    before: Table,
    by: Seq<Field>,
    gives: Seq<Field>,
    group: Group,
    row: Record,
    values: Seq<Value>,
) -> bool {
    &&& group_values(t, cols, before, by, gives, group, values)
    &&& row == put_all(put_all(Seq::empty(), titles(t, by), group.values), titles(t, gives), values)
}

/// The rows of a table of groups without the added columns are what the query's `STATS` says.
#[verifier::spinoff_prover]
proof fn lemma_left_groups(
    t: Told,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
    drop: means::Naming,
    cols: Columns,
    before: Table,
    groups: Seq<Group>,
    mid: Flow,
    bare: Table,
) -> (out: Table)
    requires
        named_fields(t, of, wide),
        names_helpers(t.text, of, wide, gone),
        drops(mid.cols, piece_texts(gone), drop),
        forall|name: Text|
            is_added(t, of, wide, name) ==> #[trigger] mid.cols.known.contains_key(name)
                && meaning::stored(mid.cols, name) == doubled(name),
        tidy_flow(mid),
        groups_said(t, cols, before, of.by@, wide.gives@, groups, bare),
        mid.rows.len() == bare.len(),
        forall|i: int|
            0 <= i < bare.len() ==> reads_alike(
                (#[trigger] mid.rows[i]).row,
                bare[i].row,
                titles(t, of.by@),
            ) && mid.rows[i].behind == bare[i].behind,
    ensures
        groups_said(t, cols, before, of.by@, of.gives@, groups, out),
        out.len() == bare.len(),
        forall|i: int|
            0 <= i < out.len() ==> reads_alike(
                moved_row(Seq::empty(), None, drop, (#[trigger] mid.rows[i]).row),
                out[i].row,
                titles(t, of.by@),
            ) && mid.rows[i].behind == out[i].behind,
{
    hide(group_values);
    hide(reads_alike);
    hide(moved_row);
    hide(drops);
    let n = of.gives@.len() as int;
    let by = titles(t, of.by@);
    let key_row = |g: int| put_all(Seq::empty(), by, groups[g].values);
    let held = |g: int|
        choose|values: Seq<Value>| #[trigger]
            row_said(t, cols, before, of.by@, wide.gives@, groups[g], bare[g].row, values);
    let out = Seq::new(
        groups.len(),
        |g: int|
            Tuple {
                row: put_all(key_row(g), titles(t, of.gives@), held(g).take(n)),
                behind: bare[g].behind,
            },
    );
    assert forall|g: int| 0 <= g < groups.len() implies row_said(
        t,
        cols,
        before,
        of.by@,
        wide.gives@,
        groups[g],
        bare[g].row,
        #[trigger] held(g),
    ) by {
        assert(bare[g].behind == bare[g].behind);
        let values = choose|values: Seq<Value>|
            {
                &&& #[trigger] group_values(t, cols, before, of.by@, wide.gives@, groups[g], values)
                &&& bare[g].row == put_all(
                    put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                    titles(t, wide.gives@),
                    values,
                )
            };
        assert(row_said(t, cols, before, of.by@, wide.gives@, groups[g], bare[g].row, values));
    }
    assert forall|i: int| 0 <= i < out.len() implies reads_alike(
        moved_row(Seq::empty(), None, drop, (#[trigger] mid.rows[i]).row),
        out[i].row,
        by,
    ) && mid.rows[i].behind == out[i].behind by {
        let values = held(i);
        assert(row_said(t, cols, before, of.by@, wide.gives@, groups[i], bare[i].row, values));
        assert(values.len() == wide.gives@.len()) by {
            reveal(group_values);
        }
        assert(tidy_row(mid.cols, mid.rows[i].row));
        lemma_put_all_order(Seq::empty(), by, groups[i].values);
        assert forall|name: Text| is_added(t, of, wide, name) implies value_at(
            key_row(i),
            #[trigger] doubled(name),
        ) is Missing by {
            lemma_key_row(t, of, wide, groups[i].values, name);
        }
        lemma_row_left(t, of, wide, mid.cols, gone, drop, mid.rows[i].row, key_row(i), values);
    }
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] out[g]).behind == opentide_semantics::env::behind(
            opentide_semantics::keys::those(before, groups[g].rows),
        )
        &&& exists|values: Seq<Value>|
            {
                &&& #[trigger] group_values(t, cols, before, of.by@, of.gives@, groups[g], values)
                &&& out[g].row == put_all(
                    put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                    titles(t, of.gives@),
                    values,
                )
            }
    } by {
        let values = held(g);
        assert(row_said(t, cols, before, of.by@, wide.gives@, groups[g], bare[g].row, values));
        assert(out[g].behind == bare[g].behind);
        lemma_values_left(t, cols, before, of, wide, groups[g], values);
        assert(group_values(t, cols, before, of.by@, of.gives@, groups[g], values.take(n)));
    }
    out
}

/// The `STATS` with the added fields, and then without their columns, is the query's.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_step_left(
    t: Told,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
    before: Flow,
    mid: Flow,
    last: Flow,
)
    requires
        named_fields(t, of, wide),
        names_helpers(t.text, of, wide, gone),
        over_step(t, wide)(before, mid),
        dropped_step(gone)(mid, last),
    ensures
        over_step(t, of)(before, last),
{
    hide(stats_command);
    hide(stats_groups);
    hide(groups_said);
    hide(drops);
    hide(reads_alike);
    hide(moved_row);
    hide(tidy_row);
    let cols = before.cols;
    let by = titles(t, of.by@);
    let bare = choose|bare: Flow| #[trigger]
        stats_command(t, wide.by@, wide.gives@, before, bare) && over_alike(
            mid,
            bare,
            titles(t, wide.by@),
        ) && tidy_flow(mid);
    let drop = choose|drop: means::Naming|
        {
            &&& #[trigger] drops(mid.cols, piece_texts(gone), drop)
            &&& last.cols == projected_columns(mid.cols, piece_texts(gone), false)
            &&& last.series == mid.series
            &&& last.rows == mid.rows.map_values(remade_tuple(row_maker(Seq::empty(), None, drop)))
        };
    assert(bare.cols == stats_cols(t, cols, wide) && !bare.series) by {
        reveal(stats_command);
    }
    let groups = lemma_command_groups(t, cols, wide.by@, wide.gives@, before, bare);
    lemma_cols_left(t, cols, of, wide, gone, mid.cols);
    let out = lemma_left_groups(t, of, wide, gone, drop, cols, before.rows, groups, mid, bare.rows);
    let to = Flow { cols: stats_cols(t, cols, of), rows: out, series: false };
    lemma_groups_left(t, cols, before.rows, of, wide, groups);
    lemma_groups_command(t, cols, of.by@, of.gives@, groups, before, to);
    lemma_stats_apart(t, cols, wide);
    assert forall|name: Text| #[trigger]
        mid.cols.known.contains_key(name) implies mid.cols.known[name].stored == doubled(name) by {
        assert(stats_cols(t, cols, wide).known.contains_key(name));
    }
    lemma_named_apart(mid.cols);
    assert forall|i: int| 0 <= i < last.rows.len() implies tidy_row(
        last.cols,
        (#[trigger] last.rows[i]).row,
    ) && last.rows[i].row == moved_row(Seq::empty(), None, drop, mid.rows[i].row)
        && last.rows[i].behind == mid.rows[i].behind by {
        assert(tidy_row(mid.cols, mid.rows[i].row));
        lemma_drop_row(t, Seq::empty(), mid.cols, piece_texts(gone), drop, mid.rows[i].row);
    }
    assert(over_alike(last, to, by)) by {
        assert forall|i: int| 0 <= i < last.rows.len() implies reads_alike(
            (#[trigger] last.rows[i]).row,
            to.rows[i].row,
            by,
        ) && last.rows[i].behind == to.rows[i].behind by {
            assert(mid.rows[i].behind == out[i].behind);
        }
    }
    assert(stats_command(t, of.by@, of.gives@, before, to));
}

/// The plan that drops the added columns gives what the query's `STATS` says.
pub(in crate::esql) proof fn lemma_gives_left(
    j: Json,
    h: How,
    cols: Columns,
    end: Columns,
    of: Stats,
    wide: Stats,
    gone: Seq<Pattern>,
    may: spec_fn(Flow) -> bool,
)
    requires
        named_fields(h.t, of, wide),
        names_helpers(h.t.text, of, wide, gone),
        alike_cols(end, stats_cols(h.t, cols, wide)),
        singles_bounded(h.t, cols, wide, end),
        gives(
            j,
            h,
            projected_columns(end, piece_texts(gone), false),
            false,
            then(then(may, over_step(h.t, wide)), dropped_step(gone)),
        ),
    ensures
        ({
            let left = projected_columns(end, piece_texts(gone), false);
            &&& gives(j, h, left, false, then(may, over_step(h.t, of)))
            &&& tidy(j, h, left)
            &&& alike_cols(left, stats_cols(h.t, cols, of))
            &&& singles_bounded(h.t, cols, of, left)
        }),
{
    hide(stats_cols);
    hide(projected_columns);
    hide(over_step);
    hide(dropped_step);
    hide(named_fields);
    hide(names_helpers);
    let left = projected_columns(end, piece_texts(gone), false);
    let (a, b) = (
        then(then(may, over_step(h.t, wide)), dropped_step(gone)),
        then(may, over_step(h.t, of)),
    );
    lemma_cols_left(h.t, cols, of, wide, gone, end);
    lemma_singles_left(h.t, cols, of, wide, gone, end);
    assert forall|f: Flow| #[trigger] a(f) implies b(f) by {
        let mid = choose|mid: Flow| #[trigger]
            then(may, over_step(h.t, wide))(mid) && dropped_step(gone)(mid, f);
        let before = choose|before: Flow| #[trigger]
            may(before) && over_step(h.t, wide)(before, mid);
        lemma_step_left(h.t, of, wide, gone, before, mid, f);
    }
    super::super::sorted_proof::lemma_gives_weaker(j, h, left, false, a, b);
    lemma_stats_apart(h.t, cols, of);
    assert forall|name: Text| #[trigger]
        left.known.contains_key(name) implies left.known[name].stored == doubled(name) by {
        assert(stats_cols(h.t, cols, of).known.contains_key(name));
    }
    lemma_named_apart(left);
    assert forall|f: Flow| #[trigger] b(f) && f.cols == left implies tidy_flow(f) by {
        reveal(over_step);
        let before = choose|before: Flow| #[trigger] may(before) && over_step(h.t, of)(before, f);
        assert(over_step(h.t, of)(before, f));
    }
    lemma_tidy_given(j, h, left, false, b);
}

} // verus!
