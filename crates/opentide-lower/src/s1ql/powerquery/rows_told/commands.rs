//! What the plans of `columns`, `let`, `sort` and `parse` make of their input's rows.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Does, Piece, Set, Stage};
use opentide_s1ql::reading::Part;
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, lemma_one_is_settled, listed, one, value_at,
};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::super::super::kind::Kind;
use super::super::super::meaning;
use super::super::flows::{
    Hunting, Knows, Ordering, after_knows, beside, carried, carries, commands, does_so, found_at,
    hunted, hunting, is_ours, is_plain, keeps_order, lemma_commands, lemma_itself,
    lemma_made_less, lemma_placed, lemma_then, lemma_widened_beside, makes, mapped, mapped_by,
    names_of, neat, neat_key, nth_name, one_command, plain, puts_beside, rank_of, read_name,
        reads_written,
    row_of, flow_of, starts, widens, windows_read, ways_of,
};
use super::super::order_told::{
    copies_key, holds_key, keeps_key, key_seen, lemma_rank_settled, reads_column, stays,
};
use super::super::meaning::rows::{
    assigned, assigned_rows, assigned_row, assigned_value, column_names, columns,
    columns_row, columns_rows, elements_of, every_element, expands, gives_row, group_at,
    has_unsaid, is_expanded, parsed, parsed_row, parsed_rows, set_names, sort_rank, sort_ways,
    sorted, sorted_row, sorted_rows, rank_value, captured_at, takes, unusable, widened,
};
use super::super::meaning::{Flow, Hunted, Row, a_table, alike, cell, is_box, on, second, seen};
use super::super::{Keys, Known, Making};
use super::{
    capture_of, carried_into, column_places, format_with, key_copied, key_count, key_name,
    lemma_alike_over, lemma_column_places, lemma_dotless, lemma_expand_makes, lemma_format,
    lemma_kept_alike, lemma_made_nothing, lemma_made_set, lemma_made_unset, lemma_mapped_same,
    lemma_nth, lemma_nth_key, lemma_nth_value, lemma_origins, lemma_rows_map, lemma_same_cell,
    lemma_same_rank, made_of, names_set, opening, piece_name, set_record, spread_by, terms_worth,
    texts_of,
};
use crate::form::{Term, Unknown, Value as _};
use crate::made::nodes::{each_two, is_node};
use crate::made::{dressed, each, each_pair, lemma_dressed_term, says_term};
use crate::session::Session;
use crate::told::expanded::{
    Opening, cell as expand_cell, count, element_at, elements, lemma_count, lemma_longest,
    lemma_row_is, lists_of, row_at, set_at, spread,
};
use crate::told::fields::lemma_open_term_taken;
use crate::told::plans::{Names, ground};
use crate::told::{gives, worth};

verus! {

// ---- Names
/// Names that can be columns are plain ones, and no two are one.
pub proof fn lemma_usable(names: Seq<Text>, i: int)
    requires
        !unusable(names),
        0 <= i < names.len(),
    ensures
        is_plain(names[i]),
        forall|j: int| 0 <= j < names.len() && j != i ==> #[trigger] names[j] != names[i],
{
    assert forall|j: int| 0 <= j < names.len() && j != i implies
        #[trigger] names[j] != names[i] by {
        if j < i {
            assert(names[j] == names[j]);
        }
    }
}

// ---- `columns`
/// What the value of the `i`th key of an order is on a row.
pub open spec fn key_value(s: Hunted, k: Knows, row: Record, i: int) -> Value {
    rank_of(s, k, row)[i]
}

/// The key that a column `$keep{i}` is of.
pub open spec fn keep_index(k: Knows, name: Text) -> int {
    choose|i: int| 0 <= i < key_count(k) && #[trigger] nth_name("$keep"@, i as nat) == name
}

/// The values that the terms of `columns` are worth on a row.
pub open spec fn columns_values(
    of: Hunting,
    sets: Seq<Set>,
    all: Seq<(String, Term)>,
    k: Knows,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        {
            let s = hunted(ground(w), of);
            Seq::new(
                all.len(),
                |j: int|
                    if j < sets.len() {
                        meaning::kept(on(s, row, found), sets[j].value)
                    } else {
                        key_value(s, k, row, keep_index(k, all[j].0@))
                    },
            )
        }
}

/// What `columns` makes of a row.
pub open spec fn columns_made(
    of: Hunting,
    sets: Seq<Set>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
) -> spec_fn(World, Seq<Value>, Record) -> Record {
    |w: World, found: Seq<Value>, row: Record|
        made_of(
            names_set(all),
            Some(texts_of(keeps)),
            row,
            columns_values(of, sets, all, k)(w, found, row),
        )
}

/// A `$keep{i}` that is set has what the row stands by at `i`.
proof fn lemma_columns_keep(
    s: Hunted,
    k: Knows,
    listed: Seq<Text>,
    keep: Option<Seq<Text>>,
    row: Record,
    values: Seq<Value>,
    n: int,
    at: int,
    i: int,
)
    requires
        0 <= n <= at < listed.len(),
        listed.len() == values.len(),
        0 <= i,
        listed[at] == nth_name("$keep"@, i as nat),
        forall|j: int| 0 <= j < n ==> is_plain(#[trigger] listed[j]),
        forall|j: int|
            0 <= j < listed.len() && n <= j ==> #[trigger] values[j] == key_value(
                s,
                k,
                row,
                keep_index(k, listed[j]),
            ),
        keep_index(k, nth_name("$keep"@, i as nat)) == i,
    ensures
        value_at(made_of(listed, keep, row, values), nth_name("$keep"@, i as nat)) == key_value(
            s,
            k,
            row,
            i,
        ),
{
    let name = nth_name("$keep"@, i as nat);
    lemma_nth_key(i as nat);
    assert forall|j: int| 0 <= j < listed.len() && #[trigger] listed[j] == name implies values[j]
        == key_value(s, k, row, i) by {
        if j < n {
            assert(is_plain(listed[j]));
        } else {
            assert(values[j] == key_value(s, k, row, keep_index(k, listed[j])));
        }
    }
    lemma_made_set(listed, keep, row, values, name, key_value(s, k, row, i));
}

/// What a row stands by is settled: a list of one value is that value.
proof fn lemma_key_settled(s: Hunted, k: Knows, row: Record, i: int)
    requires
        0 <= i < key_count(k),
    ensures
        one(key_value(s, k, row, i)) == key_value(s, k, row, i),
{
    match k.keys {
        Ordering::By(keys) => {
            lemma_one_is_settled(cell(row, keys[i].0));
        },
        Ordering::Grouped(keys) => {
            lemma_rank_settled(s, keys[i].1, cell(row, keys[i].0));
        },
    }
}

/// The row that `columns` makes stands by what the row it is made of did.
#[verifier::spinoff_prover]
proof fn lemma_columns_rank(
    s: Hunted,
    k: Knows,
    after: Knows,
    listed: Seq<Text>,
    keeps: Seq<String>,
    row: Record,
    values: Seq<Value>,
    n: int,
)
    requires
        neat(k),
        after.keys == Ordering::By(carried(k.keys)),
        listed.len() == values.len(),
        forall|j: int| 0 <= j < n && j < listed.len() ==> is_plain(#[trigger] listed[j]),
        forall|j: int| n <= j < listed.len() ==> is_copy(k, #[trigger] listed[j]),
        forall|i: int|
            0 <= i < key_count(k) && #[trigger] key_copied(k, i) ==> value_at(
                made_of(listed, Some(texts_of(keeps)), row, values),
                nth_name("$keep"@, i as nat),
            ) == key_value(s, k, row, i),
        forall|name: Text|
            #[trigger] texts_of(keeps).contains(name) <==> exists|i: int|
                0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name,
    ensures
        rank_of(s, after, made_of(listed, Some(texts_of(keeps)), row, values)) == rank_of(
            s,
            k,
            row,
        ),
{
    let keep = Some(texts_of(keeps));
    let new = made_of(listed, keep, row, values);
    assert(rank_of(s, after, new).len() == key_count(k));
    assert(rank_of(s, k, row).len() == key_count(k));
    assert forall|i: int| 0 <= i < key_count(k) implies #[trigger] rank_of(s, after, new)[i]
        == rank_of(s, k, row)[i] by {
        if key_copied(k, i) {
            lemma_nth_key(i as nat);
            lemma_dotless(new, nth_name("$keep"@, i as nat));
            lemma_key_settled(s, k, row, i);
        } else {
            lemma_columns_own_key(s, k, listed, keeps, row, values, n, i);
        }
    }
    assert(rank_of(s, after, new) =~= rank_of(s, k, row));
}

/// A key of the lowering's own stays where it is.
#[verifier::spinoff_prover]
proof fn lemma_columns_own_key(
    s: Hunted,
    k: Knows,
    listed: Seq<Text>,
    keeps: Seq<String>,
    row: Record,
    values: Seq<Value>,
    n: int,
    i: int,
)
    requires
        neat(k),
        0 <= i < key_count(k),
        !key_copied(k, i),
        listed.len() == values.len(),
        forall|j: int| 0 <= j < n && j < listed.len() ==> is_plain(#[trigger] listed[j]),
        forall|j: int| n <= j < listed.len() ==> is_copy(k, #[trigger] listed[j]),
        texts_of(keeps).contains(key_name(k, i)),
    ensures
        ({
            let new = made_of(listed, Some(texts_of(keeps)), row, values);
            cell(new, key_name(k, i)) == cell(row, key_name(k, i))
        }),
{
    let new = made_of(listed, Some(texts_of(keeps)), row, values);
    let name = key_name(k, i);
    let keys = k.keys->By_0;
    assert(neat_key(keys[i].0, i));
    assert(neat_key(name, i) && is_ours(name));
    assert(!listed.contains(name)) by {
        if listed.contains(name) {
            let j = choose|j: int| 0 <= j < listed.len() && listed[j] == name;
            if j < n {
                assert(is_plain(listed[j]));
            } else {
                assert(is_copy(k, listed[j]));
                let other = choose|o: int|
                    0 <= o < key_count(k) && #[trigger] key_copied(k, o) && listed[j] == nth_name(
                        "$keep"@,
                        o as nat,
                    );
                reveal_strlit("$keep");
                lemma_nth("$keep"@, other as nat);
                assert(name.take("$keep"@.len() as int) =~= "$keep"@);
                assert(starts(name, "$keep"@));
                assert(other == i);
            }
        }
    }
    lemma_made_unset(listed, Some(texts_of(keeps)), row, values, name);
    lemma_dotless(new, name);
    lemma_dotless(row, name);
}

/// The columns of the query's are set first.
proof fn lemma_carried_mine(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    j: int,
)
    requires
        carried_into(names, of, k, mine, all, keeps),
        0 <= j < mine.len(),
    ensures
        all[j] == mine[j],
{
    assert(all.take(mine.len() as int)[j] == mine[j]);
}

/// What comes after them is the `$keep` of a key that is copied.
proof fn lemma_carried_theirs(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    j: int,
) -> (i: int)
    requires
        carried_into(names, of, k, mine, all, keeps),
        mine.len() <= j < all.len(),
    ensures
        0 <= i < key_count(k),
        key_copied(k, i),
        all[j].0@ == nth_name("$keep"@, i as nat),
        holds_key(names, of, k, all[j].1, i),
{
    let more = all.skip(mine.len() as int);
    assert(more[j - mine.len()] == all[j]);
    assert(copies_key(names, of, k, more[j - mine.len()]));
    choose|i: int|
        0 <= i < carried(k.keys).len() && all[j].0@ == nth_name("$keep"@, i as nat) && (
        #[trigger] carried(k.keys)[i]).0 == all[j].0@ && !stays(k, i) && holds_key(
            names,
            of,
            k,
            all[j].1,
            i,
        )
}

/// Each key that is copied has its `$keep`.
proof fn lemma_carried_copy(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    i: int,
) -> (j: int)
    requires
        carried_into(names, of, k, mine, all, keeps),
        0 <= i < key_count(k),
        key_copied(k, i),
    ensures
        mine.len() <= j < all.len(),
        all[j].0@ == nth_name("$keep"@, i as nat),
{
    let more = all.skip(mine.len() as int);
    assert(carried(k.keys).len() == key_count(k));
    assert(!stays(k, i));
    assert(key_seen(names, of, k, more, keeps, i));
    assert(carried(k.keys)[i].0 == nth_name("$keep"@, i as nat));
    let at = choose|at: int|
        0 <= at < more.len() && (#[trigger] more[at]).0@ == carried(k.keys)[i].0 && holds_key(
            names,
            of,
            k,
            more[at].1,
            i,
        );
    assert(more[at] == all[at + mine.len()]);
    at + mine.len()
}

/// The names that are kept are those of the keys that are not copied.
proof fn lemma_carried_text(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    name: Text,
)
    requires
        carried_into(names, of, k, mine, all, keeps),
    ensures
        texts_of(keeps).contains(name) <==> exists|i: int|
            0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name,
{
    let more = all.skip(mine.len() as int);
    assert(carried(k.keys).len() == key_count(k));
    if texts_of(keeps).contains(name) {
        let j = choose|j: int| 0 <= j < keeps.len() && texts_of(keeps)[j] == name;
        assert(keeps_key(k, keeps[j]));
        let i = choose|i: int|
            0 <= i < carried(k.keys).len() && name == (#[trigger] carried(k.keys)[i]).0 && stays(
                k,
                i,
            );
        assert(!key_copied(k, i));
        assert(key_name(k, i) == name);
    }
    if exists|i: int|
        0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name {
        let i = choose|i: int|
            0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name;
        assert(stays(k, i));
        assert(key_seen(names, of, k, more, keeps, i));
        let j = choose|j: int| 0 <= j < keeps.len() && (#[trigger] keeps[j])@
            == carried(k.keys)[i].0;
        assert(texts_of(keeps)[j] == name);
    }
}

/// Whether a name is the `$keep` of a key that is copied.
pub open spec fn is_copy(k: Knows, name: Text) -> bool {
    exists|i: int|
        0 <= i < key_count(k) && #[trigger] key_copied(k, i) && name == nth_name("$keep"@, i as nat)
}

/// Whether the columns that `columns` sets are those of the assignments, which are plain, and
/// then `$keep`s of keys that are copied.
pub open spec fn columns_listed(sets: Seq<Set>, k: Knows, listed: Seq<Text>) -> bool {
    &&& sets.len() <= listed.len()
    &&& forall|j: int|
        0 <= j < sets.len() ==> #[trigger] listed[j] == sets[j].name@ && is_plain(listed[j])
    &&& forall|j: int| sets.len() <= j < listed.len() ==> is_copy(k, #[trigger] listed[j])
}

/// The columns that are set are so.
#[verifier::spinoff_prover]
proof fn lemma_columns_listed(
    names: Names,
    of: Hunting,
    sets: Seq<Set>,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
)
    requires
        !unusable(set_names(sets)),
        mine.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] mine[j]).0@ == sets[j].name@,
        carried_into(names, of, k, mine, all, keeps),
    ensures
        columns_listed(sets, k, names_set(all)),
{
    hide(carried_into);
    let n = sets.len() as int;
    let listed = names_set(all);
    let at = lemma_carried_len(names, of, k, mine, all, keeps);
    assert forall|j: int| 0 <= j < n implies #[trigger] listed[j] == sets[j].name@ && is_plain(
        listed[j],
    ) by {
        lemma_carried_mine(names, of, k, mine, all, keeps, j);
        lemma_usable(set_names(sets), j);
        assert(set_names(sets)[j] == sets[j].name@);
        assert(listed[j] == all[j].0@);
        assert(mine[j].0@ == sets[j].name@);
    }
    assert(n <= listed.len() && listed.len() == all.len());
    assert forall|j: int| n <= j < listed.len() implies is_copy(k, #[trigger] listed[j]) by {
        let i = lemma_carried_theirs(names, of, k, mine, all, keeps, j);
        assert(listed[j] == all[j].0@);
        assert(key_copied(k, i));
    }
}

/// What a row that `columns` makes stands by.
#[verifier::spinoff_prover]
proof fn lemma_columns_stands(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
    after: Knows,
    names: Names,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        neat(k),
        mine.len() == sets.len(),
        columns_listed(sets, k, names_set(all)),
        carried_into(names, of, k, mine, all, keeps),
        after.keys == Ordering::By(carried(k.keys)),
    ensures
        rank_of(s, after, columns_made(of, sets, all, keeps, k)(w, found, row)) == rank_of(
            s,
            k,
            row,
        ),
{
    hide(carried_into);
    let values = columns_values(of, sets, all, k)(w, found, row);
    let new = columns_made(of, sets, all, keeps, k)(w, found, row);
    let listed = names_set(all);
    let keep = Some(texts_of(keeps));
    let n = sets.len() as int;
    assert forall|j: int| 0 <= j < listed.len() && n <= j implies #[trigger] values[j]
        == key_value(s, k, row, keep_index(k, listed[j])) by {
        assert(listed[j] == all[j].0@);
    }
    assert forall|i: int|
        0 <= i < key_count(k) && #[trigger] key_copied(k, i) implies value_at(
        new,
        nth_name("$keep"@, i as nat),
    ) == key_value(s, k, row, i) by {
        let at = lemma_carried_copy(names, of, k, mine, all, keeps, i);
        assert(listed[at] == all[at].0@);
        lemma_nth("$keep"@, i as nat);
        let other = keep_index(k, nth_name("$keep"@, i as nat));
        assert(nth_name("$keep"@, other as nat) == nth_name("$keep"@, i as nat));
        assert(other == i);
        lemma_columns_keep(s, k, listed, keep, row, values, n, at, i);
    }
    assert forall|name: Text| #[trigger] texts_of(keeps).contains(name) <==> exists|i: int|
        0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name by {
        lemma_carried_text(names, of, k, mine, all, keeps, name);
    }
    lemma_columns_rank(s, k, after, listed, keeps, row, values, n);
}

/// What a row that `columns` makes holds.
#[verifier::spinoff_prover]
proof fn lemma_columns_holds(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
    names: Names,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        neat(k),
        !unusable(set_names(sets)),
        columns_listed(sets, k, names_set(all)),
        carried_into(names, of, k, mine, all, keeps),
    ensures
        ({
            let new = columns_made(of, sets, all, keeps, k)(w, found, row);
            &&& forall|j: int|
                0 <= j < sets.len() ==> value_at(new, (#[trigger] sets[j]).name@) == meaning::kept(
                    on(s, row, found),
                    sets[j].value,
                )
            &&& forall|name: Text|
                seen(name) && !set_names(sets).contains(name) ==> #[trigger] value_at(new, name)
                    == Value::Missing
        }),
{
    hide(carried_into);
    let values = columns_values(of, sets, all, k)(w, found, row);
    let new = columns_made(of, sets, all, keeps, k)(w, found, row);
    let listed = names_set(all);
    let keep = Some(texts_of(keeps));
    let n = sets.len() as int;
    assert forall|j: int| n <= j < listed.len() implies is_ours(#[trigger] listed[j]) by {
        assert(is_copy(k, listed[j]));
        let i = choose|i: int|
            0 <= i < key_count(k) && #[trigger] key_copied(k, i) && listed[j] == nth_name(
                "$keep"@,
                i as nat,
            );
        lemma_nth_key(i as nat);
    }
    assert forall|j: int| 0 <= j < n implies value_at(new, (#[trigger] sets[j]).name@)
        == meaning::kept(on(s, row, found), sets[j].value) by {
        let name = sets[j].name@;
        assert(listed[j] == name);
        assert forall|o: int| 0 <= o < listed.len() && #[trigger] listed[o] == name implies
            values[o]
            == meaning::kept(on(s, row, found), sets[j].value) by {
            if o < n {
                lemma_usable(set_names(sets), j);
                assert(set_names(sets)[j] == name);
                assert(listed[o] == sets[o].name@);
                assert(set_names(sets)[o] == sets[o].name@);
            } else {
                assert(is_ours(listed[o]));
                assert(is_plain(listed[j]));
            }
        }
        lemma_made_set(listed, keep, row, values, name, meaning::kept(on(s, row, found),
            sets[j].value));
    }
    assert forall|name: Text|
        seen(name) && !set_names(sets).contains(name) implies #[trigger] value_at(new, name)
        == Value::Missing by {
        assert(!listed.contains(name)) by {
            if listed.contains(name) {
                let j = choose|j: int| 0 <= j < listed.len() && listed[j] == name;
                if j < n {
                    assert(set_names(sets)[j] == name);
                } else {
                    assert(is_ours(listed[j]));
                }
            }
        }
        assert(!texts_of(keeps).contains(name)) by {
            lemma_carried_text(names, of, k, mine, all, keeps, name);
            if texts_of(keeps).contains(name) {
                let i = choose|i: int|
                    0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name;
                assert(key_name(k, i) == name);
                match k.keys {
                    Ordering::By(keys) => {
                        assert(is_ours(keys[i].0));
                    },
                    Ordering::Grouped(keys) => {},
                }
            }
        }
        lemma_made_unset(listed, keep, row, values, name);
    }
}

/// The columns of the query's are among them.
proof fn lemma_carried_len(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
) -> (n: int)
    requires
        carried_into(names, of, k, mine, all, keeps),
    ensures
        n == mine.len() <= all.len(),
{
    mine.len() as int
}

/// The plan of `columns` makes what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_columns(
    to: formal::Json,
    bare: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    sets: Seq<Set>,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
    l: Knows,
)
    requires
        dressed(to, bare),
        is_node(
            bare,
            "map"@,
            seq![("input"@, wide), ("set"@, each_pair(all)), ("keep"@, each(keeps))],
        ),
        mine.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] mine[j]).0@ == sets[j].name@,
        forall|j: int, w: World, here: Scope, found: Seq<Value>|
            0 <= j < sets.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                mine[j].1,
                here,
                meaning::kept(on(hunted(ground(w), of), here.row, found), sets[j].value),
            ),
        carried_into(names, of, l, mine, all, keeps),
        neat(l),
        !unusable(set_names(sets)),
        stage.does matches Does::Columns(v) && v@ == sets,
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
    ensures
        makes(to, from, names, terms, commands(of, stage, k, after_knows(l, stage.does))),
        neat(after_knows(l, stage.does)),
        forall|before: Flow| !is_box(stage, before),
{
    let after = after_knows(l, stage.does);
    let values = columns_values(of, sets, all, l);
    let made = columns_made(of, sets, all, keeps, l);
    assert(forall|before: Flow| !is_box(stage, before));
    assert(terms_worth(names, terms, all, values)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, j: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= j
                < all.len() implies
                    #[trigger] worth(w, all[j].1, here, values(w, found, here.row)[j]) by {
            let n = sets.len() as int;
            if j < n {
                assert(all.take(n)[j] == mine[j]);
            } else {
                let i = lemma_carried_theirs(names, of, l, mine, all, keeps, j);
                assert(values(w, found, here.row)[j] == key_value(
                    hunted(ground(w), of),
                    l,
                    here.row,
                    keep_index(l, all[j].0@),
                ) || j < n);
                lemma_nth("$keep"@, i as nat);
                let other = keep_index(l, all[j].0@);
                assert(nth_name("$keep"@, other as nat) == all[j].0@);
                assert(other == i);
                assert(values(w, found, here.row)[j] == rank_of(
                    hunted(ground(w), of),
                    l,
                    here.row,
                )[i]);
            }
        }
    }
    lemma_rows_map(bare, wide, names, terms, all, Some(keeps), values, made);
    lemma_placed(to, bare, wide, names, terms, mapped_by(made));
    let so = does_so(of, stage.does, l, after);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && #[trigger] mapped_by(made)(w, found, rows, out) implies so(
        w,
        found,
        rows,
        out,
    ) by {
        let s = hunted(ground(w), of);
        let (a, b) = (flow_of(s, l, rows), flow_of(s, after, out));
        assert(ways_of(s, after) =~= ways_of(s, l));
        assert(b == (Flow { rows: b.rows, events: false, clock: false, ..a }));
        let which = Seq::new(rows.len(), |i: int| i);
        assert(is_order(which, a.rows.len()));
        assert forall|i: int| 0 <= i < b.rows.len() implies columns_row(
            s,
            sets,
            found,
            a.rows[which[i]],
            #[trigger] b.rows[i],
        ) by {
            lemma_columns_listed(names, of, sets, mine, all, keeps, l);
            lemma_columns_stands(
                s, of, w, found, sets, mine, all, keeps, l, after, names, rows[i].row,
            );
            lemma_columns_holds(s, of, w, found, sets, mine, all, keeps, l, names, rows[i].row);
            assert(b.rows[i] == row_of(s, after, made(w, found, rows[i].row)));
        }
        assert(columns_rows(s, sets, found, a, b, which));
        assert(columns(s, sets, found, a, b));
    }
    lemma_made_less(to, wide, names, terms, mapped_by(made), so);
    lemma_commands(to, wide, from, names, terms, of, stage, k, l, after);
    assert(neat(after)) by {
        let keys = after.keys->By_0;
        assert forall|i: int| 0 <= i < keys.len() implies neat_key(#[trigger] keys[i].0, i) by {
            lemma_nth_key(i as nat);
            if l.keys is By {
                let had = l.keys->By_0;
                assert(neat_key(had[i].0, i));
            }
        }
    }
}

// ---- `let`
/// A term of an assignment is worth what the meaning gives its column, before any `expand`.
pub(in crate::s1ql) open spec fn assigned_term(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Term,
    set: Set,
    expand: Seq<String>,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(w, r, here, set_value(hunted(ground(w), hunting(me)), set,
                expand, found, here.row))
}

/// The value that the `map` of a `let` sets.
pub open spec fn set_value(
    s: Hunted,
    set: Set,
    expand: Seq<String>,
    found: Seq<Value>,
    row: Record,
) -> Value {
    if is_expanded(expand, set.name@) {
        meaning::value(on(s, row, found), set.value)
    } else {
        meaning::kept(on(s, row, found), set.value)
    }
}

/// The columns that are spread, of the first `n` assignments.
pub open spec fn picked(sets: Seq<Set>, expand: Seq<String>, n: nat) -> Seq<(Text, Text)>
    decreases n,
{
    if n == 0 || n > sets.len() {
        Seq::empty()
    } else {
        let less = picked(sets, expand, (n - 1) as nat);
        if is_expanded(expand, sets[n - 1].name@) {
            less.push((sets[n - 1].name@, sets[n - 1].name@))
        } else {
            less
        }
    }
}

/// The assignment that a spread column is of.
proof fn lemma_picked_from(sets: Seq<Set>, expand: Seq<String>, n: nat, c: int) -> (j: int)
    requires
        n <= sets.len(),
        0 <= c < picked(sets, expand, n).len(),
    ensures
        0 <= j < n,
        is_expanded(expand, sets[j].name@),
        picked(sets, expand, n)[c] == (sets[j].name@, sets[j].name@),
    decreases n,
{
    let m = (n - 1) as nat;
    let less = picked(sets, expand, m);
    if c < less.len() {
        let j = lemma_picked_from(sets, expand, m, c);
        assert(picked(sets, expand, n)[c] == less[c]);
        j
    } else {
        m as int
    }
}

/// The spread column of an assignment that is expanded.
proof fn lemma_picked_has(sets: Seq<Set>, expand: Seq<String>, n: nat, j: int) -> (c: int)
    requires
        0 <= j < n <= sets.len(),
        is_expanded(expand, sets[j].name@),
    ensures
        0 <= c < picked(sets, expand, n).len(),
        picked(sets, expand, n)[c] == (sets[j].name@, sets[j].name@),
    decreases n,
{
    let m = (n - 1) as nat;
    let less = picked(sets, expand, m);
    if j < m {
        let c = lemma_picked_has(sets, expand, m, j);
        assert(picked(sets, expand, n)[c] == less[c]);
        c
    } else {
        less.len() as int
    }
}

/// No two spread columns have one name.
proof fn lemma_picked_apart(sets: Seq<Set>, expand: Seq<String>, n: nat, c: int, d: int)
    requires
        n <= sets.len(),
        !unusable(set_names(sets)),
        0 <= c < d < picked(sets, expand, n).len(),
    ensures
        picked(sets, expand, n)[c].1 != picked(sets, expand, n)[d].1,
    decreases n,
{
    let m = (n - 1) as nat;
    let less = picked(sets, expand, m);
    let all = picked(sets, expand, n);
    assert(all[c] == less[c]);
    if d < less.len() {
        lemma_picked_apart(sets, expand, m, c, d);
        assert(all[d] == less[d]);
    } else {
        let k = lemma_picked_from(sets, expand, m, c);
        lemma_usable(set_names(sets), k);
        assert(set_names(sets)[k] == sets[k].name@);
        assert(set_names(sets)[m as int] == sets[m as int].name@);
    }
}

/// The values that the terms of `let` are worth on a row.
pub open spec fn let_values(
    of: Hunting,
    sets: Seq<Set>,
    expand: Seq<String>,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        Seq::new(
            sets.len(),
            |j: int| set_value(hunted(ground(w), of), sets[j], expand, found, row),
        )
}

/// What the `map` of a `let` makes of a row.
pub open spec fn let_made(
    of: Hunting,
    sets: Seq<Set>,
    expand: Seq<String>,
) -> spec_fn(World, Seq<Value>, Record) -> Record {
    |w: World, found: Seq<Value>, row: Record|
        made_of(set_names(sets), None, row, let_values(of, sets, expand)(w, found, row))
}

/// What a row holds after the `map` of a `let`, and that its keys read as before.
proof fn lemma_let_map(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    expand: Seq<String>,
    listed: Seq<String>,
    m: Knows,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        !unusable(set_names(sets)),
        keeps_order(m, listed),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
    ensures
        ({
            let new = let_made(of, sets, expand)(w, found, row);
            &&& forall|j: int|
                0 <= j < sets.len() ==> value_at(new, (#[trigger] sets[j]).name@) == set_value(
                    s,
                    sets[j],
                    expand,
                    found,
                    row,
                )
            &&& forall|name: Text|
                !set_names(sets).contains(name) ==> #[trigger] value_at(new, name) == value_at(
                    row,
                    name,
                )
            &&& rank_of(s, m, new) == rank_of(s, m, row)
            &&& forall|j: int|
                0 <= j < sets.len() ==> opentide_semantics::value::holds(
                    new,
                    (#[trigger] sets[j]).name@,
                )
        }),
{
    let names = set_names(sets);
    let values = let_values(of, sets, expand)(w, found, row);
    let new = let_made(of, sets, expand)(w, found, row);
    assert forall|j: int| 0 <= j < sets.len() implies value_at(new, (#[trigger] sets[j]).name@)
        == set_value(s, sets[j], expand, found, row) && opentide_semantics::value::holds(
        new,
        sets[j].name@,
    ) by {
        let name = sets[j].name@;
        assert(names[j] == name);
        lemma_usable(names, j);
        assert forall|other: int| 0 <= other < names.len() && #[trigger] names[other]
            == name implies values[other]
            == set_value(s, sets[j], expand, found, row) by {
            assert(other == j);
        }
        lemma_made_set(names, None, row, values, name, set_value(s, sets[j], expand, found, row));
    }
    assert forall|name: Text| !names.contains(name) implies #[trigger] value_at(new, name)
        == value_at(row, name) by {
        lemma_made_unset(names, None, row, values, name);
    }
    assert forall|key: Text|
        (forall|i: int|
            0 <= i < listed.len() ==> !#[trigger] opentide_semantics::demand::read_from(
                key,
                listed[i]@,
            )) implies #[trigger] cell(new, key) == cell(row, key) by {
        assert forall|c: Text| #[trigger] opentide_semantics::demand::read_from(key, c) implies
            opentide_semantics::value::holds(new, c) == opentide_semantics::value::holds(row, c)
            && value_at(new, c) == value_at(row, c) by {
            if names.contains(c) {
                let j = choose|j: int| 0 <= j < names.len() && names[j] == c;
                assert(listed[j]@ == c);
            }
            lemma_made_unset(names, None, row, values, c);
        }
        lemma_same_cell(new, row, key);
    }
    match m.keys {
        Ordering::By(keys) => {
            assert forall|i: int| 0 <= i < keys.len() implies cell(new, (#[trigger] keys[i]).0)
                == cell(row, keys[i].0) by {}
        },
        Ordering::Grouped(keys) => {
            assert forall|i: int| 0 <= i < keys.len() implies cell(new, (#[trigger] keys[i]).0)
                == cell(row, keys[i].0) by {}
        },
    }
    lemma_same_rank(s, m, new, row);
}

/// A row of `let` without `expand`.
proof fn lemma_let_one(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    expand: Seq<String>,
    listed: Seq<String>,
    m: Knows,
    after: Knows,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        !unusable(set_names(sets)),
        keeps_order(m, listed),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
        forall|j: int| 0 <= j < sets.len() ==> !is_expanded(expand, (#[trigger] sets[j]).name@),
        after.keys == m.keys,
        after.sorted == m.sorted,
    ensures
        assigned_row(
            s,
            sets,
            expand,
            found,
            row_of(s, m, row),
            0,
            row_of(s, after, let_made(of, sets, expand)(w, found, row)),
        ),
{
    let new = let_made(of, sets, expand)(w, found, row);
    lemma_let_map(s, of, w, found, sets, expand, listed, m, row);
    assert(rank_of(s, after, new) == rank_of(s, m, new)) by {
        assert(rank_of(s, after, new) =~= rank_of(s, m, new));
    }
    assert forall|j: int| 0 <= j < sets.len() implies value_at(new, (#[trigger] sets[j]).name@)
        == assigned_value(s, sets[j], expand, found, row, 0) by {
        assert(!is_expanded(expand, sets[j].name@));
    }
}

/// Rows that differ only in the columns of the assignments stand by the same values.
proof fn lemma_spread_rank(
    s: Hunted,
    sets: Seq<Set>,
    listed: Seq<String>,
    m: Knows,
    a: Record,
    b: Record,
)
    requires
        keeps_order(m, listed),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
        forall|c: Text|
            !set_names(sets).contains(c) ==> opentide_semantics::value::holds(a, c)
                == opentide_semantics::value::holds(b, c) && #[trigger] value_at(a, c) == value_at(
                b,
                c,
            ),
    ensures
        rank_of(s, m, a) == rank_of(s, m, b),
{
    let names = set_names(sets);
    assert forall|key: Text|
        (forall|i: int|
            0 <= i < listed.len() ==> !#[trigger] opentide_semantics::demand::read_from(
                key,
                listed[i]@,
            )) implies #[trigger] cell(a, key) == cell(b, key) by {
        assert forall|c: Text| #[trigger] opentide_semantics::demand::read_from(key, c) implies
            opentide_semantics::value::holds(a, c) == opentide_semantics::value::holds(b, c)
            && value_at(a, c) == value_at(b, c) by {
            if names.contains(c) {
                let j = choose|j: int| 0 <= j < names.len() && names[j] == c;
                assert(listed[j]@ == c);
            }
            assert(value_at(a, c) == value_at(b, c));
        }
        lemma_same_cell(a, b, key);
    }
    match m.keys {
        Ordering::By(keys) => {
            assert forall|i: int| 0 <= i < keys.len() implies cell(a, (#[trigger] keys[i]).0)
                == cell(b, keys[i].0) by {}
        },
        Ordering::Grouped(keys) => {
            assert forall|i: int| 0 <= i < keys.len() implies cell(a, (#[trigger] keys[i]).0)
                == cell(b, keys[i].0) by {}
        },
    }
    lemma_same_rank(s, m, a, b);
}

/// A column that no `expand` sets is as it was.
proof fn lemma_element_unspread(t: Tuple, o: Opening, e: int)
    requires
        o.index is None,
    ensures
        forall|c: Text|
            (forall|d: int| 0 <= d < o.columns.len() ==> (#[trigger] o.columns[d]).1 != c)
                ==> opentide_semantics::value::holds(row_at(t, o, e).row, c)
                == opentide_semantics::value::holds(t.row, c) && #[trigger] value_at(
                row_at(t, o, e).row,
                c,
            ) == value_at(t.row, c),
{
    let set = set_at(t, o, e);
    assert(row_at(t, o, e).row == opentide_semantics::value::over(t.row, set));
    assert forall|c: Text|
        (forall|d: int| 0 <= d < o.columns.len() ==> (#[trigger] o.columns[d]).1 != c)
            implies opentide_semantics::value::holds(row_at(t, o, e).row, c)
        == opentide_semantics::value::holds(t.row, c) && #[trigger] value_at(
        row_at(t, o, e).row,
        c,
    ) == value_at(t.row, c) by {
        opentide_semantics::kept_columns::lemma_listed(set, c);
        if opentide_semantics::value::holds(set, c) {
            let d = choose|d: int| 0 <= d < set.len() && (#[trigger] set[d]).0 == c;
            assert(o.columns[d].1 == c);
        }
        opentide_semantics::kept_columns::lemma_over(t.row, set, c);
    }
}

/// What the column of an assignment holds after the `expand`.
#[verifier::spinoff_prover]
proof fn lemma_element_value(
    t: Tuple,
    o: Opening,
    e: int,
    sets: Seq<Set>,
    expand: Seq<String>,
    j: int,
)
    requires
        0 <= j < sets.len(),
        !unusable(set_names(sets)),
        o.columns == picked(sets, expand, sets.len()),
        o.index is None,
        o.maps == Maps::One,
        opentide_semantics::value::holds(t.row, sets[j].name@),
    ensures
        value_at(row_at(t, o, e).row, sets[j].name@) == if is_expanded(expand, sets[j].name@) {
            element_at(elements_of(value_at(t.row, sets[j].name@)), e)
        } else {
            value_at(t.row, sets[j].name@)
        },
{
    let name = sets[j].name@;
    let spread_row = row_at(t, o, e).row;
    if is_expanded(expand, name) {
        let c = lemma_picked_has(sets, expand, sets.len(), j);
        assert(o.columns[c] == (name, name));
        assert forall|d: int| c < d < o.columns.len() implies (#[trigger] o.columns[d]).1
            != o.columns[c].1 by {
            lemma_picked_apart(sets, expand, sets.len(), c, d);
        }
        lemma_row_is(t, o, e);
        assert(value_at(spread_row, o.columns[c].1) == element_at(lists_of(t, o)[c], e));
        lemma_spread_value(t, o, c, name);
    } else {
        assert forall|d: int| 0 <= d < o.columns.len() implies (#[trigger] o.columns[d]).1
            != name by {
            let k = lemma_picked_from(sets, expand, sets.len(), d);
        }
        lemma_element_unspread(t, o, e);
        assert(value_at(spread_row, name) == value_at(t.row, name));
    }
}

/// A row of `let` with `expand`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_let_element(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    expand: Seq<String>,
    listed: Seq<String>,
    columns: Seq<(String, String)>,
    m: Knows,
    after: Knows,
    t: Tuple,
    e: int,
)
    requires
        s == hunted(ground(w), of),
        !unusable(set_names(sets)),
        keeps_order(m, listed),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
        opening(columns).columns == picked(sets, expand, sets.len()),
        after.keys == m.keys,
        after.sorted == m.sorted,
    ensures
        ({
            let o = opening(columns);
            let mapped = Tuple { row: let_made(of, sets, expand)(w, found, t.row), ..t };
            assigned_row(
                s,
                sets,
                expand,
                found,
                row_of(s, m, t.row),
                e,
                row_of(s, after, row_at(mapped, o, e).row),
            )
        }),
{
    let o = opening(columns);
    let names = set_names(sets);
    let new = let_made(of, sets, expand)(w, found, t.row);
    let mapped = Tuple { row: new, ..t };
    let spread_row = row_at(mapped, o, e).row;
    let set = set_at(mapped, o, e);
    assert(spread_row == opentide_semantics::value::over(new, set));
    lemma_let_map(s, of, w, found, sets, expand, listed, m, t.row);
    lemma_element_unspread(mapped, o, e);
    assert forall|c: Text| !names.contains(c) implies forall|d: int|
        0 <= d < o.columns.len() ==> (#[trigger] o.columns[d]).1 != c by {
        assert forall|d: int| 0 <= d < o.columns.len() implies (#[trigger] o.columns[d]).1 != c by {
            let j = lemma_picked_from(sets, expand, sets.len(), d);
            assert(names[j] == sets[j].name@);
        }
    }
    assert(rank_of(s, after, spread_row) == rank_of(s, m, t.row)) by {
        assert forall|c: Text| !set_names(sets).contains(c) implies
            opentide_semantics::value::holds(
            spread_row,
            c,
        ) == opentide_semantics::value::holds(new, c) && #[trigger] value_at(spread_row, c)
            == value_at(new, c) by {}
        lemma_spread_rank(s, sets, listed, m, spread_row, new);
        assert(rank_of(s, after, spread_row) =~= rank_of(s, m, spread_row));
    }
    assert forall|j: int| 0 <= j < sets.len() implies value_at(
        spread_row,
        (#[trigger] sets[j]).name@,
    ) == assigned_value(s, sets[j], expand, found, t.row, e) by {
        let name = sets[j].name@;
        assert(value_at(new, name) == set_value(s, sets[j], expand, found, t.row));
        assert(opentide_semantics::value::holds(new, name));
        lemma_element_value(mapped, o, e, sets, expand, j);
    }
    assert forall|name: Text| seen(name) && !names.contains(name) implies #[trigger] value_at(
        spread_row,
        name,
    ) == value_at(t.row, name) by {
        assert(value_at(spread_row, name) == value_at(new, name));
    }
}

/// The list that a column of an `expand` gives is that of what it holds.
proof fn lemma_spread_value(t: Tuple, o: Opening, c: int, name: Text)
    requires
        0 <= c < o.columns.len(),
        o.columns[c].0 == name,
        o.maps == Maps::One,
        opentide_semantics::value::holds(t.row, name),
    ensures
        lists_of(t, o)[c] == elements_of(value_at(t.row, name)),
{
    reveal(opentide_semantics::value::column);
    assert(expand_cell(t, name) == value_at(t.row, name));
    assert(lists_of(t, o)[c] == elements(expand_cell(t, name), o.maps));
    assert(elements(value_at(t.row, name), Maps::One) =~= elements_of(value_at(t.row, name)));
}

/// The plan of `let` makes what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_assign(
    to: formal::Json,
    spread_bare: formal::Json,
    mapped_plan: formal::Json,
    bare: formal::Json,
    shielded: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    sets: Seq<Set>,
    expand: Seq<String>,
    all: Seq<(String, Term)>,
    columns: Seq<(String, String)>,
    listed: Seq<String>,
    k: Knows,
    l: Knows,
    m: Knows,
)
    requires
        dressed(mapped_plan, bare),
        is_node(bare, "map"@, seq![("input"@, shielded), ("set"@, each_pair(all))]),
        columns.len() == 0 && to == mapped_plan || columns.len() > 0 && dressed(to, spread_bare)
            && is_node(
            spread_bare,
            "expand"@,
            seq![
                ("input"@, mapped_plan),
                ("columns"@, each_two(columns)),
                ("missing"@, DropKeep::Drop.formal()),
                ("empty"@, DropKeep::Drop.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        ),
        all.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] all[j]).0@ == sets[j].name@,
        forall|j: int, w: World, here: Scope, found: Seq<Value>|
            0 <= j < sets.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                all[j].1,
                here,
                set_value(hunted(ground(w), of), sets[j], expand, found, here.row),
            ),
        opening(columns).columns == picked(sets, expand, sets.len()),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
        keeps_order(m, listed),
        neat(m),
        !unusable(set_names(sets)),
        stage.does matches Does::Let(v, x) && v@ == sets && x@ == expand,
        windows_read(stage.windows@),
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
        makes(shielded, wide, names, terms, puts_beside(of, l, m)),
    ensures
        makes(to, from, names, terms, commands(of, stage, k, after_knows(m, stage.does))),
        neat(after_knows(m, stage.does)),
        forall|before: Flow| !is_box(stage, before),
{
    let after = after_knows(m, stage.does);
    assert(forall|before: Flow| !is_box(stage, before));
    assert(neat(after));
    lemma_widened(shielded, wide, from, names, terms, of, stage, k, l, m);
    let values = let_values(of, sets, expand);
    let made = let_made(of, sets, expand);
    assert(terms_worth(names, terms, all, values)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, j: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= j
                < all.len() implies
                    #[trigger] worth(w, all[j].1, here, values(w, found, here.row)[j]) by {
            assert(values(w, found, here.row)[j] == set_value(
                hunted(ground(w), of),
                sets[j],
                expand,
                found,
                here.row,
            ));
        }
    }
    assert(names_set(all) =~= set_names(sets));
    lemma_rows_map(bare, shielded, names, terms, all, None, values, made);
    lemma_placed(mapped_plan, bare, shielded, names, terms, mapped_by(made));
    let so = does_so(of, stage.does, m, after);
    let o = opening(columns);
    let both: spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool = if columns.len() == 0 {
        mapped_by(made)
    } else {
        |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
            out == spread(mapped(rows, |row: Record| made(w, found, row)), o)
    };
    if columns.len() > 0 {
        lemma_expand_makes(spread_bare, mapped_plan, names, terms, columns);
        lemma_placed(to, spread_bare, mapped_plan, names, terms, spread_by(columns));
        lemma_then(
            to,
            mapped_plan,
            shielded,
            names,
            terms,
            mapped_by(made),
            spread_by(columns),
            both,
        );
    }
    assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && #[trigger] both(w, found, rows, out) implies
            so(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        let (a, b) = (flow_of(s, m, rows), flow_of(s, after, out));
        assert(ways_of(s, after) =~= ways_of(s, m));
        assert(after.defined == m.defined.union(set_names(sets).to_set()));
        assert(b == (Flow { rows: b.rows, clock: a.clock
            && !set_names(sets).contains("timestamp"@), ..a }));
        let some = mapped(rows, |row: Record| made(w, found, row));
        assert(expands(sets, expand) <==> columns.len() > 0) by {
            assert(o.columns.len() == columns.len());
            if columns.len() > 0 {
                let j = lemma_picked_from(sets, expand, sets.len(), 0);
            }
            if expands(sets, expand) {
                let j = choose|j: int|
                    0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@);
                let c = lemma_picked_has(sets, expand, sets.len(), j);
            }
        }
        if columns.len() == 0 {
            assert(out == some);
            let origin = Seq::new(rows.len(), |i: int| (i, 0int));
            assert(every_element(s, sets, expand, found, a.rows, origin)) by {
                assert forall|x: int, e: int|
                    #[trigger] gives_row(s, sets, expand, found, a.rows, x, e) implies
                        origin.contains(
                    (x, e),
                ) by {
                    assert(origin[x] == (x, e));
                }
            }
            assert forall|i: int| 0 <= i < b.rows.len() implies assigned_row(
                s,
                sets,
                expand,
                found,
                a.rows[origin[i].0],
                origin[i].1,
                #[trigger] b.rows[i],
            ) by {
                assert forall|j: int| 0 <= j < sets.len() implies !is_expanded(
                    expand,
                    (#[trigger] sets[j]).name@,
                ) by {}
                lemma_let_one(s, of, w, found, sets, expand, listed, m, after, rows[i].row);
                assert(b.rows[i] == row_of(s, after, made(w, found, rows[i].row)));
            }
            assert(assigned_rows(s, sets, expand, found, a, b, origin));
        } else {
            assert(out == spread(some, o));
            let origin = lemma_origins(some, o);
            assert forall|x: int, e: int| 0 <= x < rows.len() implies #[trigger] gives_row(
                s,
                sets,
                expand,
                found,
                a.rows,
                x,
                e,
            ) == (0 <= e < count(some[x], o)) by {
                lemma_gives_element(s, of, w, found, sets, expand, listed, columns, m, rows[x], e);
                assert(some[x] == Tuple { row: made(w, found, rows[x].row), ..rows[x] });
                assert(a.rows[x] == row_of(s, m, rows[x].row));
            }
            assert(every_element(s, sets, expand, found, a.rows, origin)) by {
                assert forall|i: int| 0 <= i < origin.len() implies gives_row(
                    s,
                    sets,
                    expand,
                    found,
                    a.rows,
                    (#[trigger] origin[i]).0,
                    origin[i].1,
                ) by {}
                assert forall|x: int, e: int|
                    #[trigger] gives_row(s, sets, expand, found, a.rows, x, e) implies
                        origin.contains(
                    (x, e),
                ) by {
                    assert(origin.contains((x, e)));
                }
            }
            assert forall|i: int| 0 <= i < b.rows.len() implies assigned_row(
                s,
                sets,
                expand,
                found,
                a.rows[origin[i].0],
                origin[i].1,
                #[trigger] b.rows[i],
            ) by {
                let (x, e) = origin[i];
                assert(some[x] == Tuple { row: made(w, found, rows[x].row), ..rows[x] });
                lemma_let_element(s, of, w, found, sets, expand, listed, columns, m, after,
                    rows[x], e);
                assert(b.rows[i] == row_of(s, after, row_at(some[x], o, e).row));
            }
            assert(assigned_rows(s, sets, expand, found, a, b, origin));
        }
        assert(assigned(s, sets, expand, found, a, b));
    }
    lemma_made_less(to, shielded, names, terms, both, so);
    lemma_commands(to, shielded, from, names, terms, of, stage, k, m, after);
}

/// Whether a row gives a row for an element is how many its `expand` gives.
#[verifier::spinoff_prover]
proof fn lemma_gives_element(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    sets: Seq<Set>,
    expand: Seq<String>,
    listed: Seq<String>,
    columns: Seq<(String, String)>,
    m: Knows,
    t: Tuple,
    e: int,
)
    requires
        s == hunted(ground(w), of),
        !unusable(set_names(sets)),
        keeps_order(m, listed),
        listed.len() == sets.len(),
        forall|j: int| 0 <= j < sets.len() ==> (#[trigger] listed[j])@ == sets[j].name@,
        opening(columns).columns == picked(sets, expand, sets.len()),
        columns.len() > 0,
    ensures
        ({
            let o = opening(columns);
            let mapped = Tuple { row: let_made(of, sets, expand)(w, found, t.row), ..t };
            (0 <= e < count(mapped, o)) == (0 <= e && exists|j: int|
                0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                    < elements_of(meaning::value(on(s, t.row, found), sets[j].value)).len())
        }),
{
    let o = opening(columns);
    let new = let_made(of, sets, expand)(w, found, t.row);
    let mapped = Tuple { row: new, ..t };
    let lists = lists_of(mapped, o);
    lemma_let_map(s, of, w, found, sets, expand, listed, m, t.row);
    lemma_count(mapped, o);
    let vals = Seq::new(
        sets.len(),
        |j: int| elements_of(meaning::value(on(s, t.row, found), sets[j].value)),
    );
    assert forall|c: int, j: int|
        0 <= c < o.columns.len() && 0 <= j < sets.len() && is_expanded(expand, sets[j].name@)
            && #[trigger] o.columns[c] == (sets[j].name@, #[trigger] sets[j].name@) implies lists[c]
        == vals[j] by {
        assert(value_at(new, sets[j].name@) == set_value(s, sets[j], expand, found, t.row));
        assert(opentide_semantics::value::holds(new, sets[j].name@));
        lemma_spread_value(mapped, o, c, sets[j].name@);
    }
    lemma_longest_of(sets, expand, o.columns, lists, vals, e);
    assert((exists|j: int|
        0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e < vals[j].len())
        == (exists|j: int|
        0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
            < elements_of(meaning::value(on(s, t.row, found), sets[j].value)).len())) by {
        if exists|j: int|
            0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                < vals[j].len() {
            let j = choose|j: int|
                0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                    < vals[j].len();
            assert(e < elements_of(meaning::value(on(s, t.row, found), sets[j].value)).len());
        }
        if exists|j: int|
            0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                < elements_of(meaning::value(on(s, t.row, found), sets[j].value)).len() {
            let j = choose|j: int|
                0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                    < elements_of(meaning::value(on(s, t.row, found), sets[j].value)).len();
            assert(e < vals[j].len());
        }
    }
    assert(count(mapped, o) == opentide_semantics::nodes::longest(lists));
}

/// A place is below the longest list of the columns exactly when it is below one of the lists
/// of the assignments that are spread.
proof fn lemma_longest_of(
    sets: Seq<Set>,
    expand: Seq<String>,
    columns: Seq<(Text, Text)>,
    lists: Seq<Seq<Value>>,
    vals: Seq<Seq<Value>>,
    e: int,
)
    requires
        !unusable(set_names(sets)),
        columns == picked(sets, expand, sets.len()),
        lists.len() == columns.len(),
        vals.len() == sets.len(),
        forall|c: int, j: int|
            0 <= c < columns.len() && 0 <= j < sets.len() && is_expanded(expand, sets[j].name@)
                && #[trigger] columns[c] == (sets[j].name@, #[trigger] sets[j].name@) ==> lists[c]
                == vals[j],
    ensures
        (0 <= e < opentide_semantics::nodes::longest(lists)) == (0 <= e && exists|j: int|
            0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                < vals[j].len()),
{
    let many = opentide_semantics::nodes::longest(lists);
    lemma_longest(lists);
    if 0 <= e < many {
        let c = choose|c: int| 0 <= c < lists.len() && (#[trigger] lists[c]).len() == many;
        let j = lemma_picked_from(sets, expand, sets.len(), c);
        assert(columns[c] == (sets[j].name@, sets[j].name@));
        assert(e < vals[j].len());
    }
    if 0 <= e && exists|j: int|
        0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e < vals[j].len()
    {
        let j = choose|j: int|
            0 <= j < sets.len() && is_expanded(expand, (#[trigger] sets[j]).name@) && e
                < vals[j].len();
        let c = lemma_picked_has(sets, expand, sets.len(), j);
        assert(columns[c] == (sets[j].name@, sets[j].name@));
        assert(lists[c].len() <= many);
    }
}

/// The windows, and then what is set beside them, widen the table.
proof fn lemma_widened(
    shielded: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    k: Knows,
    l: Knows,
    m: Knows,
)
    requires
        windows_read(stage.windows@),
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
        makes(shielded, wide, names, terms, puts_beside(of, l, m)),
    ensures
        makes(shielded, from, names, terms, widens(of, stage.windows@, k, m)),
{
    let windows = stage.windows@;
    let (first, then, both) = (
        widens(of, windows, k, l),
        puts_beside(of, l, m),
        widens(of, windows, k, m),
    );
    lemma_windows_theirs(windows);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            out,
        ) implies both(w, found, rows, out) by {
        lemma_widened_beside(hunted(ground(w), of), windows, found, k, l, m, rows, some, out);
    }
    lemma_then(shielded, wide, from, names, terms, first, then, both);
}

/// No window holds its aggregate in a column of the lowering's own.
proof fn lemma_windows_theirs(windows: Seq<opentide_s1ql::hunt::Window>)
    requires
        windows_read(windows),
    ensures
        forall|i: int| 0 <= i < windows.len() ==> !is_ours((#[trigger] windows[i]).column@),
{
    assert forall|i: int| 0 <= i < windows.len() implies
        !is_ours((#[trigger] windows[i]).column@) by {
        assert(starts(windows[i].column@, "$table"@));
    }
}

// ---- `sort`
/// What the term of a key is worth on a row.
pub open spec fn sort_value(
    s: Hunted,
    part: Part,
    n: nat,
    large: bool,
    found: Seq<Value>,
    row: Record,
) -> Value {
    rank_value(
        s,
        meaning::kind_of(part),
        if large {
            one(cell(row, nth_name("$value"@, n)))
        } else {
            meaning::kept(on(s, row, found), part)
        },
    )
}

/// Whether the term of the key at `n` is worth that.
pub(in crate::s1ql) open spec fn sort_made(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Term,
    part: Part,
    n: nat,
    large: bool,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            r,
            here,
            sort_value(hunted(ground(w), hunting(me)), part, n, large, found, here.row),
        )
}

/// Whether the columns that are set beside a table are `$value`s of large keys, each worth what
/// its key is.
pub(in crate::s1ql) open spec fn values_made(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    values: Seq<(String, Term)>,
    places: Seq<int>,
    keys: Seq<(Part, bool)>,
    n: int,
) -> bool {
    &&& places.len() == values.len()
    &&& forall|j: int|
        0 <= j < values.len() ==> 0 <= #[trigger] places[j] < n && values[j].0@ == nth_name(
            "$value"@,
            places[j] as nat,
        )
    &&& forall|j: int, w: World, here: Scope, found: Seq<Value>|
        0 <= j < values.len() && carries(w, names_of(me)) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) ==> #[trigger] worth(
            w,
            values[j].1,
            here,
            meaning::kept(on(hunted(ground(w), hunting(me)), here.row, found), keys[places[j]].0),
        )
    &&& forall|i: int, j: int|
        0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j]
}

/// One key more.
pub(in crate::s1ql) proof fn lemma_sort_step(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    given: Term,
    read: Term,
    term: Term,
    kind: Option<Kind>,
    keys: Seq<(Part, bool)>,
    i: int,
    before: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    was: Seq<int>,
    places: Seq<int>,
)
    requires
        0 <= i < keys.len(),
        kind == meaning::kind_of(keys[i].0),
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] worth(
                w,
                given,
                here,
                meaning::kept(on(hunted(ground(w), hunting(me)), here.row, found), keys[i].0),
            ),
        read == given && after == before || {
            let column = nth_name("$value"@, i as nat);
            &&& after == before.push((after.last().0, given))
            &&& after.last().0@ == column
            &&& reads_column(read, column)
        },
        forall|w: World, here: Scope, v: Value|
            carries(w, names_of(me)) && #[trigger] worth(w, read, here, v) ==> #[trigger] worth(
                w,
                term,
                here,
                rank_value(hunted(ground(w), hunting(me)), kind, v),
            ),
        values_made(me, terms, before, was, keys, i),
        places == if after.len() != before.len() {
            was.push(i)
        } else {
            was
        },
    ensures
        sort_made(me, terms, term, keys[i].0, i as nat, after.len() != before.len()),
        values_made(me, terms, after, places, keys, i + 1),
{
    let big = after.len() != before.len();
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found) implies
            #[trigger] worth(
        w,
        term,
        here,
        sort_value(hunted(ground(w), hunting(me)), keys[i].0, i as nat, big, found, here.row),
    ) by {
        let s = hunted(ground(w), hunting(me));
        let v = if big {
            one(cell(here.row, nth_name("$value"@, i as nat)))
        } else {
            meaning::kept(on(s, here.row, found), keys[i].0)
        };
        assert(worth(w, read, here, v));
    }
    if big {
        assert forall|j: int| 0 <= j < after.len() implies 0 <= #[trigger] places[j] < i + 1
            && after[j].0@ == nth_name("$value"@, places[j] as nat) by {
            if j < before.len() {
                assert(places[j] == was[j]);
            }
        }
        assert forall|j: int, w: World, here: Scope, found: Seq<Value>|
            0 <= j < after.len() && carries(w, names_of(me)) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) implies #[trigger] worth(
            w,
            after[j].1,
            here,
            meaning::kept(on(hunted(ground(w), hunting(me)), here.row, found), keys[places[j]].0),
        ) by {
            if j < before.len() {
                assert(places[j] == was[j]);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < places.len() implies #[trigger] places[a]
            < #[trigger] places[b] by {
            if b < was.len() {
                assert(was[a] < was[b]);
            } else {
                assert(0 <= was[a] < i);
            }
        }
    } else {
        assert(after == before);
    }
}

/// The values that the `$value`s are worth.
pub open spec fn value_values(
    of: Hunting,
    keys: Seq<(Part, bool)>,
    places: Seq<int>,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        Seq::new(
            places.len(),
            |j: int| meaning::kept(on(hunted(ground(w), of), row, found), keys[places[j]].0),
        )
}

/// The values that the `$sort`s are worth.
pub open spec fn sort_values(
    of: Hunting,
    keys: Seq<(Part, bool)>,
    large: Seq<bool>,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        Seq::new(
            keys.len(),
            |i: int|
                sort_value(hunted(ground(w), of), keys[i].0, i as nat, large[i], found, row),
        )
}

/// The `$value`s beside a row do not change what it stands by.
#[verifier::spinoff_prover]
proof fn lemma_sorted_rank(
    s: Hunted,
    l: Knows,
    named: Seq<Text>,
    row: Record,
    first: Seq<Value>,
)
    requires
        neat(l),
        forall|j: int|
            0 <= j < named.len() ==> is_ours(#[trigger] named[j]) && starts(named[j], "$value"@),
    ensures
        rank_of(s, l, made_of(named, None, row, first)) == rank_of(s, l, row),
{
    let beside = made_of(named, None, row, first);
    match l.keys {
        Ordering::By(had) => {
            assert forall|i: int| 0 <= i < had.len() implies cell(beside, (#[trigger] had[i]).0)
                == cell(row, had[i].0) by {
                assert(neat_key(had[i].0, i));
                lemma_sorted_key(named, row, first, had[i].0, i);
            }
        },
        Ordering::Grouped(had) => {
            assert forall|i: int| 0 <= i < had.len() implies cell(beside, (#[trigger] had[i]).0)
                == cell(row, had[i].0) by {
                assert(is_plain(had[i].0));
                lemma_sorted_key(named, row, first, had[i].0, i);
            }
        },
    }
    lemma_same_rank(s, l, beside, row);
}

/// The same of one key.
#[verifier::spinoff_prover]
proof fn lemma_sorted_key(named: Seq<Text>, row: Record, first: Seq<Value>, key: Text, i: int)
    requires
        neat_key(key, i) || is_plain(key),
        forall|j: int|
            0 <= j < named.len() ==> is_ours(#[trigger] named[j]) && starts(named[j], "$value"@),
    ensures
        cell(made_of(named, None, row, first), key) == cell(row, key),
{
    let beside = made_of(named, None, row, first);
    if is_ours(key) {
        assert(!named.contains(key)) by {
            if named.contains(key) {
                let j = choose|j: int| 0 <= j < named.len() && named[j] == key;
                assert(starts(named[j], "$value"@));
            }
        }
        lemma_made_unset(named, None, row, first, key);
        lemma_dotless(beside, key);
        lemma_dotless(row, key);
    } else {
        assert forall|c: Text| #[trigger] opentide_semantics::demand::read_from(
            key,
            c,
        ) implies opentide_semantics::value::holds(beside, c)
            == opentide_semantics::value::holds(row, c) && value_at(beside, c)
                == value_at(row, c) by {
            assert(!named.contains(c)) by {
                if named.contains(c) {
                    let j = choose|j: int| 0 <= j < named.len() && named[j] == c;
                    assert(is_ours(named[j]));
                    assert(c[0] == '$');
                    if c != key {
                        assert(key.take(c.len() as int)[0] == key[0]);
                    }
                }
            }
            lemma_made_unset(named, None, row, first, c);
        }
        lemma_same_cell(beside, row, key);
    }
}

/// A row that `sort` makes, of one that has the `$value`s beside it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_sorted_row(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    keys: Seq<(Part, bool)>,
    mine: Seq<(String, Term)>,
    some: Seq<(String, Term)>,
    places: Seq<int>,
    large: Seq<bool>,
    l: Knows,
    after: Knows,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        mine.len() == keys.len(),
        large.len() == keys.len(),
        places.len() == some.len(),
        forall|k: int| 0 <= k < keys.len()
            ==> (#[trigger] mine[k]).0@ == nth_name("$sort"@, k as nat),
        forall|j: int|
            0 <= j < some.len() ==> 0 <= #[trigger] places[j] < keys.len() && some[j].0@
                == nth_name("$value"@, places[j] as nat),
        forall|i: int, j: int|
            0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j],
        forall|k: int| 0 <= k < keys.len() && #[trigger] large[k] ==> places.contains(k),
        forall|i: int| 0 <= i < keys.len() ==> reads_written((#[trigger] keys[i]).0),
        large_alike(of, keys, large),
        neat(l),
        after.keys == after_knows_sort(keys),
        after.sorted,
    ensures
        ({
            let beside = made_of(names_set(some), None, row, value_values(of, keys, places)(w,
                found, row));
            let new = made_of(names_set(mine), None, beside, sort_values(of, keys, large)(w,
                found, beside));
            &&& sorted_row(s, keys, found, row_of(s, l, beside), row_of(s, after, new))
            &&& rank_of(s, l, beside) == rank_of(s, l, row)
            &&& forall|name: Text| !is_ours(name)
                ==> #[trigger] value_at(beside, name) == value_at(row, name)
        }),
{
    let first = value_values(of, keys, places)(w, found, row);
    let named = names_set(some);
    let beside = made_of(named, None, row, first);
    let second_values = sort_values(of, keys, large)(w, found, beside);
    let sorts = names_set(mine);
    let new = made_of(sorts, None, beside, second_values);
    assert forall|j: int| 0 <= j < some.len() implies is_ours(#[trigger] named[j]) && starts(
        named[j],
        "$value"@,
    ) by {
        lemma_nth_value(places[j] as nat);
    }
    // The row beside has what the row had.
    assert forall|name: Text| !is_ours(name) implies #[trigger] value_at(beside, name) == value_at(
        row,
        name,
    ) by {
        assert(!named.contains(name));
        lemma_made_unset(named, None, row, first, name);
    }
    assert(staying_all(row) == row) by {
        lemma_made_nothing(row, Seq::empty());
    }
    assert(beside == opentide_semantics::value::over(row, set_record(named, first))) by {
        lemma_made_is_over(named, row, first);
    }
    assert(meaning_same(s, keys, found, row, beside)) by {
        let set = set_record(named, first);
        assert forall|j: int| 0 <= j < set.len() implies is_ours((#[trigger] set[j]).0) by {
            assert(set[j].0 == named[j]);
        }
        lemma_alike_over(row, set);
        assert forall|i: int| 0 <= i < keys.len() implies meaning::kept(
            on(s, beside, found),
            (#[trigger] keys[i]).0,
        ) == meaning::kept(on(s, row, found), keys[i].0) by {
            lemma_kept_alike(on(s, row, found), beside, keys[i].0);
            assert(on(s, beside, found) == super::of_row(on(s, row, found), beside));
        }
    }
    lemma_sorted_rank(s, l, named, row, first);
    // The new row is the one beside, with the `$sort`s.
    assert forall|k: int| 0 <= k < keys.len() implies value_at(new, #[trigger] sorts[k])
        == second_values[k] by {
        assert(sorts[k] == nth_name("$sort"@, k as nat));
        assert forall|j: int| 0 <= j < sorts.len() && #[trigger] sorts[j] == sorts[k] implies
            second_values[j]
            == second_values[k] by {
            lemma_nth("$sort"@, k as nat);
            assert(sorts[j] == nth_name("$sort"@, j as nat));
        }
        lemma_made_set(sorts, None, beside, second_values, sorts[k], second_values[k]);
    }
    assert(alike(new, beside)) by {
        assert forall|name: Text| seen(name) implies #[trigger] value_at(new, name) == value_at(
            beside,
            name,
        ) by {
            assert(!sorts.contains(name)) by {
                if sorts.contains(name) {
                    let k = choose|k: int| 0 <= k < sorts.len() && sorts[k] == name;
                    assert(sorts[k] == nth_name("$sort"@, k as nat));
                    lemma_nth_key(k as nat);
                }
            }
            lemma_made_unset(sorts, None, beside, second_values, name);
        }
    }
    assert(rank_of(s, after, new) =~= sort_rank(s, keys, found, beside)) by {
        assert forall|k: int| 0 <= k < keys.len() implies #[trigger] rank_of(s, after, new)[k]
            == sort_rank(s, keys, found, beside)[k] by {
            lemma_nth_key(k as nat);
            lemma_dotless(new, nth_name("$sort"@, k as nat));
            assert(sorts[k] == nth_name("$sort"@, k as nat));
            assert(value_at(new, sorts[k]) == second_values[k]);
            if large[k] {
                let j = choose|j: int| 0 <= j < places.len() && places[j] == k;
                let column = nth_name("$value"@, k as nat);
                assert(named[j] == column);
                assert forall|o: int| 0 <= o < named.len() && #[trigger] named[o]
                    == column implies first[o]
                    == first[j] by {
                    lemma_nth("$value"@, k as nat);
                    assert(named[o] == nth_name("$value"@, places[o] as nat));
                    assert(places[o] == k);
                }
                lemma_made_set(named, None, row, first, column, first[j]);
                lemma_nth("$value"@, k as nat);
                reveal_strlit("$value");
                lemma_dotless(beside, column);
                assert(ranks_alike(
                    hunted(ground(w), of),
                    meaning::kind_of(keys[k].0),
                    meaning::kept(on(s, row, found), keys[k].0),
                ));
                assert(meaning::kept(on(s, beside, found), keys[k].0) == meaning::kept(
                    on(s, row, found),
                    keys[k].0,
                ));
            }
        }
    }
}

/// A row with nothing dropped.
pub open spec fn staying_all(row: Record) -> Record {
    made_of(Seq::empty(), None, row, Seq::empty())
}

/// A `map` that keeps all sets its columns over the row.
proof fn lemma_made_is_over(names: Seq<Text>, row: Record, values: Seq<Value>)
    ensures
        made_of(names, None, row, values) == opentide_semantics::value::over(
            row,
            set_record(names, values),
        ),
{
    lemma_made_nothing(row, Seq::empty());
    assert(set_record(Seq::empty(), Seq::empty()) =~= Seq::empty());
}

/// Whether two rows give each key's value alike.
pub open spec fn meaning_same(
    s: Hunted,
    keys: Seq<(Part, bool)>,
    found: Seq<Value>,
    a: Record,
    b: Record,
) -> bool {
    forall|i: int|
        0 <= i < keys.len() ==> meaning::kept(on(s, b, found), (#[trigger] keys[i]).0)
            == meaning::kept(on(s, a, found), keys[i].0)
}

/// Whether two rows read the same under a key.
pub open spec fn key_reads(a: Record, b: Record, key: Text, i: int) -> bool {
    cell(a, key) == cell(b, key)
}

/// The keys of the order that a `sort` sets.
pub open spec fn after_knows_sort(keys: Seq<(Part, bool)>) -> Ordering {
    Ordering::By(
        Seq::new(
            keys.len(),
            |k: int|
                (
                    nth_name("$sort"@, k as nat),
                    if keys[k].1 {
                        opentide_semantics::words::Dir::Desc
                    } else {
                        opentide_semantics::words::Dir::Asc
                    },
                ),
        ),
    )
}

/// Whether the keys that are columns of their own rank a list of one value as that value does.
/// A large key is read back from its column, where a list of one value is that value, and the
/// meaning ranks what the key gives: the two differ where a key of no known kind gives a list of
/// one text, which the plan lower-cases.
pub open spec fn large_alike(of: Hunting, keys: Seq<(Part, bool)>, large: Seq<bool>) -> bool {
    forall|i: int, w: World, v: Value|
        0 <= i < keys.len() && large[i] ==> #[trigger] ranks_alike(
            hunted(ground(w), of),
            meaning::kind_of(keys[i].0),
            v,
        )
}

/// Whether a value and the one that a read of it gives rank alike.
pub open spec fn ranks_alike(s: Hunted, kind: Option<Kind>, v: Value) -> bool {
    one(rank_value(s, kind, one(v))) == one(rank_value(s, kind, v))
}

/// The plan of `sort` makes what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_sort(
    to: formal::Json,
    bare: formal::Json,
    beside_plan: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    keys: Seq<(Part, bool)>,
    mine: Seq<(String, Term)>,
    some: Seq<(String, Term)>,
    places: Seq<int>,
    large: Seq<bool>,
    k: Knows,
    l: Knows,
)
    requires
        dressed(to, bare),
        is_node(bare, "map"@, seq![("input"@, beside_plan), ("set"@, each_pair(mine))]),
        some.len() == 0 ==> beside_plan == wide,
        some.len() > 0 ==> exists|inner: formal::Json| #[trigger] dressed(beside_plan, inner)
            && is_node(inner, "map"@, seq![("input"@, wide), ("set"@, each_pair(some))]),
        mine.len() == keys.len(),
        large.len() == keys.len(),
        places.len() == some.len(),
        forall|i: int| 0 <= i < keys.len()
            ==> (#[trigger] mine[i]).0@ == nth_name("$sort"@, i as nat),
        forall|i: int, w: World, here: Scope, found: Seq<Value>|
            0 <= i < keys.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                mine[i].1,
                here,
                sort_value(hunted(ground(w), of), keys[i].0, i as nat, large[i], found, here.row),
            ),
        forall|j: int|
            0 <= j < some.len() ==> 0 <= #[trigger] places[j] < keys.len() && some[j].0@
                == nth_name("$value"@, places[j] as nat),
        forall|j: int, w: World, here: Scope, found: Seq<Value>|
            0 <= j < some.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                some[j].1,
                here,
                meaning::kept(on(hunted(ground(w), of), here.row, found), keys[places[j]].0),
            ),
        forall|i: int, j: int|
            0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j],
        forall|i: int| 0 <= i < keys.len() && #[trigger] large[i] ==> places.contains(i),
        forall|i: int| 0 <= i < keys.len() ==> reads_written((#[trigger] keys[i]).0),
        large_alike(of, keys, large),
        neat(l),
        windows_read(stage.windows@),
        stage.does matches Does::Sort(v) && v@ == keys,
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
    ensures
        makes(to, from, names, terms, commands(of, stage, k, after_knows(l, stage.does))),
        neat(after_knows(l, stage.does)),
        forall|before: Flow| !is_box(stage, before),
{
    let after = after_knows(l, stage.does);
    assert(forall|before: Flow| !is_box(stage, before));
    assert(after.keys->By_0 =~= after_knows_sort(keys)->By_0);
    assert(after.sorted);
    assert(neat(after)) by {
        let had = after.keys->By_0;
        assert forall|i: int| 0 <= i < had.len() implies neat_key(#[trigger] had[i].0, i) by {
            lemma_nth_key(i as nat);
        }
    }
    // The `$value`s.
    let values1 = value_values(of, keys, places);
    let made1 = |w: World, found: Seq<Value>, row: Record|
        made_of(names_set(some), None, row, values1(w, found, row));
    if some.len() == 0 {
        assert forall|w: World, found: Seq<Value>, rows: Tuples| #[trigger] mapped_by(made1)(
            w,
            found,
            rows,
            rows,
        ) by {
            assert forall|row: Record| #[trigger] made1(w, found, row) == row by {
                assert(names_set(some) =~= Seq::empty());
                lemma_made_nothing(row, values1(w, found, row));
            }
            lemma_mapped_same(rows, |row: Record| made1(w, found, row));
        }
        lemma_itself(wide, names, terms, mapped_by(made1));
    } else {
        let inner = choose|inner: formal::Json| #[trigger] dressed(beside_plan, inner) && is_node(
            inner,
            "map"@,
            seq![("input"@, wide), ("set"@, each_pair(some))],
        );
        assert(terms_worth(names, terms, some, values1)) by {
            assert forall|w: World, here: Scope, found: Seq<Value>, j: int|
                carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= j
                    < some.len() implies
                        #[trigger] worth(w, some[j].1, here, values1(w, found, here.row)[j]) by {
                assert(values1(w, found, here.row)[j] == meaning::kept(
                    on(hunted(ground(w), of), here.row, found),
                    keys[places[j]].0,
                ));
            }
        }
        lemma_rows_map(inner, wide, names, terms, some, None, values1, made1);
        lemma_placed(beside_plan, inner, wide, names, terms, mapped_by(made1));
    }
    // The `$sort`s.
    let values2 = sort_values(of, keys, large);
    let made2 = |w: World, found: Seq<Value>, row: Record|
        made_of(names_set(mine), None, row, values2(w, found, row));
    assert(terms_worth(names, terms, mine, values2)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= i
                < mine.len() implies
                    #[trigger] worth(w, mine[i].1, here, values2(w, found, here.row)[i]) by {
            assert(values2(w, found, here.row)[i] == sort_value(
                hunted(ground(w), of),
                keys[i].0,
                i as nat,
                large[i],
                found,
                here.row,
            ));
        }
    }
    lemma_rows_map(bare, beside_plan, names, terms, mine, None, values2, made2);
    lemma_placed(to, bare, beside_plan, names, terms, mapped_by(made2));
    let both = |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        out == mapped(
            mapped(rows, |row: Record| made1(w, found, row)),
            |row: Record| made2(w, found, row),
        );
    lemma_then(to, beside_plan, wide, names, terms, mapped_by(made1), mapped_by(made2), both);
    let windows = stage.windows@;
    let first = widens(of, windows, k, l);
    let whole = commands(of, stage, k, after);
    lemma_windows_theirs(windows);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, table: Tuples, out: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, table) && #[trigger] both(
            w,
            found,
            table,
            out,
        ) implies whole(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        let mid = mapped(table, |row: Record| made1(w, found, row));
        let (a, b) = (flow_of(s, l, mid), flow_of(s, after, out));
        assert forall|i: int| 0 <= i < mid.len() implies {
            &&& sorted_row(s, keys, found, #[trigger] a.rows[i], b.rows[i])
            &&& rank_of(s, l, mid[i].row) == rank_of(s, l, table[i].row)
            &&& forall|name: Text|
                !is_ours(name) ==> #[trigger] value_at(mid[i].row, name) == value_at(
                    table[i].row,
                    name,
                )
        } by {
            lemma_sorted_row(
                s, of, w, found, keys, mine, some, places, large, l, after, table[i].row,
            );
            assert(mid[i].row == made1(w, found, table[i].row));
            assert(out[i].row == made2(w, found, mid[i].row));
        }
        assert(beside(s, l, l, table, mid)) by {
            assert forall|i: int| 0 <= i < mid.len() implies (#[trigger] a.rows[i]).rank == flow_of(
                s,
                l,
                table,
            ).rows[i].rank by {
                assert(sorted_row(s, keys, found, a.rows[i], b.rows[i]));
            }
            assert forall|i: int, name: Text| 0 <= i < mid.len() && !is_ours(name) implies
                #[trigger] value_at(
                mid[i].row,
                name,
            ) == value_at(table[i].row, name) by {
                assert(sorted_row(s, keys, found, a.rows[i], b.rows[i]));
            }
        }
        lemma_widened_beside(s, windows, found, k, l, l, rows, table, mid);
        assert(ways_of(s, after) =~= sort_ways(s, keys));
        assert(b == (Flow { rows: b.rows, ways: sort_ways(s, keys), sorted: true, events: false,
            ..a }));
        let which = Seq::new(mid.len(), |i: int| i);
        assert(is_order(which, a.rows.len()));
        assert forall|i: int| 0 <= i < b.rows.len() implies sorted_row(
            s,
            keys,
            found,
            a.rows[which[i]],
            #[trigger] b.rows[i],
        ) by {
            assert(sorted_row(s, keys, found, a.rows[i], b.rows[i]));
        }
        assert(sorted_rows(s, keys, found, a, b, which));
        assert(sorted(s, keys, found, a, b));
        assert(a_table(a));
    }
    lemma_then(to, wide, from, names, terms, first, both, whole);
}

// ---- `parse`
/// The lowering chose between the two patterns by the name that the format asks for.
pub(in crate::s1ql) open spec fn open_as(
    me: Making<'_, '_>,
    open: Option<Unknown>,
    pieces: Seq<Piece>,
    first: Text,
    second: Text,
) -> bool {
    match open {
        None => first == second,
        Some(why) => why.name() == me.session.speaks() + seq![':'] + (if has_unsaid(pieces) {
            "placeholder"@
        } else {
            "identifier-pattern"@
        }),
    }
}

/// Each field is a column of the format, with its group.
pub open spec fn fields_of(fields: Seq<(String, usize)>, pieces: Seq<Piece>) -> bool {
    let places = column_places(pieces, pieces.len());
    &&& fields.len() == places.len()
    &&& forall|j: int|
        0 <= j < fields.len() ==> (#[trigger] fields[j]).0@ == piece_name(pieces[places[j]])
            && fields[j].1 == group_at(pieces, places[j])
}

/// What the column at `place` takes of the text that a part gives.
pub open spec fn parsed_value(
    s: Hunted,
    source: Part,
    pieces: Seq<Piece>,
    place: int,
    found: Seq<Value>,
    row: Record,
) -> Value {
    captured_at(s, pieces, place, meaning::value(on(s, row, found), source))
}

/// Whether a term is worth that.
pub(in crate::s1ql) open spec fn parsed_term(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    r: Term,
    source: Part,
    pieces: Seq<Piece>,
    place: int,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            r,
            here,
            parsed_value(hunted(ground(w), hunting(me)), source, pieces, place, found, here.row),
        )
}

/// Whether a term is the capture of a text by a pattern.
pub(in crate::s1ql) open spec fn captures(
    me: Making<'_, '_>,
    r: Term,
    text: Term,
    pattern: Text,
    group: nat,
) -> bool {
    forall|w: World, here: Scope, v: Value|
        carries(w, names_of(me)) && #[trigger] worth(w, text, here, v) ==> worth(
            w,
            r,
            here,
            capture_of(w, hunting(me), pattern, group, v),
        )
}

/// Where the two patterns are one, its capture is the meaning's.
pub(in crate::s1ql) proof fn lemma_parsed_one(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    made: Term,
    text: Term,
    source: Part,
    pieces: Seq<Piece>,
    first: Text,
    second_one: Text,
    place: int,
)
    requires
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] worth(
                w,
                text,
                here,
                meaning::value(on(hunted(ground(w), hunting(me)), here.row, found), source),
            ),
        forall|w: World, here: Scope, v: Value|
            carries(w, names_of(me)) && #[trigger] worth(w, text, here, v) ==> worth(
                w,
                made,
                here,
                capture_of(w, hunting(me), first, group_at(pieces, place), v),
            ),
        first == second_one,
        first == format_with(pieces, false, pieces.len()),
        second_one == format_with(pieces, true, pieces.len()),
    ensures
        parsed_term(me, terms, made, source, pieces, place),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found) implies
            #[trigger] worth(
        w,
        made,
        here,
        parsed_value(hunted(ground(w), hunting(me)), source, pieces, place, found, here.row),
    ) by {
        let s = hunted(ground(w), hunting(me));
        let v = meaning::value(on(s, here.row, found), source);
        lemma_format(s, pieces, pieces.len());
        assert(worth(w, text, here, v));
    }
}

/// Where they differ, the one that is taken is the meaning's.
pub(in crate::s1ql) proof fn lemma_parsed_open(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    made: Term,
    one_term: Term,
    other: Term,
    text: Term,
    why: Unknown,
    source: Part,
    pieces: Seq<Piece>,
    first: Text,
    second_one: Text,
    place: int,
)
    requires
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] worth(
                w,
                text,
                here,
                meaning::value(on(hunted(ground(w), hunting(me)), here.row, found), source),
            ),
        forall|w: World, here: Scope, v: Value|
            carries(w, names_of(me)) && #[trigger] worth(w, text, here, v) ==> worth(
                w,
                one_term,
                here,
                capture_of(w, hunting(me), first, group_at(pieces, place), v),
            ),
        forall|w: World, here: Scope, v: Value|
            carries(w, names_of(me)) && #[trigger] worth(w, text, here, v) ==> worth(
                w,
                other,
                here,
                capture_of(w, hunting(me), second_one, group_at(pieces, place), v),
            ),
        forall|x: means::Term| #[trigger] says_term(made.formal(), x)
            ==> (x matches means::Term::Open(
            of,
        ) && crate::made::term_opens(of, why, one_term.formal(), other.formal())),
        open_as(me, Some(why), pieces, first, second_one),
        first == format_with(pieces, false, pieces.len()),
        second_one == format_with(pieces, true, pieces.len()),
    ensures
        parsed_term(me, terms, made, source, pieces, place),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found) implies
            #[trigger] worth(
        w,
        made,
        here,
        parsed_value(hunted(ground(w), hunting(me)), source, pieces, place, found, here.row),
    ) by {
        let s = hunted(ground(w), hunting(me));
        let v = meaning::value(on(s, here.row, found), source);
        let name = if has_unsaid(pieces) {
            "placeholder"@
        } else {
            "identifier-pattern"@
        };
        let b = second(s, name);
        lemma_format(s, pieces, pieces.len());
        assert((names_of(me).given)(ground(w)));
        reveal_strlit("powerquery:");
        reveal_strlit("powerquery");
        assert("powerquery:"@ =~= "powerquery"@ + seq![':']);
        assert(why.name() == "powerquery:"@ + name);
        assert(worth(w, text, here, v));
        let want = parsed_value(s, source, pieces, place, found, here.row);
        assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
            w,
            x,
            here,
            want,
        ) by {
            let open = x->Open_0;
            let all = open.candidates->0;
            let n = if b {
                1int
            } else {
                0int
            };
            assert(says_term(one_term.formal(), all[0]));
            assert(says_term(other.formal(), all[1]));
            assert(gives(w, all[n], here, want));
            lemma_open_term_taken(w, open, here, want);
        }
    }
}

/// A term at its place is worth what it is.
pub(in crate::s1ql) proof fn lemma_parsed_placed(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    placed: Term,
    made: Term,
    source: Part,
    pieces: Seq<Piece>,
    place: int,
)
    requires
        parsed_term(me, terms, made, source, pieces, place),
        dressed(placed.formal(), made.formal()),
    ensures
        parsed_term(me, terms, placed, source, pieces, place),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names_of(me)) && plain(here) && #[trigger] found_at(w, terms, found) implies
            #[trigger] worth(
        w,
        placed,
        here,
        parsed_value(hunted(ground(w), hunting(me)), source, pieces, place, found, here.row),
    ) by {
        let want = parsed_value(
            hunted(ground(w), hunting(me)),
            source,
            pieces,
            place,
            found,
            here.row,
        );
        assert(worth(w, made, here, want));
        assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(
            w,
            x,
            here,
            want,
        ) by {
            lemma_dressed_term(placed.formal(), made.formal(), x);
        }
    }
}

/// The values that the terms of `parse` are worth.
pub open spec fn parse_values(
    of: Hunting,
    source: Part,
    pieces: Seq<Piece>,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        Seq::new(
            column_places(pieces, pieces.len()).len(),
            |j: int|
                parsed_value(
                    hunted(ground(w), of),
                    source,
                    pieces,
                    column_places(pieces, pieces.len())[j],
                    found,
                    row,
                ),
        )
}

/// A row that `parse` makes.
proof fn lemma_parsed_row(
    s: Hunted,
    of: Hunting,
    w: World,
    found: Seq<Value>,
    source: Part,
    pieces: Seq<Piece>,
    all: Seq<(String, Term)>,
    listed: Seq<String>,
    m: Knows,
    after: Knows,
    row: Record,
)
    requires
        s == hunted(ground(w), of),
        all.len() == column_places(pieces, pieces.len()).len(),
        forall|j: int|
            0 <= j < all.len() ==> (#[trigger] all[j]).0@ == piece_name(
                pieces[column_places(pieces, pieces.len())[j]],
            ),
        listed.map_values(|name: String| name@) == column_names(pieces),
        !unusable(column_names(pieces)),
        keeps_order(m, listed),
        after.keys == m.keys,
        after.sorted == m.sorted,
    ensures
        parsed_row(
            s,
            source,
            pieces,
            found,
            row_of(s, m, row),
            row_of(
                s,
                after,
                made_of(names_set(all), None, row, parse_values(of, source, pieces)(w, found, row)),
            ),
        ),
{
    let places = column_places(pieces, pieces.len());
    let named = names_set(all);
    let values = parse_values(of, source, pieces)(w, found, row);
    let new = made_of(named, None, row, values);
    let names = column_names(pieces);
    lemma_column_places(pieces, pieces.len());
    assert(pieces.take(pieces.len() as int) =~= pieces);
    assert(named =~= names) by {
        assert(names == places.map_values(|i: int| piece_name(pieces[i])));
    }
    assert(listed.len() == names.len()) by {
        assert(listed.map_values(|name: String| name@).len() == listed.len());
    }
    assert forall|i: int| 0 <= i < pieces.len() implies takes(
        s,
        pieces,
        i,
        meaning::value(on(s, row, found), source),
        new,
    ) by {
        if pieces[i] is Column {
            assert(places.contains(i));
            let j = choose|j: int| 0 <= j < places.len() && places[j] == i;
            let name = piece_name(pieces[i]);
            assert(named[j] == name);
            assert forall|o: int| 0 <= o < named.len() && #[trigger] named[o] == name implies
                values[o]
                == values[j] by {
                lemma_usable(names, j);
                assert(names[o] == named[o]);
            }
            lemma_made_set(named, None, row, values, name, values[j]);
        }
    }
    assert forall|name: Text| seen(name) && !names.contains(name) implies #[trigger] value_at(
        new,
        name,
    ) == value_at(row, name) by {
        lemma_made_unset(named, None, row, values, name);
    }
    assert(rank_of(s, after, new) == rank_of(s, m, row)) by {
        assert forall|key: Text|
            (forall|i: int|
                0 <= i < listed.len() ==> !#[trigger] opentide_semantics::demand::read_from(
                    key,
                    listed[i]@,
                )) implies #[trigger] cell(new, key) == cell(row, key) by {
            assert forall|c: Text| #[trigger] opentide_semantics::demand::read_from(
                key,
                c,
            ) implies opentide_semantics::value::holds(new, c)
                == opentide_semantics::value::holds(row, c) && value_at(new, c)
                    == value_at(row, c) by {
                if named.contains(c) {
                    let j = choose|j: int| 0 <= j < named.len() && named[j] == c;
                    assert(listed.map_values(|name: String| name@)[j] == listed[j]@);
                }
                lemma_made_unset(named, None, row, values, c);
            }
            lemma_same_cell(new, row, key);
        }
        match m.keys {
            Ordering::By(keys) => {
                assert forall|i: int| 0 <= i < keys.len() implies cell(new, (#[trigger] keys[i]).0)
                    == cell(row, keys[i].0) by {}
            },
            Ordering::Grouped(keys) => {
                assert forall|i: int| 0 <= i < keys.len() implies cell(new, (#[trigger] keys[i]).0)
                    == cell(row, keys[i].0) by {}
            },
        }
        lemma_same_rank(s, m, new, row);
        assert(rank_of(s, after, new) =~= rank_of(s, m, new));
    }
}

/// The plan of `parse` makes what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_parse(
    to: formal::Json,
    bare: formal::Json,
    shielded: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    stage: Stage,
    source: Part,
    pieces: Seq<Piece>,
    all: Seq<(String, Term)>,
    listed: Seq<String>,
    k: Knows,
    l: Knows,
    m: Knows,
)
    requires
        dressed(to, bare),
        is_node(bare, "map"@, seq![("input"@, shielded), ("set"@, each_pair(all))]),
        all.len() == column_places(pieces, pieces.len()).len(),
        forall|j: int|
            0 <= j < all.len() ==> (#[trigger] all[j]).0@ == piece_name(
                pieces[column_places(pieces, pieces.len())[j]],
            ),
        forall|j: int, w: World, here: Scope, found: Seq<Value>|
            0 <= j < all.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                all[j].1,
                here,
                parsed_value(
                    hunted(ground(w), of),
                    source,
                    pieces,
                    column_places(pieces, pieces.len())[j],
                    found,
                    here.row,
                ),
            ),
        listed.map_values(|name: String| name@) == column_names(pieces),
        column_names(pieces).len() > 0,
        column_names(pieces).len() <= 32,
        !unusable(column_names(pieces)),
        keeps_order(m, listed),
        neat(m),
        windows_read(stage.windows@),
        stage.does matches Does::Parse(x, v) && x == source && v@ == pieces,
        makes(wide, from, names, terms, widens(of, stage.windows@, k, l)),
        makes(shielded, wide, names, terms, puts_beside(of, l, m)),
    ensures
        makes(to, from, names, terms, commands(of, stage, k, after_knows(m, stage.does))),
        neat(after_knows(m, stage.does)),
        forall|before: Flow| !is_box(stage, before),
{
    let after = after_knows(m, stage.does);
    assert(forall|before: Flow| !is_box(stage, before));
    assert(neat(after));
    lemma_widened(shielded, wide, from, names, terms, of, stage, k, l, m);
    let values = parse_values(of, source, pieces);
    let made = |w: World, found: Seq<Value>, row: Record|
        made_of(names_set(all), None, row, values(w, found, row));
    assert(terms_worth(names, terms, all, values)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, j: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= j
                < all.len() implies
                    #[trigger] worth(w, all[j].1, here, values(w, found, here.row)[j]) by {
            assert(values(w, found, here.row)[j] == parsed_value(
                hunted(ground(w), of),
                source,
                pieces,
                column_places(pieces, pieces.len())[j],
                found,
                here.row,
            ));
        }
    }
    lemma_rows_map(bare, shielded, names, terms, all, None, values, made);
    lemma_placed(to, bare, shielded, names, terms, mapped_by(made));
    let so = does_so(of, stage.does, m, after);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && #[trigger] mapped_by(made)(w, found, rows, out) implies so(
        w,
        found,
        rows,
        out,
    ) by {
        let s = hunted(ground(w), of);
        let (a, b) = (flow_of(s, m, rows), flow_of(s, after, out));
        assert(ways_of(s, after) =~= ways_of(s, m));
        assert(after.defined == m.defined.union(column_names(pieces).to_set()));
        assert(b == (Flow { rows: b.rows, clock: a.clock
            && !column_names(pieces).contains("timestamp"@), ..a }));
        let which = Seq::new(rows.len(), |i: int| i);
        assert(is_order(which, a.rows.len()));
        assert forall|i: int| 0 <= i < b.rows.len() implies parsed_row(
            s,
            source,
            pieces,
            found,
            a.rows[which[i]],
            #[trigger] b.rows[i],
        ) by {
            lemma_parsed_row(
                s, of, w, found, source, pieces, all, listed, m, after, rows[i].row,
            );
            assert(b.rows[i] == row_of(s, after, made(w, found, rows[i].row)));
        }
        assert(parsed_rows(s, source, pieces, found, a, b, which));
        assert(parsed(s, source, pieces, found, a, b));
    }
    lemma_made_less(to, shielded, names, terms, mapped_by(made), so);
    lemma_commands(to, shielded, from, names, terms, of, stage, k, m, after);
}

} // verus!
