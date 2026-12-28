//! The proof of `given`, continued: the rows of a rule with the columns set, split by the keys and
//! the counted values that hold several elements, are the rows of its hits read as [`Cut`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value as Means, column, holds, in_order, one, over, value_at,
};
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

use super::super::super::correlated::{
    self, Hit, are_parts, as_a_number, as_counted, as_key, counts_values, element, elements,
    fields_of, has_part, inner, is_part, is_place, near, same_part, under, when,
};
use super::super::are_once;
use super::super::says::{
    Cut, by_column, gives_columns, happened, has_columns, hit_of, hits_of, is_cut, is_own, nests,
    nth_column, prepared, prepares, prepares_as, same_fields, seen, time_column, value_column,
};
use super::super::split::rows::{
    Part, Split, are_apart, fits, has_pick, has_split, is_split, lemma_split_row, lemma_splits,
    lemma_spread, sets, several, several_read, split_from, split_row, splits, spread, taken_at,
};
use super::rows::{
    field_read, given_right, lemma_after, lemma_map_read, lemma_name, lemma_names,
    lemma_number_one, lemma_set_row, lemma_under_row, names_set, number_read, readings, reads_term,
    right_at, rule_read, sets_right, time_read, under_row,
};
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::windowed::{lemma_map_rows, reads_row, reads_rows, row_with, values_of};

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- the columns that are split ----
/// The splits of some keys.
pub(in super::super) open spec fn key_parts(keys: Seq<&Word>) -> Seq<Part> {
    Seq::new(keys.len(), |i: int| Part { column: by_column(keys[i].text@), index: None })
}

/// And of some counted values, whose elements are numbered.
pub(in super::super) open spec fn value_parts(fields: Seq<&Word>) -> Seq<Part> {
    Seq::new(
        fields.len(),
        |i: int|
            Part {
                column: value_column(fields[i].text@),
                index: Some(nth_column(fields[i].text@)),
            },
    )
}

/// All splits of the rows of a rule, in their order.
pub(in super::super) open spec fn parts_of(
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    as_value: bool,
) -> Seq<Part> {
    key_parts(keys) + if as_value {
        value_parts(fields)
    } else {
        Seq::empty()
    }
}

/// The name that the split at a place is of.
spec fn name_at(keys: Seq<&Word>, fields: Seq<&Word>, k: int) -> Word {
    if k < keys.len() {
        *keys[k]
    } else {
        *fields[k - keys.len()]
    }
}

/// They are of columns of a correlation's own, each once.
proof fn lemma_parts_apart(of: Correlation, keys: Seq<&Word>, fields: Seq<&Word>, as_value: bool)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
    ensures
        are_apart(parts_of(keys, fields, as_value)),
{
    letters!["sigma:" "sigma::by::" "sigma::value::" "sigma:nth::"];
    let parts = parts_of(keys, fields, as_value);
    let k = keys.len() as int;
    assert forall|i: int, name: Text|
        0 <= i < parts.len() && #[trigger] sets(parts[i], name) implies {
        &&& is_own(name)
        &&& i < k ==> name == by_column(keys[i].text@) && name[6] == ':' && name[7] == 'b'
        &&& i >= k ==> name == value_column(fields[i - k].text@) && name[6] == ':' && name[7] == 'v'
            || name == nth_column(fields[i - k].text@) && name[6] == 'n'
    } by {
        assert("sigma:"@ =~= name.subrange(0, 6));
    }
    assert forall|i: int, j: int, name: Text|
        0 <= i < parts.len() && 0 <= j < parts.len() && #[trigger] sets(parts[i], name)
            && #[trigger] sets(parts[j], name) implies i == j by {
        if i < k && j < k {
            lemma_after("sigma::by::"@, keys[i].text@, keys[j].text@);
        } else if i >= k && j >= k {
            lemma_after("sigma::value::"@, fields[i - k].text@, fields[j - k].text@);
            lemma_after("sigma:nth::"@, fields[i - k].text@, fields[j - k].text@);
        }
    }
    assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i]).index != Some(
        parts[i].column,
    ) by {
        assert(sets(parts[i], parts[i].column));
    }
}

// ---- the row with the columns set ----
/// The row of a rule with the columns set.
spec fn set_row(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    row: Record,
) -> Record {
    row_with(names_set(rules, of, keys, fields), readings(e, rules, of, keys, fields, n), row)
}

/// The columns that are set hold what they are to, and a field reads as before.
proof fn lemma_set(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    row: Record,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(row),
    ensures
        ({
            let made = set_row(e, rules, of, keys, fields, n, row);
            let names = names_set(rules, of, keys, fields);
            &&& in_order(made)
            &&& same_fields(row, made)
            &&& forall|k: int|
                0 <= k < names.len() ==> holds(made, #[trigger] names[k]) && value_at(
                    made,
                    names[k],
                ) == readings(e, rules, of, keys, fields, n)[k](row)
        }),
{
    let names = names_set(rules, of, keys, fields);
    let says = readings(e, rules, of, keys, fields, n);
    lemma_names(rules, of, keys, fields);
    assert(names.len() == says.len());
    lemma_set_row(row, names, says);
}

/// The column of each split holds the elements of what its name is of the hit.
proof fn lemma_elements(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
    ensures
        ({
            let made = set_row(e, rules, of, keys, fields, n, t.row);
            let parts = parts_of(keys, fields, counts_values(of));
            forall|k: int|
                0 <= k < parts.len() ==> holds(made, (#[trigger] parts[k]).column) && spread(
                    value_at(made, parts[k].column),
                ) == elements(
                    e,
                    under(e, rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t)),
                )
        }),
{
    let made = set_row(e, rules, of, keys, fields, n, t.row);
    let parts = parts_of(keys, fields, counts_values(of));
    let names = names_set(rules, of, keys, fields);
    let says = readings(e, rules, of, keys, fields, n);
    lemma_set(e, rules, of, keys, fields, n, t.row);
    assert forall|k: int| 0 <= k < parts.len() implies holds(made, (#[trigger] parts[k]).column)
        && spread(value_at(made, parts[k].column)) == elements(
        e,
        under(e, rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t)),
    ) by {
        let name = name_at(keys, fields, k);
        lemma_name(rules, of, keys, fields, k);
        assert(names[k] == parts[k].column);
        assert(says[k] == several_read(e, under_row(e, rules, of, name, n)));
        lemma_under_row(e, rules, of, name, name, n, t);
        lemma_spread(e, under_row(e, rules, of, name, n)(t.row));
    }
}

// ---- the hit that a split row is ----
/// Which element of a key some picks are.
spec fn key_pick(keys: Seq<&Word>, pick: Seq<int>) -> spec_fn(Text) -> int {
    |name: Text|
        if exists|k: int| 0 <= k < keys.len() && (#[trigger] keys[k]).text@ == name {
            pick[choose|k: int| 0 <= k < keys.len() && (#[trigger] keys[k]).text@ == name]
        } else {
            0
        }
}

/// And which of a counted value.
spec fn value_pick(keys: Seq<&Word>, fields: Seq<&Word>, as_value: bool, pick: Seq<int>) -> spec_fn(
    Text,
) -> int {
    |name: Text|
        if as_value && exists|k: int|
            0 <= k < fields.len() && (#[trigger] fields[k]).text@ == name {
            pick[keys.len() + choose|k: int|
                0 <= k < fields.len() && (#[trigger] fields[k]).text@ == name]
        } else {
            0
        }
}

/// The hit of a row read with some elements.
spec fn picked_hit(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
) -> Hit {
    Hit {
        key: key_pick(keys, pick),
        counted: value_pick(keys, fields, counts_values(of), pick),
        ..hit_of(rules, of, n, t)
    }
}

/// Each word of a list has its pick.
proof fn lemma_key_pick(keys: Seq<&Word>, of: Seq<Word>, pick: Seq<int>)
    requires
        are_once(keys, of),
    ensures
        forall|k: int|
            0 <= k < keys.len() ==> key_pick(keys, pick)((#[trigger] keys[k]).text@) == pick[k],
{
    assert forall|k: int| 0 <= k < keys.len() implies key_pick(keys, pick)(
        (#[trigger] keys[k]).text@,
    ) == pick[k] by {
        let name = keys[k].text@;
        let j = choose|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).text@ == name;
        assert(j == k);
    }
}

/// And each counted value.
proof fn lemma_value_pick(keys: Seq<&Word>, fields: Seq<&Word>, of: Seq<Word>, pick: Seq<int>)
    requires
        are_once(fields, of),
    ensures
        forall|k: int|
            0 <= k < fields.len() ==> value_pick(keys, fields, true, pick)(
                (#[trigger] fields[k]).text@,
            ) == pick[keys.len() + k],
{
    assert forall|k: int| 0 <= k < fields.len() implies value_pick(keys, fields, true, pick)(
        (#[trigger] fields[k]).text@,
    ) == pick[keys.len() + k] by {
        let name = fields[k].text@;
        let j = choose|j: int| 0 <= j < fields.len() && (#[trigger] fields[j]).text@ == name;
        assert(j == k);
    }
}

/// The place of the word of a list that is kept for one of its text.
proof fn lemma_kept_word(once: Seq<&Word>, of: Seq<Word>, i: int) -> (j: int)
    requires
        are_once(once, of),
        0 <= i < of.len(),
    ensures
        0 <= j < once.len(),
        once[j].text@ == of[i].text@,
{
    choose|j: int| 0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] of[i]).text@
}

/// The element that a split takes at a place is the one of the key.
proof fn lemma_taken(e: Env, v: Means, at: int)
    requires
        is_place(elements(e, v), at),
    ensures
        one(taken_at(elements(e, v), at)) == element(elements(e, v), at),
{
    lemma_spread(e, v);
    opentide_semantics::value::lemma_one_is_settled(Means::Missing);
    if at < elements(e, v).len() {
        assert(one(elements(e, v)[at]) == elements(e, v)[at]);
    }
}

/// The name at a place of the splits is a word of the correlation.
proof fn lemma_name_at(of: Correlation, keys: Seq<&Word>, fields: Seq<&Word>, k: int)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= k < keys.len() + fields.len(),
    ensures
        k < keys.len() ==> of.group_by@.contains(name_at(keys, fields, k)),
        k >= keys.len() ==> fields_of(of).contains(name_at(keys, fields, k)),
{
    if k < keys.len() {
        assert(of.group_by@.contains(*keys[k]));
    } else {
        assert(fields_of(of).contains(*fields[k - keys.len()]));
    }
}

/// Some picks fit the row with the columns set where each is a place of its name's elements.
proof fn lemma_fits(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
    ensures
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ) <==> forall|k: int|
            0 <= k < pick.len() ==> is_place(
                elements(
                    e,
                    under(
                        e,
                        rules,
                        of,
                        #[trigger] name_at(keys, fields, k),
                        hit_of(rules, of, n, t),
                    ),
                ),
                pick[k],
            ),
{
    let parts = parts_of(keys, fields, counts_values(of));
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    lemma_parts_apart(of, keys, fields, counts_values(of));
    lemma_set(e, rules, of, keys, fields, n, t.row);
    lemma_elements(e, rules, of, keys, fields, n, t);
    lemma_split_row(parts, set, pick);
    let hit = hit_of(rules, of, n, t);
    if fits(parts, set, pick) {
        assert forall|k: int| 0 <= k < pick.len() implies is_place(
            elements(e, under(e, rules, of, #[trigger] name_at(keys, fields, k), hit)),
            pick[k],
        ) by {
            let column = parts[k].column;
            assert(is_place(spread(value_at(set, column)), pick[k]));
        }
    }
    if forall|k: int|
        0 <= k < pick.len() ==> is_place(
            elements(e, under(e, rules, of, #[trigger] name_at(keys, fields, k), hit)),
            pick[k],
        ) {
        assert forall|k: int| 0 <= k < parts.len() implies is_place(
            spread(value_at(set, (#[trigger] parts[k]).column)),
            pick[k],
        ) by {
            let name = name_at(keys, fields, k);
            assert(is_place(elements(e, under(e, rules, of, name, hit)), pick[k]));
        }
    }
}

/// A column that a row has reads as it holds it.
proof fn lemma_seen(row: Record, name: Text)
    requires
        holds(row, name),
    ensures
        seen(row, name) == one(value_at(row, name)),
{
    reveal(column);
}

/// The row with the columns set and then split.
spec fn made_row(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
) -> Record {
    split_row(
        parts_of(keys, fields, counts_values(of)),
        set_row(e, rules, of, keys, fields, n, t.row),
        pick,
    )
}

/// The column of a split holds the picked element of its name, and its index column the place.
proof fn lemma_split_column(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    k: int,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
        0 <= k < pick.len(),
    ensures
        ({
            let made = made_row(e, rules, of, keys, fields, n, t, pick);
            let part = parts_of(keys, fields, counts_values(of))[k];
            let v = under(e, rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t));
            &&& is_place(elements(e, v), pick[k])
            &&& seen(made, part.column) == element(elements(e, v), pick[k])
            &&& part.index matches Some(index) ==> seen(made, index) == Means::Int(pick[k])
        }),
{
    let parts = parts_of(keys, fields, counts_values(of));
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    let made = made_row(e, rules, of, keys, fields, n, t, pick);
    let v = under(e, rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t));
    let column = parts[k].column;
    assert(is_place(elements(e, v), pick[k])) by {
        lemma_fits(e, rules, of, keys, fields, n, t, pick);
    }
    assert(holds(set, column) && spread(value_at(set, column)) == elements(e, v)) by {
        lemma_elements(e, rules, of, keys, fields, n, t);
    }
    assert(holds(made, column) && value_at(made, column) == taken_at(
        spread(value_at(set, column)),
        pick[k],
    ) && (parts[k].index matches Some(index) ==> holds(made, index) && value_at(made, index)
        == Means::Int(pick[k]))) by {
        lemma_parts_apart(of, keys, fields, counts_values(of));
        lemma_set(e, rules, of, keys, fields, n, t.row);
        lemma_elements(e, rules, of, keys, fields, n, t);
        lemma_split_row(parts, set, pick);
    }
    lemma_taken(e, v, pick[k]);
    lemma_seen(made, column);
    if let Some(index) = parts[k].index {
        lemma_seen(made, index);
    }
    opentide_semantics::value::lemma_one_is_settled(Means::Int(pick[k]));
}

/// A column that no split sets is as it was set, and a field as it was.
proof fn lemma_split_other(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    name: Text,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
    ensures
        ({
            let made = made_row(e, rules, of, keys, fields, n, t, pick);
            let set = set_row(e, rules, of, keys, fields, n, t.row);
            let parts = parts_of(keys, fields, counts_values(of));
            &&& in_order(made)
            &&& same_fields(t.row, made)
            &&& (forall|m: int| 0 <= m < parts.len() ==> !sets(#[trigger] parts[m], name))
                ==> holds(made, name) == holds(set, name) && value_at(made, name) == value_at(
                set,
                name,
            )
        }),
{
    let parts = parts_of(keys, fields, counts_values(of));
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    let made = made_row(e, rules, of, keys, fields, n, t, pick);
    lemma_parts_apart(of, keys, fields, counts_values(of));
    assert(in_order(set) && same_fields(t.row, set)) by {
        lemma_set(e, rules, of, keys, fields, n, t.row);
    }
    assert forall|m: int| 0 <= m < parts.len() implies holds(set, (#[trigger] parts[m]).column) by {
        lemma_elements(e, rules, of, keys, fields, n, t);
    }
    lemma_split_row(parts, set, pick);
    assert forall|c: Text| !is_own(c) implies #[trigger] seen(t.row, c) == seen(made, c) by {
        assert(seen(t.row, c) == seen(set, c));
        assert(seen(set, c) == seen(made, c));
    }
}

/// A split row has the element of a key under the column of the key.
proof fn lemma_split_key(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    i: int,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
        0 <= i < of.group_by@.len(),
    ensures
        seen(made_row(e, rules, of, keys, fields, n, t, pick), by_column(of.group_by@[i].text@))
            == as_key(
            e,
            rules,
            of,
            of.group_by@[i],
            picked_hit(rules, of, keys, fields, n, t, pick),
        ),
{
    let word = of.group_by@[i];
    let hit = hit_of(rules, of, n, t);
    let picked = picked_hit(rules, of, keys, fields, n, t, pick);
    let j = lemma_kept_word(keys, of.group_by@, i);
    lemma_key_pick(keys, of.group_by@, pick);
    assert(parts_of(keys, fields, counts_values(of))[j].column == by_column(word.text@));
    assert(under(e, rules, of, word, picked) == under(e, rules, of, name_at(keys, fields, j), hit));
    assert((picked.key)(word.text@) == pick[j]) by {
        assert(key_pick(keys, pick)(keys[j].text@) == pick[j]);
    }
    lemma_split_column(e, rules, of, keys, fields, n, t, pick, j);
}

/// Where the split of a value that is counted as one is: its place among the splits.
proof fn lemma_counted_place(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    i: int,
) -> (k: int)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
        counts_values(of),
        0 <= i < fields_of(of).len(),
    ensures
        ({
            let parts = parts_of(keys, fields, counts_values(of));
            let picked = picked_hit(rules, of, keys, fields, n, t, pick);
            let word = fields_of(of)[i];
            &&& 0 <= k < pick.len()
            &&& parts[k].column == value_column(word.text@)
            &&& parts[k].index == Some(nth_column(word.text@))
            &&& under(e, rules, of, word, picked) == under(
                e,
                rules,
                of,
                name_at(keys, fields, k),
                hit_of(rules, of, n, t),
            )
            &&& (picked.counted)(word.text@) == pick[k]
        }),
{
    hide(set_row);
    hide(fits);
    let word = fields_of(of)[i];
    let hit = hit_of(rules, of, n, t);
    let picked = picked_hit(rules, of, keys, fields, n, t, pick);
    let j = lemma_kept_word(fields, fields_of(of), i);
    let k = keys.len() + j;
    lemma_value_pick(keys, fields, fields_of(of), pick);
    let part = parts_of(keys, fields, counts_values(of))[k];
    assert(part == value_parts(fields)[j]);
    assert(part.column == value_column(word.text@));
    assert(part.index == Some(nth_column(word.text@)));
    assert(name_at(keys, fields, k) == *fields[j]);
    assert(under(e, rules, of, word, picked) == under(e, rules, of, *fields[j], hit));
    assert((picked.counted)(word.text@) == pick[k]) by {
        assert(value_pick(keys, fields, true, pick)(fields[j].text@) == pick[keys.len() + j]);
    }
    k
}

/// And that of a value that is counted as one, with its number.
#[verifier::spinoff_prover]
proof fn lemma_split_counted(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    i: int,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
        counts_values(of),
        0 <= i < fields_of(of).len(),
    ensures
        ({
            let made = made_row(e, rules, of, keys, fields, n, t, pick);
            let picked = picked_hit(rules, of, keys, fields, n, t, pick);
            let word = fields_of(of)[i];
            &&& seen(made, value_column(word.text@)) == as_counted(e, rules, of, word, picked)
            &&& seen(made, nth_column(word.text@)) == Means::Int((picked.counted)(word.text@))
        }),
{
    hide(set_row);
    hide(made_row);
    hide(fits);
    hide(under);
    let k = lemma_counted_place(e, rules, of, keys, fields, n, t, pick, i);
    lemma_split_column(e, rules, of, keys, fields, n, t, pick, k);
}

/// The column of a value that is not counted as one is not split: it has the number.
proof fn lemma_split_number(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
    i: int,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        !counts_values(of),
        0 <= i < fields_of(of).len(),
    ensures
        seen(made_row(e, rules, of, keys, fields, n, t, pick), value_column(fields_of(of)[i].text@))
            == as_a_number(
            e,
            under(e, rules, of, fields_of(of)[i], picked_hit(rules, of, keys, fields, n, t, pick)),
        ),
{
    let word = fields_of(of)[i];
    let hit = hit_of(rules, of, n, t);
    let picked = picked_hit(rules, of, keys, fields, n, t, pick);
    let j = lemma_kept_word(fields, fields_of(of), i);
    let k = keys.len() + j;
    let column = value_column(word.text@);
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    let made = made_row(e, rules, of, keys, fields, n, t, pick);
    let parts = parts_of(keys, fields, counts_values(of));
    let v = under(e, rules, of, *fields[j], hit);
    assert(under(e, rules, of, word, picked) == v);
    assert(holds(set, column) && value_at(set, column) == as_a_number(e, v)) by {
        let names = names_set(rules, of, keys, fields);
        assert(k < names.len());
        lemma_name(rules, of, keys, fields, k);
        assert(names[k] == column);
        assert(readings(e, rules, of, keys, fields, n)[k] == field_read(
            e,
            of,
            under_row(e, rules, of, *fields[j], n),
        ));
        lemma_under_row(e, rules, of, *fields[j], word, n, t);
        lemma_set(e, rules, of, keys, fields, n, t.row);
    }
    assert forall|m: int| 0 <= m < parts.len() implies !sets(#[trigger] parts[m], column) by {
        letters!["sigma::by::" "sigma::value::"];
        assert(parts[m] == key_parts(keys)[m]);
        assert(by_column(keys[m].text@)[7] == 'b');
        assert(column[7] == 'v');
    }
    lemma_split_other(e, rules, of, keys, fields, n, t, pick, column);
    lemma_seen(made, column);
    lemma_number_one(e, v);
}

/// No split sets the column of the rule's number or of the time.
proof fn lemma_marks_apart(of: Correlation, keys: Seq<&Word>, fields: Seq<&Word>, name: Text)
    requires
        name == "sigma::rule"@ || name == "sigma::time"@,
    ensures
        forall|m: int|
            0 <= m < parts_of(keys, fields, counts_values(of)).len() ==> !sets(
                #[trigger] parts_of(keys, fields, counts_values(of))[m],
                name,
            ),
{
    letters!["sigma::by::" "sigma::value::" "sigma:nth::" "sigma::rule" "sigma::time"];
    let parts = parts_of(keys, fields, counts_values(of));
    assert forall|m: int| 0 <= m < parts.len() implies !sets(#[trigger] parts[m], name) by {
        assert(name[6] == ':' && (name[7] == 'r' || name[7] == 't'));
        if m < keys.len() {
            assert(parts[m] == key_parts(keys)[m]);
            assert(by_column(keys[m].text@)[7] == 'b');
        } else {
            let field = fields[m - keys.len()].text@;
            assert(parts[m] == value_parts(fields)[m - keys.len()]);
            assert(value_column(field)[7] == 'v');
            assert(nth_column(field)[6] == 'n');
        }
    }
}

/// A split row has the number of its rule where events are near each other.
proof fn lemma_split_rule(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        near(of.kind->0.text@),
    ensures
        seen(made_row(e, rules, of, keys, fields, n, t, pick), "sigma::rule"@) == Means::Int(n),
{
    let name = "sigma::rule"@;
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    assert(holds(set, name) && value_at(set, name) == Means::Int(n)) by {
        let names = names_set(rules, of, keys, fields);
        let at = keys.len() + fields.len() as int;
        assert(names[at] == name);
        assert(readings(e, rules, of, keys, fields, n)[at] == rule_read(n));
        lemma_set(e, rules, of, keys, fields, n, t.row);
    }
    lemma_marks_apart(of, keys, fields, name);
    lemma_split_other(e, rules, of, keys, fields, n, t, pick, name);
    lemma_seen(made_row(e, rules, of, keys, fields, n, t, pick), name);
    opentide_semantics::value::lemma_one_is_settled(Means::Int(n));
}

/// And when it was, where the nodes read that.
proof fn lemma_split_time(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
    ensures
        seen(made_row(e, rules, of, keys, fields, n, t, pick), time_column(rules, of)) == when(
            e,
            hit_of(rules, of, n, t),
        ),
{
    let made = made_row(e, rules, of, keys, fields, n, t, pick);
    let set = set_row(e, rules, of, keys, fields, n, t.row);
    let hit = hit_of(rules, of, n, t);
    if nests(rules, of) {
        let name = "sigma::time"@;
        assert(holds(set, name) && value_at(set, name) == when(e, hit)) by {
            let names = names_set(rules, of, keys, fields);
            let last = names.len() - 1;
            assert(names[last] == name);
            assert(readings(e, rules, of, keys, fields, n)[last] == time_read(e, rules, of, n));
            lemma_set(e, rules, of, keys, fields, n, t.row);
        }
        lemma_marks_apart(of, keys, fields, name);
        lemma_split_other(e, rules, of, keys, fields, n, t, pick, name);
        lemma_seen(made, name);
        opentide_semantics::value::lemma_one_is_settled(hit.last);
        opentide_semantics::value::lemma_one_is_settled(hit.first);
    } else {
        let name = "$time"@;
        assert(!is_own(name)) by {
            letters!["sigma:" "$time"];
            assert(name.len() == 5);
        }
        lemma_split_other(e, rules, of, keys, fields, n, t, pick, name);
        assert(seen(t.row, name) == seen(made, name));
        assert(inner(rules, of, n) is None);
        opentide_semantics::value::lemma_one_is_settled(column(Means::Map(t.row), name));
    }
}

/// A split row has, under the names that the nodes read, what they are of its hit.
#[verifier::spinoff_prover]
proof fn lemma_split_prepared(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        happened(rules, of, n, t),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
    ensures
        ({
            let made = split_row(
                parts_of(keys, fields, counts_values(of)),
                set_row(e, rules, of, keys, fields, n, t.row),
                pick,
            );
            &&& same_fields(t.row, made)
            &&& prepared(e, rules, of, picked_hit(rules, of, keys, fields, n, t, pick), made)
        }),
{
    let made = made_row(e, rules, of, keys, fields, n, t, pick);
    let picked = picked_hit(rules, of, keys, fields, n, t, pick);
    let id = "$id"@;
    assert(in_order(made) && same_fields(t.row, made) && seen(made, id) == picked.id) by {
        lemma_split_other(e, rules, of, keys, fields, n, t, pick, id);
        assert(!is_own(id)) by {
            letters!["sigma:" "$id"];
            assert(id.len() == 3);
        }
        assert(seen(t.row, id) == seen(made, id));
    }
    assert forall|i: int| 0 <= i < of.group_by@.len() implies seen(
        made,
        by_column((#[trigger] of.group_by@[i]).text@),
    ) == as_key(e, rules, of, of.group_by@[i], picked) by {
        lemma_split_key(e, rules, of, keys, fields, n, t, pick, i);
    }
    assert(counts_values(of) == (of.kind->0.text@ == "value_count"@));
    assert forall|i: int| 0 <= i < fields_of(of).len() implies seen(
        made,
        value_column((#[trigger] fields_of(of)[i]).text@),
    ) == if of.kind->0.text@ == "value_count"@ {
        as_counted(e, rules, of, fields_of(of)[i], picked)
    } else {
        as_a_number(e, under(e, rules, of, fields_of(of)[i], picked))
    } by {
        if counts_values(of) {
            lemma_split_counted(e, rules, of, keys, fields, n, t, pick, i);
        } else {
            lemma_split_number(e, rules, of, keys, fields, n, t, pick, i);
        }
    }
    assert(counts_values(of) ==> forall|i: int|
        0 <= i < fields_of(of).len() ==> seen(made, nth_column((#[trigger] fields_of(of)[i]).text@))
            == Means::Int((picked.counted)(fields_of(of)[i].text@))) by {
        if counts_values(of) {
            assert forall|i: int| 0 <= i < fields_of(of).len() implies seen(
                made,
                nth_column((#[trigger] fields_of(of)[i]).text@),
            ) == Means::Int((picked.counted)(fields_of(of)[i].text@)) by {
                lemma_split_counted(e, rules, of, keys, fields, n, t, pick, i);
            }
        }
    }
    assert(near(of.kind->0.text@) ==> seen(made, "sigma::rule"@) == Means::Int(picked.rule)) by {
        if near(of.kind->0.text@) {
            lemma_split_rule(e, rules, of, keys, fields, n, t, pick);
        }
    }
    assert(seen(made, time_column(rules, of)) == when(e, picked)) by {
        lemma_split_time(e, rules, of, keys, fields, n, t, pick);
    }
}

/// The picks that a part of a hit is read with.
spec fn picks_of(keys: Seq<&Word>, fields: Seq<&Word>, len: nat, part: Hit) -> Seq<int> {
    Seq::new(
        len,
        |k: int|
            if k < keys.len() {
                (part.key)(keys[k].text@)
            } else {
                (part.counted)(fields[k - keys.len()].text@)
            },
    )
}

/// Picks that fit are a place of the elements of each key.
proof fn lemma_picked_keys(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
    ensures
        forall|i: int|
            0 <= i < of.group_by@.len() ==> is_place(
                elements(
                    e,
                    under(e, rules, of, #[trigger] of.group_by@[i], hit_of(rules, of, n, t)),
                ),
                key_pick(keys, pick)(of.group_by@[i].text@),
            ),
{
    let whole = hit_of(rules, of, n, t);
    lemma_fits(e, rules, of, keys, fields, n, t, pick);
    lemma_key_pick(keys, of.group_by@, pick);
    assert forall|i: int| 0 <= i < of.group_by@.len() implies is_place(
        elements(e, under(e, rules, of, #[trigger] of.group_by@[i], whole)),
        key_pick(keys, pick)(of.group_by@[i].text@),
    ) by {
        let j = lemma_kept_word(keys, of.group_by@, i);
        let name = name_at(keys, fields, j);
        assert(under(e, rules, of, of.group_by@[i], whole) == under(e, rules, of, name, whole));
        assert(is_place(elements(e, under(e, rules, of, name, whole)), pick[j]));
        assert(key_pick(keys, pick)(keys[j].text@) == pick[j]);
    }
}

/// And of each counted value.
proof fn lemma_picked_values(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
        counts_values(of),
    ensures
        forall|i: int|
            0 <= i < fields_of(of).len() ==> is_place(
                elements(
                    e,
                    under(e, rules, of, #[trigger] fields_of(of)[i], hit_of(rules, of, n, t)),
                ),
                value_pick(keys, fields, true, pick)(fields_of(of)[i].text@),
            ),
{
    let whole = hit_of(rules, of, n, t);
    lemma_fits(e, rules, of, keys, fields, n, t, pick);
    lemma_value_pick(keys, fields, fields_of(of), pick);
    assert forall|i: int| 0 <= i < fields_of(of).len() implies is_place(
        elements(e, under(e, rules, of, #[trigger] fields_of(of)[i], whole)),
        value_pick(keys, fields, true, pick)(fields_of(of)[i].text@),
    ) by {
        let j = lemma_kept_word(fields, fields_of(of), i);
        let k = keys.len() + j;
        let name = name_at(keys, fields, k);
        assert(name == *fields[j]);
        assert(under(e, rules, of, fields_of(of)[i], whole) == under(e, rules, of, name, whole));
        assert(is_place(elements(e, under(e, rules, of, name, whole)), pick[k]));
        assert(value_pick(keys, fields, true, pick)(fields[j].text@) == pick[keys.len() + j]);
    }
}

/// A hit that is read with picks that fit is a part of its hit.
proof fn lemma_picked_part(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    pick: Seq<int>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        pick.len() == parts_of(keys, fields, counts_values(of)).len(),
        fits(
            parts_of(keys, fields, counts_values(of)),
            set_row(e, rules, of, keys, fields, n, t.row),
            pick,
        ),
    ensures
        is_part(
            e,
            rules,
            of,
            hit_of(rules, of, n, t),
            picked_hit(rules, of, keys, fields, n, t, pick),
        ),
{
    lemma_picked_keys(e, rules, of, keys, fields, n, t, pick);
    if counts_values(of) {
        lemma_picked_values(e, rules, of, keys, fields, n, t, pick);
    }
}

/// The picks of a part of a hit fit the row, and the hit read with them has the same elements.
proof fn lemma_part_picks(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    part: Hit,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(t.row),
        is_part(e, rules, of, hit_of(rules, of, n, t), part),
    ensures
        ({
            let parts = parts_of(keys, fields, counts_values(of));
            let pick = picks_of(keys, fields, parts.len(), part);
            &&& fits(parts, set_row(e, rules, of, keys, fields, n, t.row), pick)
            &&& same_part(of, picked_hit(rules, of, keys, fields, n, t, pick), part)
        }),
{
    let parts = parts_of(keys, fields, counts_values(of));
    let pick = picks_of(keys, fields, parts.len(), part);
    let whole = hit_of(rules, of, n, t);
    let picked = picked_hit(rules, of, keys, fields, n, t, pick);
    assert forall|k: int| 0 <= k < pick.len() implies is_place(
        elements(e, under(e, rules, of, #[trigger] name_at(keys, fields, k), whole)),
        pick[k],
    ) by {
        let name = name_at(keys, fields, k);
        if k < keys.len() {
            assert(of.group_by@.contains(*keys[k]));
            let i = choose|i: int| 0 <= i < of.group_by@.len() && of.group_by@[i] == *keys[k];
            assert(is_place(
                elements(e, under(e, rules, of, of.group_by@[i], whole)),
                (part.key)(of.group_by@[i].text@),
            ));
        } else {
            assert(counts_values(of));
            assert(fields_of(of).contains(*fields[k - keys.len()]));
            let i = choose|i: int|
                0 <= i < fields_of(of).len() && fields_of(of)[i] == *fields[k - keys.len()];
            assert(is_place(
                elements(e, under(e, rules, of, fields_of(of)[i], whole)),
                (part.counted)(fields_of(of)[i].text@),
            ));
        }
    }
    lemma_fits(e, rules, of, keys, fields, n, t, pick);
    lemma_key_pick(keys, of.group_by@, pick);
    assert forall|i: int| 0 <= i < of.group_by@.len() implies (picked.key)(
        (#[trigger] of.group_by@[i]).text@,
    ) == (part.key)(of.group_by@[i].text@) by {
        let j = lemma_kept_word(keys, of.group_by@, i);
        assert(key_pick(keys, pick)(keys[j].text@) == pick[j]);
    }
    if counts_values(of) {
        lemma_value_pick(keys, fields, fields_of(of), pick);
        assert forall|i: int| 0 <= i < fields_of(of).len() implies (picked.counted)(
            (#[trigger] fields_of(of)[i]).text@,
        ) == (part.counted)(fields_of(of)[i].text@) by {
            let j = lemma_kept_word(fields, fields_of(of), i);
            assert(value_pick(keys, fields, true, pick)(fields[j].text@) == pick[keys.len() + j]);
        }
    }
}

/// Two hits with the same elements have been read with the same picks.
proof fn lemma_same_picks(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    one_row: Tuple,
    other_row: Tuple,
    a: Seq<int>,
    b: Seq<int>,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        a.len() == parts_of(keys, fields, counts_values(of)).len(),
        b.len() == a.len(),
        same_part(
            of,
            picked_hit(rules, of, keys, fields, n, one_row, a),
            picked_hit(rules, of, keys, fields, n, other_row, b),
        ),
    ensures
        a == b,
{
    let x = picked_hit(rules, of, keys, fields, n, one_row, a);
    let y = picked_hit(rules, of, keys, fields, n, other_row, b);
    lemma_key_pick(keys, of.group_by@, a);
    lemma_key_pick(keys, of.group_by@, b);
    if counts_values(of) {
        lemma_value_pick(keys, fields, fields_of(of), a);
        lemma_value_pick(keys, fields, fields_of(of), b);
    }
    assert forall|k: int| 0 <= k < a.len() implies a[k] == b[k] by {
        if k < keys.len() {
            assert(of.group_by@.contains(*keys[k]));
            let i = choose|i: int| 0 <= i < of.group_by@.len() && of.group_by@[i] == *keys[k];
            assert((x.key)(of.group_by@[i].text@) == (y.key)(of.group_by@[i].text@));
            assert(key_pick(keys, a)(keys[k].text@) == a[k]);
            assert(key_pick(keys, b)(keys[k].text@) == b[k]);
        } else {
            let j = k - keys.len();
            assert(counts_values(of));
            assert(fields_of(of).contains(*fields[j]));
            let i = choose|i: int| 0 <= i < fields_of(of).len() && fields_of(of)[i] == *fields[j];
            assert((x.counted)(fields_of(of)[i].text@) == (y.counted)(fields_of(of)[i].text@));
            assert(value_pick(keys, fields, true, a)(fields[j].text@) == a[keys.len() + j]);
            assert(value_pick(keys, fields, true, b)(fields[j].text@) == b[keys.len() + j]);
        }
    }
    assert(a =~= b);
}

/// The rows of a rule with the columns set and then split are those of its hits, cut.
#[verifier::spinoff_prover]
proof fn lemma_prepares(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    rows: Table,
    out: Table,
    split: Split,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        forall|i: int| 0 <= i < rows.len() ==> happened(rules, of, n, #[trigger] rows[i]),
        is_split(
            parts_of(keys, fields, counts_values(of)),
            rows.map_values(
                |t: Tuple| Tuple { row: set_row(e, rules, of, keys, fields, n, t.row), ..t },
            ),
            out,
            split,
        ),
    ensures
        prepares(e, rules, of, n, rows, out),
{
    let parts = parts_of(keys, fields, counts_values(of));
    let set = |t: Tuple| Tuple { row: set_row(e, rules, of, keys, fields, n, t.row), ..t };
    let below = rows.map_values(set);
    assert(is_split(parts, below, out, split));
    let cut = Cut {
        parts: Seq::new(
            out.len(),
            |j: int| picked_hit(rules, of, keys, fields, n, rows[split.from[j]], split.at[j]),
        ),
        from: split.from,
    };
    assert forall|j: int| 0 <= j < out.len() implies {
        let i = #[trigger] split.from[j];
        &&& 0 <= i < rows.len()
        &&& split.at[j].len() == parts.len()
        &&& fits(parts, set_row(e, rules, of, keys, fields, n, rows[i].row), split.at[j])
        &&& out[j].behind == rows[i].behind
        &&& out[j].row == split_row(
            parts,
            set_row(e, rules, of, keys, fields, n, rows[i].row),
            split.at[j],
        )
    } by {
        let i = split.from[j];
        assert(out[j] == Tuple { row: split_row(parts, below[i].row, split.at[j]), ..below[i] });
        assert(below[i] == set(rows[i]));
    }
    assert(prepares_as(e, rules, of, rows, out, cut)) by {
        assert forall|j: int| 0 <= j < out.len() implies {
            &&& (#[trigger] out[j]).behind == rows[cut.from[j]].behind
            &&& same_fields(rows[cut.from[j]].row, out[j].row)
            &&& prepared(e, rules, of, cut.parts[j], out[j].row)
        } by {
            let i = split.from[j];
            assert(happened(rules, of, n, rows[i]));
            lemma_split_prepared(e, rules, of, keys, fields, n, rows[i], split.at[j]);
        }
    }
    let hits = hits_of(rules, of, n, rows);
    assert forall|j: int| 0 <= j < cut.parts.len() implies 0 <= cut.from[j] < hits.len() && is_part(
        e,
        rules,
        of,
        hits[cut.from[j]],
        #[trigger] cut.parts[j],
    ) by {
        let i = split.from[j];
        assert(happened(rules, of, n, rows[i]));
        assert(hits[i] == hit_of(rules, of, n, rows[i]));
        lemma_picked_part(e, rules, of, keys, fields, n, rows[i], split.at[j]);
    }
    assert forall|i: int, part: Hit|
        0 <= i < hits.len() && #[trigger] is_part(e, rules, of, hits[i], part) implies has_part(
        of,
        cut.parts,
        cut.from,
        i,
        part,
    ) by {
        assert(happened(rules, of, n, rows[i]));
        assert(hits[i] == hit_of(rules, of, n, rows[i]));
        let pick = picks_of(keys, fields, parts.len(), part);
        lemma_part_picks(e, rules, of, keys, fields, n, rows[i], part);
        assert(below[i] == set(rows[i]));
        assert(fits(parts, below[i].row, pick));
        assert(has_pick(split, i, pick));
        let j = choose|j: int|
            0 <= j < split.at.len() && split.from[j] == i && #[trigger] split.at[j] == pick;
        assert(same_part(of, cut.parts[j], part));
    }
    assert forall|j: int, k: int|
        0 <= j < k < cut.parts.len() && cut.from[j] == cut.from[k] implies !same_part(
        of,
        #[trigger] cut.parts[j],
        #[trigger] cut.parts[k],
    ) by {
        if same_part(of, cut.parts[j], cut.parts[k]) {
            let (a, b) = (split.from[j], split.from[k]);
            assert(split.at[j] != split.at[k]);
            lemma_same_picks(
                rules,
                of,
                keys,
                fields,
                n,
                rows[a],
                rows[b],
                split.at[j],
                split.at[k],
            );
        }
    }
    assert(is_cut(e, rules, of, n, rows, cut));
}

// ---- the plans ----
/// Whether a draft is that of a rule with the columns set, or as it is where there are none.
pub(in super::super) open spec fn is_set(
    from: formal::Json,
    made: formal::Json,
    set: Seq<(String, Term)>,
) -> bool {
    &&& set.len() == 0 ==> made == from
    &&& set.len() > 0 ==> is_node(made, "map"@, seq![("input"@, from), ("set"@, each_pair(set))])
}

/// A `map` that sets the columns of a rule gives its input's rows with them.
proof fn lemma_set_mapped(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    set: Seq<(String, Term)>,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        sets_right(rules, of, keys, fields, n, set),
        p matches means::Plan::Map { set: read, keep, drop, .. } && keep is None && drop.names.len()
            == 0 && drop.like.len() == 0 && read.len() == set.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] read[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                read[i].1,
            ),
    ensures
        match table(w, *p->Map_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) == Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple|
                        Tuple { row: set_row(w.env, rules, of, keys, fields, n, t.row), ..t },
                ),
            ),
        },
{
    let read = p->Map_set;
    let names = names_set(rules, of, keys, fields);
    let says = readings(w.env, rules, of, keys, fields, n);
    assert(names.len() == says.len());
    let terms = read.map_values(|s: (Text, means::Term)| s.1);
    assert forall|i: int| 0 <= i < terms.len() implies reads_row(
        w,
        #[trigger] terms[i],
        says[i],
    ) by {
        assert(right_at(rules, of, keys, fields, n, i, set[i]));
        assert(reads_term(w, set[i].1, says[i]));
        assert(says_term(set[i].1.formal(), read[i].1));
    }
    assert(reads_rows(w, terms, says));
    lemma_map_rows(w, p, at, says);
    let set_names = read.map_values(|s: (Text, means::Term)| s.0);
    assert forall|i: int| 0 <= i < set_names.len() implies #[trigger] set_names[i] == names[i] by {
        assert(read[i].0 == set[i].0@);
        assert(right_at(rules, of, keys, fields, n, i, set[i]));
    }
    assert(set_names =~= names);
    if let Ok(rows) = table(w, *p->Map_input, at.part(0)) {
        let out = rows.map_values(|t: Tuple| Tuple { row: row_with(names, says, t.row), ..t });
        assert(table(w, p, at) == Ok::<Table, Stop>(out));
        assert(out =~= rows.map_values(
            |t: Tuple| Tuple { row: set_row(w.env, rules, of, keys, fields, n, t.row), ..t },
        ));
    }
}

/// Whether one scope gives rows below that are the plan's rows before the columns are set.
spec fn set_below(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    w: World,
    q: means::Plan,
    p: means::Plan,
    at: Scope,
) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) == Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple|
                        Tuple { row: set_row(w.env, rules, of, keys, fields, n, t.row), ..t },
                ),
            ),
        }
}

/// The plan with the columns set has the rows of the one below with them.
proof fn lemma_set_plan(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    from: formal::Json,
    made: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
) -> (q: means::Plan)
    requires
        sets_right(rules, of, keys, fields, n, set),
        is_set(from, made, set),
        says_plan(made, p),
    ensures
        says_plan(from, q),
        forall|w: World, at: Scope| #[trigger] set_below(rules, of, keys, fields, n, w, q, p, at),
{
    let names = names_set(rules, of, keys, fields);
    let q = if set.len() == 0 {
        p
    } else {
        lemma_map_read(made, from, set, p);
        *p->Map_input
    };
    assert(says_plan(from, q));
    assert forall|w: World, at: Scope| #[trigger]
        set_below(rules, of, keys, fields, n, w, q, p, at) by {
        if set.len() == 0 {
            if let Ok(rows) = table(w, p, at) {
                let set_one = |t: Tuple|
                    Tuple { row: set_row(w.env, rules, of, keys, fields, n, t.row), ..t };
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] set_one(rows[i])
                    == rows[i] by {
                    let says = readings(w.env, rules, of, keys, fields, n);
                    let row = rows[i].row;
                    let cols = Seq::new(names.len(), |k: int| (names[k], values_of(says, row)[k]));
                    assert(cols.len() == 0);
                    assert(row_with(names, says, row) == over(row, cols));
                }
                assert(rows.map_values(set_one) =~= rows);
            }
            assert(table(w, q, at) == table(w, p, at));
        } else {
            lemma_set_mapped(rules, of, keys, fields, n, set, w, p, at);
            assert(table(w, q, at.part(0)) == table(w, q, at.part(0)));
        }
    }
    q
}

/// The draft that is made of a rule's: its plan with the columns, split by the keys and the counted
/// values.
pub(in super::super) proof fn lemma_given(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    from: formal::Json,
    mid: formal::Json,
    made: formal::Json,
    set: Seq<(String, Term)>,
)
    requires
        of.kind is Some,
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        sets_right(rules, of, keys, fields, n, set),
        is_set(from, mid, set),
        split_from(mid, made, parts_of(keys, fields, counts_values(of))),
    ensures
        given_right(rules, of, from, made, n),
{
    let parts = parts_of(keys, fields, counts_values(of));
    assert forall|p: means::Plan| #[trigger] says_plan(made, p) implies exists|q: means::Plan|
     #[trigger]
        says_plan(from, q) && gives_columns(rules, of, n, q, p) by {
        let m = choose|m: means::Plan| #[trigger] says_plan(mid, m) && splits(m, p, parts);
        let q = lemma_set_plan(rules, of, keys, fields, n, from, mid, set, m);
        assert forall|w: World, at: Scope|
            has_columns(rules, of, n, w, q, #[trigger] table(w, p, at)) by {
            let here = lemma_splits(w, m, p, parts, at);
            assert(set_below(rules, of, keys, fields, n, w, q, m, here));
            let set_one = |t: Tuple|
                Tuple { row: set_row(w.env, rules, of, keys, fields, n, t.row), ..t };
            let below = choose|below: Scope|
                match #[trigger] table(w, q, below) {
                    Err(stop) => table(w, m, here) == Err::<Table, Stop>(stop),
                    Ok(rows) => table(w, m, here) == Ok::<Table, Stop>(rows.map_values(set_one)),
                };
            if let Ok(rows) = table(w, q, below) {
                let out = table(w, p, at)->Ok_0;
                let split = choose|split: Split| #[trigger]
                    is_split(parts, rows.map_values(set_one), out, split);
                if forall|i: int|
                    0 <= i < rows.len() ==> happened(rules, of, n, #[trigger] rows[i]) {
                    lemma_prepares(w.env, rules, of, keys, fields, n, rows, out, split);
                }
            }
        }
        assert(says_plan(from, q) && gives_columns(rules, of, n, q, p));
    }
}

} // verus!
