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
use crate::form::Term;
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
    assert forall|i: int, name: Text| 0 <= i < parts.len() && #[trigger] sets(parts[i], name) implies {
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
                    under(rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t)),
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
        under(rules, of, name_at(keys, fields, k), hit_of(rules, of, n, t)),
    ) by {
        let name = name_at(keys, fields, k);
        lemma_name(rules, of, keys, fields, k);
        assert(names[k] == parts[k].column);
        assert(says[k] == several_read(e, under_row(rules, of, name, n)));
        lemma_under_row(rules, of, name, name, n, t);
        lemma_spread(e, under_row(rules, of, name, n)(t.row));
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
spec fn value_pick(
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    as_value: bool,
    pick: Seq<int>,
) -> spec_fn(Text) -> int {
    |name: Text|
        if as_value && exists|k: int| 0 <= k < fields.len() && (#[trigger] fields[k]).text@ == name {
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
    choose|j: int|
        0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] of[i]).text@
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
    admit();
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
    admit();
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
        forall|w: World, at: Scope|
            exists|below: Scope|
                match #[trigger] table(w, q, below) {
                    Err(stop) => #[trigger] table(w, p, at) == Err::<Table, Stop>(stop),
                    Ok(rows) => table(w, p, at) == Ok::<Table, Stop>(
                        rows.map_values(
                            |t: Tuple|
                                Tuple {
                                    row: set_row(w.env, rules, of, keys, fields, n, t.row),
                                    ..t
                                },
                        ),
                    ),
                },
{
    admit();
    p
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
     #[trigger] says_plan(from, q) && gives_columns(rules, of, n, q, p) by {
        let m = choose|m: means::Plan| #[trigger] says_plan(mid, m) && splits(m, p, parts);
        let q = lemma_set_plan(rules, of, keys, fields, n, from, mid, set, m);
        assert forall|w: World, at: Scope|
            has_columns(rules, of, n, w, q, #[trigger] table(w, p, at)) by {
            let here = lemma_splits(w, m, p, parts, at);
            assert(table(w, m, here) == table(w, m, here));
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
                if forall|i: int| 0 <= i < rows.len() ==> happened(rules, of, n, #[trigger] rows[i]) {
                    lemma_prepares(w.env, rules, of, keys, fields, n, rows, out, split);
                }
            }
        }
        assert(says_plan(from, q) && gives_columns(rules, of, n, q, p));
    }
}

} // verus!
