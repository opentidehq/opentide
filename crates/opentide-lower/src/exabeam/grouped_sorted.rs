//! What the rows of a group are sorted by, and what a row of the result shows of them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Shows, Statement};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::Holds;
#[cfg(verus_keep_ghost)]
use super::given::{lemma_same_names, row_alone};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{
    agg_places, counted_name, has_source, is_from, lemma_own_counted, made_name,
};
#[cfg(verus_keep_ghost)]
use super::grouped_made::{is_result_row, set_reads, sort_name};
#[cfg(verus_keep_ghost)]
use super::grouped_rows::gives_agg;
#[cfg(verus_keep_ghost)]
use super::grouped_runs::{is_run_of, lemma_agg_places};
#[cfg(verus_keep_ghost)]
use super::grouped_shown::*;
#[cfg(verus_keep_ghost)]
use super::grouped_told::read_of_group;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Named, field_of, field_of_event, lower, starts, unsaid_value, value_of,
};
#[cfg(verus_keep_ghost)]
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked_names};
#[cfg(verus_keep_ghost)]
use super::select_asked_told::lemma_dollar_in_any_case;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_column_there;

verus! {

// ---- What the rows are sorted by
/// Whether a column sorts by what no key has: what the rows of the group have under
/// its name, or what no page says of a field that is not handed on.
pub open spec fn is_sorted_from(q: Asked, keys: Seq<Named>, name: Seq<char>, from: Named) -> bool {
    if results::is_among(keys, field_of(q, name)) {
        read_of_group(keys, field_of(q, name), from)
    } else {
        from == (Named { unsaid: Some(lower(name)), ..field_of_event(name) })
    }
}

/// Whether a column sorts by this read of a group's rows: one that a column of the
/// result shows, or one that is set for it.
pub open spec fn is_carried(
    of: Lower<'_, '_>,
    out: Seq<(Seq<char>, Named)>,
    from: Named,
    n: nat,
    by: Named,
    set: Seq<(String, Term)>,
) -> bool {
    ||| from.unsaid is None && exists|k: int|
        0 <= k < out.len() && (#[trigger] out[k]).1.unsaid is None && out[k].1.name == from.name
            && by == (Named { name: out[k].0, holds: from.holds, unsaid: None, other: None })
    ||| by == (Named { name: sort_name(n), holds: from.holds, unsaid: None, other: None })
        && exists|p: int|
        0 <= p < set.len() && (#[trigger] set[p]).0@ == sort_name(n) && set_reads(
            of,
            set[p].1,
            from,
        )
}

/// Whether `by` is the column that the `n`th field of the `ORDER-BY`, `name`, sorts by.
pub open spec fn is_sorter(
    of: Lower<'_, '_>,
    q: Asked,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    name: Seq<char>,
    n: nat,
    by: Named,
    set: Seq<(String, Term)>,
) -> bool {
    ||| !starts(name, "$"@) && exists|c: int|
        0 <= c < counted.len() && lower(#[trigger] counted[c]) == lower(name) && by == (Named {
            name: counted[c],
            holds: Holds::Number,
            unsaid: None,
            other: None,
        })
    ||| {
        &&& !starts(name, "$"@) ==> forall|c: int|
            0 <= c < counted.len() ==> lower(#[trigger] counted[c]) != lower(name)
        &&& exists|k: int|
            0 <= k < out.len() && lower((#[trigger] out[k]).0) == lower(name) && by == (Named {
                name: out[k].0,
                holds: Holds::Unknown,
                unsaid: None,
                other: None,
            })
    }
    ||| {
        &&& !starts(name, "$"@) ==> forall|c: int|
            0 <= c < counted.len() ==> lower(#[trigger] counted[c]) != lower(name)
        &&& forall|k: int| 0 <= k < out.len() ==> lower((#[trigger] out[k]).0) != lower(name)
        &&& exists|from: Named|
            is_sorted_from(q, keys, name, from) && #[trigger] is_carried(of, out, from, n, by, set)
    }
}

/// What sorts by a column still does when more terms are set.
pub proof fn lemma_sorter_grows(
    of: Lower<'_, '_>,
    q: Asked,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    name: Seq<char>,
    n: nat,
    by: Named,
    set: Seq<(String, Term)>,
    more: Seq<(String, Term)>,
)
    requires
        is_sorter(of, q, keys, out, counted, name, n, by, set),
        set.is_prefix_of(more),
    ensures
        is_sorter(of, q, keys, out, counted, name, n, by, more),
{
    assert forall|from: Named| #[trigger] is_carried(of, out, from, n, by, set) implies is_carried(
        of,
        out,
        from,
        n,
        by,
        more,
    ) by {
        if by == (Named { name: sort_name(n), holds: from.holds, unsaid: None, other: None })
            && exists|p: int|
            0 <= p < set.len() && (#[trigger] set[p]).0@ == sort_name(n) && set_reads(
                of,
                set[p].1,
                from,
            ) {
            let p = choose|p: int|
                0 <= p < set.len() && (#[trigger] set[p]).0@ == sort_name(n) && set_reads(
                    of,
                    set[p].1,
                    from,
                );
            assert(more[p] == set[p]);
        }
    }
}

/// Whether each set term under a name of the module's own has, in the row, what it
/// reads of the row of the group.
pub open spec fn holds_sorted(
    of: Lower<'_, '_>,
    e: Env,
    set: Seq<(String, Term)>,
    base: int,
    grouped: Record,
    after: Record,
) -> bool {
    forall|p: int, from: Named|
        base <= p < set.len() && #[trigger] set_reads(of, set[p].1, from) ==> as_map(
            after,
        ).contains_key(set[p].0@) && one(as_map(after)[set[p].0@]) == value_of(
            row_alone(e, grouped),
            from,
        )
}

/// What `results` says of the value that a row is sorted by, for one field.
pub open spec fn sorted_as(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    name: Seq<char>,
    v: Value,
) -> bool {
    let values = shown_values(e, q, keys, columns, key, said);
    let field = field_of(q, name);
    &&& forall|i: int| #[trigger] results::has_name(q, columns, i, name) ==> v == values[i]
    &&& (forall|i: int| !#[trigger] results::has_name(q, columns, i, name))
        ==> if results::is_among(keys, field) {
        exists|j: int|
            0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(field.name) && v
                == key[j]
    } else {
        v == one(unsaid_value(e, lower(name), grouped))
    }
}

/// Sorted by the name of a function of rows, a row is sorted by what it says.
pub(super) proof fn lemma_sorted_counted(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    name: Seq<char>,
    c: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        forall|m: int| 0 <= m < said.len() ==> one(#[trigger] said[m]) == said[m],
        said.len() == counted.len(),
        0 <= c < counted.len(),
        lower(counted[c]) == lower(name),
        !starts(name, "$"@),
    ensures
        sorted_as(
            e,
            q,
            keys,
            columns,
            key,
            said,
            grouped,
            name,
            value_of(
                row_alone(e, after),
                Named { name: counted[c], holds: Holds::Number, unsaid: None, other: None },
            ),
        ),
{
    let places = agg_places(columns, columns.len() as int);
    let names = results::names_of(q, columns);
    let values = shown_values(e, q, keys, columns, key, said);
    let v = value_of(
        row_alone(e, after),
        Named { name: counted[c], holds: Holds::Number, unsaid: None, other: None },
    );
    lemma_function_column(e, q, keys, columns, out, counted, key, said, c);
    let place = places[c];
    lemma_agg_places(columns, columns.len() as int);
    assert(counted[c] == counted_name(q, keys, columns, place));
    if results::name_of(q, columns, place) is None {
        lemma_own_counted(q, keys, columns, place);
        lemma_dollar_in_any_case(counted[c], name);
    }
    lemma_counted_plain(q, keys, columns, place);
    assert(as_map(after).contains_key(counted[c]));
    lemma_column_there(after, counted[c]);
    assert(one(said[c]) == said[c]);
    assert(v == said[c]);
    assert forall|i: int| #[trigger] results::has_name(q, columns, i, name) implies v
        == values[i] by {
        assert(results::name_of(q, columns, i) is Some);
        lemma_counted_plain(q, keys, columns, i);
        if i != place {
            lemma_one_name(q, keys, columns, out, counted, i, place);
        }
    }
    assert(results::has_name(q, columns, place, name)) by {
        if results::is_again(names, place) {
            let j = choose|j: int|
                0 <= j < place && ((#[trigger] names[j]) matches Some(a)
                    && names[place] matches Some(b) && lower(a) == lower(b));
            assert(names[j] == results::name_of(q, columns, j));
            lemma_counted_plain(q, keys, columns, j);
            lemma_one_name(q, keys, columns, out, counted, j, place);
        }
    }
}

/// Sorted by the name of a column that shows a key, a row is sorted by what it shows.
pub(super) proof fn lemma_sorted_shown(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    name: Seq<char>,
    k: int,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        0 <= k < out.len(),
        lower(out[k].0) == lower(name),
    ensures
        sorted_as(
            e,
            q,
            keys,
            columns,
            key,
            said,
            grouped,
            name,
            value_of(
                row_alone(e, after),
                Named { name: out[k].0, holds: Holds::Unknown, unsaid: None, other: None },
            ),
        ),
{
    let names = results::names_of(q, columns);
    let values = shown_values(e, q, keys, columns, key, said);
    let v = value_of(
        row_alone(e, after),
        Named { name: out[k].0, holds: Holds::Unknown, unsaid: None, other: None },
    );
    assert(has_source(q, keys, columns, columns.len() as int, out[k].0, out[k].1));
    let c = choose|c: int|
        c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[k].0, out[k].1);
    lemma_named(q, keys, columns, out, counted, c);
    lemma_key_column(e, q, keys, columns, out, counted, key, said, grouped, after, k);
    assert(as_map(after).contains_key(out[k].0));
    lemma_column_there(after, out[k].0);
    assert(v == values[c]);
    assert forall|i: int| #[trigger] results::has_name(q, columns, i, name) implies v
        == values[i] by {
        lemma_named(q, keys, columns, out, counted, i);
        if i != c {
            lemma_one_name(q, keys, columns, out, counted, i, c);
        }
        if i < c {
            assert(!(columns[i].shows is Aggregate));
            assert(lower(made_name(q, columns, i)) != lower(out[k].0));
        }
        if c < i {
            assert(names[c] == Some(made_name(q, columns, c)));
            assert(names[i] == Some(made_name(q, columns, i)));
            assert(results::is_again(names, i));
        }
    }
    assert(results::has_name(q, columns, c, name)) by {
        if results::is_again(names, c) {
            let j = choose|j: int|
                0 <= j < c && ((#[trigger] names[j]) matches Some(a) && names[c] matches Some(b)
                    && lower(a) == lower(b));
            lemma_named(q, keys, columns, out, counted, j);
            lemma_one_name(q, keys, columns, out, counted, j, c);
            assert(!(columns[j].shows is Aggregate));
            assert(lower(made_name(q, columns, j)) != lower(out[k].0));
        }
    }
}

/// No column of the result has a name that neither a function of rows nor a column
/// that shows a key has.
pub(super) proof fn lemma_no_column(
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    name: Seq<char>,
)
    requires
        is_shape(q, keys, columns, out, counted),
        !starts(name, "$"@) ==> forall|c: int|
            0 <= c < counted.len() ==> lower(#[trigger] counted[c]) != lower(name),
        forall|k: int| 0 <= k < out.len() ==> lower((#[trigger] out[k]).0) != lower(name),
    ensures
        forall|i: int| !#[trigger] results::has_name(q, columns, i, name),
{
    let places = agg_places(columns, columns.len() as int);
    lemma_agg_places(columns, columns.len() as int);
    assert forall|i: int| !#[trigger] results::has_name(q, columns, i, name) by {
        if results::has_name(q, columns, i, name) {
            assert(results::name_of(q, columns, i) is Some);
            lemma_counted_plain(q, keys, columns, i);
            if starts(name, "$"@) {
                lemma_dollar_in_any_case(name, made_name(q, columns, i));
            }
            if columns[i].shows is Aggregate {
                let m = choose|m: int| 0 <= m < places.len() && #[trigger] places[m] == i;
                lemma_function_column(e, q, keys, columns, out, counted, key, said, m);
                assert(lower(counted[m]) != lower(name));
            } else {
                let m = choose|m: int|
                    0 <= m < out.len() && lower((#[trigger] out[m]).0) == lower(
                        made_name(q, columns, i),
                    );
                assert(lower(out[m].0) != lower(name));
            }
        }
    }
}

/// A column that is carried for the order has what the read it stands for gives of the
/// row of the group.
pub(super) proof fn lemma_carried_value(
    of: Lower<'_, '_>,
    e: Env,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    from: Named,
    n: nat,
    by: Named,
)
    requires
        is_result_row(e, out, counted, said, grouped, after),
        holds_sorted(of, e, set, base.len() as int, grouped, after),
        is_carried(of, out, from, n, by, set),
        base.len() <= set.len(),
        forall|p: int| 0 <= p < base.len() ==> (#[trigger] set[p]).0@ != sort_name(n),
        from.unsaid is None ==> from.other is None,
        forall|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).1.unsaid is None ==> out[k].1.other is None,
    ensures
        value_of(row_alone(e, after), by) == value_of(row_alone(e, grouped), from),
{
    if from.unsaid is None && exists|k: int|
        0 <= k < out.len() && (#[trigger] out[k]).1.unsaid is None && out[k].1.name == from.name
            && by == (Named { name: out[k].0, holds: from.holds, unsaid: None, other: None }) {
        let k = choose|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).1.unsaid is None && out[k].1.name == from.name
                && by == (Named { name: out[k].0, holds: from.holds, unsaid: None, other: None });
        assert(as_map(after).contains_key(out[k].0));
        lemma_column_there(after, out[k].0);
        assert(value_of(row_alone(e, grouped), out[k].1) == value_of(row_alone(e, grouped), from));
    } else {
        let p = choose|p: int|
            0 <= p < set.len() && (#[trigger] set[p]).0@ == sort_name(n) && set_reads(
                of,
                set[p].1,
                from,
            );
        assert(p >= base.len());
        assert(set_reads(of, set[p].1, from));
        lemma_column_there(after, set[p].0@);
    }
}

/// Sorted by a name that no column of the result has, a row is sorted by what
/// `results` says of the field.
pub(super) proof fn lemma_sorted_beside(
    of: Lower<'_, '_>,
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    name: Seq<char>,
    n: nat,
    by: Named,
    from: Named,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        !starts(name, "$"@) ==> forall|c: int|
            0 <= c < counted.len() ==> lower(#[trigger] counted[c]) != lower(name),
        forall|k: int| 0 <= k < out.len() ==> lower((#[trigger] out[k]).0) != lower(name),
        is_sorted_from(q, keys, name, from),
        is_carried(of, out, from, n, by, set),
        holds_sorted(of, e, set, base.len() as int, grouped, after),
        base.len() <= set.len(),
        forall|p: int| 0 <= p < base.len() ==> (#[trigger] set[p]).0@ != sort_name(n),
    ensures
        sorted_as(e, q, keys, columns, key, said, grouped, name, value_of(row_alone(e, after), by)),
{
    let v = value_of(row_alone(e, after), by);
    let field = field_of(q, name);
    lemma_no_column(e, q, keys, columns, out, counted, key, said, name);
    assert forall|k: int|
        0 <= k < out.len() && (
        #[trigger] out[k]).1.unsaid is None implies out[k].1.other is None by {
        assert(has_source(q, keys, columns, columns.len() as int, out[k].0, out[k].1));
    }
    lemma_carried_value(of, e, out, counted, said, grouped, after, base, set, from, n, by);
    assert(v == value_of(row_alone(e, grouped), from));
    if results::is_among(keys, field) {
        let j = choose|j: int|
            0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(field.name) && from
                == (Named { name: keys[j].name, holds: field.holds, unsaid: None, other: None });
        lemma_key_value(e, keys, key, grouped, field, j);
        assert(from == read_as(keys[j].name, field.holds));
        assert(v == key[j]);
    } else {
        assert(v == one(unsaid_value(e, lower(name), grouped)));
    }
}

/// What a row of the result is sorted by is what `results` says.
pub(super) proof fn lemma_sorted(
    of: Lower<'_, '_>,
    e: Env,
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    key: Seq<Value>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    name: Seq<char>,
    n: nat,
    by: Named,
)
    requires
        is_shape(q, keys, columns, out, counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_key(keys, key, grouped),
        forall|m: int| 0 <= m < said.len() ==> one(#[trigger] said[m]) == said[m],
        said.len() == counted.len(),
        is_sorter(of, q, keys, out, counted, name, n, by, set),
        holds_sorted(of, e, set, base.len() as int, grouped, after),
        base.len() <= set.len(),
        forall|p: int| 0 <= p < base.len() ==> (#[trigger] set[p]).0@ != sort_name(n),
    ensures
        sorted_as(e, q, keys, columns, key, said, grouped, name, value_of(row_alone(e, after), by)),
{
    assert forall|k: int| 0 <= k < out.len() && starts(name, "$"@) implies lower(
        (#[trigger] out[k]).0,
    ) != lower(name) by {
        assert(has_source(q, keys, columns, columns.len() as int, out[k].0, out[k].1));
        let c = choose|c: int|
            c < columns.len() && #[trigger] is_from(q, keys, columns, c, out[k].0, out[k].1);
        assert(results::name_of(q, columns, c) is Some);
        lemma_counted_plain(q, keys, columns, c);
        if lower(out[k].0) == lower(name) {
            lemma_dollar_in_any_case(name, out[k].0);
        }
    }
    if !starts(name, "$"@) && exists|c: int|
        0 <= c < counted.len() && lower(#[trigger] counted[c]) == lower(name) && by == (Named {
            name: counted[c],
            holds: Holds::Number,
            unsaid: None,
            other: None,
        }) {
        let c = choose|c: int|
            0 <= c < counted.len() && lower(#[trigger] counted[c]) == lower(name) && by == (Named {
                name: counted[c],
                holds: Holds::Number,
                unsaid: None,
                other: None,
            });
        lemma_sorted_counted(e, q, keys, columns, out, counted, key, said, grouped, after, name, c);
    } else if exists|k: int|
        0 <= k < out.len() && lower((#[trigger] out[k]).0) == lower(name) && by == (Named {
            name: out[k].0,
            holds: Holds::Unknown,
            unsaid: None,
            other: None,
        }) {
        let k = choose|k: int|
            0 <= k < out.len() && lower((#[trigger] out[k]).0) == lower(name) && by == (Named {
                name: out[k].0,
                holds: Holds::Unknown,
                unsaid: None,
                other: None,
            });
        lemma_sorted_shown(e, q, keys, columns, out, counted, key, said, grouped, after, name, k);
    } else {
        let from = choose|from: Named|
            is_sorted_from(q, keys, name, from) && #[trigger] is_carried(of, out, from, n, by, set);
        lemma_sorted_beside(
            of,
            e,
            q,
            keys,
            columns,
            out,
            counted,
            key,
            said,
            grouped,
            after,
            base,
            set,
            name,
            n,
            by,
            from,
        );
    }
}

/// Each column has, in the row of a group, what `results` says that it shows.
pub(super) proof fn lemma_shows_group(
    s: Setting,
    k: Known,
    once: bool,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    group: opentide_semantics::keys::Group,
    said: Seq<Value>,
    shown: Seq<Value>,
    grouped: Record,
)
    requires
        is_shape(asked_names(k), keys, columns, out, counted),
        is_run_of(s, k, once, columns, keys, counted, before, group, said, shown, grouped),
        holds_key(keys, shown, grouped),
    ensures
        forall|i: int|
            0 <= i < columns.len() ==> results::is_shown_of_group(
                s,
                k,
                #[trigger] columns[i],
                before,
                keys,
                group.values,
                group.rows,
                shown_values(s.env, asked_names(k), keys, columns, shown, said)[i],
            ),
{
    let q0 = results::asked(s, k, Seq::empty());
    let q = asked_names(k);
    let key = group.values;
    let members = group.rows;
    let values = shown_values(s.env, q, keys, columns, shown, said);
    let places = agg_places(columns, columns.len() as int);
    lemma_same_names(q0, q, columns);
    lemma_agg_places(columns, columns.len() as int);
    assert forall|i: int| 0 <= i < columns.len() implies results::is_shown_of_group(
        s,
        k,
        #[trigger] columns[i],
        before,
        keys,
        key,
        members,
        values[i],
    ) by {
        lemma_named(q, keys, columns, out, counted, i);
        match columns[i].shows {
            Shows::Aggregate(..) => {
                let n = choose|n: int| 0 <= n < places.len() && #[trigger] places[n] == i;
                lemma_function_column(s.env, q, keys, columns, out, counted, shown, said, n);
                assert(gives_agg(s, k, columns[places[n]], before, members, said[n]));
            },
            _ => {
                let read = results::read_by(q, columns[i]);
                assert(!(columns[i].shows is Star));
                assert(results::is_among(keys, read));
                if columns[i].shows is Extract {
                    assert(results::is_made(columns[i]));
                }
                let j = choose|j: int|
                    0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(read.name);
                lemma_key_value(s.env, keys, shown, grouped, read, j);
                assert(results::is_shown_key(s, k, before, members, keys, j, key[j], shown[j]));
            },
        }
    }
}

/// The row that is made of the row of a group is what `results` says of that group.
pub proof fn lemma_made_of_group(
    of: Lower<'_, '_>,
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    group: opentide_semantics::keys::Group,
    said: Seq<Value>,
    shown: Seq<Value>,
    grouped: Record,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    by: Seq<Named>,
    after: Row,
)
    requires
        is_shape(asked_names(k), keys, columns, out, counted),
        is_run_of(
            s,
            k,
            statement.group is None,
            columns,
            keys,
            counted,
            before,
            group,
            said,
            shown,
            grouped,
        ),
        holds_key(keys, shown, grouped),
        is_result_row(s.env, out, counted, said, grouped, after.row),
        holds_sorted(of, s.env, set, base.len() as int, grouped, after.row),
        base.len() <= set.len(),
        forall|p: int, n: nat|
            0 <= p < base.len() ==> (#[trigger] set[p]).0@ != #[trigger] sort_name(n),
        by.len() == results::order_fields(statement).len(),
        forall|n: int|
            0 <= n < by.len() ==> is_sorter(
                of,
                asked_names(k),
                keys,
                out,
                counted,
                results::order_fields(statement)[n].0@,
                n as nat,
                #[trigger] by[n],
                set,
            ),
        after.place == super::given::place_of(s.env, by, after.row),
    ensures
        results::is_made_of_group(s, k, statement, columns, before, keys, group.values, after),
{
    let q0 = results::asked(s, k, Seq::empty());
    let q = asked_names(k);
    let fields = results::order_fields(statement);
    let key = group.values;
    let members = group.rows;
    let values = shown_values(s.env, q, keys, columns, shown, said);
    lemma_same_names(q0, q, columns);
    assert(said.len() == counted.len());
    assert(forall|n: int| 0 <= n < said.len() ==> one(#[trigger] said[n]) == said[n]);
    lemma_shows_group(
        s,
        k,
        statement.group is None,
        columns,
        before,
        keys,
        out,
        counted,
        group,
        said,
        shown,
        grouped,
    );
    lemma_has_only(s.env, q, keys, columns, out, counted, shown, said, grouped, after.row);
    super::grouped_shown::lemma_has_nameless(
        s.env,
        q,
        keys,
        columns,
        out,
        counted,
        shown,
        said,
        grouped,
        after.row,
    );
    assert(results::has_key(s, k, before, members, keys, key, grouped)) by {
        assert forall|j: int| 0 <= j < keys.len() implies results::is_shown_key(
            s,
            k,
            before,
            members,
            keys,
            j,
            key[j],
            one(column(Value::Map(grouped), (#[trigger] keys[j]).name)),
        ) by {
            lemma_column_there(grouped, keys[j].name);
            assert(results::is_shown_key(s, k, before, members, keys, j, key[j], shown[j]));
        }
    }
    assert(results::names_of(q0, columns) == results::names_of(q, columns));
    assert forall|n: int| 0 <= n < fields.len() implies results::is_sorted_by(
        q0,
        columns,
        values,
        (#[trigger] fields[n]).0@,
        |field: Named, v: Value|
            if results::is_among(keys, field) {
                results::key_value(s, k, before, members, keys, key, field, v)
            } else {
                results::not_handed_on(s, k, before, members, keys, key, fields[n].0@, v)
            },
        after.place[n],
    ) by {
        let name = fields[n].0@;
        assert(after.place[n] == value_of(row_alone(s.env, after.row), by[n]));
        assert forall|p: int| 0 <= p < base.len() implies (#[trigger] set[p]).0@ != sort_name(
            n as nat,
        ) by {}
        lemma_sorted(
            of,
            s.env,
            q,
            keys,
            columns,
            out,
            counted,
            shown,
            said,
            grouped,
            after.row,
            base,
            set,
            name,
            n as nat,
            by[n],
        );
        assert(field_of(q0, name) == field_of(q, name));
        let v = after.place[n];
        assert(sorted_as(s.env, q, keys, columns, shown, said, grouped, name, v));
        let field = field_of(q, name);
        assert((forall|i: int| !#[trigger] results::has_name(q, columns, i, name))
            && results::is_among(keys, field) ==> results::key_value(
            s,
            k,
            before,
            members,
            keys,
            key,
            field,
            v,
        )) by {
            if (forall|i: int| !#[trigger] results::has_name(q, columns, i, name))
                && results::is_among(keys, field) {
                let j = choose|j: int|
                    0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(field.name)
                        && v == shown[j];
                assert(results::is_shown_key(s, k, before, members, keys, j, key[j], shown[j]));
            }
        }
        assert(results::names_of(q0, columns) == results::names_of(q, columns));
        assert forall|i: int| #[trigger] results::has_name(q0, columns, i, name) implies v
            == values[i] by {
            assert(results::name_of(q0, columns, i) == results::name_of(q, columns, i));
            assert(results::has_name(q, columns, i, name));
        }
        if forall|i: int| !#[trigger] results::has_name(q0, columns, i, name) {
            assert forall|i: int| !#[trigger] results::has_name(q, columns, i, name) by {
                if 0 <= i < columns.len() {
                    assert(results::name_of(q0, columns, i) == results::name_of(q, columns, i));
                    assert(!results::has_name(q0, columns, i, name));
                }
            }
        }
    }
    assert(values.len() == columns.len() && members.len() == members.len());
}

} // verus!
