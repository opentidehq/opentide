//! What a query asks of the columns of a result, and what it is sorted by.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Statement};
use opentide_semantics::env::{Scope, Table, Tuple, as_map};
use opentide_semantics::json::{self as formal};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::{ascii_lower, decimal};
use opentide_semantics::value::{Record, Text, Value, below, column, in_order, one, over};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::column::Shown;
use super::column::{Column, names_of};
use super::extracted_told::{lemma_each_set, lemma_fits_there, lemma_gives_there, lemma_reads_map};
use super::given::{
    How, May, all_in_order, given, is_below, is_read, knows, lemma_given_boxed,
    lemma_given_dressed, lemma_given_step, lemma_given_wider, lemma_part_is_below,
    lemma_same_names, lowers, place_of, row_alone, rows_of, setting, sorts, steps, then,
};
use super::meaning::{self, Asked, Named, field_of, value_of};
use super::names_told::{asked_of, lemma_asked};
use super::place::Lower;
use super::results::{self, Known, Row, Setting, asked, asked_names};
use super::select::{
    Listed, apart, column_want, is_set, keeps, listed_from, listed_name, name_among, projected,
    read_want, shown_value,
};
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Term};
use crate::made::nodes::{is_node, lemma_box_says, lemma_map_says, pairs_say};
use crate::made::{each, each_pair, lemma_there, pair, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_keys, lemma_less_map, lemma_less_over, lemma_over_in_order,
    lemma_over_map, lemma_staying_less, less, not_listed,
};
use crate::told::rows::{lemma_map_tells, set_on, within};
use crate::told::{gives, worth};
use crate::words::{BoxRows, OnFailure};

use super::select_each_told::*;
use super::select_node_told::*;
use super::select_rows_told::*;
use super::select_sort_told::*;
use super::select_told::*;

verus! {

// ---- The rows of a `SELECT`
/// Where no column has a name as the module's own, each is listed under its own name,
/// and one that no page names under one of the module's.
pub proof fn lemma_names_plain(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        !results::has_own_name(asked_names(k), columns),
    ensures
        plain_names(out),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(
                asked_names(k),
                columns,
                #[trigger] src[p],
            ),
{
    assert forall|p: int| 0 <= p < out.len() implies out[p].name@ == listed_name(
        asked_names(k),
        columns,
        #[trigger] src[p],
    ) by {
        let i = src[p];
        assert(0 <= i < columns.len());
        assert(listed_as(of, columns, i, out[p]));
    }
    assert forall|p: int| 0 <= p < src.len() implies 0 <= #[trigger] src[p] < columns.len() by {}
    lemma_listed_plain(asked_names(k), columns, out, src);
}

/// Columns that are listed so have a name of the module's own only where no page names
/// them.
proof fn lemma_listed_plain(q: Asked, columns: Seq<Selected>, out: Seq<Listed>, src: Seq<int>)
    requires
        !results::has_own_name(q, columns),
        src.len() == out.len(),
        forall|p: int| 0 <= p < src.len() ==> 0 <= #[trigger] src[p] < columns.len(),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
    ensures
        plain_names(out),
{
    assert forall|p: int|
        0 <= p < out.len() && meaning::starts(
            (#[trigger] out[p]).name@,
            "$"@,
        ) implies meaning::starts(out[p].name@, "$f"@) by {
        let i = src[p];
        assert(out[p].name@ == listed_name(q, columns, i));
        match results::name_of(q, columns, i) {
            Some(name) => {},
            None => {
                lemma_own_f(i as nat);
            },
        }
    }
}

/// A name of the module's own for a column begins with `$f`.
pub proof fn lemma_own_f(n: nat)
    ensures
        meaning::starts(seq!['$', 'f'] + decimal(n), "$f"@),
        meaning::starts(seq!['$', 'f'] + decimal(n), "$"@),
        results::hidden(seq!['$', 'f'] + decimal(n)),
{
    reveal_strlit("$");
    reveal_strlit("$f");
    let name = seq!['$', 'f'] + decimal(n);
    assert(name.take(2) =~= "$f"@);
    assert(name.take(1) =~= "$"@);
    lemma_starts_hidden(name);
}

/// Names that are one in any case begin with `$` or neither does.
pub proof fn lemma_dollar_in_any_case(a: Text, b: Text)
    requires
        meaning::lower(a) == meaning::lower(b),
        meaning::starts(a, "$"@),
    ensures
        meaning::starts(b, "$"@),
{
    reveal_strlit("$");
    assert(a.take(1)[0] == a[0]);
    assert(meaning::lower(a).len() == a.len());
    assert(meaning::lower(b).len() == b.len());
    assert(meaning::lower(a)[0] == ascii_lower(a[0]));
    assert(meaning::lower(b)[0] == ascii_lower(b[0]));
    assert(b[0] == '$');
    assert(b.take(1) =~= "$"@);
}

/// What a column of a `SELECT` shows is what the column that is listed for it has.
pub proof fn lemma_listed_value(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    q: Asked,
    listed: Listed,
    i: int,
)
    requires
        0 <= i < columns.len(),
        listed_as(of, columns, i, listed),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.shown == names_of(of.shown.names@),
        q.closed == of.shown.closed,
        q.before == super::column::before_of(of.shown.before),
        true,
        !(columns[i].shows is Star),
        !(columns[i].shows is Aggregate),
        results::name_of(q, columns, i) is Some,
    ensures
        results::name_of(q, columns, i) == Some(listed.name@),
        results::value_shown(q, columns, i) == shown_value(
            q,
            listed,
            results::shows_all(columns) && columns[i].alias is Some,
        ),
{
    lemma_same_names(asked_names(k), q, columns);
    assert(listed.name@ == listed_name(asked_names(k), columns, i));
    assert(results::name_of(q, columns, i) == Some(listed.name@));
    assert(listed_from(q, columns, i, listed.name@) == listed.from.means());
    match (columns[i].shows, columns[i].alias) {
        (Shows::Field(written), Some(alias)) => {},
        (Shows::Field(written), None) => {},
        (_, Some(alias)) => {},
        (_, None) => {},
    }
}

/// A column of the result that no earlier one has the name of is listed.
#[verifier::spinoff_prover]
pub proof fn lemma_first_listed(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    i: int,
) -> (p: int)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        0 <= i < columns.len(),
        !(columns[i].shows is Star),
        results::name_of(q, columns, i) is Some,
        !results::is_again(results::names_of(q, columns), i),
        !results::has_own_name(q, columns),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
    ensures
        0 <= p < out.len(),
        src[p] == i,
        results::name_of(q, columns, i) == Some(out[p].name@),
{
    hide(results::name_of);
    hide(read);
    let names = results::names_of(q, columns);
    let written = name_at(of, columns, i);
    assert(results::name_of(q, columns, i) == Some(written)) by {
        reveal(results::name_of);
        lemma_asked(*of.shown);
        lemma_same_names(asked_of(*of.shown), q, columns);
    }
    let p = lemma_covering(of, columns, out, aliased, src, i);
    assert(src.len() == out.len() && 0 <= src[p]) by {
        reveal(read);
    }
    assert(names[i] == results::name_of(q, columns, i));
    if results::name_of(q, columns, src[p]) is None {
        lemma_own_f(src[p] as nat);
        lemma_dollar_in_any_case(out[p].name@, written);
        assert(results::name_of(q, columns, i) matches Some(name) && meaning::starts(name, "$"@));
        assert(false);
    }
    if src[p] < i {
        assert(names[src[p]] == results::name_of(q, columns, src[p]));
        assert(results::is_again(names, i));
    }
    p
}

/// What a query can say of the rows that are read is what the lowering knows.
pub proof fn lemma_asked_by(of: Lower<'_, '_>, k: Known, q: Asked)
    requires
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
    ensures
        q.shown == names_of(of.shown.names@),
        q.closed == of.shown.closed,
        q.before == super::column::before_of(of.shown.before),
{
}

/// A column that is read sorts by the value that the field had.
pub proof fn lemma_place_carried(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    q: Asked,
    row: Record,
    from: Named,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    after: Record,
)
    requires
        carries(of, out, from, by, set, wants),
        q.row == row,
        forall|k: int| 0 <= k < out.len() ==> !#[trigger] beside[k],
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        forall|k: int|
            0 <= k < out.len() ==> results::has(
                after,
                (#[trigger] out[k]).name@,
                shown_value(q, out[k], beside[k]),
            ),
    ensures
        value_of(row_alone(q.env, after), by) == value_of(q, from),
{
    if from.unsaid is None && from.other is None && exists|k: int|
        0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None && out[k].from.other is None
            && out[k].from.name@ == from.name && by == (Named {
            name: out[k].name@,
            holds: from.holds,
            unsaid: None,
            other: None,
        }) {
        let k = choose|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None
                && out[k].from.other is None && out[k].from.name@ == from.name && by == (Named {
                name: out[k].name@,
                holds: from.holds,
                unsaid: None,
                other: None,
            });
        assert(!beside[k]);
        assert(shown_value(q, out[k], beside[k]) == value_of(q, out[k].from.means()));
    } else {
        let p = choose|p: int|
            0 <= p < set.len() && (#[trigger] set[p]).0@ == by.name && wants[p] == read_want(from);
        assert(results::has(after, set[p].0@, (wants[p])(q)));
    }
}

/// Each column that is listed has its value in the row.
pub proof fn lemma_columns_there(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Option<Seq<Text>>,
    q: Asked,
    row: Record,
    after: Record,
)
    requires
        apart(out),
        plain_names(out),
        projected(of, out, beside, out.len() as int, set0, first, kept),
        sorting(of, out, set0, first, n, set, wants),
        keep matches Some(names) ==> names == kept.map_values(|s: String| s@),
        q.shown == names_of(of.shown.names@),
        q.closed == of.shown.closed,
        q.before == super::column::before_of(of.shown.before),
        q.row == row,
        in_order(row),
        mapped_row(row, keep, set, wants, q, after),
    ensures
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], beside[m]),
            ),
{
    lemma_row_has(row, keep, set, wants, q, after);
    assert forall|m: int| 0 <= m < out.len() implies results::has(
        after,
        (#[trigger] out[m]).name@,
        shown_value(q, out[m], beside[m]),
    ) by {
        let name = out[m].name@;
        if exists|p: int| 0 <= p < set0.len() && (#[trigger] set0[p]).0@ == name {
            let p = choose|p: int| 0 <= p < set0.len() && (#[trigger] set0[p]).0@ == name;
            lemma_first_wanted(of, out, beside, set0, first, kept, p, m);
            assert(set[p] == set0[p]);
            assert(wants[p] == first[p]);
            assert(results::has(after, set[p].0@, (wants[p])(q)));
        } else {
            assert(keeps(of, out[m], beside[m]) && exists|j: int|
                0 <= j < kept.len() && (#[trigger] kept[j])@ == name);
            assert forall|p: int| 0 <= p < set.len() implies (#[trigger] set[p]).0@ != name by {
                if p < set0.len() {
                    assert(set[p] == set0[p]);
                } else {
                    assert(is_sort_name(set[p].0@, n));
                    lemma_sort_is_own(set[p].0@, n);
                    if set[p].0@ == name {
                        let m = choose|m: nat|
                            m < n && set[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
                        reveal_strlit("$f");
                        assert(meaning::starts(name, "$f"@));
                        assert(name.take(2)[1] == name[1]);
                    }
                }
            }
            if let Some(listed) = keep {
                let j = choose|j: int| 0 <= j < kept.len() && (#[trigger] kept[j])@ == name;
                assert(listed[j] == name);
                assert(listed.contains(name));
            }
            assert(results::same_at(after, row, name));
            lemma_plain_column(row, name);
            lemma_plain_column(after, name);
            lemma_stays(of, out[m], beside[m], q);
        }
    }
}

/// A name of the module's own begins with `$`.
pub proof fn lemma_sort_is_own(name: Text, n: int)
    requires
        is_sort_name(name, n),
    ensures
        meaning::starts(name, "$"@),
{
    reveal_strlit("$");
    let m = choose|m: nat| m < n && name == seq!['$', 's'] + #[trigger] decimal(m);
    assert(name.take(1) =~= "$"@);
}

/// What is wanted under the name of a column is what the column has.
pub proof fn lemma_first_wanted(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    kept: Seq<String>,
    p: int,
    m: int,
)
    requires
        apart(out),
        projected(of, out, beside, out.len() as int, set0, first, kept),
        0 <= p < set0.len(),
        0 <= m < out.len(),
        set0[p].0@ == out[m].name@,
    ensures
        first[p] == column_want(out[m], beside[m]),
{
    assert(is_set(of, set0[p].1, first[p]));
    let n = choose|n: int|
        0 <= n < out.len() && set0[p].0@ == (#[trigger] out[n]).name@ && first[p] == column_want(
            out[n],
            beside[n],
        );
    assert(meaning::lower(out[n].name@) == meaning::lower(out[m].name@));
}

/// The values of the columns of a row of the result: those that the statement shows,
/// and, for `*` with a name, what the row has there.
pub open spec fn shown_values(q: Asked, columns: Seq<Selected>, after: Record) -> Seq<Value> {
    Seq::new(
        columns.len(),
        |i: int|
            if columns[i].shows is Star {
                one(column(Value::Map(after), columns[i].alias->0@))
            } else {
                results::value_shown(q, columns, i)
            },
    )
}

/// Whether a query is asked of the columns that are listed so: their names, and their
/// values.
pub open spec fn tells_of(
    q: Asked,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    src: Seq<int>,
    beside: Seq<bool>,
) -> bool {
    forall|p: int|
        0 <= p < out.len() ==> {
            &&& out[p].name@ == listed_name(q, columns, #[trigger] src[p])
            &&& results::name_of(q, columns, src[p]) is Some ==> results::value_shown(
                q,
                columns,
                src[p],
            ) == shown_value(q, out[p], beside[p])
        }
}

/// A row with the value of each column listed has every column of the statement.
#[verifier::spinoff_prover]
pub proof fn lemma_has_all(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    beside: Seq<bool>,
    q: Asked,
    after: Record,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::has_own_name(q, columns),
        tells_of(q, columns, out, src, beside),
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], beside[m]),
            ),
    ensures
        results::has_all(after, results::names_of(q, columns), shown_values(q, columns, after)),
{
    let names = results::names_of(q, columns);
    let values = shown_values(q, columns, after);
    assert forall|i: int| 0 <= i < names.len() && !results::is_again(names, i) implies ((
    #[trigger] names[i]) matches Some(name) ==> results::has(after, name, values[i])) by {
        assert(names[i] == results::name_of(q, columns, i));
        if names[i] is Some && !(columns[i].shows is Star) {
            let p = lemma_first_listed(of, k, columns, out, aliased, src, q, i);
            assert(results::has(after, out[p].name@, shown_value(q, out[p], beside[p])));
            assert(results::value_shown(q, columns, src[p]) == shown_value(q, out[p], beside[p]));
        }
    }
}

/// A listed column that the statement names is the first column of its name.
#[verifier::spinoff_prover]
pub proof fn lemma_listed_named(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    m: int,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::has_own_name(q, columns),
        !results::clash(q, columns),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
        0 <= m < out.len(),
    ensures
        results::hidden(out[m].name@) || results::is_named(
            results::names_of(q, columns),
            out[m].name@,
        ),
{
    let i = src[m];
    let names = results::names_of(q, columns);
    assert(0 <= i < columns.len()) by {
        assert(out.len() == src.len());
    }
    assert(names[i] == results::name_of(q, columns, i));
    assert(out[m].name@ == listed_name(q, columns, i));
    if names[i] is None {
        lemma_own_f(i as nat);
    } else {
        if results::is_again(names, i) {
            lemma_listed_first(of, k, columns, out, aliased, src, q, m);
        }
    }
}

/// Each column but `*` has a listed one of its name, no later than it.
proof fn lemma_covering(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    j: int,
) -> (p: int)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        0 <= j < columns.len(),
        !(columns[j].shows is Star),
    ensures
        0 <= p < out.len(),
        src[p] <= j,
        meaning::lower(out[p].name@) == meaning::lower(name_at(of, columns, j)),
{
    assert(covered(of, columns, out, src, columns.len() as int));
    choose|p: int|
        0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
            == meaning::lower(name_at(of, columns, j))
}

/// Listed columns of one name are one column.
proof fn lemma_one_listed(out: Seq<Listed>, p: int, m: int)
    requires
        apart(out),
        0 <= p < out.len(),
        0 <= m < out.len(),
        meaning::lower(out[p].name@) == meaning::lower(out[m].name@),
    ensures
        p == m,
{
}

/// No column before a listed one has its name.
#[verifier::spinoff_prover]
proof fn lemma_listed_first(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    m: int,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::clash(q, columns),
        0 <= m < out.len(),
        results::name_of(q, columns, src[m]) == Some(out[m].name@),
    ensures
        !results::is_again(results::names_of(q, columns), src[m]),
{
    hide(results::name_of);
    hide(read);
    hide(apart);
    let i = src[m];
    let names = results::names_of(q, columns);
    assert(0 <= i < columns.len()) by {
        reveal(read);
    }
    assert(apart(out)) by {
        reveal(read);
    }
    assert(names[i] == results::name_of(q, columns, i));
    if results::is_again(names, i) {
        let j = choose|j: int|
            0 <= j < i && ((#[trigger] names[j]) matches Some(a) && names[i] matches Some(b)
                && meaning::lower(a) == meaning::lower(b));
        assert(names[j] == results::name_of(q, columns, j));
        assert(results::name_twice(q, columns, j, i));
        assert(results::field_at(q, columns[j]) is Some);
        assert(!(columns[j].shows is Star));
        lemma_asked(*of.shown);
        lemma_same_names(asked_of(*of.shown), q, columns);
        assert(name_at(of, columns, j) == names[j]->0) by {
            reveal(results::name_of);
        }
        let p = lemma_covering(of, columns, out, aliased, src, j);
        lemma_one_listed(out, p, m);
        assert(false);
    }
}

/// A name that is set is that of a column of the statement, or a hidden one.
pub proof fn lemma_set_names(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    set0: Seq<(String, Term)>,
    first: Seq<spec_fn(Asked) -> Value>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    q: Asked,
)
    requires
        sorting(of, out, set0, first, n, set, wants),
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::has_own_name(q, columns),
        !results::clash(q, columns),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
    ensures
        forall|p: int|
            0 <= p < set.len() ==> results::hidden((#[trigger] set[p]).0@) || results::is_named(
                results::names_of(q, columns),
                set[p].0@,
            ),
        forall|m: int|
            0 <= m < out.len() ==> results::hidden((#[trigger] out[m]).name@) || results::is_named(
                results::names_of(q, columns),
                out[m].name@,
            ),
{
    let names = results::names_of(q, columns);
    assert forall|m: int| 0 <= m < out.len() implies results::hidden((#[trigger] out[m]).name@)
        || results::is_named(names, out[m].name@) by {
        lemma_listed_named(of, k, columns, out, aliased, src, q, m);
    }
    assert forall|p: int| 0 <= p < set.len() implies results::hidden((#[trigger] set[p]).0@)
        || results::is_named(names, set[p].0@) by {
        if p < set0.len() {
            assert(set[p] == set0[p]);
            assert(is_listed(out, set[p].0@));
            let m = choose|m: int| 0 <= m < out.len() && set[p].0@ == (#[trigger] out[m]).name@;
            assert(results::hidden(out[m].name@) || results::is_named(names, out[m].name@));
        } else {
            assert(is_sort_name(set[p].0@, n));
            let m = choose|m: nat| m < n && set[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
            lemma_sort_hidden(m);
        }
    }
}

/// A column with no name that a page gives has its value in some hidden column of a row.
pub proof fn lemma_nameless_there(q: Asked, columns: Seq<Selected>, after: Record)
    requires
        forall|i: int| 0 <= i < columns.len() ==> !((#[trigger] columns[i]).shows is Aggregate),
    ensures
        results::has_nameless(
            after,
            columns,
            results::names_of(q, columns),
            shown_values(q, columns, after),
        ),
{
    let names = results::names_of(q, columns);
    let values = shown_values(q, columns, after);
    assert forall|i: int|
        0 <= i < columns.len() && results::is_made(#[trigger] columns[i])
            && names[i] is None implies exists|name: Text| #[trigger]
        results::hidden(name) && results::has(after, name, values[i]) by {
        assert(names[i] == results::name_of(q, columns, i));
        assert(values[i] == Value::Missing);
        lemma_hidden_absent(after);
    }
}

/// The same for one column.
#[verifier::spinoff_prover]
pub proof fn lemma_name_listed(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    name: Text,
    i: int,
)
    requires
        !results::has_own_name(q, columns),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::shows_all(columns),
        results::has_name(q, columns, i, name),
    ensures
        exists|p: int|
            0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                == meaning::lower(name),
{
    assert(!(columns[i].shows is Star));
    assert(results::names_of(q, columns)[i] == results::name_of(q, columns, i));
    let p = lemma_first_listed(of, k, columns, out, aliased, src, q, i);
    assert(src[p] == i);
}

/// A column of the result that has a name is listed with that name.
pub proof fn lemma_names_listed(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    q: Asked,
    name: Text,
)
    requires
        !results::has_own_name(q, columns),
        forall|p: int|
            0 <= p < out.len() ==> out[p].name@ == listed_name(q, columns, #[trigger] src[p]),
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::shows_all(columns),
    ensures
        forall|i: int| #[trigger]
            results::has_name(q, columns, i, name) ==> exists|p: int|
                0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                    == meaning::lower(name),
{
    assert forall|i: int| #[trigger] results::has_name(q, columns, i, name) implies exists|p: int|
        0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
            == meaning::lower(name) by {
        lemma_name_listed(of, k, columns, out, aliased, src, q, name, i);
    }
}

/// The column that is listed of a name is the first of that name.
proof fn lemma_none_before(out: Seq<Listed>, src: Seq<int>, m: int, j: int)
    requires
        super::select::apart(out),
        src.len() == out.len(),
        forall|p: int, r: int| 0 <= p < r < src.len() ==> #[trigger] src[p] < #[trigger] src[r],
        0 <= m < out.len(),
        exists|p: int|
            0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
                == meaning::lower(out[m].name@),
    ensures
        src[m] <= j,
{
    let p = choose|p: int|
        0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
            == meaning::lower(out[m].name@);
    if p < m {
        assert(meaning::lower(out[p].name@) != meaning::lower(out[m].name@));
    }
    if m < p {
        assert(meaning::lower(out[m].name@) != meaning::lower(out[p].name@));
    }
}

/// Without `*`, the column of the result that is listed first has its name.
#[verifier::spinoff_prover]
pub proof fn lemma_has_its_name(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    beside: Seq<bool>,
    q: Asked,
    m: int,
    name: Text,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        !results::shows_all(columns),
        !results::has_own_name(q, columns),
        tells_of(q, columns, out, src, beside),
        0 <= m < out.len(),
        meaning::lower(out[m].name@) == meaning::lower(name),
        !meaning::starts(name, "$"@),
    ensures
        results::has_name(q, columns, src[m], name),
{
    hide(results::value_shown);
    hide(shown_value);
    hide(super::select::listed_from);
    hide(results::name_of);
    hide(super::meaning::field_of);
    hide(super::meaning::value_of);
    let i = src[m];
    let names = results::names_of(q, columns);
    assert(0 <= i < columns.len());
    assert(out[m].name@ == listed_name(q, columns, i));
    if results::name_of(q, columns, i) is None {
        lemma_own_f(i as nat);
        lemma_dollar_in_any_case(out[m].name@, name);
        assert(false);
    }
    assert(results::name_of(q, columns, i) == Some(out[m].name@));
    assert(names[i] == results::name_of(q, columns, i));
    if results::is_again(names, i) {
        let j = choose|j: int|
            0 <= j < i && ((#[trigger] names[j]) matches Some(a) && names[i] matches Some(b)
                && meaning::lower(a) == meaning::lower(b));
        assert(names[j] == results::name_of(q, columns, j));
        assert(!(columns[j].shows is Star));
        lemma_asked(*of.shown);
        lemma_same_names(asked_of(*of.shown), q, columns);
        assert(results::name_of(asked_of(*of.shown), columns, j) == names[j]);
        assert(name_at(of, columns, j) == names[j]->0);
        assert(covered(of, columns, out, src, columns.len() as int));
        lemma_none_before(out, src, m, j);
    }
}

} // verus!
