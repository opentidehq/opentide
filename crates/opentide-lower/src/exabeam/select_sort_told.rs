//! What a row of a `SELECT` is sorted by.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Statement};
use opentide_semantics::env::{Scope, Table, Tuple, as_map};
use opentide_semantics::json::{self as formal};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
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

use super::select_asked_told::*;
use super::select_each_told::*;
use super::select_node_told::*;
use super::select_rows_told::*;
use super::select_told::*;

verus! {

// ---- What a row is sorted by
/// Whether a column is what the name of a field is in the rows that are read.
pub open spec fn is_read_of(of: Lower<'_, '_>, from: Named, name: Text) -> bool {
    forall|q: Asked|
        q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
            == super::column::before_of(of.shown.before) ==> from == #[trigger] field_of(q, name)
}

/// Whether a column has, on a row of the result, what a field had on the row that was
/// read.
pub open spec fn carries(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    from: Named,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
) -> bool {
    ||| from.unsaid is Some && by == from
    ||| from.unsaid is None && from.other is None && exists|k: int|
        0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None && out[k].from.other is None
            && out[k].from.name@ == from.name && by == (Named {
            name: out[k].name@,
            holds: from.holds,
            unsaid: None,
            other: None,
        })
    ||| from.unsaid is None && by.unsaid is None && by.other is None && exists|p: int|
        0 <= p < set.len() && (#[trigger] set[p]).0@ == by.name && wants[p] == read_want(from)
}

/// Whether a column sorts the rows of a result as a name of `ORDER-BY` asks. A name of
/// the module's own, which no query has, asks of no column of the result.
pub open spec fn sorts_by(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    name: Text,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
) -> bool {
    ||| !meaning::starts(name, "$"@) && exists|k: int|
        0 <= k < out.len() && meaning::lower((#[trigger] out[k]).name@) == meaning::lower(name)
            && by == (Named {
            name: out[k].name@,
            holds: out[k].from.holds,
            unsaid: None,
            other: None,
        })
    ||| (meaning::starts(name, "$"@) || forall|k: int|
        0 <= k < out.len() ==> meaning::lower((#[trigger] out[k]).name@) != meaning::lower(name))
        && exists|from: Named| #[trigger]
        is_read_of(of, from, name) && carries(of, out, from, by, set, wants)
}

/// Whether a column is what a name is in the rows that a statement after reads.
pub open spec fn read_after(after: Shown, name: Text, by: Named) -> bool {
    forall|q: Asked|
        q.shown == names_of(after.names@) && q.closed == after.closed && q.before
            == super::column::before_of(after.before) ==> by == #[trigger] field_of(q, name)
}

/// Whether each field of an `ORDER-BY` has a column that sorts as it asks.
pub open spec fn sorted_as(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    order: Seq<(String, Option<bool>)>,
    star: bool,
    after: Shown,
    by: Seq<Column>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
) -> bool {
    &&& star ==> forall|m: int|
        0 <= m < order.len() ==> read_after(after, order[m].0@, (#[trigger] by[m]).means())
    &&& !star ==> forall|m: int|
        0 <= m < order.len() ==> sorts_by(
            of,
            out,
            order[m].0@,
            (#[trigger] by[m]).means(),
            set,
            wants,
        )
}

/// Whether a column has a name of the module's own only where no page names it.
pub open spec fn plain_names(out: Seq<Listed>) -> bool {
    forall|k: int|
        0 <= k < out.len() && meaning::starts((#[trigger] out[k]).name@, "$"@) ==> meaning::starts(
            out[k].name@,
            "$f"@,
        )
}

/// Whether a name is a query's, or one of the module's own for a column that no page
/// names or that only a sort reads.
pub open spec fn is_plain_read(name: Text) -> bool {
    meaning::starts(name, "$"@) ==> meaning::starts(name, "$f"@) || meaning::starts(name, "$s"@)
}

/// Such a name is none of those that a row hands on, or that a box of names sets.
pub proof fn lemma_plain_read(name: Text)
    requires
        is_plain_read(name),
    ensures
        !meaning::starts(name, "$before"@),
        !meaning::starts(name, "$names"@),
{
    reveal_strlit("$");
    reveal_strlit("$f");
    reveal_strlit("$s");
    reveal_strlit("$before");
    reveal_strlit("$names");
    if meaning::starts(name, "$before"@) {
        assert(name.take(7)[0] == name[0] && name.take(7)[1] == name[1]);
        assert(name.take(1) =~= "$"@);
        assert(name.take(2)[1] == name[1]);
    }
    if meaning::starts(name, "$names"@) {
        assert(name.take(6)[0] == name[0] && name.take(6)[1] == name[1]);
        assert(name.take(1) =~= "$"@);
        assert(name.take(2)[1] == name[1]);
    }
}

/// What a `map` sets has a name of the columns, or one for what only a sort reads.
pub proof fn lemma_set_plain(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    first: Seq<(String, Term)>,
    firsts: Seq<spec_fn(Asked) -> Value>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
)
    requires
        sorting(of, out, first, firsts, n, set, wants),
        plain_names(out),
    ensures
        forall|p: int| 0 <= p < set.len() ==> is_plain_read((#[trigger] set[p]).0@),
{
    assert forall|p: int| 0 <= p < set.len() implies is_plain_read((#[trigger] set[p]).0@) by {
        if p < first.len() {
            assert(set[p] == first[p]);
            assert(is_listed(out, set[p].0@));
            let k = choose|k: int| 0 <= k < out.len() && set[p].0@ == (#[trigger] out[k]).name@;
        } else {
            assert(is_sort_name(set[p].0@, n));
            let m = choose|m: nat| m < n && set[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
            reveal_strlit("$s");
            assert(set[p].0@.take(2) =~= "$s"@);
        }
    }
}

/// Whether a name is one of the module's own for one of the first `n` fields of an
/// `ORDER-BY`.
pub open spec fn is_sort_name(name: Text, n: int) -> bool {
    exists|m: nat| m < n && name == seq!['$', 's'] + #[trigger] decimal(m)
}

/// Whether a name is that of a column.
pub open spec fn is_listed(out: Seq<Listed>, name: Text) -> bool {
    exists|k: int| 0 <= k < out.len() && name == (#[trigger] out[k]).name@
}

/// Whether what a `map` sets is the columns, `first`, and after them those that only
/// the first `n` fields of the `ORDER-BY` read.
pub open spec fn sorting(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    first: Seq<(String, Term)>,
    firsts: Seq<spec_fn(Asked) -> Value>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
) -> bool {
    &&& wants.len() == set.len()
    &&& first.len() <= set.len()
    &&& forall|p: int| 0 <= p < set.len() ==> is_set(of, (#[trigger] set[p]).1, wants[p])
    &&& firsts.len() == first.len()
    &&& forall|p: int| 0 <= p < first.len() ==> #[trigger] set[p] == first[p]
    &&& forall|p: int| 0 <= p < first.len() ==> #[trigger] wants[p] == firsts[p]
    &&& forall|p: int| 0 <= p < first.len() ==> is_listed(out, (#[trigger] set[p]).0@)
    &&& forall|p: int| first.len() <= p < set.len() ==> is_sort_name((#[trigger] set[p]).0@, n)
    &&& plain_names(out) ==> forall|p: int, r: int|
        0 <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@
}

/// The columns that are set are those of the result, before any is added for the order.
pub proof fn lemma_sorted_start(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
)
    requires
        projected(of, out, beside, out.len() as int, set, wants, keep),
    ensures
        sorting(of, out, set, wants, 0, set, wants),
{
    assert forall|p: int| 0 <= p < set.len() implies is_listed(out, (#[trigger] set[p]).0@) by {
        assert(is_set(of, set[p].1, wants[p]));
        let k = choose|k: int|
            0 <= k < out.len() && set[p].0@ == (#[trigger] out[k]).name@ && wants[p] == column_want(
                out[k],
                beside[k],
            );
    }
    assert forall|p: int| 0 <= p < set.len() implies is_set(
        of,
        (#[trigger] set[p]).1,
        wants[p],
    ) by {}
}

/// A field of the `ORDER-BY` that adds no column.
pub proof fn lemma_sorting_more(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    first: Seq<(String, Term)>,
    firsts: Seq<spec_fn(Asked) -> Value>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
)
    requires
        sorting(of, out, first, firsts, n, set, wants),
    ensures
        sorting(of, out, first, firsts, n + 1, set, wants),
{
    assert forall|p: int| first.len() <= p < set.len() implies is_sort_name(
        (#[trigger] set[p]).0@,
        n + 1,
    ) by {
        assert(is_sort_name(set[p].0@, n));
        let m = choose|m: nat| m < n && set[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
    }
}

/// A column of the result sorts by its own name.
pub proof fn lemma_sorts_called(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    name: Text,
    i: int,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
)
    requires
        0 <= i < out.len(),
        meaning::lower(out[i].name@) == meaning::lower(name),
        !meaning::starts(name, "$"@),
        by == (Named { name: out[i].name@, holds: out[i].from.holds, unsaid: None, other: None }),
    ensures
        sorts_by(of, out, name, by, set, wants),
{
}

/// What sorts so goes on doing it when more columns are set.
pub proof fn lemma_sorts_more(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    name: Text,
    by: Named,
    had: Seq<(String, Term)>,
    wanted: Seq<spec_fn(Asked) -> Value>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
)
    requires
        sorts_by(of, out, name, by, had, wanted),
        had.len() == wanted.len(),
        had.len() <= set.len(),
        set.len() == wants.len(),
        forall|p: int| 0 <= p < had.len() ==> #[trigger] set[p] == had[p],
        forall|p: int| 0 <= p < wanted.len() ==> #[trigger] wants[p] == wanted[p],
    ensures
        sorts_by(of, out, name, by, set, wants),
{
    if !(!meaning::starts(name, "$"@) && exists|k: int|
        0 <= k < out.len() && meaning::lower((#[trigger] out[k]).name@) == meaning::lower(name)
            && by == (Named {
            name: out[k].name@,
            holds: out[k].from.holds,
            unsaid: None,
            other: None,
        })) {
        let from = choose|from: Named| #[trigger]
            is_read_of(of, from, name) && carries(of, out, from, by, had, wanted);
        if from.unsaid is None && by.unsaid is None && by.other is None && exists|p: int|
            0 <= p < had.len() && (#[trigger] had[p]).0@ == by.name && wanted[p] == read_want(
                from,
            ) {
            let p = choose|p: int|
                0 <= p < had.len() && (#[trigger] had[p]).0@ == by.name && wanted[p] == read_want(
                    from,
                );
            assert(set[p] == had[p]);
            assert(wants[p] == wanted[p]);
        }
        assert(carries(of, out, from, by, set, wants));
        assert(is_read_of(of, from, name));
    }
}

/// Names of the module's own for two fields of an `ORDER-BY` differ.
pub proof fn lemma_sort_names(m: nat, n: nat)
    requires
        m != n,
    ensures
        seq!['$', 's'] + decimal(m) != seq!['$', 's'] + decimal(n),
{
    let (a, b) = (seq!['$', 's'] + decimal(m), seq!['$', 's'] + decimal(n));
    if a == b {
        assert(a.skip(2) =~= decimal(m));
        assert(b.skip(2) =~= decimal(n));
        lemma_decimal(m);
        lemma_decimal(n);
    }
}

/// What `carried` gives sorts as the name of the field asks.
pub proof fn lemma_sorts_carried(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    first: Seq<(String, Term)>,
    firsts: Seq<spec_fn(Asked) -> Value>,
    name: Text,
    n: nat,
    from: Column,
    column: Column,
    had: Seq<(String, Term)>,
    wanted: Seq<spec_fn(Asked) -> Value>,
    set: Seq<(String, Term)>,
) -> (wants: Seq<spec_fn(Asked) -> Value>)
    requires
        sorting(of, out, first, firsts, n as int, had, wanted),
        meaning::starts(name, "$"@) || forall|k: int|
            0 <= k < out.len() ==> meaning::lower((#[trigger] out[k]).name@) != meaning::lower(
                name,
            ),
        is_read_of(of, from.means(), name),
        from.unsaid is Some ==> column.means() == from.means() && set == had,
        from.unsaid is None ==> {
            ||| set == had && from.other is None && exists|k: int|
                0 <= k < out.len() && (#[trigger] out[k]).from.unsaid is None
                    && out[k].from.other is None && out[k].from.name@ == from.name@
                    && column.means() == (Named {
                    name: out[k].name@,
                    holds: from.holds,
                    unsaid: None,
                    other: None,
                })
            ||| column.means() == (Named {
                name: seq!['$', 's'] + decimal(n),
                holds: from.holds,
                unsaid: None,
                other: None,
            }) && set.len() == had.len() + 1 && set.drop_last() == had && set.last().0@
                == column.name@ && is_set(of, set.last().1, read_want(from.means()))
        },
    ensures
        sorting(of, out, first, firsts, n + 1int, set, wants),
        sorts_by(of, out, name, column.means(), set, wants),
        wanted.len() <= wants.len(),
        had.len() <= set.len(),
        forall|p: int| 0 <= p < had.len() ==> #[trigger] set[p] == had[p],
        forall|p: int| 0 <= p < wanted.len() ==> #[trigger] wants[p] == wanted[p],
{
    let read = from.means();
    if set.len() == had.len() {
        assert(set == had) by {
            if set != had {
                assert(set.len() == had.len() + 1);
            }
        }
        lemma_sorting_more(of, out, first, firsts, n as int, had, wanted);
        assert(carries(of, out, read, column.means(), set, wanted));
        assert(is_read_of(of, read, name));
        wanted
    } else {
        let wants = wanted.push(read_want(read));
        let last = had.len() as int;
        assert forall|p: int| 0 <= p < had.len() implies #[trigger] set[p] == had[p] by {
            assert(set.drop_last()[p] == set[p]);
        }
        assert(set[last] == set.last());
        assert forall|p: int| 0 <= p < set.len() implies is_set(
            of,
            (#[trigger] set[p]).1,
            wants[p],
        ) by {
            if p < last {
                assert(set[p] == had[p]);
            }
        }
        assert forall|p: int| 0 <= p < first.len() implies #[trigger] set[p] == first[p] by {
            assert(set[p] == had[p]);
        }
        assert forall|p: int| 0 <= p < first.len() implies #[trigger] wants[p] == firsts[p] by {
            assert(wants[p] == wanted[p]);
        }
        assert forall|p: int| 0 <= p < first.len() implies is_listed(
            out,
            (#[trigger] set[p]).0@,
        ) by {
            assert(set[p] == had[p]);
            assert(is_listed(out, had[p].0@));
        }
        assert forall|p: int| first.len() <= p < set.len() implies is_sort_name(
            (#[trigger] set[p]).0@,
            n + 1int,
        ) by {
            if p < last {
                assert(set[p] == had[p]);
                assert(is_sort_name(had[p].0@, n as int));
                let m = choose|m: nat| m < n && had[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
            } else {
                assert(set[p].0@ == seq!['$', 's'] + decimal(n));
            }
        }
        if plain_names(out) {
            assert forall|p: int, r: int| 0 <= p < r < set.len() implies (#[trigger] set[p]).0@ != (
            #[trigger] set[r]).0@ by {
                assert(set[p] == had[p]);
                if r < last {
                    assert(set[r] == had[r]);
                } else {
                    reveal_strlit("$");
                    let name = seq!['$', 's'] + decimal(n);
                    assert(set[r].0@ == name);
                    if p < first.len() {
                        assert(is_listed(out, had[p].0@));
                        let k = choose|k: int|
                            0 <= k < out.len() && had[p].0@ == (#[trigger] out[k]).name@;
                        assert(name.take(1) =~= "$"@);
                        assert(meaning::starts(name, "$"@));
                        reveal_strlit("$f");
                        assert(name.take(2)[1] == 's');
                        assert("$f"@[1] == 'f');
                    } else {
                        assert(is_sort_name(had[p].0@, n as int));
                        let m = choose|m: nat|
                            m < n && had[p].0@ == seq!['$', 's'] + #[trigger] decimal(m);
                        lemma_sort_names(m, n);
                    }
                }
            }
        }
        assert(set[last].0@ == column.means().name && wants[last] == read_want(read));
        assert(carries(of, out, read, column.means(), set, wants));
        assert(is_read_of(of, read, name));
        wants
    }
}

/// The same, where the name is that of a column.
#[verifier::spinoff_prover]
pub proof fn lemma_sorted_by_listed(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    beside: Seq<bool>,
    q: Asked,
    row: Record,
    name: Text,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    after: Record,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.row == row,
        !results::shows_all(columns),
        !results::has_own_name(q, columns),
        tells_of(q, columns, out, src, beside),
        forall|m: int| 0 <= m < out.len() ==> !#[trigger] beside[m],
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], beside[m]),
            ),
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        sorts_by(of, out, name, by, set, wants),
        !meaning::starts(name, "$"@),
        forall|i: int| #[trigger]
            results::has_name(q, columns, i, name) ==> exists|p: int|
                0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                    == meaning::lower(name),
        exists|m: int|
            0 <= m < out.len() && meaning::lower((#[trigger] out[m]).name@) == meaning::lower(name)
                && by == (Named {
                name: out[m].name@,
                holds: out[m].from.holds,
                unsaid: None,
                other: None,
            }),
    ensures
        results::is_sorted_by(
            q,
            columns,
            shown_values(q, columns, after),
            name,
            |field: Named, v: Value| v == value_of(q, field),
            value_of(row_alone(q.env, after), by),
        ),
{
    let values = shown_values(q, columns, after);
    let place = value_of(row_alone(q.env, after), by);
    let m = choose|m: int|
        0 <= m < out.len() && meaning::lower((#[trigger] out[m]).name@) == meaning::lower(name)
            && by == (Named {
            name: out[m].name@,
            holds: out[m].from.holds,
            unsaid: None,
            other: None,
        });
    assert(results::has(after, out[m].name@, shown_value(q, out[m], beside[m])));
    assert(place == shown_value(q, out[m], beside[m]));
    assert forall|i: int| #[trigger] results::has_name(q, columns, i, name) implies place
        == values[i] by {
        let p = choose|p: int|
            0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                == meaning::lower(name);
        assert(p == m);
        assert(results::value_shown(q, columns, src[m]) == shown_value(q, out[m], beside[m]));
        assert(!(columns[i].shows is Star));
    }
    lemma_has_its_name(of, k, columns, out, aliased, src, beside, q, m, name);
}

/// The same, where the name is that of what only the order reads.
#[verifier::spinoff_prover]
pub proof fn lemma_sorted_by_read(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    beside: Seq<bool>,
    q: Asked,
    row: Record,
    name: Text,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    after: Record,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.row == row,
        !results::shows_all(columns),
        !results::has_own_name(q, columns),
        tells_of(q, columns, out, src, beside),
        forall|m: int| 0 <= m < out.len() ==> !#[trigger] beside[m],
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], beside[m]),
            ),
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        sorts_by(of, out, name, by, set, wants),
        forall|i: int| #[trigger]
            results::has_name(q, columns, i, name) ==> exists|p: int|
                0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                    == meaning::lower(name),
        meaning::starts(name, "$"@) || !(exists|m: int|
            0 <= m < out.len() && meaning::lower((#[trigger] out[m]).name@) == meaning::lower(name)
                && by == (Named {
                name: out[m].name@,
                holds: out[m].from.holds,
                unsaid: None,
                other: None,
            })),
    ensures
        results::is_sorted_by(
            q,
            columns,
            shown_values(q, columns, after),
            name,
            |field: Named, v: Value| v == value_of(q, field),
            value_of(row_alone(q.env, after), by),
        ),
{
    let values = shown_values(q, columns, after);
    let place = value_of(row_alone(q.env, after), by);
    assert(!meaning::starts(name, "$"@) ==> forall|m: int|
        0 <= m < out.len() ==> meaning::lower((#[trigger] out[m]).name@) != meaning::lower(name));
    let from = choose|from: Named| #[trigger]
        is_read_of(of, from, name) && carries(of, out, from, by, set, wants);
    lemma_asked_by(of, k, q);
    assert(from == field_of(q, name));
    assert forall|i: int| !#[trigger] results::has_name(q, columns, i, name) by {
        if results::has_name(q, columns, i, name) {
            let p = choose|p: int|
                0 <= p < out.len() && #[trigger] src[p] == i && meaning::lower(out[p].name@)
                    == meaning::lower(name);
            if meaning::starts(name, "$"@) {
                let shown = results::name_of(q, columns, i)->0;
                lemma_dollar_in_any_case(name, shown);
                assert(results::name_of(q, columns, i) matches Some(a) && meaning::starts(a, "$"@));
            } else {
                assert(meaning::lower(out[p].name@) != meaning::lower(name));
            }
        }
    }
    lemma_place_carried(of, out, beside, q, row, from, by, set, wants, after);
}

/// What a row of the result is sorted by is what the field of the `ORDER-BY` asks.
pub proof fn lemma_sorted_place(
    of: Lower<'_, '_>,
    k: Known,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    beside: Seq<bool>,
    q: Asked,
    row: Record,
    name: Text,
    by: Named,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    after: Record,
)
    requires
        read(of, columns, out, aliased, src, columns.len() as int),
        knows(*of.shown, k),
        q.shown == k.shown,
        q.closed == k.closed,
        q.before == k.before,
        q.row == row,
        !results::shows_all(columns),
        !results::has_own_name(q, columns),
        tells_of(q, columns, out, src, beside),
        forall|m: int| 0 <= m < out.len() ==> !#[trigger] beside[m],
        forall|m: int|
            0 <= m < out.len() ==> results::has(
                after,
                (#[trigger] out[m]).name@,
                shown_value(q, out[m], beside[m]),
            ),
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        sorts_by(of, out, name, by, set, wants),
    ensures
        results::is_sorted_by(
            q,
            columns,
            shown_values(q, columns, after),
            name,
            |field: Named, v: Value| v == value_of(q, field),
            value_of(row_alone(q.env, after), by),
        ),
{
    assert forall|p: int| 0 <= p < out.len() implies out[p].name@ == listed_name(
        q,
        columns,
        #[trigger] src[p],
    ) by {
        assert(tells_of(q, columns, out, src, beside));
    }
    lemma_names_listed(of, k, columns, out, aliased, src, q, name);
    if !meaning::starts(name, "$"@) && exists|m: int|
        0 <= m < out.len() && meaning::lower((#[trigger] out[m]).name@) == meaning::lower(name)
            && by == (Named {
            name: out[m].name@,
            holds: out[m].from.holds,
            unsaid: None,
            other: None,
        }) {
        lemma_sorted_by_listed(
            of,
            k,
            columns,
            out,
            aliased,
            src,
            beside,
            q,
            row,
            name,
            by,
            set,
            wants,
            after,
        );
    } else {
        lemma_sorted_by_read(
            of,
            k,
            columns,
            out,
            aliased,
            src,
            beside,
            q,
            row,
            name,
            by,
            set,
            wants,
            after,
        );
    }
}

} // verus!
