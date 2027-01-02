//! The columns of a `SELECT` that are read, and what a projection sets and keeps.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Statement};
use opentide_semantics::env::{Scope, Table, Tuple, as_map};
use opentide_semantics::formed::admits;
use opentide_semantics::json::{self as formal};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Record, Text, Value, below, column, in_order, one, over};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::column::Shown;
use super::column::{Column, lemma_raw, names_of, raw};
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
use super::select_sort_told::*;

verus! {

// ---- A name of one part
/// A name with no dot is no part of a longer one.
pub proof fn lemma_no_prefix(r: Record, name: Text, most: nat)
    requires
        !name.contains('.'),
        most <= name.len(),
    ensures
        below(Value::Map(r), name, most) == Value::Missing,
    decreases most,
{
    if most > 1 {
        let at = (most - 1) as nat;
        assert(name[at as int] != '.');
        lemma_no_prefix(r, name, at);
    }
}

/// A name with no dot reads the column of the row that has it, or nothing.
pub proof fn lemma_plain_column(r: Record, name: Text)
    requires
        !name.contains('.'),
    ensures
        column(Value::Map(r), name) == if as_map(r).contains_key(name) {
            as_map(r)[name]
        } else {
            Value::Missing
        },
{
    reveal(column);
    lemma_keys(r, name);
    lemma_no_prefix(r, name, name.len());
}

// ---- A term that is set
/// A read of a column is a term with the value of the field.
pub proof fn lemma_is_read(of: Lower<'_, '_>, read: Term, from: Column)
    requires
        forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(
                w,
                read,
                at,
                raw(w.env, from.means(), at.row),
            ),
    ensures
        is_set(of, read, read_want(from.means())),
{
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.on_row(q, w, s) implies exists|
        x: Value,
    | #[trigger]
        worth(w, read, s, x) && one(x) == (read_want(from.means()))(q) by {
        lemma_raw(q, from.means());
        assert(worth(w, read, s, raw(w.env, from.means(), s.row)));
    }
}

/// A column that stays has its value as the rows have it.
pub proof fn lemma_keeps(of: Lower<'_, '_>, listed: Listed, there: Column, beside: bool)
    requires
        listed.from.unsaid is None,
        listed.from.other is None,
        listed.name@ == listed.from.name@,
        !listed.name@.contains('.'),
        forall|q: Asked|
            q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
                == super::column::before_of(of.shown.before) ==> there.means()
                == #[trigger] field_of(q, listed.name@),
        beside ==> forall|q: Asked| #[trigger]
            value_of(q, there.means()) == value_of(q, listed.from.means()),
    ensures
        keeps(of, listed, beside),
{
    assert forall|q: Asked|
        q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
            == super::column::before_of(of.shown.before) implies value_of(q, listed.from.means())
        == #[trigger] shown_value(q, listed, beside) by {
        assert(there.means() == field_of(q, listed.name@));
    }
}

/// The term of a column that is set has the value of the column.
pub proof fn lemma_sets_listed(
    of: Lower<'_, '_>,
    listed: Listed,
    there: Column,
    read: Term,
    value: Term,
    beside_read: bool,
    beside: bool,
)
    requires
        forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(
                w,
                read,
                at,
                raw(w.env, listed.from.means(), at.row),
            ),
        forall|q: Asked, w: World, s: Scope, x: Value|
            #![trigger of.on_row(q, w, s), worth(w, read, s, x)]
            of.on_row(q, w, s) && worth(w, read, s, x) ==> exists|y: Value| #[trigger]
                worth(w, value, s, y) && one(y) == (if beside_read {
                    results::kept_beside(q, listed.name@, one(x))
                } else {
                    one(x)
                }),
        forall|q: Asked|
            q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
                == super::column::before_of(of.shown.before) ==> there.means()
                == #[trigger] field_of(q, listed.name@),
        beside ==> beside_read,
        beside_read && !beside ==> forall|q: Asked| #[trigger]
            value_of(q, there.means()) == value_of(q, listed.from.means()),
    ensures
        is_set(of, value, column_want(listed, beside)),
{
    lemma_is_read(of, read, listed.from);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.on_row(q, w, s) implies exists|
        y: Value,
    | #[trigger]
        worth(w, value, s, y) && one(y) == (column_want(listed, beside))(q) by {
        let x = choose|x: Value| #[trigger]
            worth(w, read, s, x) && one(x) == (read_want(listed.from.means()))(q);
        assert(worth(w, read, s, x));
        assert(there.means() == field_of(q, listed.name@));
    }
}

// ---- The columns that are read
/// Whether a column of a `SELECT` is listed so.
pub open spec fn listed_as(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    i: int,
    listed: Listed,
) -> bool {
    &&& forall|k: Known| #[trigger]
        knows(*of.shown, k) ==> listed.name@ == listed_name(asked_names(k), columns, i)
    &&& forall|q: Asked|
        q.shown == names_of(of.shown.names@) && q.closed == of.shown.closed && q.before
            == super::column::before_of(of.shown.before) ==> #[trigger] listed_from(
            q,
            columns,
            i,
            listed.name@,
        ) == listed.from.means()
}

/// The name that a column of a `SELECT` is listed under.
pub open spec fn name_at(of: Lower<'_, '_>, columns: Seq<Selected>, i: int) -> Text {
    listed_name(asked_of(*of.shown), columns, i)
}

/// Whether these are the first `n` columns but for `*`, each name once, `src` saying
/// which column each is and `aliased` whether `AS` names it.
pub open spec fn read(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    n: int,
) -> bool {
    &&& src.len() == out.len()
    &&& aliased.len() == out.len()
    &&& apart(out)
    &&& forall|p: int|
        0 <= p < out.len() ==> {
            &&& 0 <= #[trigger] src[p] < n
            &&& !(columns[src[p]].shows is Star)
            &&& listed_as(of, columns, src[p], out[p])
            &&& aliased[p] == columns[src[p]].alias is Some
        }
    &&& forall|p: int, r: int| 0 <= p < r < src.len() ==> #[trigger] src[p] < #[trigger] src[r]
    &&& covered(of, columns, out, src, n)
}

/// Whether each of the first `n` columns but `*` has a listed one of its name, no later
/// than it.
pub open spec fn covered(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    src: Seq<int>,
    n: int,
) -> bool {
    forall|j: int|
        0 <= j < n && !((#[trigger] columns[j]).shows is Star) ==> exists|p: int|
            0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
                == meaning::lower(name_at(of, columns, j))
}

/// `*` is not listed.
pub proof fn lemma_read_star(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    n: int,
)
    requires
        read(of, columns, out, aliased, src, n),
        0 <= n < columns.len(),
        columns[n].shows is Star,
    ensures
        read(of, columns, out, aliased, src, n + 1),
{
}

/// A column of a name that is listed already is not listed again.
pub proof fn lemma_read_again(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    n: int,
    more: Listed,
)
    requires
        read(of, columns, out, aliased, src, n),
        0 <= n < columns.len(),
        listed_as(of, columns, n, more),
        exists|p: int|
            0 <= p < out.len() && meaning::lower((#[trigger] out[p]).name@) == meaning::lower(
                more.name@,
            ),
    ensures
        read(of, columns, out, aliased, src, n + 1),
{
    lemma_asked(*of.shown);
    assert(more.name@ == name_at(of, columns, n));
    assert forall|j: int| 0 <= j < n + 1 && !((#[trigger] columns[j]).shows is Star) implies exists|
        p: int,
    |
        0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
            == meaning::lower(name_at(of, columns, j)) by {
        if j == n {
            let p = choose|p: int|
                0 <= p < out.len() && meaning::lower((#[trigger] out[p]).name@) == meaning::lower(
                    more.name@,
                );
            assert(src[p] <= j);
        }
    }
}

/// A column of a name that is not listed yet is listed.
pub proof fn lemma_read_new(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    n: int,
    more: Listed,
)
    requires
        read(of, columns, out, aliased, src, n),
        0 <= n < columns.len(),
        !(columns[n].shows is Star),
        listed_as(of, columns, n, more),
        forall|p: int|
            0 <= p < out.len() ==> meaning::lower((#[trigger] out[p]).name@) != meaning::lower(
                more.name@,
            ),
    ensures
        read(
            of,
            columns,
            out.push(more),
            aliased.push(columns[n].alias is Some),
            src.push(n),
            n + 1,
        ),
{
    lemma_asked(*of.shown);
    assert(more.name@ == name_at(of, columns, n));
    lemma_apart_new(out, more);
    lemma_from_new(of, columns, out, aliased, src, n, more);
    lemma_covered_new(of, columns, out, src, n, more);
}

/// Each listed column is still of an earlier one of the statement, and in their order.
proof fn lemma_from_new(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    aliased: Seq<bool>,
    src: Seq<int>,
    n: int,
    more: Listed,
)
    requires
        read(of, columns, out, aliased, src, n),
        0 <= n < columns.len(),
        !(columns[n].shows is Star),
        listed_as(of, columns, n, more),
    ensures
        ({
            let (all, named, from) = (
                out.push(more),
                aliased.push(columns[n].alias is Some),
                src.push(n),
            );
            &&& forall|p: int|
                0 <= p < all.len() ==> {
                    &&& 0 <= #[trigger] from[p] < n + 1
                    &&& !(columns[from[p]].shows is Star)
                    &&& listed_as(of, columns, from[p], all[p])
                    &&& named[p] == columns[from[p]].alias is Some
                }
            &&& forall|p: int, r: int|
                0 <= p < r < from.len() ==> #[trigger] from[p] < #[trigger] from[r]
        }),
{
    let (all, named, from) = (out.push(more), aliased.push(columns[n].alias is Some), src.push(n));
    assert forall|p: int| 0 <= p < all.len() implies {
        &&& 0 <= #[trigger] from[p] < n + 1
        &&& !(columns[from[p]].shows is Star)
        &&& listed_as(of, columns, from[p], all[p])
        &&& named[p] == columns[from[p]].alias is Some
    } by {
        if p < out.len() {
            assert(from[p] == src[p]);
            assert(all[p] == out[p]);
            assert(named[p] == aliased[p]);
        }
    }
    assert forall|p: int, r: int| 0 <= p < r < from.len() implies #[trigger] from[p]
        < #[trigger] from[r] by {
        assert(from[p] == src[p]);
        if r < src.len() {
            assert(from[r] == src[r]);
        }
    }
}

/// A column of a new name leaves the names apart.
pub proof fn lemma_apart_new(out: Seq<Listed>, more: Listed)
    requires
        apart(out),
        forall|p: int|
            0 <= p < out.len() ==> meaning::lower((#[trigger] out[p]).name@) != meaning::lower(
                more.name@,
            ),
    ensures
        apart(out.push(more)),
{
    let all = out.push(more);
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies meaning::lower(
        (#[trigger] all[i]).name@,
    ) != meaning::lower((#[trigger] all[j]).name@) by {
        assert(all[i] == out[i]);
        if j < out.len() {
            assert(all[j] == out[j]);
        }
    }
}

/// A column that is listed leaves no column up to it without one of its name.
pub proof fn lemma_covered_new(
    of: Lower<'_, '_>,
    columns: Seq<Selected>,
    out: Seq<Listed>,
    src: Seq<int>,
    n: int,
    more: Listed,
)
    requires
        src.len() == out.len(),
        more.name@ == name_at(of, columns, n),
        covered(of, columns, out, src, n),
    ensures
        covered(of, columns, out.push(more), src.push(n), n + 1),
{
    let (all, from) = (out.push(more), src.push(n));
    assert forall|j: int| 0 <= j < n + 1 && !((#[trigger] columns[j]).shows is Star) implies exists|
        p: int,
    |
        0 <= p < all.len() && #[trigger] from[p] <= j && meaning::lower(all[p].name@)
            == meaning::lower(name_at(of, columns, j)) by {
        if j == n {
            let p = out.len() as int;
            assert(from[p] == n && all[p] == more);
        } else {
            let p = choose|p: int|
                0 <= p < out.len() && #[trigger] src[p] <= j && meaning::lower(out[p].name@)
                    == meaning::lower(name_at(of, columns, j));
            assert(from[p] == src[p] && all[p] == out[p]);
        }
    }
}

// ---- What a projection sets and keeps
/// A column that is kept as the rows have it leaves what is so of those before it.
#[verifier::spinoff_prover]
proof fn lemma_projected_kept(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    n: int,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep0: Seq<String>,
    keep: Seq<String>,
)
    requires
        projected(of, out, beside, n, set, wants, keep0),
        0 <= n < out.len(),
        keep.len() == keep0.len() + 1,
        keep.drop_last() == keep0,
        keep.last()@ == out[n].name@,
        keeps(of, out[n], beside[n]),
    ensures
        projected(of, out, beside, n + 1, set, wants, keep),
{
    assert forall|j: int| 0 <= j < keep0.len() implies #[trigger] keep[j] == keep0[j] by {
        assert(keep.drop_last()[j] == keep[j]);
    }
    let last = keep.len() - 1;
    assert(keep[last]@ == out[n].name@);
    assert forall|p: int| 0 <= p < set.len() implies is_set(of, (#[trigger] set[p]).1, wants[p])
        && exists|k: int|
        0 <= k < n + 1 && set[p].0@ == (#[trigger] out[k]).name@ && wants[p] == column_want(
            out[k],
            beside[k],
        ) by {}
    assert forall|j: int| 0 <= j < keep.len() implies exists|k: int|
        0 <= k < n + 1 && (#[trigger] keep[j])@ == (#[trigger] out[k]).name@ by {
        if j < keep0.len() {
            assert(keep[j] == keep0[j]);
        } else {
            assert(keep[j]@ == out[n].name@);
        }
    }
    assert forall|k: int| 0 <= k < n + 1 implies (exists|p: int|
        0 <= p < set.len() && (#[trigger] set[p]).0@ == (#[trigger] out[k]).name@) || (keeps(
        of,
        out[k],
        beside[k],
    ) && exists|j: int| 0 <= j < keep.len() && (#[trigger] keep[j])@ == out[k].name@) by {
        if k < n {
            if !(exists|p: int| 0 <= p < set.len() && (#[trigger] set[p]).0@ == out[k].name@) {
                let j = choose|j: int|
                    0 <= j < keep0.len() && (#[trigger] keep0[j])@ == out[k].name@;
                assert(keep[j] == keep0[j]);
            }
        } else {
            assert(keep[last]@ == out[k].name@);
        }
    }
}

/// A column that is set leaves what is so of those before it, and is set as wanted.
#[verifier::spinoff_prover]
proof fn lemma_projected_set(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    n: int,
    set0: Seq<(String, Term)>,
    wants0: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    set: Seq<(String, Term)>,
)
    requires
        projected(of, out, beside, n, set0, wants0, keep),
        0 <= n < out.len(),
        apart(out),
        set.len() == set0.len() + 1,
        set.drop_last() == set0,
        set.last().0@ == out[n].name@,
        is_set(of, set.last().1, column_want(out[n], beside[n])),
    ensures
        projected(of, out, beside, n + 1, set, wants0.push(column_want(out[n], beside[n])), keep),
{
    let wants = wants0.push(column_want(out[n], beside[n]));
    assert forall|p: int| 0 <= p < set0.len() implies #[trigger] set[p] == set0[p] by {
        assert(set.drop_last()[p] == set[p]);
    }
    let last = set0.len() as int;
    assert forall|p: int| 0 <= p < set.len() implies is_set(of, (#[trigger] set[p]).1, wants[p])
        && exists|k: int|
        0 <= k < n + 1 && set[p].0@ == (#[trigger] out[k]).name@ && wants[p] == column_want(
            out[k],
            beside[k],
        ) by {
        if p < last {
            assert(set[p] == set0[p]);
            assert(wants[p] == wants0[p]);
        } else {
            assert(set[p] == set.last());
            assert(set[p].0@ == out[n].name@);
        }
    }
    assert forall|p: int, r: int| 0 <= p < r < set.len() implies (#[trigger] set[p]).0@ != (
    #[trigger] set[r]).0@ by {
        assert(set[p] == set0[p]);
        if r < last {
            assert(set[r] == set0[r]);
        } else {
            assert(set[r] == set.last());
            let k = choose|k: int|
                0 <= k < n && set0[p].0@ == (#[trigger] out[k]).name@ && wants0[p] == column_want(
                    out[k],
                    beside[k],
                );
            assert(meaning::lower(out[k].name@) != meaning::lower(out[n].name@));
        }
    }
    assert forall|j: int| 0 <= j < keep.len() implies exists|k: int|
        0 <= k < n + 1 && (#[trigger] keep[j])@ == (#[trigger] out[k]).name@ by {
        let k = choose|k: int| 0 <= k < n && keep[j]@ == (#[trigger] out[k]).name@;
    }
    assert forall|k: int| 0 <= k < n + 1 implies (exists|p: int|
        0 <= p < set.len() && (#[trigger] set[p]).0@ == (#[trigger] out[k]).name@) || (keeps(
        of,
        out[k],
        beside[k],
    ) && exists|j: int| 0 <= j < keep.len() && (#[trigger] keep[j])@ == out[k].name@) by {
        if k < n {
            if exists|p: int| 0 <= p < set0.len() && (#[trigger] set0[p]).0@ == out[k].name@ {
                let p = choose|p: int|
                    0 <= p < set0.len() && (#[trigger] set0[p]).0@ == out[k].name@;
                assert(set[p] == set0[p]);
            }
        } else {
            assert(set[last] == set.last());
            assert(set[last].0@ == out[k].name@);
        }
    }
}

/// What `set_or_keep` does with one column keeps what is so of those before it.
pub proof fn lemma_projected_step(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    n: int,
    set0: Seq<(String, Term)>,
    wants0: Seq<spec_fn(Asked) -> Value>,
    keep0: Seq<String>,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
) -> (wants: Seq<spec_fn(Asked) -> Value>)
    requires
        projected(of, out, beside, n, set0, wants0, keep0),
        0 <= n < out.len(),
        apart(out),
        ({
            ||| set == set0 && keep.len() == keep0.len() + 1 && keep.drop_last() == keep0
                && keep.last()@ == out[n].name@ && keeps(of, out[n], beside[n])
            ||| keep == keep0 && set.len() == set0.len() + 1 && set.drop_last() == set0
                && set.last().0@ == out[n].name@ && is_set(
                of,
                set.last().1,
                column_want(out[n], beside[n]),
            )
        }),
    ensures
        projected(of, out, beside, n + 1, set, wants, keep),
{
    if set.len() == set0.len() {
        lemma_projected_kept(of, out, beside, n, set, wants0, keep0, keep);
        wants0
    } else {
        lemma_projected_set(of, out, beside, n, set0, wants0, keep, set);
        wants0.push(column_want(out[n], beside[n]))
    }
}

} // verus!
