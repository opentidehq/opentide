//! What a `join()` of any number of fields keeps of its subquery's rows, and what its
//! nodes say: the words that [`joins_right`](super::joins_right) and
//! [`joins_pairs`](super::joins_pairs) share.
//!
//! The module keeps the first rows of the subquery, up to `limit`. On each it sets the
//! texts of the keys in columns of its own, the fields of `include`, and for a negated
//! join a mark; it keeps `max` rows of each key, and joins the rows of the query with
//! those.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::joins::{key_of, key_says};
#[cfg(verus_keep_ghost)]
use super::maps::says_map;
#[cfg(verus_keep_ghost)]
use super::{Shape, asked, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Clash, JoinKind as Kinds, KeepTies, ListKey, MissingKey as Missing, PastKeep,
};
use vstd::prelude::*;

verus! {

/// What a join asks of its subquery.
pub ghost struct Joining {
    /// The fields of the subquery that are its key.
    pub by: Seq<Text>,
    /// The fields that it adds, each once.
    pub inc: Seq<Text>,
    /// How many rows of one key are taken.
    pub max: nat,
    /// How many rows of the subquery are read.
    pub limit: nat,
    /// Whether a row carries the mark of a row found.
    pub hit: bool,
}

/// The column that holds the key's text number `i`.
pub open spec fn keyed(i: int) -> Text {
    seq!['$', 'k'] + decimal(i as nat)
}

/// The column that marks a row found.
pub open spec fn mark() -> Text {
    "$hit"@
}

/// Whether the names are ones that such a join can read and set.
pub open spec fn joinable(a: Joining) -> bool {
    &&& a.by.len() > 0
    &&& forall|i: int| 0 <= i < a.by.len() ==> (#[trigger] a.by[i]).len() > 0
    &&& forall|i: int| 0 <= i < a.inc.len() ==> (#[trigger] a.inc[i]).len() > 0
    &&& a.inc.no_duplicates()
    &&& a.max > 0
    &&& a.limit > 0
}

/// What an included field is given as: "For events in the subquery that do not have one
/// or more of the named include fields, the output will be the empty string".
pub open spec fn or_empty(v: Value) -> Value {
    if there(v) {
        v
    } else {
        Value::Str(Seq::empty())
    }
}

/// The same of a row, as a term says it.
pub open spec fn included_says(name: Text) -> spec_fn(Asked) -> Value {
    |q: Asked| or_empty(field(q, name))
}

/// What the row `r` of the right side has of the row `u` of the subquery, and nothing
/// else.
pub open spec fn carries(g: Ground, t: Shape, a: Joining, u: Record, r: Record) -> bool {
    &&& forall|i: int|
        0 <= i < a.by.len() ==> value_at(r, #[trigger] keyed(i)) == key_of(g, t, a.by[i], u)
    &&& forall|i: int|
        0 <= i < a.inc.len() ==> value_at(r, column_of(#[trigger] a.inc[i])) == or_empty(
            field(asked(g, t.query, t.cols, u), a.inc[i]),
        )
    &&& a.hit ==> value_at(r, mark()) == Value::Bool(true)
    &&& forall|c: Text|
        (forall|i: int| 0 <= i < a.by.len() ==> c != #[trigger] keyed(i)) && (forall|i: int|
            0 <= i < a.inc.len() ==> c != column_of(#[trigger] a.inc[i])) && !(a.hit && c == mark())
            ==> #[trigger] value_at(r, c) is Missing
}

/// Whether a row of the subquery has each field of the key.
pub open spec fn has_keys(g: Ground, t: Shape, by: Seq<Text>, u: Record) -> bool {
    forall|i: int| 0 <= i < by.len() ==> there(key_of(g, t, #[trigger] by[i], u))
}

/// Whether two rows of the subquery have one key.
pub open spec fn one_key(g: Ground, t: Shape, by: Seq<Text>, u: Record, v: Record) -> bool {
    forall|i: int| 0 <= i < by.len() ==> key_of(g, t, #[trigger] by[i], u) == key_of(g, t, by[i], v)
}

/// The rows of the right side, where `first` are the places of the rows of the subquery
/// that are read, and `at` the places in `first` of those that are kept: no row without
/// its key, at most `max` of one key, and `max` of it where one is left out.
pub open spec fn kept_rows(
    g: Ground,
    t: Shape,
    a: Joining,
    sub: Table,
    first: Seq<int>,
    at: Seq<int>,
    right: Table,
) -> bool {
    &&& first.no_duplicates()
    &&& forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len()
    &&& first.len() == if sub.len() < a.limit {
        sub.len()
    } else {
        a.limit
    }
    &&& at.no_duplicates()
    &&& at.len() == right.len()
    &&& forall|r: int|
        0 <= r < at.len() ==> 0 <= #[trigger] at[r] < first.len() && carries(
            g,
            t,
            a,
            sub[first[at[r]]].row,
            right[r].row,
        ) && has_keys(g, t, a.by, sub[first[at[r]]].row)
    &&& forall|x: int|
        0 <= x < first.len() && has_keys(g, t, a.by, sub[#[trigger] first[x]].row) ==> {
            let of = at.filter(|y: int| one_key(g, t, a.by, sub[first[x]].row, sub[first[y]].row));
            of.len() <= a.max && (!at.contains(x) ==> of.len() == a.max)
        }
}

/// The node for the first rows of the subquery, up to `limit`.
pub open spec fn first_plan(p: means::Plan, j_sub: formal::Json, limit: nat) -> bool {
    p matches means::Plan::Keep { input, n, per, order, ties, past } && {
        &&& says_plan(j_sub, *input)
        &&& n == means::Choice::Set(limit)
        &&& per.terms.len() == 0
        &&& per.missing is None
        &&& per.list == means::Choice::Set(ListKey::Whole)
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
    }
}

/// The three nodes over the subquery: its first rows, `of` set on each and nothing else
/// kept, and `max` rows of each key.
pub open spec fn right_plan(
    p: means::Plan,
    j_sub: formal::Json,
    a: Joining,
    of: Seq<(String, Term)>,
) -> bool {
    p matches means::Plan::Keep { input, n, per, order, ties, past } && {
        &&& n == means::Choice::Set(a.max)
        &&& per.terms == Seq::new(a.by.len(), |i: int| means::Term::Field(keyed(i), None))
        &&& per.missing == Some(means::Choice::Set(Missing::Drop))
        &&& per.list == means::Choice::Set(ListKey::Whole)
        &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
        &&& exists|j_first: formal::Json|
            #![trigger says_map(*input, j_first, of, Some(Seq::<Text>::empty()), Seq::empty())]
            says_map(*input, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()) && forall|
                q: means::Plan,
            | #[trigger]
                says_plan(j_first, q) ==> first_plan(q, j_sub, a.limit)
    }
}

/// What is set on each row: the texts of the keys, the included fields, and the mark.
pub open spec fn sets_right(names: Names, t: Shape, a: Joining, of: Seq<(String, Term)>) -> bool {
    &&& of.len() == a.by.len() + a.inc.len() + if a.hit {
        1int
    } else {
        0
    }
    &&& forall|i: int|
        0 <= i < a.by.len() ==> (#[trigger] of[i]).0@ == keyed(i) && worth_there(
            names,
            t.query,
            t.cols,
            of[i].1,
            key_says(a.by[i]),
        )
    &&& forall|i: int|
        0 <= i < a.inc.len() ==> (#[trigger] of[a.by.len() + i]).0@ == column_of(a.inc[i])
            && worth_there(names, t.query, t.cols, of[a.by.len() + i].1, included_says(a.inc[i]))
    &&& a.hit ==> of.last().0@ == mark() && worth_there(
        names,
        t.query,
        t.cols,
        of.last().1,
        |q: Asked| Value::Bool(true),
    )
}

/// The node that joins the rows of the query with those: `mains` are the terms of the
/// keys over the query's rows.
pub open spec fn pair_plan(
    p: means::Plan,
    j_main: formal::Json,
    j_sub: formal::Json,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    left: bool,
) -> bool {
    p matches means::Plan::Join {
        kind,
        left: l,
        right: r,
        on,
        missing,
        list,
        condition,
        names,
        clash,
    } && {
        &&& kind == if left {
            Kinds::Left
        } else {
            Kinds::Inner
        }
        &&& says_plan(j_main, *l)
        &&& right_plan(*r, j_sub, a, of)
        &&& mains.len() == a.by.len()
        &&& on.len() == a.by.len()
        &&& forall|i: int|
            0 <= i < on.len() ==> says_term(mains[i].formal(), (#[trigger] on[i]).0) && on[i].1
                == means::Term::Field(keyed(i), None)
        &&& missing == Some(
            means::Choice::Set(
                if left {
                    Missing::Alone
                } else {
                    Missing::Drop
                },
            ),
        )
        &&& list == means::Choice::Set(ListKey::Whole)
        &&& condition is None
        &&& names == Map::<Text, Text>::empty()
        &&& a.inc.len() > 0 ==> clash == means::Choice::Set(Clash::Right)
    }
}

} // verus!
