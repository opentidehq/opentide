//! What a node that writes columns leaves of those a row had: the lemmas that
//! say which columns of its input a row it gives was made from.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{names_it, staying};
#[cfg(verus_keep_ghost)]
use crate::records::lemma_texts;
use crate::value::*;

verus! {

/// The names of some columns.
pub open spec fn names_in(of: Record) -> ISet<Text> {
    ISet::new(|name: Text| holds(of, name))
}

/// What a row has once a column is set.
pub proof fn lemma_with(r: Record, name: Text, v: Value, c: Text)
    ensures
        holds(with(r, name, v), c) == (c == name || holds(r, c)),
        value_at(with(r, name, v), c) == if c == name {
            v
        } else {
            value_at(r, c)
        },
    decreases r.len(),
{
    let all = with(r, name, v);
    lemma_place(r, c);
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_place(rest, c);
        match texts(r.last().0, name) {
            Order::Before => {
                assert(all.drop_last() =~= r);
            },
            Order::Tied => {
                lemma_texts(r.last().0, name);
                assert(all.drop_last() =~= rest);
            },
            Order::After => {
                lemma_with(rest, name, v, c);
                lemma_texts(r.last().0, name);
                assert(all.drop_last() =~= with(rest, name, v));
                lemma_place(with(rest, name, v), c);
            },
        }
    } else {
        assert(all.drop_last() =~= r);
        assert(place(r, c) == -1);
        assert(all.last() == (name, v));
    }
}

/// What a row has once several are.
pub proof fn lemma_over(r: Record, other: Record, c: Text)
    ensures
        holds(over(r, other), c) == (holds(other, c) || holds(r, c)),
        value_at(over(r, other), c) == if holds(other, c) {
            value_at(other, c)
        } else {
            value_at(r, c)
        },
    decreases other.len(),
{
    if other.len() > 0 {
        let rest = other.drop_last();
        lemma_over(r, rest, c);
        lemma_with(over(r, rest), other.last().0, other.last().1, c);
        lemma_place(rest, c);
    }
}

/// Columns that are set are not asked of the row they are set in.
pub proof fn over_near(a: Record, b: Record, other: Record, columns: Columns)
    requires
        near(a, b, columns.but(names_in(other))),
    ensures
        near(over(a, other), over(b, other), columns),
{
    assert forall|c: Text| #[trigger] columns.names.contains(c) implies same_in(
        over(a, other),
        over(b, other),
        c,
    ) by {
        lemma_over(a, other, c);
        lemma_over(b, other, c);
        if !holds(other, c) {
            assert(columns.but(names_in(other)).names.contains(c));
        }
    }
}

/// A column that is set is not asked of the row it is set in.
pub proof fn with_near(a: Record, b: Record, name: Text, v: Value, columns: Columns)
    requires
        near(a, b, columns.but(iset![name])),
    ensures
        near(with(a, name, v), with(b, name, v), columns),
{
    assert forall|c: Text| #[trigger] columns.names.contains(c) implies same_in(
        with(a, name, v),
        with(b, name, v),
        c,
    ) by {
        lemma_with(a, name, v, c);
        lemma_with(b, name, v, c);
        if c != name {
            assert(columns.but(iset![name]).names.contains(c));
        }
    }
}

/// A record holds the names it lists.
pub proof fn lemma_listed(of: Record, name: Text)
    ensures
        holds(of, name) <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == name,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_listed(rest, name);
        if holds(rest, name) {
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
            assert(of[i].0 == name);
        }
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == name {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == name;
            if i < rest.len() {
                assert(rest[i].0 == name);
            }
        }
    }
}

/// What a row has once some of its columns are left out.
pub proof fn lemma_left(r: Record, keep: spec_fn((Text, Value)) -> bool, c: Text)
    requires
        forall|n: Text, x: Value, y: Value| #[trigger] keep((n, x)) == #[trigger] keep((n, y)),
    ensures
        holds(r.filter(keep), c) == (holds(r, c) && keep((c, Value::Missing))),
        holds(r.filter(keep), c) ==> value_at(r.filter(keep), c) == value_at(r, c),
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_left(rest, keep, c);
        lemma_place(rest, c);
        lemma_place(rest.filter(keep), c);
        assert(keep((r.last().0, r.last().1)) == keep((r.last().0, Value::Missing)));
        if keep(r.last()) {
            assert(r.filter(keep) == rest.filter(keep).push(r.last()));
            assert(r.filter(keep).drop_last() =~= rest.filter(keep));
        }
    }
}

/// The columns that `keep` and `drop` may leave. A pattern names columns that
/// nobody can list, so it is taken to keep any and to drop none: one that it
/// does take away is asked for though nothing needs it, never the reverse.
pub open spec fn staying_names(
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
) -> ISet<Text> {
    ISet::new(
        |c: Text|
            !drop.names.contains(c) && match keep {
                Some(of) => of.like.len() > 0 || of.names.contains(c),
                None => true,
            },
    )
}

/// Columns that do not stay are not asked for.
pub proof fn staying_near(
    a: Record,
    b: Record,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
    columns: Columns,
)
    requires
        near(a, b, columns.among(staying_names(keep, drop))),
    ensures
        near(staying(a, keep, drop), staying(b, keep, drop), columns),
{
    let left = columns.among(staying_names(keep, drop));
    let stays = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(a, keep, drop) == a.filter(stays));
    assert(staying(b, keep, drop) == b.filter(stays));
    assert forall|c: Text| #[trigger] columns.names.contains(c) implies same_in(
        staying(a, keep, drop),
        staying(b, keep, drop),
        c,
    ) by {
        lemma_left(a, stays, c);
        lemma_left(b, stays, c);
        if stays((c, Value::Missing)) {
            assert(left.names.contains(c));
        }
    }
}

} // verus!
