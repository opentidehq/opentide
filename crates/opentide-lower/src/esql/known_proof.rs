//! What the list of the columns of a query is when one is set, taken away, or all are
//! forgotten: the columns that [`known_of`] reads of it, the first of a name counting.
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

use super::expr::Column;
use super::fits::{column_of, known_of, lemma_absent};
use super::meaning;
use super::value::Ty;
use opentide_semantics::value::Text;

verus! {

/// Whether each name of a list is there once.
pub(super) open spec fn unique_names(list: Seq<(String, Column)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < list.len() ==> (#[trigger] list[i]).0@ != (#[trigger] list[j]).0@
}

/// What a column is after it is forgotten: what is known of its type and of whether it
/// holds a list is nothing.
pub(super) open spec fn forgotten(c: meaning::Column) -> meaning::Column {
    meaning::Column { ty: Ty::Unknown, single: false, ..c }
}

/// Whether a list is another one with every column forgotten.
pub(super) open spec fn forgets(a: Seq<(String, Column)>, b: Seq<(String, Column)>) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int|
        0 <= j < a.len() ==> {
            &&& (#[trigger] b[j]).0@ == a[j].0@
            &&& b[j].1.stored@ == a[j].1.stored@
            &&& b[j].1.ty == Ty::Unknown
            &&& !b[j].1.one
        }
}

/// The list with the column of the first of a name replaced knows what it knew, and that
/// column.
pub(super) proof fn lemma_known_replace(
    list: Seq<(String, Column)>,
    i: int,
    name: Text,
    column: Column,
    fresh: Seq<(String, Column)>,
)
    requires
        0 <= i < list.len(),
        list[i].0@ == name,
        forall|j: int| 0 <= j < i ==> (#[trigger] list[j]).0@ != name,
        fresh.len() == list.len(),
        fresh[i].0@ == name,
        fresh[i].1 == column,
        forall|j: int| 0 <= j < list.len() && j != i ==> fresh[j] == list[j],
    ensures
        known_of(fresh) == known_of(list).insert(name, column_of(column)),
    decreases list.len(),
{
    let rest = list.drop_first();
    let rest_fresh = fresh.drop_first();
    if i == 0 {
        assert forall|j: int| 0 <= j < rest.len() implies rest_fresh[j] == rest[j] by {
            assert(rest_fresh[j] == fresh[j + 1]);
            assert(rest[j] == list[j + 1]);
        }
        assert(rest_fresh =~= rest);
        assert(known_of(fresh) =~= known_of(rest).insert(name, column_of(column)));
        assert(known_of(list) =~= known_of(rest).insert(name, column_of(list[0].1)));
        assert(known_of(fresh) =~= known_of(list).insert(name, column_of(column)));
    } else {
        assert(rest[i - 1] == list[i]);
        assert forall|j: int| 0 <= j < i - 1 implies (#[trigger] rest[j]).0@ != name by {
            assert(rest[j] == list[j + 1]);
        }
        assert forall|j: int| 0 <= j < rest.len() && j != i - 1 implies rest_fresh[j]
            == rest[j] by {
            assert(rest_fresh[j] == fresh[j + 1]);
            assert(rest[j] == list[j + 1]);
        }
        assert(rest_fresh[i - 1] == fresh[i]);
        lemma_known_replace(rest, i - 1, name, column, rest_fresh);
        assert(fresh[0] == list[0]);
        assert(list[0].0@ != name);
        assert(known_of(fresh) =~= known_of(list).insert(name, column_of(column)));
    }
}

/// The list with a column of a name that no other has knows what it knew, and that column.
pub(super) proof fn lemma_known_push(
    list: Seq<(String, Column)>,
    name: Text,
    column: Column,
    pushed: Seq<(String, Column)>,
)
    requires
        forall|j: int| 0 <= j < list.len() ==> (#[trigger] list[j]).0@ != name,
        pushed.len() == list.len() + 1,
        pushed[list.len() as int].0@ == name,
        pushed[list.len() as int].1 == column,
        forall|j: int| 0 <= j < list.len() ==> pushed[j] == list[j],
    ensures
        known_of(pushed) == known_of(list).insert(name, column_of(column)),
    decreases list.len(),
{
    if list.len() == 0 {
        let none = pushed.drop_first();
        assert(none.len() == 0);
        assert(known_of(none) == Map::<Text, meaning::Column>::empty());
        assert(pushed[0].0@ == name && pushed[0].1 == column);
        assert(known_of(pushed) =~= Map::empty().insert(name, column_of(column)));
    } else {
        let rest = list.drop_first();
        let rest_pushed = pushed.drop_first();
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]).0@ != name by {
            assert(rest[j] == list[j + 1]);
        }
        assert forall|j: int| 0 <= j < rest.len() implies rest_pushed[j] == rest[j] by {
            assert(rest_pushed[j] == pushed[j + 1]);
            assert(rest[j] == list[j + 1]);
        }
        assert(rest_pushed[rest.len() as int] == pushed[list.len() as int]);
        lemma_known_push(rest, name, column, rest_pushed);
        assert(pushed[0] == list[0]);
        assert(list[0].0@ != name);
        assert(known_of(pushed) =~= known_of(list).insert(name, column_of(column)));
    }
}

/// A list in which a name stands once, with it taken away, knows what it knew but for it.
pub(super) proof fn lemma_known_remove(list: Seq<(String, Column)>, i: int, name: Text)
    requires
        unique_names(list),
        0 <= i < list.len(),
        list[i].0@ == name,
    ensures
        known_of(list.remove(i)) == known_of(list).remove(name),
        unique_names(list.remove(i)),
    decreases list.len(),
{
    let rest = list.drop_first();
    assert forall|a: int, b: int| 0 <= a < b < rest.len() implies (#[trigger] rest[a]).0@ != (
    #[trigger] rest[b]).0@ by {
        assert(rest[a] == list[a + 1]);
        assert(rest[b] == list[b + 1]);
    }
    assert forall|a: int, b: int| 0 <= a < b < list.remove(i).len() implies (#[trigger] list.remove(
        i,
    )[a]).0@ != (#[trigger] list.remove(i)[b]).0@ by {
        let ia = if a < i {
            a
        } else {
            a + 1
        };
        let ib = if b < i {
            b
        } else {
            b + 1
        };
        assert(list.remove(i)[a] == list[ia]);
        assert(list.remove(i)[b] == list[ib]);
    }
    if i == 0 {
        assert(list.remove(0) =~= rest);
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]).0@ != name by {
            assert(rest[j] == list[j + 1]);
        }
        lemma_absent(rest, name);
        assert(known_of(list.remove(0)) =~= known_of(list).remove(name));
    } else {
        assert(rest[i - 1] == list[i]);
        lemma_known_remove(rest, i - 1, name);
        assert(list.remove(i).drop_first() =~= rest.remove(i - 1));
        assert(list.remove(i)[0] == list[0]);
        assert(list[0].0@ != name);
        assert(known_of(list.remove(i)) =~= known_of(list).remove(name));
    }
}

/// A list with every column forgotten knows the same names, each forgotten.
pub(super) proof fn lemma_known_forget(a: Seq<(String, Column)>, b: Seq<(String, Column)>)
    requires
        forgets(a, b),
    ensures
        known_of(b) == known_of(a).map_values(|c: meaning::Column| forgotten(c)),
    decreases a.len(),
{
    if a.len() > 0 {
        let (rest_a, rest_b) = (a.drop_first(), b.drop_first());
        assert forall|j: int| 0 <= j < rest_a.len() implies {
            &&& (#[trigger] rest_b[j]).0@ == rest_a[j].0@
            &&& rest_b[j].1.stored@ == rest_a[j].1.stored@
            &&& rest_b[j].1.ty == Ty::Unknown
            &&& !rest_b[j].1.one
        } by {
            assert(rest_b[j] == b[j + 1]);
            assert(rest_a[j] == a[j + 1]);
        }
        lemma_known_forget(rest_a, rest_b);
        assert(known_of(b) =~= known_of(a).map_values(|c: meaning::Column| forgotten(c)));
    }
}

} // verus!
