//! The names that the lowering gives the right side's columns after a `join` (#5243), one
//! column after the other, and that they are those of the meaning ([`names_beside`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::json as formal;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::abreast::{names_map, names_read};
use super::beside::{
    all_plain, each_once, hidden, left_out, lemma_named, lemma_right_kept, lemma_was_there,
    names_beside, plain_sides,
};
use super::meaning::Tabled;
use super::meaning::tables::joined::{right_kept, right_name, right_named};
use super::meaning::tables::rows::has_column;
use super::types::Type;
use crate::made::nodes::by_name;

verus! {

/// Those of some right columns that a `join` keeps.
pub(in crate::kql) open spec fn kept_of(
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
) -> Seq<(Text, Type)> {
    right.filter(|c: (Text, Type)| !left_out(pairs, looks_up, c.0))
}

/// What the first `n` right columns become.
pub(in crate::kql) open spec fn named_until(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= right.len() {
        let before = named_until(left, right, pairs, looks_up, (n - 1) as nat);
        let (name, ty) = right[n - 1];
        if left_out(pairs, looks_up, name) {
            before
        } else {
            before.push((right_name(left, left + right + before, name), ty))
        }
    } else {
        Seq::empty()
    }
}

/// The new names of the first `n` right columns, each after the one that it is for.
pub(in crate::kql) open spec fn new_names(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
) -> Seq<(Text, Text)>
    decreases n,
{
    if 0 < n <= right.len() {
        let before = new_names(left, right, pairs, looks_up, (n - 1) as nat);
        let name = right[n - 1].0;
        if !has_column(left, name) {
            before
        } else if left_out(pairs, looks_up, name) {
            if pairs.contains((name, name)) {
                before
            } else {
                before.push((name, hidden(name)))
            }
        } else {
            let named = named_until(left, right, pairs, looks_up, (n - 1) as nat);
            before.push((name, right_name(left, left + right + named, name)))
        }
    } else {
        Seq::empty()
    }
}

/// Of the first `n` right columns those that go again, by the names they have then.
pub(in crate::kql) open spec fn gone_names(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
) -> Seq<Text>
    decreases n,
{
    if 0 < n <= right.len() {
        let before = gone_names(left, right, pairs, looks_up, (n - 1) as nat);
        let name = right[n - 1].0;
        if !left_out(pairs, looks_up, name) {
            before
        } else if !has_column(left, name) {
            before.push(name)
        } else if pairs.contains((name, name)) {
            before
        } else {
            before.push(hidden(name))
        }
    } else {
        Seq::empty()
    }
}

/// One right column more.
proof fn lemma_kept_next(right: Seq<(Text, Type)>, pairs: Seq<(Text, Text)>, looks_up: bool, n: nat)
    requires
        n < right.len(),
    ensures
        kept_of(right.take(n as int + 1), pairs, looks_up) == if left_out(
            pairs,
            looks_up,
            right[n as int].0,
        ) {
            kept_of(right.take(n as int), pairs, looks_up)
        } else {
            kept_of(right.take(n as int), pairs, looks_up).push(right[n as int])
        },
{
    reveal(Seq::filter);
    let all = right.take(n as int + 1);
    assert(all.drop_last() =~= right.take(n as int));
    assert(all.last() == right[n as int]);
}

/// The names of the first columns are the same whatever comes after them.
proof fn lemma_named_before(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    a: Seq<(Text, Type)>,
    b: Seq<(Text, Type)>,
    n: nat,
)
    requires
        n <= a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> a[i] == b[i],
    ensures
        right_named(left, right, a, n) == right_named(left, right, b, n),
    decreases n,
{
    if n > 0 {
        lemma_named_before(left, right, a, b, (n - 1) as nat);
        assert(a[n - 1] == b[n - 1]);
    }
}

/// What the columns become is what the meaning says of those that are kept.
proof fn lemma_named_until(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
)
    requires
        n <= right.len(),
    ensures
        ({
            let kept = kept_of(right.take(n as int), pairs, looks_up);
            named_until(left, right, pairs, looks_up, n) == right_named(
                left,
                right,
                kept,
                kept.len(),
            )
        }),
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        let was = (n - 1) as nat;
        let before = kept_of(right.take(was as int), pairs, looks_up);
        let kept = kept_of(right.take(n as int), pairs, looks_up);
        lemma_named_until(left, right, pairs, looks_up, was);
        lemma_kept_next(right, pairs, looks_up, was);
        if !left_out(pairs, looks_up, right[was as int].0) {
            lemma_named_before(left, right, before, kept, before.len());
            assert(kept.last() == right[was as int]);
        }
    } else {
        assert(right.take(0) =~= Seq::empty());
    }
}

/// The right columns that are kept, as the meaning says it.
pub(in crate::kql) proof fn lemma_kept_of(
    left: Seq<(Text, Type)>,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
)
    ensures
        ({
            let kept = right_kept(u, pairs, looks_up);
            &&& kept_of(u.columns, pairs, looks_up) == kept
            &&& named_until(left, u.columns, pairs, looks_up, u.columns.len()) == right_named(
                left,
                u.columns,
                kept,
                kept.len(),
            )
        }),
{
    let right = u.columns;
    let a = |c: (Text, Type)| !left_out(pairs, looks_up, c.0);
    let b = |c: (Text, Type)|
        !(looks_up && exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == c.0);
    assert(a =~= b);
    lemma_named_until(left, right, pairs, looks_up, right.len());
    assert(right.take(right.len() as int) =~= right);
}

/// What is known of the new names and of what goes, of the first `n` right columns.
pub(in crate::kql) open spec fn names_say(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
) -> bool {
    let kept = kept_of(right.take(n as int), pairs, looks_up);
    let named = named_until(left, right, pairs, looks_up, n);
    let names = new_names(left, right, pairs, looks_up, n);
    let gone = gone_names(left, right, pairs, looks_up, n);
    &&& kept.len() == named.len()
    &&& forall|i: int|
        0 <= i < kept.len() && has_column(left, (#[trigger] kept[i]).0) ==> names.contains(
            (kept[i].0, named[i].0),
        )
    &&& forall|m: int|
        0 <= m < n && left_out(pairs, looks_up, (#[trigger] right[m]).0) ==> {
            let c = right[m].0;
            if !has_column(left, c) {
                gone.contains(c)
            } else {
                !pairs.contains((c, c)) ==> names.contains((c, hidden(c))) && gone.contains(
                    hidden(c),
                )
            }
        }
    &&& forall|k: int|
        0 <= k < names.len() ==> {
            let c = (#[trigger] names[k]).0;
            &&& is_first(right, n, c)
            &&& has_column(left, c)
            &&& left_out(pairs, looks_up, c) ==> !pairs.contains((c, c))
        }
    &&& forall|g: Text| #[trigger]
        gone.contains(g) ==> {
            ||| !has_column(left, g) && has_column(right, g) && left_out(pairs, looks_up, g)
            ||| exists|c: Text| #[trigger] hidden(c) == g && has_column(right, c)
        }
}

/// Whether one of the first `n` columns has a name.
pub(in crate::kql) open spec fn is_first(right: Seq<(Text, Type)>, n: nat, c: Text) -> bool {
    exists|m: int| 0 <= m < n && m < right.len() && (#[trigger] right[m]).0 == c
}

/// A list with one more has what it had.
proof fn lemma_has_still<T>(of: Seq<T>, more: T)
    ensures
        forall|x: T| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more,
{
    assert forall|x: T| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more by {
        let all = of.push(more);
        if of.contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
            assert(all[i] == x);
        }
        if x == more {
            assert(all[of.len() as int] == x);
        }
        if all.contains(x) && x != more {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            assert(of[i] == x);
        }
    }
}

/// That it holds of each number of them.
proof fn lemma_names_say(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
)
    requires
        n <= right.len(),
    ensures
        names_say(left, right, pairs, looks_up, n),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(right.take(0) =~= Seq::empty());
    } else {
        let was = (n - 1) as nat;
        lemma_names_say(left, right, pairs, looks_up, was);
        lemma_kept_next(right, pairs, looks_up, was);
        let c = right[was as int].0;
        let old_names = new_names(left, right, pairs, looks_up, was);
        let old_gone = gone_names(left, right, pairs, looks_up, was);
        let names = new_names(left, right, pairs, looks_up, n);
        let gone = gone_names(left, right, pairs, looks_up, n);
        lemma_has_still(old_names, (c, hidden(c)));
        lemma_has_still(
            old_names,
            (c, right_name(left, left + right + named_until(left, right, pairs, looks_up, was), c)),
        );
        lemma_has_still(old_gone, c);
        lemma_has_still(old_gone, hidden(c));
        assert(has_column(right, c)) by {
            assert(right[was as int].0 == c);
        }
        assert(is_first(right, n, c)) by {
            assert(right[was as int].0 == c);
        }
        assert forall|x: Text| is_first(right, was, x) implies #[trigger] is_first(right, n, x) by {
            let m = choose|m: int| 0 <= m < was && m < right.len() && (#[trigger] right[m]).0 == x;
            assert(right[m].0 == x);
        }
        assert forall|k: int| 0 <= k < names.len() implies {
            let c = (#[trigger] names[k]).0;
            &&& is_first(right, n, c)
            &&& has_column(left, c)
            &&& left_out(pairs, looks_up, c) ==> !pairs.contains((c, c))
        } by {
            if k < old_names.len() {
                assert(names[k] == old_names[k]);
                assert(is_first(right, was, old_names[k].0));
            }
        }
    }
}

/// No two new names are for one column.
proof fn lemma_names_once(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    n: nat,
)
    requires
        n <= right.len(),
        each_once(right),
    ensures
        once(new_names(left, right, pairs, looks_up, n)),
    decreases n,
{
    if n > 0 {
        let was = (n - 1) as nat;
        lemma_names_once(left, right, pairs, looks_up, was);
        lemma_names_say(left, right, pairs, looks_up, was);
        let (before, names) = (
            new_names(left, right, pairs, looks_up, was),
            new_names(left, right, pairs, looks_up, n),
        );
        assert forall|a: int, b: int| 0 <= a < b < names.len() implies (#[trigger] names[a]).0 != (
        #[trigger] names[b]).0 by {
            assert(names[a] == before[a]);
            if b < before.len() {
                assert(names[b] == before[b]);
            } else {
                assert(is_first(right, was, before[a].0));
                let m = choose|m: int|
                    0 <= m < was && m < right.len() && (#[trigger] right[m]).0 == before[a].0;
                assert(right[m].0 != right[was as int].0);
            }
        }
    }
}

/// Whether no two of these are for one name.
pub(in crate::kql) open spec fn once(names: Seq<(Text, Text)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < names.len() ==> (#[trigger] names[a]).0 != (#[trigger] names[b]).0
}

/// The texts of some names.
pub(in crate::kql) open spec fn texts_of(names: Seq<(String, String)>) -> Seq<(Text, Text)> {
    names.map_values(|n: (String, String)| (n.0@, n.1@))
}

/// A member of an object whose names are all different.
proof fn lemma_member(of: Seq<(Text, formal::Json)>, k: int)
    requires
        0 <= k < of.len(),
        forall|a: int, b: int|
            0 <= a < b < of.len() ==> (#[trigger] of[a]).0 != (#[trigger] of[b]).0,
    ensures
        opentide_semantics::canonical::member(of, of[k].0) == Some(of[k].1),
    decreases of.len(),
{
    if k < of.len() - 1 {
        let rest = of.drop_last();
        assert(rest[k] == of[k]);
        assert(of[k].0 != of[of.len() - 1].0);
        lemma_member(rest, k);
    }
}

/// The module reads each new name as it is written.
pub(in crate::kql) proof fn lemma_names_map(names: Seq<(String, String)>)
    requires
        once(texts_of(names)),
        names_read(names),
    ensures
        forall|a: Text, b: Text| #[trigger]
            texts_of(names).contains((a, b)) ==> names_map(names).contains_key(a) && names_map(
                names,
            )[a] == b,
        forall|a: Text| #[trigger]
            names_map(names).contains_key(a) ==> exists|k: int|
                0 <= k < names.len() && (#[trigger] texts_of(names)[k]).0 == a,
{
    let j = by_name(names);
    let of = j->Object_0;
    let texts = texts_of(names);
    let all = of.map_values(|m: (Text, formal::Json)| m.0);
    assert forall|a: int, b: int| 0 <= a < b < of.len() implies (#[trigger] of[a]).0 != (
    #[trigger] of[b]).0 by {
        assert(of[a].0 == texts[a].0 && of[b].0 == texts[b].0);
    }
    assert forall|a: Text, b: Text| #[trigger] texts.contains((a, b)) implies names_map(
        names,
    ).contains_key(a) && names_map(names)[a] == b by {
        let k = choose|k: int| 0 <= k < texts.len() && texts[k] == (a, b);
        assert(all[k] == a);
        lemma_member(of, k);
        assert(of[k] == (a, formal::Json::Str(b)));
    }
    assert forall|a: Text| #[trigger] names_map(names).contains_key(a) implies exists|k: int|
        0 <= k < names.len() && (#[trigger] texts[k]).0 == a by {
        assert(all.to_set().contains(a));
        let k = choose|k: int| 0 <= k < all.len() && all[k] == a;
        assert(texts[k].0 == a);
    }
}

/// The names that the lowering gives are those of the meaning.
pub(in crate::kql) proof fn lemma_names_beside(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Seq<(String, String)>,
    gone: Seq<Text>,
)
    requires
        plain_sides(t, u),
        texts_of(names) == new_names(t.columns, u.columns, pairs, looks_up, u.columns.len()),
        gone == gone_names(t.columns, u.columns, pairs, looks_up, u.columns.len()),
        names.len() == 0 || names_read(names),
    ensures
        names_beside(
            t,
            u,
            pairs,
            looks_up,
            if names.len() == 0 {
                Map::empty()
            } else {
                names_map(names)
            },
            gone,
        ),
{
    let (left, right) = (t.columns, u.columns);
    let map = if names.len() == 0 {
        Map::<Text, Text>::empty()
    } else {
        names_map(names)
    };
    let texts = texts_of(names);
    let kept = right_kept(u, pairs, looks_up);
    let named = right_named(left, right, kept, kept.len());
    lemma_names_say(left, right, pairs, looks_up, right.len());
    lemma_names_once(left, right, pairs, looks_up, right.len());
    lemma_kept_of(left, u, pairs, looks_up);
    lemma_right_kept(u, pairs, looks_up);
    assert(right.take(right.len() as int) =~= right);
    if names.len() > 0 {
        lemma_names_map(names);
    }
    assert(forall|a: Text, b: Text| #[trigger]
        texts.contains((a, b)) ==> map.contains_key(a) && map[a] == b);
    assert forall|a: Text| #[trigger] map.contains_key(a) implies has_column(right, a)
        && has_column(left, a) && (left_out(pairs, looks_up, a) ==> !pairs.contains((a, a))) by {
        let k = choose|k: int| 0 <= k < names.len() && (#[trigger] texts[k]).0 == a;
        assert(is_first(right, right.len(), texts[k].0));
    }
    assert forall|i: int| 0 <= i < kept.len() implies {
        let c = (#[trigger] kept[i]).0;
        &&& map.contains_key(c) == has_column(left, c)
        &&& map.contains_key(c) ==> map[c] == named[i].0
    } by {
        if has_column(left, kept[i].0) {
            assert(texts.contains((kept[i].0, named[i].0)));
        }
    }
    assert forall|m: int|
        0 <= m < right.len() && left_out(pairs, looks_up, (#[trigger] right[m]).0) implies {
        let c = right[m].0;
        if has_column(left, c) && !pairs.contains((c, c)) {
            map.contains_key(c) && map[c] == hidden(c) && gone.contains(hidden(c))
        } else {
            !map.contains_key(c) && (has_column(left, c) || gone.contains(c))
        }
    } by {
        let c = right[m].0;
        if has_column(left, c) && !pairs.contains((c, c)) {
            assert(texts.contains((c, hidden(c))));
        }
    }
}

} // verus!
