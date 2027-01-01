//! What a query names: values by name, and names alone. Both give what they
//! hold in the names' order, which is the order of their characters.

use std::cmp::Ordering;
use std::slice::Iter;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// Values by name, in the names' order: one value for each name.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct Named<V> {
    all: Vec<(String, V)>,
}

/// Names, each once, in their order.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub(super) struct Names {
    all: Vec<String>,
}

#[verus_verify]
impl<V> Default for Named<V> {
    #[verus_spec(r =>
        ensures
            forall|name: Seq<char>| (#[trigger] r.at(name)) is None,
    )]
    fn default() -> Self {
        Self { all: Vec::new() }
    }
}

#[verus_verify]
impl<V> Named<V> {
    #[rustfmt::skip]
    verus! {

/// The value of a name.
pub closed spec fn at(self, name: Seq<char>) -> Option<V> {
    first(self.all@, name)
}

} // verus!

    /// Where a name is, or where it would stand.
    #[verus_spec(r =>
        ensures
            r.0 <= self.all@.len(),
            r.1 ==> r.0 < self.all@.len() && self.all@[r.0 as int].0@ == name@,
            forall|k: int| 0 <= k < r.0 ==> (#[trigger] self.all@[k]).0@ != name@,
            !r.1 ==> self.at(name@) is None,
            !r.1 ==> forall|k: int| 0 <= k < self.all@.len() ==> (#[trigger] self.all@[k]).0@ != name@,
    )]
    fn place(&self, name: &str) -> (usize, bool) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.all@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.all@[k]).0@ != name@,
            decreases self.all@.len() - i,
        ))]
        while i < self.all.len() {
            if self.all[i].0.as_str() == name {
                return (i, true);
            }
            i += 1;
        }
        // It is not there: before the first name that comes after it.
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.all@.len(),
                forall|k: int| 0 <= k < self.all@.len() ==> (#[trigger] self.all@[k]).0@ != name@,
            decreases self.all@.len() - i,
        ))]
        while i < self.all.len() && matches!(self.all[i].0.as_str().cmp(name), Ordering::Less) {
            i += 1;
        }
        proof! { lemma_first_none(self.all@, name@); }
        (i, false)
    }

    /// Whether no name has a value.
    // unproved(no-promise): `beside_tables` asks it whether the search has named stages
    #[verus_spec]
    pub(super) fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    /// The value of a name.
    #[verus_spec(r =>
        ensures
            match r {
                Some(v) => self.at(name@) == Some(*v),
                None => self.at(name@) is None,
            },
    )]
    pub(super) fn get(&self, name: &str) -> Option<&V> {
        let (i, found) = self.place(name);
        if found {
            proof! { lemma_first_at(self.all@, name@, i as int); }
            Some(&self.all[i].1)
        } else {
            None
        }
    }

    /// Whether a name has a value.
    #[verus_spec(r =>
        ensures
            r == self.at(name@) is Some,
    )]
    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    /// Gives a name a value, over the one it has.
    #[verus_spec(
        ensures
            forall|other: Seq<char>| #[trigger]
                final(self).at(other) == if other == name@ {
                    Some(value)
                } else {
                    old(self).at(other)
                },
    )]
    pub(super) fn insert(&mut self, name: String, value: V) {
        let (i, found) = self.place(name.as_str());
        proof_decl! { let ghost before = self.all@; }
        proof_decl! { let ghost entry = (name, value); }
        if found {
            self.all[i] = (name, value);
            proof! {
                assert(self.all@ =~= before.update(i as int, entry));
                assert forall|other: Seq<char>| #[trigger]
                    first(self.all@, other) == if other == entry.0@ {
                        Some(entry.1)
                    } else {
                        first(before, other)
                    } by {
                    lemma_first_update(before, i as int, entry, other);
                }
            }
        } else {
            self.all.insert(i, (name, value));
            proof! {
                assert(self.all@ =~= before.insert(i as int, entry));
                assert forall|other: Seq<char>| #[trigger]
                    first(self.all@, other) == if other == entry.0@ {
                        Some(entry.1)
                    } else {
                        first(before, other)
                    } by {
                    lemma_first_insert(before, i as int, entry, other);
                }
            }
        }
    }

    /// The value of a name, to change: the type's default where it has none.
    #[verus_spec(r =>
        ensures
            match old(self).at(name@) {
                Some(v) => *r == v,
                None => call_ensures(V::default, (), *r),
            },
            final(self).at(name@) == Some(*final(r)),
            forall|other: Seq<char>| other != name@ ==> #[trigger]
                final(self).at(other) == old(self).at(other),
    )]
    pub(super) fn or_default(&mut self, name: String) -> &mut V
    where
        V: Default,
    {
        let (i, found) = self.place(name.as_str());
        proof_decl! { let ghost before = self.all@; }
        proof_decl! { let ghost added = name; }
        if !found {
            self.all.insert(i, (name, V::default()));
        }
        proof_decl! { let ghost kept = self.all@; }
        proof! {
            let key = kept[i as int].0;
            assert forall|k: int| 0 <= k < i implies (#[trigger] kept[k]).0@ != added@ by {
                assert(kept[k] == before[k]);
            }
            lemma_first_at(kept, added@, i as int);
            if found {
                lemma_first_at(before, added@, i as int);
            } else {
                assert(kept =~= before.insert(i as int, kept[i as int]));
                assert forall|other: Seq<char>| other != added@ implies #[trigger]
                    first(kept, other) == first(before, other) by {
                    lemma_first_insert(before, i as int, kept[i as int], other);
                }
            }
            assert forall|value: V|
                #![trigger kept.update(i as int, (key, value))]
                first(kept.update(i as int, (key, value)), added@) == Some(value) && forall|
                    other: Seq<char>,
                |
                    other != added@ ==> #[trigger] first(
                        kept.update(i as int, (key, value)),
                        other,
                    ) == first(before, other) by {
                lemma_first_update(kept, i as int, (key, value), added@);
                assert forall|other: Seq<char>| other != added@ implies #[trigger] first(
                    kept.update(i as int, (key, value)),
                    other,
                ) == first(before, other) by {
                    lemma_first_update(kept, i as int, (key, value), other);
                }
            }
        }
        &mut self.all[i].1
    }

    /// Where a name is.
    #[verus_spec(r =>
        ensures
            match r {
                Some(n) => n < self.entries().len() && self.entries()[n as int].0@ == name@,
                None => forall|k: int| 0 <= k < self.entries().len()
                    ==> (#[trigger] self.entries()[k]).0@ != name@,
            },
    )]
    pub(super) fn find(&self, name: &str) -> Option<usize> {
        let (i, found) = self.place(name);
        if found { Some(i) } else { None }
    }

    /// Where a name is, with this value where it had none.
    #[verus_spec(r =>
        ensures
            r < final(self).entries().len(),
            final(self).entries()[r as int].0@ == name@,
            final(self).entries() == old(self).entries() || {
                &&& r <= old(self).entries().len()
                &&& final(self).entries() == old(self).entries().insert(r as int, final(self).entries()[r as int])
                &&& final(self).entries()[r as int].1 == value
                &&& forall|k: int| 0 <= k < old(self).entries().len()
                    ==> (#[trigger] old(self).entries()[k]).0@ != name@
            },
    )]
    pub(super) fn place_for(&mut self, name: String, value: V) -> usize {
        let (i, found) = self.place(name.as_str());
        if !found {
            self.all.insert(i, (name, value));
        }
        i
    }

    /// The same names with the same values.
    #[verus_spec(r =>
        ensures
            r.entries() == self.entries(),
    )]
    pub(super) fn copied(&self) -> Self
    where
        V: Copy,
    {
        let mut all: Vec<(String, V)> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all@.len() <= self.all@.len(),
                all@ == self.all@.take(all@.len() as int),
            decreases self.all@.len() - all@.len(),
        ))]
        while all.len() < self.all.len() {
            let n = all.len();
            let (name, value) = &self.all[n];
            all.push((name.clone(), *value));
            proof! { assert(all@ =~= self.all@.take(n + 1)); }
        }
        proof! { assert(self.all@.take(all@.len() as int) =~= self.all@); }
        Self { all }
    }

    /// The value at a place, to change.
    #[verus_spec(r =>
        requires
            n < old(self).entries().len(),
        ensures
            *r == old(self).entries()[n as int].1,
            final(self).entries() == old(self).entries().update(
                n as int,
                (old(self).entries()[n as int].0, *final(r)),
            ),
    )]
    pub(super) fn at_mut(&mut self, n: usize) -> &mut V {
        &mut self.all[n].1
    }

    /// Every name with its value, in the names' order.
    #[verus_spec(r =>
        ensures
            r.remaining() == self.entries().as_ref(),
            r.decrease() is Some,
    )]
    pub(super) fn iter(&self) -> Iter<'_, (String, V)> {
        self.all.as_slice().iter()
    }

    /// The same, as a list.
    #[verus_spec(r =>
        ensures
            r@ == self.entries(),
    )]
    pub(super) fn all(&self) -> &[(String, V)] {
        self.all.as_slice()
    }

    #[rustfmt::skip]
    verus! {

/// Every name with its value, as they are kept.
pub closed spec fn entries(self) -> Seq<(String, V)> {
    self.all@
}

} // verus!
}

#[verus_verify]
impl Names {
    #[rustfmt::skip]
    verus! {

/// Whether it has a name.
pub closed spec fn has(self, name: Seq<char>) -> bool {
    exists|k: int| 0 <= k < self.all@.len() && (#[trigger] self.all@[k])@ == name
}

/// Every name, as they are kept.
pub closed spec fn entries(self) -> Seq<String> {
    self.all@
}

} // verus!

    /// No names.
    #[verus_spec(r =>
        ensures
            r.entries().len() == 0,
            forall|name: Seq<char>| !#[trigger] r.has(name),
    )]
    pub(super) fn none() -> Self {
        Self { all: Vec::new() }
    }

    #[verus_spec(r =>
        ensures
            r == self.has(name@),
    )]
    pub(super) fn contains(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.all@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.all@[k])@ != name@,
            decreases self.all@.len() - i,
        ))]
        while i < self.all.len() {
            if self.all[i].as_str() == name {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Adds a name, where it is not there.
    #[verus_spec(
        ensures
            forall|other: Seq<char>| #[trigger]
                final(self).has(other) == (other == name@ || old(self).has(other)),
    )]
    pub(super) fn insert(&mut self, name: String) {
        if self.contains(name.as_str()) {
            return;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.all@.len(),
                self.all@ == old(self).all@,
            decreases self.all@.len() - i,
        ))]
        while i < self.all.len()
            && matches!(self.all[i].as_str().cmp(name.as_str()), Ordering::Less)
        {
            i += 1;
        }
        proof_decl! { let ghost before = self.all@; }
        proof_decl! { let ghost added = name; }
        self.all.insert(i, name);
        proof! {
            assert(self.all@ =~= before.insert(i as int, added));
            assert forall|other: Seq<char>| #[trigger]
                self.has(other) == (other == added@ || old(self).has(other)) by {
                if old(self).has(other) {
                    let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k])@ == other;
                    let at = if k < i { k } else { k + 1 };
                    assert(self.all@[at]@ == other);
                }
                assert(self.all@[i as int]@ == added@);
                if self.has(other) && other != added@ {
                    let k = choose|k: int|
                        0 <= k < self.all@.len() && (#[trigger] self.all@[k])@ == other;
                    let at = if k < i { k } else { k - 1 };
                    assert(before[at]@ == other);
                }
            }
        }
    }

    /// Every name, in their order, as a list.
    #[verus_spec(r =>
        ensures
            forall|name: Seq<char>| #[trigger]
                self.has(name) == exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k])@ == name,
    )]
    pub(super) fn listed(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out@.len() <= self.all@.len(),
                forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k])@ == self.all@[k]@,
            decreases self.all@.len() - out@.len(),
        ))]
        while out.len() < self.all.len() {
            out.push(self.all[out.len()].clone());
        }
        proof! {
            assert forall|name: Seq<char>| #[trigger] self.has(name)
                implies exists|k: int| 0 <= k < out@.len() && (#[trigger] out@[k])@ == name by {
                let k = choose|k: int| 0 <= k < self.all@.len() && (#[trigger] self.all@[k])@ == name;
                assert(out@[k]@ == name);
            }
        }
        out
    }

    /// Whether it has no name.
    #[verus_spec(r =>
        ensures
            r == (self.entries().len() == 0),
    )]
    pub(super) fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    /// Every name, in their order.
    #[verus_spec(r =>
        ensures
            r.remaining() == self.entries().as_ref(),
            r.decrease() is Some,
    )]
    pub(super) fn iter(&self) -> Iter<'_, String> {
        self.all.as_slice().iter()
    }
}

verus! {

/// The value of the first entry of a name.
pub open spec fn first<V>(all: Seq<(String, V)>, name: Seq<char>) -> Option<V>
    decreases all.len(),
{
    if all.len() == 0 {
        None
    } else if all[0].0@ == name {
        Some(all[0].1)
    } else {
        first(all.drop_first(), name)
    }
}

/// The value of a name is that of an entry.
pub(super) proof fn lemma_at_there<V>(of: Named<V>, name: Seq<char>)
    ensures
        of.at(name) matches Some(v) ==> exists|k: int|
            0 <= k < of.entries().len() && (#[trigger] of.entries()[k]).1 == v && of.entries()[k].0@
                == name,
{
    lemma_first_there(of.all@, name);
    if let Some(v) = of.at(name) {
        let k = choose|k: int| 0 <= k < of.all@.len() && (#[trigger] of.all@[k]).1 == v;
        assert(of.entries()[k].1 == v);
    }
}

/// Where two have the same names, a name has the value of one entry in both, or none in either.
pub(super) proof fn lemma_same_at<V>(a: Named<V>, b: Named<V>, name: Seq<char>)
    requires
        a.entries().len() == b.entries().len(),
        forall|k: int|
            0 <= k < a.entries().len() ==> (#[trigger] a.entries()[k]).0 == b.entries()[k].0,
    ensures
        a.at(name) is Some == b.at(name) is Some,
        a.at(name) is Some ==> exists|k: int|
            0 <= k < a.entries().len() && a.at(name) == Some((#[trigger] a.entries()[k]).1) && b.at(
                name,
            ) == Some(b.entries()[k].1),
{
    lemma_first_same(a.all@, b.all@, name);
    if a.at(name) is Some {
        let k = choose|k: int|
            0 <= k < a.all@.len() && first(a.all@, name) == Some((#[trigger] a.all@[k]).1) && first(
                b.all@,
                name,
            ) == Some(b.all@[k].1);
        assert(a.entries()[k] == a.all@[k]);
    }
}

proof fn lemma_first_same<V>(a: Seq<(String, V)>, b: Seq<(String, V)>, name: Seq<char>)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k]).0 == b[k].0,
    ensures
        first(a, name) is Some == first(b, name) is Some,
        first(a, name) is Some ==> exists|k: int|
            0 <= k < a.len() && first(a, name) == Some((#[trigger] a[k]).1) && first(b, name)
                == Some(b[k].1),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[0].0 == b[0].0);
        if a[0].0@ != name {
            let (x, y) = (a.drop_first(), b.drop_first());
            assert forall|k: int| 0 <= k < x.len() implies (#[trigger] x[k]).0 == y[k].0 by {
                assert(a[k + 1].0 == b[k + 1].0);
            }
            lemma_first_same(x, y, name);
            if first(x, name) is Some {
                let k = choose|k: int|
                    0 <= k < x.len() && first(x, name) == Some((#[trigger] x[k]).1) && first(
                        y,
                        name,
                    ) == Some(y[k].1);
                assert(a[k + 1] == x[k] && b[k + 1] == y[k]);
            }
        }
    }
}

/// The name of an entry has a value.
pub(super) proof fn lemma_at_some<V>(of: Named<V>, n: int)
    requires
        0 <= n < of.entries().len(),
    ensures
        of.at(of.entries()[n].0@) is Some,
{
    lemma_first_some(of.all@, n);
}

proof fn lemma_first_some<V>(all: Seq<(String, V)>, n: int)
    requires
        0 <= n < all.len(),
    ensures
        first(all, all[n].0@) is Some,
    decreases n,
{
    if n > 0 && all[0].0@ != all[n].0@ {
        let less = all.drop_first();
        assert(less[n - 1] == all[n]);
        lemma_first_some(less, n - 1);
    }
}

proof fn lemma_first_there<V>(all: Seq<(String, V)>, name: Seq<char>)
    ensures
        first(all, name) matches Some(v) ==> exists|k: int|
            0 <= k < all.len() && (#[trigger] all[k]).1 == v && all[k].0@ == name,
    decreases all.len(),
{
    if all.len() > 0 && all[0].0@ != name {
        let rest = all.drop_first();
        lemma_first_there(rest, name);
        if let Some(v) = first(rest, name) {
            let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).1 == v;
            assert(all[k + 1] == rest[k]);
        }
    }
}

/// A name that no entry has, has no value.
proof fn lemma_first_none<V>(all: Seq<(String, V)>, name: Seq<char>)
    requires
        forall|k: int| 0 <= k < all.len() ==> (#[trigger] all[k]).0@ != name,
    ensures
        first(all, name) is None,
    decreases all.len(),
{
    if all.len() > 0 {
        assert(all[0].0@ != name);
        assert forall|k: int| 0 <= k < all.drop_first().len() implies (
        #[trigger] all.drop_first()[k]).0@ != name by {
            assert(all.drop_first()[k] == all[k + 1]);
        }
        lemma_first_none(all.drop_first(), name);
    }
}

/// The first entry of a name is the one before which none has it.
proof fn lemma_first_at<V>(all: Seq<(String, V)>, name: Seq<char>, i: int)
    requires
        0 <= i < all.len(),
        all[i].0@ == name,
        forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).0@ != name,
    ensures
        first(all, name) == Some(all[i].1),
    decreases i,
{
    if i > 0 {
        assert(all[0].0@ != name);
        assert forall|k: int| 0 <= k < i - 1 implies (#[trigger] all.drop_first()[k]).0@
            != name by {
            assert(all.drop_first()[k] == all[k + 1]);
        }
        lemma_first_at(all.drop_first(), name, i - 1);
    }
}

/// An entry over one of the same name changes that name's value alone.
proof fn lemma_first_update<V>(all: Seq<(String, V)>, i: int, entry: (String, V), name: Seq<char>)
    requires
        0 <= i < all.len(),
        all[i].0@ == entry.0@,
        forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).0@ != entry.0@,
    ensures
        first(all.update(i, entry), name) == if name == entry.0@ {
            Some(entry.1)
        } else {
            first(all, name)
        },
    decreases i,
{
    let after = all.update(i, entry);
    if i == 0 {
        assert(after.drop_first() =~= all.drop_first());
    } else {
        assert(all[0].0@ != entry.0@);
        assert(after.drop_first() =~= all.drop_first().update(i - 1, entry));
        assert forall|k: int| 0 <= k < i - 1 implies (#[trigger] all.drop_first()[k]).0@
            != entry.0@ by {
            assert(all.drop_first()[k] == all[k + 1]);
        }
        lemma_first_update(all.drop_first(), i - 1, entry, name);
    }
}

/// An entry of a name that none before it has changes that name's value alone.
proof fn lemma_first_insert<V>(all: Seq<(String, V)>, i: int, entry: (String, V), name: Seq<char>)
    requires
        0 <= i <= all.len(),
        forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).0@ != entry.0@,
    ensures
        first(all.insert(i, entry), name) == if name == entry.0@ {
            Some(entry.1)
        } else {
            first(all, name)
        },
    decreases i,
{
    let after = all.insert(i, entry);
    if i == 0 {
        assert(after.drop_first() =~= all);
    } else {
        assert(all[0].0@ != entry.0@);
        assert(after.drop_first() =~= all.drop_first().insert(i - 1, entry));
        assert forall|k: int| 0 <= k < i - 1 implies (#[trigger] all.drop_first()[k]).0@
            != entry.0@ by {
            assert(all.drop_first()[k] == all[k + 1]);
        }
        lemma_first_insert(all.drop_first(), i - 1, entry, name);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{Named, Names};

    /// Names that differ in case, length and script, and one twice.
    const ALL: [&str; 9] = ["b", "a", "", "ab", "B", "é", "e", "a", "z"];

    #[test]
    fn values_by_name_are_a_map_in_its_order() {
        let mut made: Named<usize> = Named::default();
        let mut as_map = BTreeMap::new();
        for (n, name) in ALL.into_iter().enumerate() {
            assert_eq!(made.get(name), as_map.get(name));
            made.insert(name.to_owned(), n);
            as_map.insert(name.to_owned(), n);
            assert_eq!(made.get(name), Some(&n));
        }
        let entries: Vec<_> = made.iter().cloned().collect();
        assert_eq!(entries, as_map.into_iter().collect::<Vec<_>>());
        *made.or_default("a".to_owned()) += 1;
        assert_eq!(made.get("a"), Some(&8));
        assert_eq!(*made.or_default("new".to_owned()), 0);
        assert!(made.contains_key("new") && !made.contains_key("no"));
    }

    #[test]
    fn names_are_a_set_in_its_order() {
        let mut made = Names::default();
        let mut as_set = BTreeSet::new();
        assert!(made.is_empty());
        for name in ALL {
            assert_eq!(made.contains(name), as_set.contains(name));
            made.insert(name.to_owned());
            as_set.insert(name.to_owned());
        }
        let entries: Vec<_> = made.iter().cloned().collect();
        assert_eq!(entries, as_set.into_iter().collect::<Vec<_>>());
    }

    #[test]
    fn a_value_is_changed_where_it_is() {
        let mut made: Named<usize> = Named::default();
        made.insert("b".to_owned(), 1);
        made.insert("a".to_owned(), 2);
        for name in ["a", "b"] {
            let n = made.find(name).unwrap();
            *made.at_mut(n) *= 2;
        }
        assert_eq!(made.find("c"), None);
        assert_eq!((made.get("a"), made.get("b")), (Some(&4), Some(&2)));
        // A name that is there keeps its value, and another stands in the names' order.
        assert_eq!(made.place_for("a".to_owned(), 9), 0);
        assert_eq!(made.place_for("aa".to_owned(), 9), 1);
        assert_eq!((made.get("a"), made.get("aa")), (Some(&4), Some(&9)));
    }
}
