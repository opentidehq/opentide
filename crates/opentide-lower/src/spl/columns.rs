//! What is known of the columns that rows have, by name.
//!
//! What is proved: it has the names that were put in and not taken out, each with
//! what was last said of it. That they are gone through in order is for the tests:
//! no proof reads it.
use vstd::hash_map::StringHashMap;
use vstd::prelude::*;

use super::table::Column;

/// Columns by name.
#[verus_verify]
pub struct Columns {
    /// What is known of each.
    of: StringHashMap<Column>,
    /// Their names, in the order of their bytes.
    names: Vec<String>,
}

verus! {

/// The texts of some names.
pub open spec fn texts_of(all: Seq<String>) -> Seq<Seq<char>> {
    all.map_values(|one: String| one@)
}

/// Whether both parts have the same names, each once.
spec fn agree(of: StringHashMap<Column>, names: Seq<String>) -> bool {
    &&& of.well_formed()
    &&& texts_of(names).no_duplicates()
    &&& forall|name: Seq<char>| #[trigger]
        of@.contains_key(name) <==> texts_of(names).contains(name)
}

impl Columns {
    #[verifier::type_invariant]
    spec fn is_whole(self) -> bool {
        agree(self.of, self.names@)
    }

    /// What is known of each column, by its name in the search.
    pub closed spec fn known(self) -> Map<Seq<char>, Column> {
        self.of@
    }
}

/// A name put in among others that do not have it.
proof fn lemma_put_in(all: Seq<Seq<char>>, at: int, one: Seq<char>)
    requires
        all.no_duplicates(),
        !all.contains(one),
        0 <= at <= all.len(),
    ensures
        all.insert(at, one).no_duplicates(),
        forall|x: Seq<char>| #[trigger]
            all.insert(at, one).contains(x) <==> all.contains(x) || x == one,
{
    let more = all.insert(at, one);
    assert forall|x: Seq<char>| #[trigger] more.contains(x) <==> all.contains(x) || x == one by {
        if more.contains(x) && x != one {
            let i = choose|i: int| 0 <= i < more.len() && more[i] == x;
            assert(all[if i < at {
                i
            } else {
                i - 1
            }] == x);
        }
        if all.contains(x) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            assert(more[if i < at {
                i
            } else {
                i + 1
            }] == x);
        }
        assert(more[at] == one);
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies more[i] != more[j] by {
        let was = |k: int|
            if k < at {
                k
            } else {
                k - 1
            };
        if i == at {
            assert(all[was(j)] == more[j]);
        } else if j == at {
            assert(all[was(i)] == more[i]);
        } else {
            assert(all[was(i)] == more[i] && all[was(j)] == more[j]);
        }
    }
}

/// A name taken out from among others.
proof fn lemma_taken_out(all: Seq<Seq<char>>, at: int)
    requires
        all.no_duplicates(),
        0 <= at < all.len(),
    ensures
        all.remove(at).no_duplicates(),
        forall|x: Seq<char>| #[trigger]
            all.remove(at).contains(x) <==> all.contains(x) && x != all[at],
{
    let left = all.remove(at);
    assert forall|x: Seq<char>| #[trigger]
        left.contains(x) <==> all.contains(x) && x != all[at] by {
        if left.contains(x) {
            let i = choose|i: int| 0 <= i < left.len() && left[i] == x;
            assert(all[if i < at {
                i
            } else {
                i + 1
            }] == x);
        }
        if all.contains(x) && x != all[at] {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            assert(left[if i < at {
                i
            } else {
                i - 1
            }] == x);
        }
    }
}

} // verus!

/// Where a name stands among names in order, or would.
#[verus_spec(r =>
    ensures
        r <= all@.len(),
)]
fn place(all: &[String], name: &str) -> usize {
    let (mut low, mut high) = (0, all.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= all@.len(),
        decreases high - low
    ))]
    while low < high {
        let middle = low + (high - low) / 2;
        if all[middle].as_str().cmp(name) == std::cmp::Ordering::Less {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

#[verus_verify]
impl Columns {
    /// None.
    #[verus_spec(r =>
        ensures
            r.known() == Map::<Seq<char>, Column>::empty(),
    )]
    pub(super) fn new() -> Self {
        Self {
            of: StringHashMap::new(),
            names: Vec::new(),
        }
    }

    /// One alone.
    #[verus_spec(r =>
        ensures
            r.known() == Map::<Seq<char>, Column>::empty().insert(name@, column),
    )]
    pub(super) fn one(name: &str, column: Column) -> Self {
        let mut r = Self::new();
        r.insert(name, column);
        r
    }

    /// Whether there is one of this name.
    #[verus_spec(r =>
        ensures
            r == self.known().contains_key(name@),
    )]
    pub(super) fn contains_key(&self, name: &str) -> bool {
        proof! { use_type_invariant(self); }
        self.of.contains_key(name)
    }

    /// What is known of one.
    #[verus_spec(r =>
        ensures
            match r {
                Some(column) => self.known().contains_key(name@) && self.known()[name@] == column,
                None => !self.known().contains_key(name@),
            },
    )]
    pub(super) fn get(&self, name: &str) -> Option<Column> {
        proof! { use_type_invariant(self); }
        self.of.get(name).copied()
    }

    /// With one more, or with something else said of one.
    #[verus_spec(
        ensures
            final(self).known() == old(self).known().insert(name@, column),
    )]
    pub(super) fn insert(&mut self, name: &str, column: Column) {
        let mut whole = Self {
            of: StringHashMap::new(),
            names: Vec::new(),
        };
        std::mem::swap(self, &mut whole);
        proof! { use_type_invariant(&whole); }
        let Self { mut of, mut names } = whole;
        proof_decl! { let ghost was = names@; }
        if !of.contains_key(name) {
            let at = place(&names, name);
            names.insert(at, name.to_owned());
            proof! {
                lemma_put_in(texts_of(was), at as int, name@);
                assert(texts_of(names@) =~= texts_of(was).insert(at as int, name@));
            }
        }
        of.insert(name.to_owned(), column);
        *self = Self { of, names };
    }

    /// Without one.
    #[verus_spec(
        ensures
            final(self).known() == old(self).known().remove(name@),
    )]
    pub(super) fn remove(&mut self, name: &str) {
        let mut whole = Self {
            of: StringHashMap::new(),
            names: Vec::new(),
        };
        std::mem::swap(self, &mut whole);
        proof! { use_type_invariant(&whole); }
        let Self { mut of, mut names } = whole;
        proof_decl! { let ghost was = names@; }
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= names@.len(),
                names@ == was,
                forall|k: int| 0 <= k < at ==> (#[trigger] names@[k])@ != name@,
            decreases names@.len() - at
        ))]
        while at < names.len() && names[at].as_str() != name {
            at += 1;
        }
        if at < names.len() {
            names.remove(at);
            proof! {
                lemma_taken_out(texts_of(was), at as int);
                assert(texts_of(names@) =~= texts_of(was).remove(at as int));
                assert(texts_of(was)[at as int] == name@);
            }
        } else {
            proof! {
                assert(!texts_of(was).contains(name@)) by {
                    if texts_of(was).contains(name@) {
                        let k = choose|k: int| 0 <= k < was.len() && texts_of(was)[k] == name@;
                        assert(was[k]@ == name@);
                    }
                }
            }
        }
        of.remove(name);
        *self = Self { of, names };
    }

    /// The names, each once, in the order of their bytes.
    #[verus_spec(r =>
        ensures
            texts_of(r@).no_duplicates(),
            forall|name: Seq<char>| #[trigger] texts_of(r@).contains(name) <==> self.known().contains_key(name),
    )]
    pub(super) fn names(&self) -> &[String] {
        proof! { use_type_invariant(self); }
        self.names.as_slice()
    }

    /// The same once more.
    #[verus_spec(r =>
        ensures
            r.known() == self.known(),
    )]
    pub(super) fn again(&self) -> Self {
        let all = self.names();
        let mut r = Self::new();
        let mut at = 0;
        proof! { assert(all@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= all@.len(),
                forall|name: Seq<char>| #[trigger] texts_of(all@).contains(name) <==> self.known().contains_key(name),
                forall|name: Seq<char>| #[trigger] r.known().contains_key(name) <==> texts_of(all@.take(at as int)).contains(name),
                forall|name: Seq<char>| #[trigger] r.known().contains_key(name) ==> self.known().contains_key(name) && r.known()[name] == self.known()[name],
            decreases all@.len() - at
        ))]
        while at < all.len() {
            let name = all[at].as_str();
            proof_decl! { let ghost (was, texts) = (r.known(), texts_of(all@.take(at as int))); }
            proof! { assert(texts_of(all@)[at as int] == name@); }
            if let Some(column) = self.get(name) {
                r.insert(name, column);
            }
            at += 1;
            proof! {
                let more = texts_of(all@.take(at as int));
                assert(more =~= texts.push(name@));
                assert forall|x: Seq<char>| #[trigger] r.known().contains_key(x) <==> more.contains(x) by {
                    if texts.contains(x) {
                        let i = choose|i: int| 0 <= i < texts.len() && texts[i] == x;
                        assert(more[i] == x);
                    }
                    if more.contains(x) && x != name@ {
                        let i = choose|i: int| 0 <= i < more.len() && more[i] == x;
                        assert(texts[i] == x);
                    }
                    assert(more[at - 1] == name@);
                    assert(texts_of(all@).contains(name@));
                }
            }
        }
        proof! {
            assert(all@.take(at as int) =~= all@);
            assert(r.known() =~= self.known());
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spl::table::Kind;

    #[test]
    fn a_column_is_there_once_until_it_is_taken_out() {
        let mut all = Columns::new();
        for name in ["b", "a", "é", "c", "B", "a"] {
            all.insert(name, Column::TEXT);
        }
        assert_eq!(all.names(), ["B", "a", "b", "c", "é"]);
        all.insert("b", Column::one(Kind::Num));
        assert_eq!(all.get("b"), Some(Column::one(Kind::Num)));
        all.remove("a");
        all.remove("no such");
        assert!(!all.contains_key("a") && all.contains_key("é"));
        assert_eq!(all.get("a"), None);
        assert_eq!(all.names(), ["B", "b", "c", "é"]);
        let same = all.again();
        assert_eq!(same.names(), all.names());
        assert_eq!(same.get("b"), all.get("b"));
    }

    #[test]
    fn one_alone() {
        let one = Columns::one("_time", Column::one(Kind::Time));
        assert_eq!(one.names(), ["_time"]);
        assert_eq!(one.get("_time"), Some(Column::one(Kind::Time)));
    }
}
