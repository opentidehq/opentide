//! The names that the lowering keeps of a pipeline's columns: a set, whose names are
//! gone through in the order in which they came.
//!
//! What is proved: it has the names that were put in and not taken out, each once.
//!
//! Only `Names` itself reads its parts. Beside it, what is read of one name.
use vstd::hash_set::StringHashSet;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{last_open, unticked};

/// Some names, each once.
#[verus_verify]
pub(super) struct Names {
    /// To find one.
    has: StringHashSet,
    /// To go through them.
    all: Vec<String>,
}

verus! {

/// The texts of some names.
pub open spec fn texts_of(all: Seq<String>) -> Seq<Seq<char>> {
    all.map_values(|one: String| one@)
}

/// Whether both parts have the same names, each once.
spec fn agree(has: StringHashSet, all: Seq<String>) -> bool {
    &&& has.well_formed()
    &&& texts_of(all).no_duplicates()
    &&& forall|name: Seq<char>| #[trigger] has@.contains(name) <==> texts_of(all).contains(name)
}

impl Names {
    #[verifier::type_invariant]
    spec fn is_whole(self) -> bool {
        agree(self.has, self.all@)
    }

    /// The names, as a set.
    pub closed spec fn of(self) -> Set<Seq<char>> {
        self.has@
    }
}

/// A sequence with one element left out has what it had but that one, each once.
proof fn lemma_without<A>(all: Seq<A>, at: int)
    requires
        all.no_duplicates(),
        0 <= at < all.len(),
    ensures
        all.remove(at).no_duplicates(),
        forall|x: A| #[trigger] all.remove(at).contains(x) <==> all.contains(x) && x != all[at],
{
    let left = all.remove(at);
    assert forall|x: A| #[trigger] left.contains(x) <==> all.contains(x) && x != all[at] by {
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

#[verus_verify]
impl Names {
    /// None.
    #[verus_spec(r =>
        ensures
            r.of() == Set::<Seq<char>>::empty(),
    )]
    pub(super) fn new() -> Self {
        let r = Self {
            has: StringHashSet::new(),
            all: Vec::new(),
        };
        proof! { assert(r.has@ =~= Set::empty()); }
        r
    }

    /// These, each once.
    #[verus_spec(r =>
        ensures
            r.of() == texts_of(all@).to_set(),
    )]
    pub(super) fn of_all(all: &[String]) -> Self {
        let mut r = Self::new();
        r.extend(all);
        proof! { assert(Set::empty().union(texts_of(all@).to_set()) =~= texts_of(all@).to_set()); }
        r
    }

    /// Whether the other has all of them.
    #[verus_spec(r =>
        ensures
            r == self.of().subset_of(other.of()),
    )]
    pub(super) fn all_in(&self, other: &Self) -> bool {
        let all = self.list();
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= all@.len(),
                texts_of(all@).to_set() == self.of(),
                forall|k: int| 0 <= k < at ==> other.of().contains(#[trigger] texts_of(all@)[k]),
            decreases all@.len() - at
        ))]
        while at < all.len() {
            if !other.contains(&all[at]) {
                proof! {
                    assert(texts_of(all@)[at as int] == all@[at as int]@);
                    assert(self.of().contains(all@[at as int]@));
                }
                return false;
            }
            at += 1;
        }
        proof! {
            assert forall|name: Seq<char>| self.of().contains(name) implies other.of().contains(name) by {
                let k = choose|k: int| 0 <= k < all@.len() && texts_of(all@)[k] == name;
                assert(other.of().contains(texts_of(all@)[k]));
            }
        }
        true
    }

    /// Whether one of them is this.
    #[verus_spec(r =>
        ensures
            r == self.of().contains(name@),
    )]
    pub(super) fn contains(&self, name: &str) -> bool {
        proof! { use_type_invariant(self); }
        self.has.contains(name)
    }

    /// Whether there is none.
    #[verus_spec(r =>
        ensures
            r == (self.of() == Set::<Seq<char>>::empty()),
    )]
    pub(super) fn is_empty(&self) -> bool {
        proof! {
            use_type_invariant(self);
            if self.all@.len() == 0 {
                assert(self.has@ =~= Set::empty());
            } else {
                let one = texts_of(self.all@)[0];
                assert(texts_of(self.all@).contains(one));
                assert(self.has@.contains(one));
            }
        }
        self.has.is_empty()
    }

    /// With one more.
    #[verus_spec(
        ensures
            final(self).of() == old(self).of().insert(name@),
    )]
    pub(super) fn insert(&mut self, name: String) {
        proof! { use_type_invariant(&*self); }
        if self.has.contains(&name) {
            proof! { assert(self.has@.insert(name@) =~= self.has@); }
            return;
        }
        let mut whole = Self::new();
        std::mem::swap(self, &mut whole);
        let Self { mut has, mut all } = whole;
        proof_decl! { let ghost (was, one) = (all@, name@); }
        all.push(name.clone());
        has.insert(name);
        proof! {
            let all = texts_of(all@);
            assert(all =~= texts_of(was).push(one));
            assert forall|x: Seq<char>| #[trigger] has@.contains(x) <==> all.contains(x) by {
                if texts_of(was).contains(x) {
                    let i = choose|i: int| 0 <= i < was.len() && texts_of(was)[i] == x;
                    assert(all[i] == x);
                }
                assert(all[was.len() as int] == one);
            }
        }
        *self = Self { has, all };
    }

    /// Without one.
    #[verus_spec(
        ensures
            final(self).of() == old(self).of().remove(name@),
    )]
    pub(super) fn remove(&mut self, name: &str) {
        proof! { use_type_invariant(&*self); }
        if !self.has.contains(name) {
            proof! { assert(self.has@.remove(name@) =~= self.has@); }
            return;
        }
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= self.all@.len(),
                *self == *old(self),
                agree(self.has, self.all@),
                self.has@.contains(name@),
                forall|k: int| 0 <= k < at ==> (#[trigger] self.all@[k])@ != name@,
            decreases self.all@.len() - at
        ))]
        while at < self.all.len() {
            if self.all[at].as_str() == name {
                let mut whole = Self::new();
                std::mem::swap(self, &mut whole);
                let Self { mut has, mut all } = whole;
                proof_decl! { let ghost was = all@; }
                all.remove(at);
                has.remove(name);
                proof! {
                    lemma_without(texts_of(was), at as int);
                    assert(texts_of(all@) =~= texts_of(was).remove(at as int));
                }
                *self = Self { has, all };
                return;
            }
            at += 1;
        }
        proof! {
            let k = choose|k: int| 0 <= k < self.all@.len() && texts_of(self.all@)[k] == name@;
            assert(self.all@[k]@ == name@);
            assert(false);
        }
    }

    /// The names, in the order in which they came.
    #[verus_spec(r =>
        ensures
            texts_of(r@).to_set() == self.of(),
            texts_of(r@).no_duplicates(),
    )]
    pub(super) fn list(&self) -> &[String] {
        proof! {
            use_type_invariant(self);
            assert(texts_of(self.all@).to_set() =~= self.has@);
        }
        self.all.as_slice()
    }

    /// With all of these.
    #[verus_spec(
        ensures
            final(self).of() == old(self).of().union(texts_of(more@).to_set()),
    )]
    pub(super) fn extend(&mut self, more: &[String]) {
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= more@.len(),
                self.of() == old(self).of().union(texts_of(more@.take(at as int)).to_set()),
            decreases more@.len() - at
        ))]
        while at < more.len() {
            proof! {
                let (was, is) = (texts_of(more@.take(at as int)), texts_of(more@.take(at + 1)));
                assert(is =~= was.push(more@[at as int]@));
                lemma_pushed(was, more@[at as int]@);
                assert(self.of().insert(more@[at as int]@) =~= old(self).of().union(is.to_set()));
            }
            self.insert(more[at].clone());
            at += 1;
        }
        proof! { assert(more@.take(at as int) =~= more@); }
    }

    /// Those that are also in the other.
    #[verus_spec(
        ensures
            final(self).of() == old(self).of().intersect(other.of()),
    )]
    pub(super) fn keep(&mut self, other: &Self) {
        let mut left = Self::new();
        let mut at = 0;
        let all = self.list();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= all@.len(),
                left.of() == texts_of(all@.take(at as int)).to_set().intersect(other.of()),
            decreases all@.len() - at
        ))]
        while at < all.len() {
            proof! {
                let (was, is) = (texts_of(all@.take(at as int)), texts_of(all@.take(at + 1)));
                assert(is =~= was.push(all@[at as int]@));
                lemma_pushed(was, all@[at as int]@);
                assert(is.to_set().intersect(other.of()) =~= if other.of().contains(all@[at as int]@) {
                    left.of().insert(all@[at as int]@)
                } else {
                    left.of()
                });
            }
            if other.contains(&all[at]) {
                left.insert(all[at].clone());
            }
            at += 1;
        }
        proof! { assert(all@.take(at as int) =~= all@); }
        *self = left;
    }
}

verus! {

/// What a sequence has with one more at its end.
proof fn lemma_pushed(was: Seq<Seq<char>>, one: Seq<char>)
    ensures
        was.push(one).to_set() == was.to_set().insert(one),
{
    let is = was.push(one);
    assert forall|x: Seq<char>|
        is.to_set().contains(x) <==> was.to_set().insert(one).contains(x) by {
        if was.contains(x) {
            let i = choose|i: int| 0 <= i < was.len() && was[i] == x;
            assert(is[i] == x);
        }
        assert(is[was.len() as int] == one);
        if is.contains(x) {
            let i = choose|i: int| 0 <= i < is.len() && is[i] == x;
            if i < was.len() {
                assert(was[i] == x);
            }
        }
    }
    assert(is.to_set() =~= was.to_set().insert(one));
}

} // verus!

verus! {

/// Whether one name is another, or an array that it is a part of.
pub(super) open spec fn is_part(name: Seq<char>, list: Seq<char>) -> bool {
    &&& list.len() <= name.len()
    &&& name.take(list.len() as int) == list
    &&& list.len() == name.len() || name[list.len() as int] == '['
}

} // verus!

/// Whether a name is that of an array, or of a part of it.
#[verus_spec(r =>
    ensures
        r == is_part(name@, list@),
)]
pub(super) fn part_of(name: &[char], list: &str) -> bool {
    let of = chars_of(list);
    let n = of.len();
    if n > name.len() {
        return false;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= n <= name@.len(),
            n == of@.len(),
            of@ == list@,
            forall|i: int| 0 <= i < at ==> name@[i] == #[trigger] of@[i],
        decreases n - at,
    ))]
    while at < n {
        if name[at] != of[at] {
            proof! { assert(name@.take(n as int)[at as int] != of@[at as int]); }
            return false;
        }
        at += 1;
    }
    proof! { assert(name@.take(n as int) =~= list@); }
    n == name.len() || name[n] == '['
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(super) fn chars_of(of: &str) -> Vec<char> {
    let mut all = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == of@,
            all@ == of@.take(it.index@ as int),
    ))]
    for c in of.chars() {
        proof! { assert(of@.take(it.index@ + 1) =~= of@.take(it.index@ as int).push(c)); }
        all.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    all
}

/// The characters from one place to another, as a text.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
pub(super) fn text_of(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut at = from;
    proof! { assert(of@.subrange(from as int, from as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to <= of@.len(),
            out@ == of@.subrange(from as int, at as int),
        decreases to - at,
    ))]
    while at < to {
        proof! {
            assert(of@.subrange(from as int, at + 1) =~= of@.subrange(from as int, at as int).push(of@[at as int]));
        }
        out.push(of[at]);
        at += 1;
    }
    out
}

/// Whether a text has this character.
#[verus_spec(r =>
    ensures
        r == of@.contains(c),
)]
pub(super) fn has_char(of: &str, c: char) -> bool {
    let all = chars_of(of);
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == of@,
            forall|i: int| 0 <= i < at ==> #[trigger] of@[i] != c,
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        if all[at] == c {
            proof! { assert(of@[at as int] == c); }
            return true;
        }
        at += 1;
    }
    false
}

/// A name without the backticks around it, with which a query quotes a field.
#[verus_spec(r =>
    ensures
        r@ == unticked(name@),
)]
pub(super) fn bare(name: &str) -> String {
    let all = chars_of(name);
    let n = all.len();
    if n >= 2 && all[0] == '`' && all[n - 1] == '`' {
        text_of(&all, 1, n - 1)
    } else {
        name.to_owned()
    }
}

/// What a name has before its last `[`, where it has one.
#[verus_spec(r =>
    ensures
        r matches Some(before) ==> 0 <= last_open(name@) && before@ == name@.take(last_open(name@)),
        r is None ==> last_open(name@) < 0,
)]
pub(super) fn before_open(name: &str) -> Option<String> {
    let all = chars_of(name);
    let mut left = all.len();
    proof! { assert(name@.take(left as int) =~= name@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left <= all@.len(),
            all@ == name@,
            last_open(name@) == last_open(name@.take(left as int)),
        decreases left,
    ))]
    while left > 0 {
        left -= 1;
        proof! {
            let to = name@.take(left + 1);
            assert(to.drop_last() =~= name@.take(left as int));
            assert(to.last() == name@[left as int]);
        }
        if all[left] == '[' {
            proof! { assert(name@.subrange(0, left as int) =~= name@.take(left as int)); }
            return Some(text_of(&all, 0, left));
        }
    }
    None
}

/// Whether a text ends with this character.
#[verus_spec(r =>
    ensures
        r == (of@.len() > 0 && of@.last() == c),
)]
pub(super) fn ends_in(of: &str, c: char) -> bool {
    let all = chars_of(of);
    !all.is_empty() && all[all.len() - 1] == c
}

#[verus_verify]
impl Clone for Names {
    #[verus_spec(r =>
        ensures
            r.of() == self.of(),
    )]
    fn clone(&self) -> Self {
        let mut r = Self::new();
        r.extend(self.list());
        proof! { assert(Set::empty().union(self.of()) =~= self.of()); }
        r
    }
}

// unproved(rule 4): what `Default` gives is said where one is made, by `new`
impl Default for Names {
    fn default() -> Self {
        Self::new()
    }
}

// unproved(rule 4): it writes a text for a reader
impl std::fmt::Debug for Names {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(&self.all).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::Names;

    fn names(of: &[&str]) -> Names {
        let of: Vec<String> = of.iter().map(|one| (*one).to_owned()).collect();
        Names::of_all(&of)
    }

    #[test]
    fn a_name_is_there_once_until_it_is_taken_out() {
        let mut all = names(&["b", "a", "b"]);
        assert_eq!(all.list(), ["b", "a"]);
        assert!(all.contains("a") && !all.contains("c"));
        all.remove("b");
        all.remove("c");
        assert_eq!(all.list(), ["a"]);
        all.remove("a");
        assert!(all.is_empty() && Names::new().is_empty());
    }

    #[test]
    fn those_in_both_are_kept() {
        let mut all = names(&["c", "a", "b"]);
        assert!(!all.all_in(&names(&["b", "c"])));
        all.keep(&names(&["b", "c", "d"]));
        assert_eq!(all.list(), ["c", "b"]);
        assert!(all.all_in(&names(&["b", "c"])) && names(&[]).all_in(&all));
        assert_eq!(format!("{all:?}"), r#"{"c", "b"}"#);
    }
}
