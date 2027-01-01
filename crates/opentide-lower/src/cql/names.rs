//! The names that the lowering keeps of a pipeline's columns: a set, whose names are
//! gone through in the order in which they came.
//!
//! What is proved: it has the names that were put in and not taken out, each once, and
//! the index of an element is read from its name as `meaning` says.
//!
//! Only `Names` itself reads its parts. Beside it, what is read of one name.
use vstd::hash_set::StringHashSet;
use vstd::prelude::*;

use crate::esql::value::stored;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, column_of, last_open, list_column, unticked};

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
    assert forall|x: Seq<char>| #[trigger]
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

/// The name that an element of an array has without its number, which has the column of
/// the array.
#[verus_spec(r =>
    ensures
        column_of(r@) == list_column(name@),
        r@ == name@ + seq!['[', ']'],
)]
pub(super) fn of_no_number(name: &str) -> String {
    let mut out = name.to_owned();
    out.push('[');
    out.push(']');
    proof! {
        assert(out@ =~= name@ + seq!['[', ']']);
        assert(name@.len() > 0 ==> out@[0] == name@[0]);
        assert(column_of(out@) =~= list_column(name@));
    }
    out
}

/// The column a module has for the elements of an array that is one column.
#[verus_spec(r =>
    ensures
        r@ == list_column(name@),
)]
pub(super) fn listed(name: &str) -> String {
    let mut out = stored(name);
    proof_decl! { let ghost was = out@; }
    out.push('[');
    out.push(']');
    proof! { assert(out@ =~= list_column(name@)); }
    out
}

/// The list that a name such as `a[2]` is of: what stands before its last `[`, where
/// it ends with `]`.
#[verus_spec(r =>
    ensures
        r matches Some(before) ==> 0 <= last_open(name@) && name@.len() > 0 && name@.last() == ']'
            && before@ == name@.take(last_open(name@)),
        r is None ==> last_open(name@) < 0 || name@.len() == 0 || name@.last() != ']',
)]
pub(super) fn before_open(name: &str) -> Option<String> {
    let all = chars_of(name);
    if all.is_empty() || all[all.len() - 1] != ']' {
        return None;
    }
    let mut left = all.len();
    proof! { assert(name@.take(left as int) =~= name@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left <= all@.len(),
            all@ == name@,
            name@.len() > 0 && name@.last() == ']',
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

verus! {

/// What the digits at the start of a text say is at most what all of them say.
proof fn lemma_digits_grow(all: Seq<char>, to: int)
    requires
        0 <= to <= all.len(),
    ensures
        digits_value(all.take(to)) <= digits_value(all),
    decreases all.len(),
{
    if to == all.len() {
        assert(all.take(to) =~= all);
    } else {
        lemma_digits_grow(all.drop_last(), to);
        assert(all.drop_last().take(to) =~= all.take(to));
    }
}

} // verus!
/// The number between the last `[` of a name and the `]` that ends it: which element
/// of a list the name is of. Digits alone are one, up to the largest `i64`.
#[verus_spec(r =>
    ensures
        match meaning::index_of(name@) {
            Some(n) => r matches Some(k) && k == n,
            None => r is None,
        },
)]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads the two comparisons"
)]
pub(super) fn index_of(name: &str) -> Option<i64> {
    let all = chars_of(name);
    let end = all.len();
    if end == 0 || all[end - 1] != ']' {
        return None;
    }
    let mut at = end - 1;
    proof! {
        assert(name@.take(end - 1) =~= name@.drop_last());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < end == all@.len(),
            all@ == name@,
            last_open(name@) == last_open(name@.take(at as int)),
        decreases at,
    ))]
    while at > 0 && all[at - 1] != '[' {
        at -= 1;
        proof! {
            assert(name@.take(at + 1).drop_last() =~= name@.take(at as int));
            assert(name@.take(at + 1).last() == name@[at as int]);
        }
    }
    if at == 0 {
        proof! { assert(name@.take(0).len() == 0); }
        return None;
    }
    proof! {
        assert(name@.take(at as int).last() == name@[at - 1]);
        assert(last_open(name@) == at - 1);
    }
    // No digit at all is no number.
    if at == end - 1 {
        return None;
    }
    // A leading zero is no index: `a[01]` is not `a[1]`.
    if at + 1 < end - 1 && all[at] == '0' {
        proof! { assert(name@.subrange(at as int, end - 1)[0] == '0'); }
        return None;
    }
    let mut value: i64 = 0;
    let mut next = at;
    proof_decl! { let ghost digits = name@.subrange(at as int, end - 1); }
    proof! { assert(digits.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < at <= next <= end - 1,
            end == all@.len(),
            all@ == name@,
            name@.last() == ']',
            last_open(name@) == at - 1,
            digits == name@.subrange(at as int, end - 1),
            forall|i: int| 0 <= i < next - at ==> '0' <= #[trigger] digits[i] <= '9',
            digits.len() == 1 || digits[0] != '0',
            0 <= value,
            value == digits_value(digits.take(next - at)),
        decreases end - next,
    ))]
    while next < end - 1 {
        let c = all[next];
        proof! { assert(digits[next - at] == c); }
        if c < '0' || c > '9' {
            return None;
        }
        let digit = i64::from(c as u32 - '0' as u32);
        proof! {
            let more = digits.take(next - at + 1);
            assert(more.drop_last() =~= digits.take(next - at));
            assert(more.last() == c);
            lemma_digits_grow(digits, next - at + 1);
        }
        value = value.checked_mul(10)?.checked_add(digit)?;
        next += 1;
    }
    proof! { assert(digits.take(next - at) =~= digits); }
    Some(value)
}

/// Whether a name ends in `[`, a number and `]` as an element's is written.
#[verus_spec(r =>
    ensures
        r == meaning::numbered(name@),
)]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads the two comparisons"
)]
pub(super) fn element_written(name: &str) -> bool {
    let all = chars_of(name);
    let end = all.len();
    if end == 0 || all[end - 1] != ']' {
        return false;
    }
    let mut at = end - 1;
    proof! { assert(name@.take(end - 1) =~= name@.drop_last()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < end == all@.len(),
            all@ == name@,
            last_open(name@) == last_open(name@.take(at as int)),
        decreases at,
    ))]
    while at > 0 && all[at - 1] != '[' {
        at -= 1;
        proof! {
            assert(name@.take(at + 1).drop_last() =~= name@.take(at as int));
            assert(name@.take(at + 1).last() == name@[at as int]);
        }
    }
    if at == 0 {
        proof! { assert(name@.take(0).len() == 0); }
        return false;
    }
    proof! {
        assert(name@.take(at as int).last() == name@[at - 1]);
        assert(last_open(name@) == at - 1);
    }
    proof_decl! { let ghost digits = name@.subrange(at as int, end - 1); }
    // No digit at all is no number, and a leading zero is no index.
    if at == end - 1 {
        return false;
    }
    if at + 1 < end - 1 && all[at] == '0' {
        proof! { assert(digits[0] == '0'); }
        return false;
    }
    let mut next = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < at <= next <= end - 1,
            end == all@.len(),
            all@ == name@,
            last_open(name@) == at - 1,
            digits == name@.subrange(at as int, end - 1),
            forall|i: int| 0 <= i < next - at ==> '0' <= #[trigger] digits[i] <= '9',
        decreases end - next,
    ))]
    while next < end - 1 {
        let c = all[next];
        proof! { assert(digits[next - at] == c); }
        if c < '0' || c > '9' {
            proof! {
                let said = name@.subrange(last_open(name@) + 1, name@.len() - 1);
                assert(said =~= digits);
                assert(!('0' <= said[next - at] <= '9'));
            }
            return false;
        }
        next += 1;
    }
    true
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
    use super::{Names, index_of};

    #[test]
    fn an_index_is_digits_alone_between_the_last_bracket_and_the_end() {
        for (name, index) in [
            ("a[0]", Some(0)),
            ("a[12]", Some(12)),
            ("a[007]", None),
            ("a[01]", None),
            ("a[10]", Some(10)),
            ("a[b[2]", Some(2)),
            ("a[9223372036854775807]", Some(i64::MAX)),
            ("a[9223372036854775808]", None),
            ("a[92233720368547758070]", None),
            ("a[]", None),
            ("a[-1]", None),
            ("a[+1]", None),
            ("a[0]x", None),
            ("a", None),
            ("a[1", None),
            ("a1]", None),
            ("", None),
        ] {
            assert_eq!(index_of(name), index, "{name}");
        }
    }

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
