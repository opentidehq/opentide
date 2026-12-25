//! Whether a text contains another, in steps that grow with their lengths added
//! and not multiplied (Knuth, Morris and Pratt's search).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{self as formal, starts};

verus! {

/// Whether the first `many` of these stand also at the end of the first `whole`.
pub open(crate) spec fn borders(v: Seq<char>, whole: int, many: int) -> bool {
    &&& 0 <= many <= whole <= v.len()
    &&& forall|x: int| 0 <= x < many ==> #[trigger] v[x] == v[whole - many + x]
}

/// Whether this is the most that border the first `whole`, those themselves
/// aside.
pub open(crate) spec fn most(v: Seq<char>, whole: int, many: int) -> bool {
    &&& many < whole
    &&& borders(v, whole, many)
    &&& forall|b: int| many < b < whole ==> !#[trigger] borders(v, whole, b)
}

/// Whether each has the most of its first so many, from one on.
pub open(crate) spec fn steps_back(v: Seq<char>, back: Seq<usize>) -> bool {
    forall|k: int| 1 <= k < back.len() ==> most(v, k, #[trigger] back[k] as int)
}

/// What borders the same and is shorter borders the longer one.
proof fn lemma_border_of_border(v: Seq<char>, whole: int, long: int, short: int)
    requires
        borders(v, whole, long),
        borders(v, whole, short),
        short <= long,
    ensures
        borders(v, long, short),
{
    assert forall|x: int| 0 <= x < short implies #[trigger] v[x] == v[long - short + x] by {
        assert(v[x] == v[whole - short + x]);
        assert(v[long - short + x] == v[whole - long + (long - short + x)]);
    }
}

/// What borders a border borders the whole.
proof fn lemma_border_through(v: Seq<char>, whole: int, long: int, short: int)
    requires
        borders(v, whole, long),
        borders(v, long, short),
    ensures
        borders(v, whole, short),
{
    assert forall|x: int| 0 <= x < short implies #[trigger] v[x] == v[whole - short + x] by {
        assert(v[long - short + x] == v[whole - long + (long - short + x)]);
    }
}

/// Whether the characters before a place are the first `many` of these.
pub open(crate) spec fn read_so_far(s: Seq<char>, i: int, v: Seq<char>, many: int) -> bool {
    &&& 0 <= many <= i <= s.len()
    &&& many <= v.len()
    &&& forall|x: int| 0 <= x < many ==> #[trigger] v[x] == s[i - many + x]
}

/// Whether the text starts at none of the places before this one.
pub open(crate) spec fn none_before(s: Seq<char>, v: Seq<char>, end: int) -> bool {
    forall|k: int| 0 <= k < end ==> !starts(#[trigger] s.skip(k), v)
}

/// Where the next differs, the text can start again only at the longest border.
proof fn lemma_start_again(s: Seq<char>, i: int, v: Seq<char>, many: int, next: int)
    requires
        read_so_far(s, i, v, many),
        i < s.len(),
        many < v.len(),
        s[i] != v[many],
        most(v, many, next),
        none_before(s, v, i - many),
    ensures
        read_so_far(s, i, v, next),
        none_before(s, v, i - next),
{
    assert forall|x: int| 0 <= x < next implies #[trigger] v[x] == s[i - next + x] by {
        assert(v[many - next + x] == s[i - many + (many - next + x)]);
    }
    assert forall|k: int| 0 <= k < i - next implies !starts(#[trigger] s.skip(k), v) by {
        if k >= i - many && starts(s.skip(k), v) {
            let rest = s.skip(k);
            let b = i - k;
            assert forall|x: int| 0 <= x < v.len() implies #[trigger] v[x] == s[k + x] by {
                assert(rest.take(v.len() as int)[x] == rest[x]);
            }
            if b == many {
                assert(v[many] == s[i]);
            } else {
                assert forall|x: int| 0 <= x < b implies #[trigger] v[x] == v[many - b + x] by {
                    assert(v[many - b + x] == s[i - many + (many - b + x)]);
                }
                assert(borders(v, many, b));
            }
        }
    }
}

/// The same where nothing is read yet.
proof fn lemma_next_place(s: Seq<char>, i: int, v: Seq<char>)
    requires
        0 <= i < s.len(),
        0 < v.len(),
        s[i] != v[0],
        none_before(s, v, i),
    ensures
        none_before(s, v, i + 1),
{
    let rest = s.skip(i);
    if starts(rest, v) {
        assert(rest.take(v.len() as int)[0] == rest[0]);
    }
}

} // verus!

/// For each number of first characters, the most of them that they also end
/// with.
#[verus_spec(r =>
    ensures
        r@.len() == v@.len() + 1,
        steps_back(v@, r@),
)]
fn back_of(v: &[char]) -> Vec<usize> {
    let mut back: Vec<usize> = Vec::with_capacity(v.len());
    back.push(0);
    if v.is_empty() {
        return back;
    }
    back.push(0);
    proof! {
        assert(most(v@, 1, 0));
    }
    let mut whole: usize = 1;
    let mut many: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= whole <= v@.len(),
            back@.len() == whole + 1,
            steps_back(v@, back@),
            many < whole,
            borders(v@, whole as int, many as int),
            forall|b: int| many < b < whole ==> !#[trigger] borders(v@, whole + 1, b + 1),
        decreases 2 * (v@.len() - whole) + many,
    ))]
    while whole < v.len() {
        if v[whole] == v[many] {
            proof! {
                let (w, m) = (whole as int, many as int);
                assert forall|x: int| 0 <= x < m + 1 implies #[trigger] v@[x] == v@[w + 1 - (m + 1) + x] by {
                    if x < m {
                        assert(v@[x] == v@[w - m + x]);
                    }
                }
                assert forall|b: int| m + 1 < b < w + 1 implies !#[trigger] borders(v@, w + 1, b) by {
                    assert(!borders(v@, w + 1, (b - 1) + 1));
                }
                assert(most(v@, w + 1, m + 1));
            }
            many += 1;
            whole += 1;
            back.push(many);
            proof! {
                lemma_no_longer(v@, whole as int, many as int);
            }
        } else if many == 0 {
            proof! {
                let w = whole as int;
                assert forall|b: int| 0 < b < w + 1 implies !#[trigger] borders(v@, w + 1, b) by {
                    if b == 1 {
                        if borders(v@, w + 1, 1) {
                            assert(v@[0] == v@[w + 1 - 1 + 0]);
                        }
                    } else {
                        assert(!borders(v@, w + 1, (b - 1) + 1));
                    }
                }
                assert(most(v@, w + 1, 0));
            }
            whole += 1;
            back.push(0);
            proof! {
                lemma_no_longer(v@, whole as int, 0);
            }
        } else {
            proof_decl! { let ghost was = many as int; }
            many = back[many];
            proof! {
                let (w, m) = (whole as int, many as int);
                assert(most(v@, was, m));
                lemma_border_through(v@, w, was, m);
                assert forall|b: int| m < b < w implies !#[trigger] borders(v@, w + 1, b + 1) by {
                    if b <= was && borders(v@, w + 1, b + 1) {
                        if b == was {
                            assert(v@[was] == v@[w + 1 - (was + 1) + was]);
                        } else {
                            assert forall|x: int| 0 <= x < b implies #[trigger] v@[x] == v@[w - b + x] by {
                                assert(v@[x] == v@[w + 1 - (b + 1) + x]);
                            }
                            assert(borders(v@, w, b));
                            lemma_border_of_border(v@, w, was, b);
                        }
                    }
                }
            }
        }
    }
    back
}

verus! {

/// What borders one character more borders these without it.
proof fn lemma_no_longer(v: Seq<char>, whole: int, many: int)
    requires
        most(v, whole, many),
    ensures
        forall|b: int| many < b < whole ==> !#[trigger] borders(v, whole + 1, b + 1),
{
    assert forall|b: int| many < b < whole implies !#[trigger] borders(v, whole + 1, b + 1) by {
        if borders(v, whole + 1, b + 1) {
            assert forall|x: int| 0 <= x < b implies #[trigger] v[x] == v[whole - b + x] by {
                assert(v[x] == v[whole + 1 - (b + 1) + x]);
            }
            assert(borders(v, whole, b));
        }
    }
}

} // verus!

/// "Or contains the value."
#[verus_spec(r =>
    ensures
        r == formal::contains(s@, v@),
)]
pub(crate) fn contains(s: &[char], v: &[char]) -> bool {
    if v.is_empty() {
        proof! {
            assert(s@.skip(0).take(0) =~= v@);
            assert(starts(s@.skip(0), v@));
        }
        return true;
    }
    if v.len() > s.len() {
        return false;
    }
    let back = back_of(v);
    let mut i: usize = 0;
    let mut many: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < v@.len(),
            back@.len() == v@.len() + 1,
            steps_back(v@, back@),
            many < v@.len(),
            read_so_far(s@, i as int, v@, many as int),
            none_before(s@, v@, i - many),
        decreases 2 * (s@.len() - i) + many,
    ))]
    while i < s.len() {
        if s[i] == v[many] {
            i += 1;
            many += 1;
            if many == v.len() {
                proof! {
                    let k = i - many;
                    assert(s@.skip(k).take(v@.len() as int) =~= v@);
                    assert(starts(s@.skip(k), v@));
                }
                return true;
            }
        } else if many == 0 {
            proof! { lemma_next_place(s@, i as int, v@); }
            i += 1;
        } else {
            proof! {
                lemma_start_again(s@, i as int, v@, many as int, back@[many as int] as int);
            }
            many = back[many];
        }
    }
    proof! {
        assert forall|k: int| 0 <= k <= s@.len() implies !starts(#[trigger] s@.skip(k), v@) by {}
    }
    false
}
