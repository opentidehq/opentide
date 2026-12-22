use vstd::prelude::*;

/// The copy of rule `i`'s uuid the file keeps.
#[verus_spec(w => requires i < u.len(), ensures is_winner(u@, i as int, w as int))]
fn winner_of(u: &[(String, bool)], i: usize) -> usize {
    let mut first_same: Option<usize> = None;
    let mut first_yes: Option<usize> = None;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= u.len(),
            i < u.len(),
            match first_same {
                None => forall|k: int| 0 <= k < j ==> !#[trigger] same_uuid(u@, i as int, k),
                Some(f) => f < j && same_uuid(u@, i as int, f as int) && forall|k: int|
                    0 <= k < f ==> !#[trigger] same_uuid(u@, i as int, k),
            },
            match first_yes {
                None => forall|k: int|
                    0 <= k < j ==> !(#[trigger] same_uuid(u@, i as int, k) && u@[k].1),
                Some(f) => f < j && same_uuid(u@, i as int, f as int) && u@[f as int].1
                    && forall|k: int| 0 <= k < f ==> !(#[trigger] same_uuid(u@, i as int, k) && u@[k].1),
            },
        decreases u.len() - j,
    ))]
    while j < u.len() {
        if u[j].0 == u[i].0 {
            if first_same.is_none() {
                first_same = Some(j);
            }
            if u[j].1 && first_yes.is_none() {
                first_yes = Some(j);
            }
        }
        j += 1;
    }
    match first_yes {
        Some(w) => {
            proof! {
                assert(has_addressed(u@, i as int)) by {
                    assert(same_uuid(u@, i as int, w as int));
                }
            }
            w
        }
        None => {
            proof! {
                assert(!has_addressed(u@, i as int));
                assert(same_uuid(u@, i as int, i as int));
            }
            match first_same {
                Some(w) => w,
                None => {
                    proof! {
                        assert(false);
                    }
                    i
                }
            }
        }
    }
}

/// Of the rules `u` (the uuid of each rule id, and whether deploy addresses
/// it), the positions kept, ascending: one per uuid, the copy deploy
/// addresses, or else the first; and each other position, ascending, with
/// the one kept in its place.
#[expect(
    clippy::too_many_lines,
    reason = "the loop's invariants and the proof that closes it are most of it"
)]
#[verus_spec(r =>
    ensures
        // The kept positions, ascending, each the winner of its uuid.
        forall|k: int|
            0 <= k < r.0.len() ==> is_winner(u@, (#[trigger] r.0@[k]) as int, r.0@[k] as int),
        forall|k1: int, k2: int| 0 <= k1 < k2 < r.0.len() ==> r.0@[k1] < r.0@[k2],
        // One kept per uuid, and every uuid has one.
        forall|k1: int, k2: int|
            0 <= k1 < k2 < r.0.len() ==> u@[(#[trigger] r.0@[k1]) as int].0@ != u@[(#[trigger] r.0@[k2]) as int].0@,
        forall|i: int| 0 <= i < u.len() ==> #[trigger] kept_for(u@, r.0@, i),
        // The others, ascending, each with the kept one of its uuid.
        forall|p: int|
            0 <= p < r.1.len() ==> (#[trigger] r.1@[p]).0 < u.len() && r.1@[p].0 != r.1@[p].1
                && is_winner(u@, r.1@[p].0 as int, r.1@[p].1 as int),
        forall|p1: int, p2: int|
            0 <= p1 < p2 < r.1.len() ==> (#[trigger] r.1@[p1]).0 < (#[trigger] r.1@[p2]).0,
        forall|p: int| 0 <= p < r.1.len() ==> has_pos(r.0@, (#[trigger] r.1@[p]).1 as int),
        // Every position is kept or left out, and not both.
        forall|i: int| 0 <= i < u.len() ==> has_pos(r.0@, i) != has_out(r.1@, i),
)]
pub fn one_per_uuid(u: &[(String, bool)]) -> (Vec<usize>, Vec<(usize, usize)>) {
    let mut kept: Vec<usize> = Vec::new();
    let mut left_out: Vec<(usize, usize)> = Vec::new();
    proof_decl! { let ghost mut winners: Seq<int> = Seq::empty(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= u.len(),
            winners.len() == i,
            forall|j: int| 0 <= j < i ==> is_winner(u@, j, #[trigger] winners[j]),
            forall|k: int|
                0 <= k < kept.len() ==> (#[trigger] kept@[k]) < i && is_winner(
                    u@,
                    kept@[k] as int,
                    kept@[k] as int,
                ),
            forall|k1: int, k2: int| 0 <= k1 < k2 < kept.len() ==> kept@[k1] < kept@[k2],
            forall|p: int|
                0 <= p < left_out.len() ==> (#[trigger] left_out@[p]).0 < i && left_out@[p].0
                    != left_out@[p].1 && is_winner(
                    u@,
                    left_out@[p].0 as int,
                    left_out@[p].1 as int,
                ),
            forall|p1: int, p2: int|
                0 <= p1 < p2 < left_out.len() ==> (#[trigger] left_out@[p1]).0 < (#[trigger] left_out@[p2]).0,
            forall|j: int| 0 <= j < i ==> #[trigger] has_pos(kept@, j) == is_winner(u@, j, j),
            forall|j: int| 0 <= j < i ==> #[trigger] has_out(left_out@, j) == !is_winner(u@, j, j),
            forall|j: int| i <= j ==> !has_pos(kept@, j) && !has_out(left_out@, j),
        decreases u.len() - i,
    ))]
    while i < u.len() {
        let w = winner_of(u, i);
        proof_decl! { let ghost kept_before = kept@; }
        proof_decl! { let ghost left_before = left_out@; }
        proof! {
            winners = winners.push(w as int);
            assert forall|j: int| i <= j implies !has_pos(kept_before, j) && !has_out(
                left_before,
                j,
            ) by {}
            if w != i {
                assert(!is_winner(u@, i as int, i as int)) by {
                    if is_winner(u@, i as int, i as int) {
                        lemma_winner_unique(u@, i as int, i as int, w as int);
                    }
                }
            }
        }
        if w == i {
            kept.push(i);
        } else {
            left_out.push((i, w));
        }
        proof! {
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] has_pos(kept@, j) == is_winner(
                u@,
                j,
                j,
            ) by {
                if w == i {
                    lemma_has_pos_push(kept_before, i, j);
                } else if j == i {
                    assert(kept@ == kept_before);
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] has_out(left_out@, j) == !is_winner(
                u@,
                j,
                j,
            ) by {
                if w != i {
                    lemma_has_out_push(left_before, (i, w), j);
                } else if j == i {
                    assert(left_out@ == left_before);
                }
            }
            assert forall|j: int| i + 1 <= j implies !has_pos(kept@, j) && !has_out(
                left_out@,
                j,
            ) by {
                if w == i {
                    lemma_has_pos_push(kept_before, i, j);
                }
                if w != i {
                    lemma_has_out_push(left_before, (i, w), j);
                }
            }
            assert forall|k: int| 0 <= k < kept.len() implies kept@[k] < i + 1 by {
                if w == i && k == kept_before.len() as int {
                    assert(kept@[k] == i);
                } else if w == i {
                    assert(kept@[k] == kept_before[k]);
                }
            }
            assert forall|p: int| 0 <= p < left_out.len() implies (#[trigger] left_out@[p]).0 < i + 1 by {
                if w != i && p == left_before.len() as int {
                    assert(left_out@[p].0 == i);
                } else if w != i {
                    assert(left_out@[p] == left_before[p]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|k1: int, k2: int|
            0 <= k1 < k2 < kept.len() implies u@[(#[trigger] kept@[k1]) as int].0@
            != u@[(#[trigger] kept@[k2]) as int].0@ by {
            if u@[kept@[k1] as int].0@ == u@[kept@[k2] as int].0@ {
                lemma_winners_of_one_uuid(u@, kept@[k1] as int, kept@[k2] as int);
            }
        }
        assert forall|i2: int| 0 <= i2 < u.len() implies #[trigger] kept_for(u@, kept@, i2) by {
            let w = winners[i2];
            lemma_winner_of_winner(u@, i2, w);
            assert(has_pos(kept@, w));
            let k = choose|k: int| 0 <= k < kept.len() && kept@[k] as int == w;
            assert(same_uuid(u@, i2, kept@[k] as int));
            assert(0 <= k < kept@.len() && same_uuid(u@, i2, kept@[k] as int));
        }
        assert forall|p: int| 0 <= p < left_out.len() implies has_pos(
            kept@,
            (#[trigger] left_out@[p]).1 as int,
        ) by {
            lemma_winner_of_winner(u@, left_out@[p].0 as int, left_out@[p].1 as int);
        }
    }
    (kept, left_out)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Rules `i` and `j` have one uuid.
pub open spec fn same_uuid(u: Seq<(String, bool)>, i: int, j: int) -> bool {
    u[i].0@ == u[j].0@
}

/// Some copy of rule `i`'s uuid is one deploy addresses.
pub open spec fn has_addressed(u: Seq<(String, bool)>, i: int) -> bool {
    exists|j: int| 0 <= j < u.len() && #[trigger] same_uuid(u, i, j) && u[j].1
}

/// `w` is the copy of rule `i`'s uuid the file keeps: the first copy deploy
/// addresses, or, when none is, the first copy.
pub open spec fn is_winner(u: Seq<(String, bool)>, i: int, w: int) -> bool {
    &&& 0 <= w < u.len()
    &&& same_uuid(u, i, w)
    &&& if has_addressed(u, i) {
        u[w].1 && forall|j: int| 0 <= j < w ==> !(#[trigger] same_uuid(u, i, j) && u[j].1)
    } else {
        forall|j: int| 0 <= j < w ==> !#[trigger] same_uuid(u, i, j)
    }
}

/// A rule has one winner.
proof fn lemma_winner_unique(u: Seq<(String, bool)>, i: int, w1: int, w2: int)
    requires
        is_winner(u, i, w1),
        is_winner(u, i, w2),
    ensures
        w1 == w2,
{
    if w1 < w2 {
        assert(same_uuid(u, i, w1));
        if has_addressed(u, i) {
            assert(u[w1].1);
        }
    }
    if w2 < w1 {
        assert(same_uuid(u, i, w2));
        if has_addressed(u, i) {
            assert(u[w2].1);
        }
    }
}

/// Rules of one uuid have one winner, and the winner is its own.
proof fn lemma_winner_of_winner(u: Seq<(String, bool)>, i: int, w: int)
    requires
        is_winner(u, i, w),
    ensures
        is_winner(u, w, w),
        forall|j: int| 0 <= j < u.len() && same_uuid(u, i, j) ==> is_winner(u, j, w),
{
    assert forall|j: int| 0 <= j < u.len() && same_uuid(u, i, j) implies is_winner(u, j, w) by {
        assert forall|k: int| 0 <= k < u.len() implies same_uuid(u, j, k) == same_uuid(
            u,
            i,
            k,
        ) by {}
        assert(has_addressed(u, j) == has_addressed(u, i)) by {
            if has_addressed(u, i) {
                let k = choose|k: int| 0 <= k < u.len() && #[trigger] same_uuid(u, i, k) && u[k].1;
                assert(same_uuid(u, j, k));
            }
            if has_addressed(u, j) {
                let k = choose|k: int| 0 <= k < u.len() && #[trigger] same_uuid(u, j, k) && u[k].1;
                assert(same_uuid(u, i, k));
            }
        }
    }
    assert(is_winner(u, w, w)) by {
        assert(same_uuid(u, i, w));
    }
}

/// Some position of `s` is `j`.
pub open spec fn has_pos(s: Seq<usize>, j: int) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] as int == j
}

/// Some position of `kept` has rule `i`'s uuid.
pub open spec fn kept_for(u: Seq<(String, bool)>, kept: Seq<usize>, i: int) -> bool {
    exists|k: int| 0 <= k < kept.len() && #[trigger] same_uuid(u, i, kept[k] as int)
}

/// Some pair of `s` leaves out rule `j`.
pub open spec fn has_out(s: Seq<(usize, usize)>, j: int) -> bool {
    exists|p: int| 0 <= p < s.len() && #[trigger] s[p].0 as int == j
}

/// A position pushed is a position more.
proof fn lemma_has_pos_push(s: Seq<usize>, x: usize, j: int)
    ensures
        has_pos(s.push(x), j) == (has_pos(s, j) || x as int == j),
{
    let t = s.push(x);
    if x as int == j {
        assert(t[s.len() as int] == x);
    }
    if has_pos(s, j) {
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] s[k] as int == j;
        assert(t[k] == s[k]);
    }
    if has_pos(t, j) && x as int != j {
        let k = choose|k: int| 0 <= k < t.len() && #[trigger] t[k] as int == j;
        assert(k < s.len());
        assert(s[k] == t[k]);
    }
}

/// A pair pushed is a rule more left out.
proof fn lemma_has_out_push(s: Seq<(usize, usize)>, x: (usize, usize), j: int)
    ensures
        has_out(s.push(x), j) == (has_out(s, j) || x.0 as int == j),
{
    let t = s.push(x);
    if x.0 as int == j {
        assert(t[s.len() as int] == x);
    }
    if has_out(s, j) {
        let p = choose|p: int| 0 <= p < s.len() && #[trigger] s[p].0 as int == j;
        assert(t[p] == s[p]);
    }
    if has_out(t, j) && x.0 as int != j {
        let p = choose|p: int| 0 <= p < t.len() && #[trigger] t[p].0 as int == j;
        assert(p < s.len());
        assert(s[p] == t[p]);
    }
}

/// Two winners of one uuid are one rule.
proof fn lemma_winners_of_one_uuid(u: Seq<(String, bool)>, a: int, b: int)
    requires
        is_winner(u, a, a),
        is_winner(u, b, b),
        same_uuid(u, a, b),
    ensures
        a == b,
{
    lemma_winner_of_winner(u, a, a);
    assert(is_winner(u, b, a));
    lemma_winner_unique(u, b, a, b);
}

} // verus!
