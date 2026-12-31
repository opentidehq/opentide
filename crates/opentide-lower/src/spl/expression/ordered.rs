//! The order of a chain of operators, said of any kind of part: what a chain gives grows by
//! one operand, or by one with all that binds to it, as the lowering takes them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{binds, bound, chained, folded, terms_joined, tight};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Join;
use vstd::prelude::*;

verus! {

/// Whether every join of these binds tighter than `+`, `-` and `.`.
pub(super) open spec fn all_bind<T>(rest: Seq<(Join, T)>) -> bool {
    forall|i: int| 0 <= i < rest.len() ==> binds(#[trigger] rest[i].0)
}

/// Then all of them come first.
pub(super) proof fn lemma_all_bind<T>(rest: Seq<(Join, T)>)
    requires
        all_bind(rest),
    ensures
        bound(rest) == rest.len(),
    decreases rest.len(),
{
    if rest.len() > 0 {
        assert(binds(rest[0].0));
        assert forall|i: int| 0 <= i < rest.skip(1).len() implies binds(
            #[trigger] rest.skip(1)[i].0,
        ) by {
            assert(rest.skip(1)[i] == rest[i + 1]);
        }
        lemma_all_bind(rest.skip(1));
    }
}

/// How many come first does not go by what follows one that does not bind.
proof fn lemma_bound_stops<T>(p: Seq<(Join, T)>, t: Seq<(Join, T)>)
    requires
        t.len() > 0,
        !binds(t[0].0),
    ensures
        bound(p + t) == bound(p),
        bound(p) <= p.len(),
    decreases p.len(),
{
    let all = p + t;
    if p.len() == 0 {
        assert(all =~= t);
    } else {
        assert(all[0] == p[0]);
        assert(all.skip(1) =~= p.skip(1) + t);
        lemma_bound_stops(p.skip(1), t);
    }
}

/// The last of some parts is joined last.
proof fn lemma_folded_last<T>(
    x: T,
    s: Seq<(Join, T)>,
    last: (Join, T),
    by: spec_fn(Join, T, T) -> T,
)
    ensures
        folded(x, s.push(last), by) == by(last.0, folded(x, s, by), last.1),
    decreases s.len(),
{
    let all = s.push(last);
    if s.len() == 0 {
        assert(all.skip(1) =~= Seq::empty());
        assert(folded(by(last.0, x, last.1), all.skip(1), by) == by(last.0, x, last.1));
    } else {
        assert(all[0] == s[0]);
        assert(all.skip(1) =~= s.skip(1).push(last));
        lemma_folded_last(by(s[0].0, x, s[0].1), s.skip(1), last, by);
    }
}

/// A term of `+`, `-` and `.` with what binds to it is joined last.
proof fn lemma_terms_last<T>(
    x: T,
    p: Seq<(Join, T)>,
    t: Seq<(Join, T)>,
    by: spec_fn(Join, T, T) -> T,
)
    requires
        p.len() > 0 ==> !binds(p[0].0),
        t.len() > 0,
        !binds(t[0].0),
        all_bind(t.skip(1)),
    ensures
        terms_joined(x, p + t, by) == by(
            t[0].0,
            terms_joined(x, p, by),
            folded(t[0].1, t.skip(1), by),
        ),
    decreases p.len(),
{
    let all = p + t;
    let after = all.skip(1);
    if p.len() == 0 {
        assert(all =~= t);
        lemma_all_bind(t.skip(1));
        let n = tight(after);
        assert(after.take(n) =~= t.skip(1));
        assert(after.skip(n) =~= Seq::empty());
        let once = by(t[0].0, x, folded(t[0].1, t.skip(1), by));
        assert(terms_joined(once, after.skip(n), by) == once);
    } else {
        let rest = p.skip(1);
        assert(all[0] == p[0]);
        assert(after =~= rest + t);
        lemma_bound_stops(rest, t);
        let n = tight(rest);
        assert(tight(after) == n);
        assert(after.take(n) =~= rest.take(n));
        assert(after.skip(n) =~= rest.skip(n) + t);
        lemma_bound_ends(rest);
        let once = by(p[0].0, x, folded(p[0].1, rest.take(n), by));
        lemma_terms_last(once, rest.skip(n), t, by);
    }
}

/// What follows the ones that come first does not bind.
proof fn lemma_bound_ends<T>(s: Seq<(Join, T)>)
    ensures
        bound(s) <= s.len(),
        bound(s) < s.len() ==> !binds(s[bound(s) as int].0),
    decreases s.len(),
{
    if s.len() > 0 && binds(s[0].0) {
        lemma_bound_ends(s.skip(1));
        if bound(s) < s.len() {
            assert(s[bound(s) as int] == s.skip(1)[bound(s) - 1]);
        }
    }
}

/// Parts that all bind, and one more that does.
pub(super) proof fn lemma_grows_tight<T>(
    x: T,
    s: Seq<(Join, T)>,
    last: (Join, T),
    by: spec_fn(Join, T, T) -> T,
)
    requires
        all_bind(s),
        binds(last.0),
    ensures
        chained(x, s.push(last), by) == by(last.0, chained(x, s, by), last.1),
{
    let all = s.push(last);
    assert(all_bind(all));
    lemma_chained_tight(x, s, by);
    lemma_chained_tight(x, all, by);
    lemma_folded_last(x, s, last, by);
}

/// Parts that all bind are joined one after the other.
proof fn lemma_chained_tight<T>(x: T, s: Seq<(Join, T)>, by: spec_fn(Join, T, T) -> T)
    requires
        all_bind(s),
    ensures
        chained(x, s, by) == folded(x, s, by),
{
    lemma_all_bind(s);
    let n = tight(s);
    assert(s.take(n) =~= s);
    assert(s.skip(n) =~= Seq::empty());
    assert(terms_joined(folded(x, s, by), s.skip(n), by) == folded(x, s, by));
}

/// Any parts, and a term with what binds to it.
pub(super) proof fn lemma_grows_term<T>(
    x: T,
    p: Seq<(Join, T)>,
    next: (Join, T),
    t: Seq<(Join, T)>,
    by: spec_fn(Join, T, T) -> T,
)
    requires
        !binds(next.0),
        all_bind(t),
    ensures
        chained(x, p.push(next) + t, by) == by(next.0, chained(x, p, by), chained(next.1, t, by)),
{
    let term = seq![next] + t;
    let all = p.push(next) + t;
    assert(all =~= p + term);
    assert(term.skip(1) =~= t);
    assert(term[0] == next);
    lemma_bound_stops(p, term);
    lemma_bound_ends(p);
    let n = tight(p);
    assert(tight(all) == n);
    assert(all.take(n) =~= p.take(n));
    assert(all.skip(n) =~= p.skip(n) + term);
    lemma_terms_last(folded(x, p.take(n), by), p.skip(n), term, by);
    lemma_chained_tight(next.1, t, by);
}

// ---- One chain read as another
/// Every part of a chain as something else.
pub(super) open spec fn each_as<T, U>(s: Seq<(Join, T)>, f: spec_fn(T) -> U) -> Seq<(Join, U)> {
    s.map_values(|side: (Join, T)| (side.0, f(side.1)))
}

/// Whether what two parts give, as something else, goes by what each is as that.
pub(super) open spec fn goes_by<T, U>(
    f: spec_fn(T) -> U,
    by: spec_fn(Join, T, T) -> T,
    other: spec_fn(Join, U, U) -> U,
) -> bool {
    forall|join: Join, a: T, b: T| #[trigger] f(by(join, a, b)) == other(join, f(a), f(b))
}

proof fn lemma_bound_as<T, U>(s: Seq<(Join, T)>, u: Seq<(Join, U)>, f: spec_fn(T) -> U)
    requires
        u == each_as(s, f),
    ensures
        bound(u) == bound(s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(u[0].0 == s[0].0);
        assert(u.skip(1) =~= each_as(s.skip(1), f));
        lemma_bound_as(s.skip(1), u.skip(1), f);
    }
}

proof fn lemma_folded_as<T, U>(
    x: T,
    s: Seq<(Join, T)>,
    by: spec_fn(Join, T, T) -> T,
    f: spec_fn(T) -> U,
    other: spec_fn(Join, U, U) -> U,
)
    requires
        goes_by(f, by, other),
    ensures
        f(folded(x, s, by)) == folded(f(x), each_as(s, f), other),
    decreases s.len(),
{
    let u = each_as(s, f);
    if s.len() > 0 {
        assert(u[0] == (s[0].0, f(s[0].1)));
        assert(u.skip(1) =~= each_as(s.skip(1), f));
        assert(f(by(s[0].0, x, s[0].1)) == other(s[0].0, f(x), f(s[0].1)));
        lemma_folded_as(by(s[0].0, x, s[0].1), s.skip(1), by, f, other);
    }
}

proof fn lemma_terms_as<T, U>(
    x: T,
    s: Seq<(Join, T)>,
    by: spec_fn(Join, T, T) -> T,
    f: spec_fn(T) -> U,
    other: spec_fn(Join, U, U) -> U,
)
    requires
        goes_by(f, by, other),
    ensures
        f(terms_joined(x, s, by)) == terms_joined(f(x), each_as(s, f), other),
    decreases s.len(),
{
    let u = each_as(s, f);
    if s.len() > 0 {
        let after = s.skip(1);
        let n = tight(after);
        assert(u[0] == (s[0].0, f(s[0].1)));
        assert(u.skip(1) =~= each_as(after, f));
        lemma_bound_as(after, u.skip(1), f);
        assert(tight(u.skip(1)) == n);
        assert(u.skip(1).take(n) =~= each_as(after.take(n), f));
        assert(u.skip(1).skip(n) =~= each_as(after.skip(n), f));
        lemma_folded_as(s[0].1, after.take(n), by, f, other);
        let side = folded(s[0].1, after.take(n), by);
        let once = by(s[0].0, x, side);
        assert(f(once) == other(s[0].0, f(x), f(side)));
        lemma_terms_as(once, after.skip(n), by, f, other);
    }
}

/// Two chains whose parts and joins are the same are the same, whatever each is written as.
pub(super) proof fn lemma_chained_same<U>(y: U, u: Seq<(Join, U)>, other: spec_fn(Join, U, U) -> U)
    ensures
        forall|v: Seq<(Join, U)>, by: spec_fn(Join, U, U) -> U|
            v =~= u && by =~= other ==> #[trigger] chained(y, v, by) == chained(y, u, other),
{
}

/// A chain as something else is the chain of what its parts are as that.
pub(super) proof fn lemma_chained_as<T, U>(
    x: T,
    s: Seq<(Join, T)>,
    by: spec_fn(Join, T, T) -> T,
    f: spec_fn(T) -> U,
    y: U,
    u: Seq<(Join, U)>,
    other: spec_fn(Join, U, U) -> U,
)
    requires
        goes_by(f, by, other),
        y == f(x),
        u =~= each_as(s, f),
    ensures
        f(chained(x, s, by)) == chained(y, u, other),
{
    let n = tight(s);
    lemma_bound_as(s, u, f);
    assert(u.take(n) =~= each_as(s.take(n), f));
    assert(u.skip(n) =~= each_as(s.skip(n), f));
    lemma_folded_as(x, s.take(n), by, f, other);
    lemma_terms_as(folded(x, s.take(n), by), s.skip(n), by, f, other);
}

} // verus!
