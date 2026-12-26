//! A field beside values of several kinds: a test for each kind, one of which is enough.
//!
//! What is proved: together they come to what `meaning` says of a field that is one of the values.
use vstd::prelude::*;

use super::absent::{empty, null};
#[cfg(verus_keep_ghost)]
use super::column::as_one;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Several, Sort, What, by_sort, compared, is_one_of, some, sort_of, sorts_of,
};
use super::other::others;
#[cfg(verus_keep_ghost)]
use super::other::says_others;
use super::sort::{Flags, Kind, is_a, networks, patterns, texts};
#[cfg(verus_keep_ghost)]
use super::sort::{all_sound, lemma_again, lemma_picked, picked, says_kind, sort};
use super::what::Made;
#[cfg(verus_keep_ghost)]
use super::what::{among, are, sound, what};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_any_only, may_be, only};
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

verus! {

/// Whether a run is the one that is asked about: its product's answers, its cuts of a text into
/// words, its event, and whose regular expressions a rule has.
pub(super) open spec fn fits(q: Asked, w: World, at: Scope, dialect: Dialect) -> bool {
    w.env == q.env && w.module.tokenizers == q.own && at.row == q.row && q.regex == dialect
}

/// Whether a predicate comes to what the meaning says of the values of a kind.
#[verifier::opaque]
spec fn for_kind(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    kind: Sort,
    exact: bool,
    dialect: Dialect,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        fits(q, w, at, dialect) && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all, set)
            ==> may_be(w, r, at, only(#[trigger] compared(q, v, set, kind, exact)))
}

/// A value of a kind makes that kind one with values.
proof fn lemma_some_picked(all: Seq<Made>, i: int)
    requires
        0 <= i < all.len(),
    ensures
        picked(all, sort_of(what(all[i]))).len() > 0,
{
    let kind = sort_of(what(all[i]));
    lemma_picked(all, kind);
    assert(among(all, what(all[i])));
}

/// Whether some kinds are those of some values.
spec fn kinds_of(kinds: Seq<Kind>, all: Seq<Made>) -> bool {
    &&& forall|i: int| 0 <= i < all.len() ==> #[trigger] has_kind(kinds, sort_of(what(all[i])))
    &&& forall|k: int| 0 <= k < kinds.len() ==> of_some(all, sort(#[trigger] kinds[k]))
}

/// Whether some value is of a kind.
spec fn of_some(all: Seq<Made>, of: Sort) -> bool {
    exists|i: int| 0 <= i < all.len() && sort_of(what(#[trigger] all[i])) == of
}

/// Whether a kind is among some.
spec fn has_kind(kinds: Seq<Kind>, of: Sort) -> bool {
    exists|k: int| 0 <= k < kinds.len() && sort(#[trigger] kinds[k]) == of
}

/// What each kind says, one of which is enough, is what is said of a field that is one of all.
proof fn lemma_kinds(
    q: Asked,
    v: Value,
    kinds: Seq<Kind>,
    all: Seq<Made>,
    set: Several,
    exact: bool,
    ts: Seq<Truth>,
)
    requires
        kinds_of(kinds, all),
        are(all, set),
        ts.len() == kinds.len(),
        forall|k: int|
            0 <= k < ts.len() ==> #[trigger] ts[k] == compared(q, v, set, sort(kinds[k]), exact),
    ensures
        any(ts) == is_one_of(q, v, set, exact),
{
    hide(compared);
    lemma_has(q, v, kinds, all, set, exact, ts, Truth::True);
    lemma_has(q, v, kinds, all, set, exact, ts, Truth::Unknown);
    let (of, each) = (sorts_of(set), by_sort(q, v, set, exact));
    assert(ts.contains(Truth::True) == exists|s: Sort| #[trigger] of(s) && each(s) is True);
    assert(ts.contains(Truth::Unknown) == exists|s: Sort| #[trigger] of(s) && each(s) is Unknown);
}

/// The same of one truth value.
proof fn lemma_has(
    q: Asked,
    v: Value,
    kinds: Seq<Kind>,
    all: Seq<Made>,
    set: Several,
    exact: bool,
    ts: Seq<Truth>,
    t: Truth,
)
    requires
        kinds_of(kinds, all),
        are(all, set),
        ts.len() == kinds.len(),
        forall|k: int|
            0 <= k < ts.len() ==> #[trigger] ts[k] == compared(q, v, set, sort(kinds[k]), exact),
    ensures
        ts.contains(t) == exists|s: Sort| #[trigger]
            sorts_of(set)(s) && by_sort(q, v, set, exact)(s) == t,
{
    hide(compared);
    if ts.contains(t) {
        let k = choose|k: int| 0 <= k < ts.len() && ts[k] == t;
        let s = sort(kinds[k]);
        assert(ts[k] == compared(q, v, set, s, exact));
        assert(of_some(all, sort(kinds[k])));
        let i = choose|i: int| 0 <= i < all.len() && sort_of(what(#[trigger] all[i])) == s;
        assert(among(all, what(all[i])));
        assert(set(what(all[i])));
        assert(sorts_of(set)(s) && by_sort(q, v, set, exact)(s) == t);
    }
    if exists|s: Sort| #[trigger] sorts_of(set)(s) && by_sort(q, v, set, exact)(s) == t {
        let s = choose|s: Sort| #[trigger] sorts_of(set)(s) && by_sort(q, v, set, exact)(s) == t;
        let x = choose|x: What| #[trigger] set(x) && sort_of(x) == s;
        assert(among(all, x));
        let i = choose|i: int| 0 <= i < all.len() && what(#[trigger] all[i]) == x;
        assert(has_kind(kinds, sort_of(what(all[i]))));
        let k = choose|k: int| 0 <= k < kinds.len() && sort(#[trigger] kinds[k]) == s;
        assert(ts[k] == t);
    }
}

} // verus!

/// The kind of a value.
#[verus_spec(r =>
    requires
        sound(*of),
    ensures
        sort(r) == sort_of(what(*of)),
)]
fn kind_of(of: &Made) -> Kind {
    match of {
        Made::Null => Kind::Null,
        Made::Text(p) => {
            if p.is_empty() {
                Kind::Empty
            } else {
                Kind::Texts
            }
        }
        Made::Number(_) | Made::Encoded(..) => Kind::Texts,
        Made::Regex(r) => Kind::Patterns(Flags {
            any_case: r.any_case,
            lines: r.lines,
            dots: r.dots,
            spaced: r.spaced,
            anchored: r.anchored,
        }),
        Made::Field(_, before, after) => Kind::Others(*before, *after),
        Made::Network(_) => Kind::Networks,
    }
}

/// Whether a kind is there already.
#[verus_spec(r =>
    requires
        sound(*of),
    ensures
        r == has_kind(kinds@, sort_of(what(*of))),
)]
fn is_there(kinds: &[Kind], of: &Made) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= kinds@.len(),
            sound(*of),
            forall|k: int| 0 <= k < n ==> sort(#[trigger] kinds@[k]) != sort_of(what(*of)),
        decreases kinds@.len() - n
    ))]
    while n < kinds.len() {
        if is_a(of, kinds[n]) {
            return true;
        }
        n += 1;
    }
    false
}

/// The kinds of some values, in the order that the rule has them.
#[verus_spec(r =>
    requires
        all_sound(all@),
    ensures
        kinds_of(r@, all@),
)]
fn kinds(all: &[Made]) -> Vec<Kind> {
    let mut out: Vec<Kind> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            forall|i: int| 0 <= i < n ==> #[trigger] has_kind(out@, sort_of(what(all@[i]))),
            forall|k: int| 0 <= k < out@.len() ==> of_some(all@, sort(#[trigger] out@[k])),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        if !is_there(&out, &all[n]) {
            proof_decl! { let ghost before = out@; }
            out.push(kind_of(&all[n]));
            proof! {
                assert(out@[out@.len() - 1] == out@.last());
                assert(sort_of(what(all@[n as int])) == sort(out@.last()));
                assert forall|i: int| 0 <= i <= n implies #[trigger] has_kind(out@, sort_of(what(all@[i]))) by {
                    if i < n {
                        let of = sort_of(what(all@[i]));
                        assert(has_kind(before, of));
                        let k = choose|k: int| 0 <= k < before.len() && sort(#[trigger] before[k]) == of;
                        assert(out@[k] == before[k]);
                    }
                }
                assert forall|k: int| 0 <= k < out@.len() implies of_some(all@, sort(#[trigger] out@[k])) by {
                    if k < before.len() {
                        assert(out@[k] == before[k]);
                    } else {
                        assert(sort_of(what(all@[n as int])) == sort(out@[k]));
                    }
                }
            }
        }
        n += 1;
    }
    out
}

/// The test of a kind.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, sort(kind)).len() > 0,
    ensures
        for_kind(r, subject, all@, sort(kind), exact, dialect),
)]
fn of_kind(subject: Term, all: &[Made], kind: Kind, exact: bool, dialect: Dialect) -> Predicate {
    let r = match kind {
        Kind::Null => null(subject),
        Kind::Empty => empty(subject),
        Kind::Texts => texts(subject, all, exact),
        Kind::Patterns(flags) => patterns(subject, all, flags, dialect),
        Kind::Others(before, after) => others(subject, all, before, after, exact),
        Kind::Networks => networks(subject, all),
    };
    proof! {
        reveal(for_kind);
        reveal(says_others);
        if kind is Texts || kind is Patterns || kind is Networks {
            assert(says_kind(r, subject, all@, sort(kind), exact, dialect));
        }
    }
    r
}

/// The tests of all the kinds.
#[verus_spec(r =>
    requires
        all_sound(all@),
        kinds_of(kinds@, all@),
    ensures
        r@.len() == kinds@.len(),
        forall|k: int| 0 <= k < r@.len() ==> for_kind(#[trigger] r@[k], *subject, all@, sort(kinds@[k]), exact, dialect),
)]
fn tests(
    subject: &Term,
    all: &[Made],
    kinds: &[Kind],
    exact: bool,
    dialect: Dialect,
) -> Vec<Predicate> {
    let mut out = Vec::with_capacity(kinds.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= kinds@.len(),
            all_sound(all@),
            kinds_of(kinds@, all@),
            out@.len() == n,
            forall|k: int| 0 <= k < n ==> for_kind(#[trigger] out@[k], *subject, all@, sort(kinds@[k]), exact, dialect),
        decreases kinds@.len() - n
    ))]
    while n < kinds.len() {
        proof! {
            assert(of_some(all@, sort(kinds@[n as int])));
            let i = choose|i: int| 0 <= i < all@.len() && sort_of(what(#[trigger] all@[i])) == sort(kinds@[n as int]);
            lemma_some_picked(all@, i);
        }
        let again = subject.again();
        let one = of_kind(again, all, kinds[n], exact, dialect);
        proof! { lemma_kind_again(one, again, *subject, all@, sort(kinds@[n as int]), exact, dialect); }
        out.push(one);
        n += 1;
    }
    out
}

verus! {

/// What is said of a term is said of one that is written like it.
proof fn lemma_kind_again(
    r: Predicate,
    a: Term,
    b: Term,
    all: Seq<Made>,
    kind: Sort,
    exact: bool,
    dialect: Dialect,
)
    requires
        a.formal() == b.formal(),
        for_kind(r, a, all, kind, exact, dialect),
    ensures
        for_kind(r, b, all, kind, exact, dialect),
{
    hide(compared);
    reveal(for_kind);
    assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        fits(q, w, at, dialect) && #[trigger] as_one(w, b, at, v) && #[trigger] are(
            all,
            set,
        ) implies may_be(w, r, at, only(#[trigger] compared(q, v, set, kind, exact))) by {
        lemma_again(w, b, a, at, v);
    }
}

/// Whether a predicate comes to whether a field is one of some values.
pub(super) open spec fn says_one(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    exact: bool,
    dialect: Dialect,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        fits(q, w, at, dialect) && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all, set)
            ==> may_be(w, r, at, only(#[trigger] is_one_of(q, v, set, exact)))
}

/// The tests of all the kinds together come to that.
proof fn lemma_together(
    subject: Term,
    all: Seq<Made>,
    kinds: Seq<Kind>,
    exact: bool,
    dialect: Dialect,
    parts: Seq<Predicate>,
    q: Asked,
    w: World,
    at: Scope,
    v: Value,
    set: Several,
) -> (ts: Seq<Truth>)
    requires
        kinds_of(kinds, all),
        parts.len() == kinds.len(),
        forall|k: int|
            0 <= k < parts.len() ==> for_kind(
                #[trigger] parts[k],
                subject,
                all,
                sort(kinds[k]),
                exact,
                dialect,
            ),
        fits(q, w, at, dialect),
        as_one(w, subject, at, v),
        are(all, set),
    ensures
        ts.len() == parts.len(),
        forall|k: int| 0 <= k < parts.len() ==> may_be(w, #[trigger] parts[k], at, only(ts[k])),
        any(ts) == is_one_of(q, v, set, exact),
{
    hide(compared);
    reveal(for_kind);
    let ts = Seq::new(kinds.len(), |k: int| compared(q, v, set, sort(kinds[k]), exact));
    assert forall|k: int| 0 <= k < parts.len() implies may_be(
        w,
        #[trigger] parts[k],
        at,
        only(ts[k]),
    ) by {
        assert(for_kind(parts[k], subject, all, sort(kinds[k]), exact, dialect));
        assert(ts[k] == compared(q, v, set, sort(kinds[k]), exact));
    }
    lemma_kinds(q, v, kinds, all, set, exact, ts);
    ts
}

} // verus!

/// Whether a field is one of some values.
#[verus_spec(r =>
    requires
        all_sound(all@),
    ensures
        says_one(r, subject, all@, exact, dialect),
)]
#[expect(
    clippy::collapsible_if,
    reason = "the prover reads no `let` in a condition with more"
)]
pub(super) fn one_of_all(subject: Term, all: &[Made], exact: bool, dialect: Dialect) -> Predicate {
    let kinds = kinds(all);
    let mut parts = tests(&subject, all, &kinds, exact, dialect);
    proof_decl! { let ghost parts_are = parts@; }
    if parts.len() == 1 {
        if let Some(one) = parts.pop() {
            proof! {
                assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
                    fits(q, w, at, dialect) && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, one, at, only(#[trigger] is_one_of(q, v, set, exact))) by {
                    let ts = lemma_together(subject, all@, kinds@, exact, dialect, parts_are, q, w, at, v, set);
                    assert(ts =~= seq![ts[0]]);
                    lemma_any_one(ts[0]);
                    assert(may_be(w, parts_are[0], at, only(ts[0])));
                }
            }
            return one;
        }
    }
    let r = Predicate::some_of(parts);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
            fits(q, w, at, dialect) && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] is_one_of(q, v, set, exact))) by {
            let ts = lemma_together(subject, all@, kinds@, exact, dialect, parts_are, q, w, at, v, set);
            lemma_some_of(w, r, at, parts_are, ts);
        }
    }
    r
}

verus! {

/// One truth value alone.
pub(super) proof fn lemma_any_one(t: Truth)
    ensures
        any(seq![t]) == t,
{
    let of = seq![t];
    assert(of.contains(of[0]));
}

/// One of some predicates comes to one of what they come to.
pub(super) proof fn lemma_some_of(
    w: World,
    r: Predicate,
    at: Scope,
    parts: Seq<Predicate>,
    ts: Seq<Truth>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                parts,
                ps,
            )),
        ts.len() == parts.len(),
        forall|k: int| 0 <= k < parts.len() ==> may_be(w, #[trigger] parts[k], at, only(ts[k])),
    ensures
        may_be(w, r, at, only(any(ts))),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        only(any(ts)),
    ) by {
        let ps = p->Any_0;
        assert forall|k: int| 0 <= k < ps.len() implies comes_to(
            w,
            #[trigger] ps[k],
            at,
            only(ts[k]),
        ) by {
            assert(says(parts[k].formal(), ps[k]));
            assert(may_be(w, parts[k], at, only(ts[k])));
        }
        lemma_any_only(w, ps, at, ts);
    }
}

} // verus!
