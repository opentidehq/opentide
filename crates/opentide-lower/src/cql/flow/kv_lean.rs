//! A row that ends in the empty expression leads where the row without it leads
//! ([`lemma_lean`]). `read_perl` ends every row so, and [`super::kv_found::whole`]
//! mostly does not.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Tree, and_go_on, and_then, behind_pass, each, leads_here, less, outcomes, passes, room,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// A tree without the empty ends of its rows.
pub open spec fn lean(t: Tree) -> Tree
    decreases t,
{
    match t {
        Tree::Row(a, b) => if *b is Empty {
            lean(*a)
        } else {
            Tree::Row(Box::new(lean(*a)), Box::new(lean(*b)))
        },
        Tree::Either(a, b) => Tree::Either(Box::new(lean(*a)), Box::new(lean(*b))),
        Tree::Group(number, a) => Tree::Group(number, Box::new(lean(*a))),
        Tree::Repeat(a, least, most, how, once) => Tree::Repeat(
            Box::new(lean(*a)),
            least,
            most,
            how,
            once,
        ),
        Tree::Ahead(a, negated) => Tree::Ahead(Box::new(lean(*a)), negated),
        Tree::Behind(a, negated, least, most) => Tree::Behind(
            Box::new(lean(*a)),
            negated,
            least,
            most,
        ),
        _ => t,
    }
}

proof fn lemma_each(
    of: Seq<opentide_semantics::pattern::State>,
    f: spec_fn(opentide_semantics::pattern::State) -> Seq<opentide_semantics::pattern::State>,
    g: spec_fn(opentide_semantics::pattern::State) -> Seq<opentide_semantics::pattern::State>,
)
    requires
        forall|x: opentide_semantics::pattern::State| #[trigger] f(x) == g(x),
    ensures
        each(of, f) == each(of, g),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_each(of.skip(1), f, g);
    }
}

proof fn lemma_each_kept(
    of: Seq<opentide_semantics::pattern::State>,
    f: spec_fn(opentide_semantics::pattern::State) -> Seq<opentide_semantics::pattern::State>,
)
    requires
        forall|x: opentide_semantics::pattern::State| #[trigger] f(x) == seq![x],
    ensures
        each(of, f) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_each_kept(of.skip(1), f);
        assert(seq![of[0]] + of.skip(1) =~= of);
    }
}

/// Trees that lead alike are repeated alike.
proof fn lemma_passes(
    a: Tree,
    b: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    st: opentide_semantics::pattern::State,
)
    requires
        forall|x: opentide_semantics::pattern::State| #[trigger]
            outcomes(a, s, x) == outcomes(b, s, x),
    ensures
        passes(a, s, least, most, lazy, once, later, st) == passes(
            b,
            s,
            least,
            most,
            lazy,
            once,
            later,
            st,
        ),
    decreases room(s, st.at),
{
    if most != Some(0nat) {
        let f = and_go_on(a, s, least, most, lazy, once, later, st.at);
        let g = and_go_on(b, s, least, most, lazy, once, later, st.at);
        assert forall|x: opentide_semantics::pattern::State| #[trigger] f(x) == g(x) by {
            assert(f(x) == behind_pass(a, s, least, most, lazy, once, later, st.at, x));
            assert(g(x) == behind_pass(b, s, least, most, lazy, once, later, st.at, x));
            if st.at < x.at && x.at <= s.len() {
                lemma_passes(a, b, s, less(Some(least))->0, less(most), lazy, once, true, x);
            }
        }
        lemma_each(outcomes(a, s, st), f, g);
    }
}

proof fn lemma_leads(
    a: Tree,
    b: Tree,
    s: Text,
    st: opentide_semantics::pattern::State,
    from: nat,
    least: nat,
)
    requires
        forall|x: opentide_semantics::pattern::State| #[trigger]
            outcomes(a, s, x) == outcomes(b, s, x),
    ensures
        leads_here(a, s, st, from, least) == leads_here(b, s, st, from, least),
    decreases st.at + 1 - from,
{
    if from + least <= st.at {
        lemma_leads(a, b, s, st, from + 1, least);
        let x = opentide_semantics::pattern::State { at: from, groups: st.groups };
        assert(outcomes(a, s, x) == outcomes(b, s, x));
    }
    assert(leads_here(a, s, st, from, least) == (from + least <= st.at && (
    opentide_semantics::pattern::first_of(
        outcomes(a, s, opentide_semantics::pattern::State { at: from, groups: st.groups }),
        opentide_semantics::pattern::Want::EndsAt(st.at),
    ) is Some || leads_here(a, s, st, from + 1, least))));
    assert(leads_here(b, s, st, from, least) == (from + least <= st.at && (
    opentide_semantics::pattern::first_of(
        outcomes(b, s, opentide_semantics::pattern::State { at: from, groups: st.groups }),
        opentide_semantics::pattern::Want::EndsAt(st.at),
    ) is Some || leads_here(b, s, st, from + 1, least))));
}

proof fn lemma_all(a: Tree, b: Tree, s: Text)
    requires
        a == lean(b),
    ensures
        forall|x: opentide_semantics::pattern::State| #[trigger]
            outcomes(a, s, x) == outcomes(b, s, x),
    decreases b, 1nat,
{
    assert forall|x: opentide_semantics::pattern::State| #[trigger]
        outcomes(a, s, x) == outcomes(b, s, x) by {
        lemma_lean(b, s, x);
    }
}

/// A tree leads where it leads without the empty ends of its rows.
pub proof fn lemma_lean(t: Tree, s: Text, st: opentide_semantics::pattern::State)
    ensures
        outcomes(lean(t), s, st) == outcomes(t, s, st),
    decreases t, 0nat,
{
    match t {
        Tree::Row(a, b) => {
            lemma_lean(*a, s, st);
            if *b is Empty {
                let f = and_then(*b, s);
                assert forall|x: opentide_semantics::pattern::State| #[trigger] f(x) == seq![x] by {
                    assert(f(x) == outcomes(*b, s, x));
                }
                lemma_each_kept(outcomes(*a, s, st), f);
            } else {
                lemma_all(lean(*b), *b, s);
                let f = and_then(lean(*b), s);
                let g = and_then(*b, s);
                assert forall|x: opentide_semantics::pattern::State| #[trigger] f(x) == g(x) by {
                    assert(f(x) == outcomes(lean(*b), s, x));
                    assert(g(x) == outcomes(*b, s, x));
                }
                lemma_each(outcomes(*a, s, st), f, g);
            }
        },
        Tree::Either(a, b) => {
            lemma_lean(*a, s, st);
            lemma_lean(*b, s, st);
        },
        Tree::Group(_, a) => {
            lemma_lean(*a, s, st);
        },
        Tree::Repeat(a, least, most, how, once) => {
            lemma_all(lean(*a), *a, s);
            lemma_passes(lean(*a), *a, s, least, most, how is Lazy, once, false, st);
        },
        Tree::Ahead(a, _) => {
            lemma_lean(*a, s, st);
        },
        Tree::Behind(a, _, least, most) => {
            lemma_all(lean(*a), *a, s);
            let from = if most <= st.at {
                (st.at - most) as nat
            } else {
                0
            };
            lemma_leads(lean(*a), *a, s, st, from, least);
        },
        _ => {},
    }
}

} // verus!
