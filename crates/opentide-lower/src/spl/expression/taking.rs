//! The patterns whose every match takes a character: the premise of what is said of `replace`
//! with a replacement that is not empty holds of them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::replaced_said::{lemma_takes_each, takes_each};
#[cfg(verus_keep_ghost)]
use super::swaps::found_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::anchors::{entries, lemma_unquoted_head, no_met, reader_flags};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Found, Named, State, Tree, Want, among, and_hold, and_then, each, first_in, first_of, fresh,
    is_in, matches_from, outcomes, outcomes_in,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Kept, Met, Quoted, agreed, alternatives, alternatives_is, at, item, keeping, one,
    part_is, passed, repeated, row, row_is, sign, starts_flags, then_is, unquoted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, match_of, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

verus! {

// ---- A tree that takes a character
/// Whether each way through a tree takes a character of the text.
pub(in crate::spl) open spec fn needs_one(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::One(_, _) => true,
        Tree::Row(a, b) => needs_one(*a) || needs_one(*b),
        Tree::Either(a, b) => needs_one(*a) && needs_one(*b),
        Tree::Group(_, a) | Tree::Atomic(a) => needs_one(*a),
        _ => false,
    }
}

/// Where nothing goes on from any state, nothing comes of them.
proof fn lemma_each_none(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        forall|i: int| 0 <= i < of.len() ==> then(#[trigger] of[i]).len() == 0,
    ensures
        each(of, then).len() == 0,
    decreases of.len(),
{
    if of.len() > 0 {
        assert(then(of[0]).len() == 0);
        assert forall|i: int| 0 <= i < of.skip(1).len() implies then(#[trigger] of.skip(1)[i]).len()
            == 0 by {
            assert(of.skip(1)[i] == of[i + 1]);
        }
        lemma_each_none(of.skip(1), then);
    }
}

/// At the end of the text such a tree leads nowhere.
#[verifier::spinoff_prover]
proof fn lemma_none_at_end(t: Tree, s: Text, st: State, groups: nat)
    requires
        needs_one(t),
        is_in(st, s, 0, groups),
        st.at == s.len(),
    ensures
        outcomes(t, s, st).len() == 0,
    decreases t,
{
    match t {
        Tree::Row(a, b) => {
            let of = outcomes(*a, s, st);
            if needs_one(*a) {
                lemma_none_at_end(*a, s, st, groups);
            } else {
                outcomes_in(*a, s, st, groups);
                assert forall|i: int| 0 <= i < of.len() implies and_then(*b, s)(
                    #[trigger] of[i],
                ).len() == 0 by {
                    assert(is_in(of[i], s, st.at, groups));
                    lemma_none_at_end(*b, s, of[i], groups);
                }
            }
            lemma_each_none(of, and_then(*b, s));
        },
        Tree::Either(a, b) => {
            lemma_none_at_end(*a, s, st, groups);
            lemma_none_at_end(*b, s, st, groups);
        },
        Tree::Group(None, a) => {
            lemma_none_at_end(*a, s, st, groups);
        },
        Tree::Group(Some(number), a) => {
            lemma_none_at_end(*a, s, st, groups);
            lemma_each_none(outcomes(*a, s, st), and_hold(number, st.at));
        },
        Tree::Atomic(a) => {
            lemma_none_at_end(*a, s, st, groups);
        },
        _ => {},
    }
}

/// Whether each match starts before a place.
spec fn all_before(found: Seq<Found>, len: nat) -> bool {
    forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]).start < len
}

/// So each of its matches starts before the end.
#[verifier::spinoff_prover]
proof fn lemma_starts_before(
    dialect: Dialect,
    t: Tree,
    s: Text,
    groups: nat,
    at: nat,
    last: Option<nat>,
)
    requires
        needs_one(t),
    ensures
        all_before(matches_from(dialect, t, s, groups, at, last), s.len()),
    decreases s.len() + 1 - at,
{
    hide(outcomes);
    if at == s.len() {
        lemma_none_at_end(t, s, fresh(at, groups), groups);
        assert(matches_from(dialect, t, s, groups, at + 1, last).len() == 0);
    } else if at < s.len() {
        let of = outcomes(t, s, fresh(at, groups));
        if let Some(x) = first_of(of, Want::Any) {
            if at < x.at && x.at <= s.len() {
                lemma_starts_before(dialect, t, s, groups, x.at, Some(x.at));
            }
        }
        if let Some(y) = first_of(of, Want::Past(at)) {
            if at < y.at && y.at <= s.len() {
                lemma_starts_before(dialect, t, s, groups, y.at, Some(y.at));
            }
        }
        lemma_starts_before(dialect, t, s, groups, at + 1, Some(at));
        lemma_starts_before(dialect, t, s, groups, at + 1, last);
    }
}

/// A pattern whose tree takes a character is one of those that `replace` is said of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_needs_one_taken(pattern: Text)
    requires
        read_pattern(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups) matches Some(
            of,
        ) && needs_one(of.tree),
    ensures
        takes_each(pattern),
{
    let of = read_pattern(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups)->0;
    assert forall|s: Text, i: int|
        #![trigger found_in(pattern, s)->0[i]]
        found_in(pattern, s) is Some && 0 <= i < found_in(pattern, s)->0.len() implies found_in(
        pattern,
        s,
    )->0[i].start < s.len() by {
        reveal(regex_matches);
        lemma_starts_before(Dialect::Pcre, of.tree, s, of.groups, 0, None);
        let all = matches_from(Dialect::Pcre, of.tree, s, of.groups, 0, None);
        assert(all[i].start < s.len());
        assert(found_in(pattern, s)->0[i] == match_of(s, all[i], of.names));
    }
    lemma_takes_each(pattern);
}

// ---- A pattern of letters and digits
/// Whether a pattern is only ASCII letters and digits.
pub(in crate::spl) open spec fn is_word(pattern: Text) -> bool {
    forall|i: int| 0 <= i < pattern.len() ==> among(Named::Alnum, #[trigger] pattern[i])
}

/// The tree of such a pattern: a row of its characters.
spec fn word_tree(w: Text) -> Tree
    decreases w.len(),
{
    if w.len() == 0 {
        Tree::Empty
    } else {
        Tree::Row(Box::new(one(w[0], Case::Exact)), Box::new(word_tree(w.skip(1))))
    }
}

/// Where a letter, a digit or nothing stands, no repetition starts.
proof fn lemma_no_sign(q: Quoted, i: nat, f: Flags, t: Tree)
    requires
        !f.spaced,
        at(q, i) matches Some(c) ==> among(Named::Alnum, c),
    ensures
        repeated(Dialect::Pcre, q, i, f, t) == Some((t, i)),
{
    reveal(among);
    assert(sign(q, i) is None);
}

/// A row of letters and digits is read as they stand, up to the end.
#[verifier::spinoff_prover]
proof fn lemma_word_row(w: Text, i: nat, f: Flags, met: Met, first: bool)
    requires
        is_word(w),
        i <= w.len(),
        !f.spaced,
        f.case is Exact,
    ensures
        row(Dialect::Pcre, entries(w), i, f, met, first) == Some(
            (word_tree(w.skip(i as int)), w.len(), f, met),
        ),
    decreases w.len() - i,
{
    let d = Dialect::Pcre;
    let q = entries(w);
    reveal(among);
    row_is(d, q, i, f, met, first);
    assert(passed(d, q, i, f) == Some(i));
    if i < w.len() {
        let c = w[i as int];
        let t = one(c, Case::Exact);
        assert(among(Named::Alnum, c));
        assert(at(q, i) == Some(c));
        assert(!starts_flags(q, i));
        part_is(d, q, i, f, met);
        assert(item(d, q, i, f, met) == Some((t, i + 1, met)));
        then_is(d, q, i + 1, f, met, t);
        if i + 1 < w.len() {
            assert(among(Named::Alnum, w[i as int + 1]));
        }
        lemma_no_sign(q, i + 1, f, t);
        lemma_word_row(w, i + 1, f, met, false);
        assert(w.skip(i as int).skip(1) =~= w.skip(i as int + 1));
    }
}

/// Engines agree on such a tree, and it stays as it is.
proof fn lemma_word_tree(w: Text, names: Seq<(Text, nat)>)
    ensures
        agreed(Dialect::Pcre, word_tree(w)),
        keeping(Kept::All, names, word_tree(w)) == word_tree(w),
        w.len() > 0 ==> needs_one(word_tree(w)),
    decreases w.len(),
{
    reveal_with_fuel(agreed, 2);
    reveal_with_fuel(keeping, 2);
    reveal_with_fuel(needs_one, 2);
    if w.len() > 0 {
        lemma_word_tree(w.skip(1), names);
    }
}

/// A pattern of letters and digits is one of those that `replace` is said of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_word_taken(pattern: Text)
    requires
        pattern.len() > 0,
        is_word(pattern),
    ensures
        takes_each(pattern),
{
    let d = Dialect::Pcre;
    let none = Seq::<char>::empty();
    let f = reader_flags(none, Case::Exact);
    let q = entries(pattern);
    assert forall|i: int| 0 <= i < pattern.len() implies pattern[i] != '\\' by {
        reveal(among);
        assert(among(Named::Alnum, pattern[i]));
    }
    lemma_unquoted_head(d, pattern, none);
    assert(pattern + none =~= pattern);
    assert(unquoted(d, none, false) == Some(Seq::<(char, bool)>::empty()));
    assert(q + Seq::<(char, bool)>::empty() =~= q);
    alternatives_is(d, q, 0, f, no_met());
    lemma_word_row(pattern, 0, f, no_met(), true);
    assert(pattern.skip(0) =~= pattern);
    lemma_word_tree(pattern, no_met().names);
    assert(read_pattern(d, pattern, none, Case::Exact, Asks::Groups) matches Some(of) && of.tree
        == word_tree(pattern)) by {
        reveal(read_pattern);
    }
    lemma_needs_one_taken(pattern);
}

} // verus!
