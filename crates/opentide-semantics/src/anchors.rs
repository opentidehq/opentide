//! Where a match of an anchored pattern starts and ends (specs/mir.md,
//! "Regular expressions").
//!
//! A pattern written `^(?:p)` is a row that starts with the start of the text,
//! and one written `(?:p)$` a row that ends with its end. So every match of the
//! first starts at 0, and every match of the second ends at the end of the text.
//! That holds when the group is the one the pattern's own parenthesis closes: for
//! a `p` such as `a)|(?:b` the reader reads `^(?:a)|(?:b)`, two alternatives, and
//! the second one matches anywhere. The contract of each theorem says which of
//! the reader's own steps it needs of `p`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pattern::{
    Found, Place, State, Tree, Want, all_matches, among, and_then, each, first_of, fresh,
    from_here, is_place, matches_from, outcomes, wanted,
};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
#[cfg(verus_keep_ghost)]
use crate::text::{Asks, are_flags, match_of, read_pattern, regex_matches};
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};

verus! {

/// What the reader has met before it starts.
pub open spec fn no_met() -> Met {
    Met { groups: 0, closed: Seq::empty(), names: Seq::empty(), refers: false, by_number: false }
}

/// The tree of a row that starts with the start of the text.
pub open spec fn after_start(x: Tree) -> Tree {
    Tree::Row(Box::new(Tree::At(Place::Start)), Box::new(x))
}

/// The tree of a row that ends with the end of the text.
pub open spec fn before_end(a: Tree) -> Tree {
    Tree::Row(
        Box::new(a),
        Box::new(Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty))),
    )
}

/// Whether a tree starts with the start of the text.
pub open spec fn starts_row(t: Tree) -> bool {
    match t {
        Tree::Row(a, _) => *a == Tree::At(Place::Start),
        _ => false,
    }
}

/// Whether a tree ends with the end of the text.
pub open spec fn ends_row(t: Tree) -> bool {
    match t {
        Tree::Row(_, b) => *b == Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty)),
        _ => false,
    }
}

// ---------------------------------------------------------------- the matcher
/// Nothing leads on from a place past the start, behind `^`.
proof fn lemma_no_outcome_past_start(x: Tree, s: Text, st: State)
    requires
        st.at != 0,
    ensures
        outcomes(after_start(x), s, st) == Seq::<State>::empty(),
{
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) == Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), and_then(x, s)) == Seq::<State>::empty());
}

/// So there is no match from there on.
pub proof fn lemma_matches_past(
    dialect: Dialect,
    x: Tree,
    s: Text,
    groups: nat,
    at: nat,
    last: Option<nat>,
)
    requires
        at >= 1,
    ensures
        matches_from(dialect, after_start(x), s, groups, at, last) == Seq::<Found>::empty(),
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        lemma_no_outcome_past_start(x, s, fresh(at, groups));
        lemma_matches_past(dialect, x, s, groups, at + 1, last);
    }
}

/// The first outcome that is wanted, is.
proof fn lemma_first_wanted(of: Seq<State>, want: Want)
    ensures
        first_of(of, want) matches Some(x) ==> wanted(want, x),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_first_wanted(of.skip(1), want);
    }
}

/// (a) Every match of a row that starts with `^` starts at the start of the text,
/// and there is one, but for the two that `pcre` may find at the same place.
pub proof fn lemma_start_matches(dialect: Dialect, x: Tree, s: Text, groups: nat, whole: bool)
    ensures
        forall|i: int|
            0 <= i < all_matches(dialect, after_start(x), s, groups, whole).len() ==> (
            #[trigger] all_matches(dialect, after_start(x), s, groups, whole)[i]).start == 0,
        all_matches(dialect, after_start(x), s, groups, whole).len() <= 2,
        !(dialect is Pcre) ==> all_matches(dialect, after_start(x), s, groups, whole).len() <= 1,
{
    let t = after_start(x);
    if !whole {
        lemma_matches_past(dialect, x, s, groups, 1, None);
        lemma_matches_past(dialect, x, s, groups, 1, Some(0nat));
        lemma_first_wanted(outcomes(t, s, fresh(0, groups)), Want::Any);
        lemma_first_wanted(outcomes(t, s, fresh(0, groups)), Want::Past(0));
        if let Some(x1) = from_here(t, s, groups, 0, Want::Any) {
            if 0 < x1.at {
                lemma_matches_past(dialect, x, s, groups, x1.at, Some(x1.at));
            }
        }
        if let Some(y) = from_here(t, s, groups, 0, Want::Past(0)) {
            lemma_matches_past(dialect, x, s, groups, y.at, Some(y.at));
        }
    }
}

/// What follows from each outcome of a row ends at `n`, when what follows from
/// any place does.
proof fn lemma_each_all(of: Seq<State>, then: spec_fn(State) -> Seq<State>, n: nat)
    requires
        forall|y: State, j: int| 0 <= j < then(y).len() ==> (#[trigger] then(y)[j]).at == n,
    ensures
        forall|j: int| 0 <= j < each(of, then).len() ==> (#[trigger] each(of, then)[j]).at == n,
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_each_all(of.skip(1), then, n);
        let a = then(of[0]);
        let b = each(of.skip(1), then);
        assert forall|j: int| 0 <= j < each(of, then).len() implies (#[trigger] each(
            of,
            then,
        )[j]).at == n by {
            if j < a.len() {
                assert(a[j].at == n);
            } else {
                assert(b[j - a.len()].at == n);
            }
        }
    }
}

/// The outcomes of `$` and then nothing: the place itself, at the end of the text.
proof fn lemma_end_outcomes(s: Text, y: State)
    ensures
        outcomes(Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty)), s, y) == (if y.at
            == s.len() {
            seq![y]
        } else {
            Seq::<State>::empty()
        }),
{
    reveal(is_place);
    let e = Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty));
    let o1 = outcomes(Tree::At(Place::End), s, y);
    if y.at == s.len() {
        assert(o1 =~= seq![y]);
        assert(outcomes(Tree::Empty, s, y) =~= seq![y]);
        assert(seq![y].skip(1) =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), and_then(Tree::Empty, s)) =~= Seq::<State>::empty());
        assert(each(o1, and_then(Tree::Empty, s)) =~= seq![y]);
        assert(outcomes(e, s, y) =~= seq![y]);
    } else {
        assert(o1 =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), and_then(Tree::Empty, s)) =~= Seq::<State>::empty());
        assert(outcomes(e, s, y) =~= Seq::<State>::empty());
    }
}

/// Every outcome of a row that ends with `$` is at the end of the text.
proof fn lemma_before_end_outcomes(a: Tree, s: Text, st: State)
    ensures
        forall|j: int|
            0 <= j < outcomes(before_end(a), s, st).len() ==> (#[trigger] outcomes(
                before_end(a),
                s,
                st,
            )[j]).at == s.len(),
{
    let e = Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty));
    assert forall|y: State, j: int| 0 <= j < and_then(e, s)(y).len() implies (#[trigger] and_then(
        e,
        s,
    )(y)[j]).at == s.len() by {
        lemma_end_outcomes(s, y);
        assert(and_then(e, s)(y) == outcomes(e, s, y));
    }
    lemma_each_all(outcomes(a, s, st), and_then(e, s), s.len());
}

/// The first outcome of some that all end at `n` ends there.
proof fn lemma_first_all(of: Seq<State>, want: Want, n: nat)
    requires
        forall|j: int| 0 <= j < of.len() ==> (#[trigger] of[j]).at == n,
    ensures
        first_of(of, want) matches Some(x) ==> x.at == n,
    decreases of.len(),
{
    if of.len() > 0 {
        assert forall|j: int| 0 <= j < of.skip(1).len() implies (#[trigger] of.skip(1)[j]).at
            == n by {
            assert(of.skip(1)[j] == of[j + 1]);
        }
        lemma_first_all(of.skip(1), want, n);
    }
}

/// Whether every one of some matches ends at a place.
pub open spec fn ends_all(ms: Seq<Found>, n: nat) -> bool {
    forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).end.at == n
}

/// So do two lists of them together.
proof fn lemma_ends_add(a: Seq<Found>, b: Seq<Found>, n: nat)
    requires
        ends_all(a, n),
        ends_all(b, n),
    ensures
        ends_all(a + b, n),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies (#[trigger] (a + b)[i]).end.at == n by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// Every match from a place ends at the end of the text.
proof fn lemma_matches_end(
    dialect: Dialect,
    a: Tree,
    s: Text,
    groups: nat,
    at: nat,
    last: Option<nat>,
)
    ensures
        ends_all(matches_from(dialect, before_end(a), s, groups, at, last), s.len()),
    decreases s.len() + 1 - at,
{
    let t = before_end(a);
    if at <= s.len() {
        let st = fresh(at, groups);
        lemma_before_end_outcomes(a, s, st);
        lemma_first_all(outcomes(t, s, st), Want::Any, s.len());
        lemma_first_all(outcomes(t, s, st), Want::Past(at), s.len());
        lemma_first_wanted(outcomes(t, s, st), Want::Any);
        lemma_first_wanted(outcomes(t, s, st), Want::Past(at));
        match from_here(t, s, groups, at, Want::Any) {
            Some(x1) if at < x1.at && x1.at <= s.len() => {
                lemma_matches_end(dialect, a, s, groups, x1.at, Some(x1.at));
                lemma_ends_add(
                    seq![Found { start: at, end: x1 }],
                    matches_from(dialect, t, s, groups, x1.at, Some(x1.at)),
                    s.len(),
                );
            },
            Some(x1) if !((dialect is Re2 || dialect is Kusto || dialect is Rust) && last == Some(
                at,
            )) => {
                lemma_matches_end(dialect, a, s, groups, at + 1, Some(at));
                match from_here(t, s, groups, at, Want::Past(at)) {
                    Some(y) if dialect is Pcre && at < y.at && y.at <= s.len() => {
                        lemma_matches_end(dialect, a, s, groups, y.at, Some(y.at));
                        lemma_ends_add(
                            seq![Found { start: at, end: y }],
                            matches_from(dialect, t, s, groups, y.at, Some(y.at)),
                            s.len(),
                        );
                        lemma_ends_add(
                            seq![Found { start: at, end: x1 }],
                            seq![Found { start: at, end: y }] + matches_from(
                                dialect,
                                t,
                                s,
                                groups,
                                y.at,
                                Some(y.at),
                            ),
                            s.len(),
                        );
                    },
                    _ => {
                        lemma_ends_add(
                            seq![Found { start: at, end: x1 }],
                            matches_from(dialect, t, s, groups, at + 1, Some(at)),
                            s.len(),
                        );
                    },
                }
            },
            _ => {
                lemma_matches_end(dialect, a, s, groups, at + 1, last);
            },
        }
    }
}

/// (b) Every match of a row that ends with `$` ends at the end of the text.
pub proof fn lemma_end_matches(dialect: Dialect, a: Tree, s: Text, groups: nat, whole: bool)
    ensures
        forall|i: int|
            0 <= i < all_matches(dialect, before_end(a), s, groups, whole).len() ==> (
            #[trigger] all_matches(dialect, before_end(a), s, groups, whole)[i]).end.at == s.len(),
{
    let t = before_end(a);
    if whole {
        lemma_before_end_outcomes(a, s, fresh(0, groups));
        lemma_first_all(outcomes(t, s, fresh(0, groups)), Want::EndsAt(s.len()), s.len());
    } else {
        lemma_matches_end(dialect, a, s, groups, 0, None);
        assert(ends_all(all_matches(dialect, t, s, groups, false), s.len()));
    }
}

// ------------------------------------------------------------------ the reader
/// Whether the first alternative of a tree starts with `^`.
pub open spec fn first_starts(t: Tree) -> bool {
    match t {
        Tree::Either(a, _) => starts_row(*a),
        _ => starts_row(t),
    }
}

/// What `^` is read as, followed by a parenthesis: a row that starts with the
/// start of the text, in the first alternative.
pub proof fn lemma_start_read(q: Quoted, f: Flags, met: Met)
    requires
        !f.lines,
        at(q, 0) == Some('^'),
        at(q, 1) == Some('('),
    ensures
        alternatives(Dialect::Kusto, q, 0, f, met) matches Some((t, _, _)) ==> first_starts(t),
{
    let d = Dialect::Kusto;
    reveal(among);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    part_is(d, q, 0, f, met);
    then_is(d, q, 1, f, met, Tree::At(Place::Start));
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(!starts_flags(q, 0));
    assert(item(d, q, 0, f, met) == Some((Tree::At(Place::Start), 1nat, met)));
    assert(passed(d, q, 1, f) == Some(1nat));
    assert(sign(q, 1) is None);
    assert(repeated(d, q, 1, f, Tree::At(Place::Start)) == Some((Tree::At(Place::Start), 1nat)));
}

/// The group of `^(?:…)` that its own parenthesis closes: the row is `^`, the
/// group and nothing else.
pub proof fn lemma_start_closes(q: Quoted, f: Flags, met: Met, t: Tree, m: Met)
    requires
        !f.lines,
        at(q, 0) == Some('^'),
        at(q, 1) == Some('('),
        at(q, 2) == Some('?'),
        at(q, 3) == Some(':'),
        enclosed(Dialect::Kusto, q, 4, f, met) == Some((t, q.len(), m)),
    ensures
        alternatives(Dialect::Kusto, q, 0, f, met) == Some(
            (after_start(Tree::Row(Box::new(t), Box::new(Tree::Empty))), q.len(), m),
        ),
{
    let d = Dialect::Kusto;
    let n = q.len();
    reveal(among);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    part_is(d, q, 0, f, met);
    then_is(d, q, 1, f, met, Tree::At(Place::Start));
    row_is(d, q, 1, f, met, false);
    part_is(d, q, 1, f, met);
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(!starts_flags(q, 0));
    assert(item(d, q, 0, f, met) == Some((Tree::At(Place::Start), 1nat, met)));
    assert(passed(d, q, 1, f) == Some(1nat));
    assert(sign(q, 1) is None);
    assert(repeated(d, q, 1, f, Tree::At(Place::Start)) == Some((Tree::At(Place::Start), 1nat)));
    assert(!starts_flags(q, 1));
    assert(opened(d, q, 1) == Some((Opened::Plain, 4nat)));
    assert(opening(Opened::Plain, met) == Some(met));
    assert(closing(Opened::Plain, met.groups, t, m) == Some((t, m)));
    assert(part(d, q, 1, f, met) == Some((t, n, m)));
    then_is(d, q, n, f, m, t);
    row_is(d, q, n, f, m, false);
    assert(passed(d, q, n, f) == Some(n));
    assert(sign(q, n) is None);
    assert(repeated(d, q, n, f, t) == Some((t, n)));
    assert(row(d, q, n, f, m, false) == Some((Tree::Empty, n, f, m)));
    assert(then(d, q, n, f, m, t) == Some(
        (Tree::Row(Box::new(t), Box::new(Tree::Empty)), n, f, m),
    ));
}

/// The group of `(?:…)$` that its own parenthesis closes, just before `$`: the
/// row is the group, then the end of the text.
pub proof fn lemma_end_read(q: Quoted, f: Flags, met: Met, t: Tree, m: Met)
    requires
        !f.lines,
        at(q, 0) == Some('('),
        at(q, 1) == Some('?'),
        at(q, 2) == Some(':'),
        enclosed(Dialect::Kusto, q, 3, f, met) == Some((t, (q.len() - 1) as nat, m)),
        at(q, (q.len() - 1) as nat) == Some('$'),
    ensures
        alternatives(Dialect::Kusto, q, 0, f, met) == Some((before_end(t), q.len(), m)),
{
    let d = Dialect::Kusto;
    let n = q.len();
    let e = (n - 1) as nat;
    assert(e != 0);
    reveal(among);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    part_is(d, q, 0, f, met);
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(!starts_flags(q, 0));
    assert(opened(d, q, 0) == Some((Opened::Plain, 3nat)));
    assert(opening(Opened::Plain, met) == Some(met));
    assert(closing(Opened::Plain, met.groups, t, m) == Some((t, m)));
    assert(part(d, q, 0, f, met) == Some((t, e, m)));
    then_is(d, q, e, f, m, t);
    assert(passed(d, q, e, f) == Some(e));
    assert(sign(q, e) is None);
    assert(repeated(d, q, e, f, t) == Some((t, e)));
    row_is(d, q, e, f, m, false);
    part_is(d, q, e, f, m);
    assert(!starts_flags(q, e));
    assert(item(d, q, e, f, m) == Some((Tree::At(Place::End), n, m)));
    then_is(d, q, n, f, m, Tree::At(Place::End));
    row_is(d, q, n, f, m, false);
    assert(passed(d, q, n, f) == Some(n));
    assert(sign(q, n) is None);
    assert(repeated(d, q, n, f, Tree::At(Place::End)) == Some((Tree::At(Place::End), n)));
    assert(row(d, q, n, f, m, false) == Some((Tree::Empty, n, f, m)));
}

// --------------------------------------------------------------- the text read
/// A text's characters, none of them quoted.
pub open spec fn entries(h: Text) -> Quoted {
    h.map_values(|c: char| (c, false))
}

/// What `\Q…\E` makes of a text that starts with characters that are no `\`.
pub proof fn lemma_unquoted_head(d: Dialect, h: Text, p: Text)
    requires
        forall|i: int| 0 <= i < h.len() ==> h[i] != '\\',
    ensures
        unquoted(d, h + p, false) == match unquoted(d, p, false) {
            Some(r) => Some(entries(h) + r),
            None => None,
        },
    decreases h.len(),
{
    if h.len() == 0 {
        assert(h + p =~= p);
        if let Some(r) = unquoted(d, p, false) {
            assert(entries(h) + r =~= r);
        }
    } else {
        let w = h + p;
        assert(w[0] == h[0]);
        assert(w.skip(1) =~= h.skip(1) + p);
        assert forall|i: int| 0 <= i < h.skip(1).len() implies h.skip(1)[i] != '\\' by {
            assert(h.skip(1)[i] == h[i + 1]);
        }
        lemma_unquoted_head(d, h.skip(1), p);
        if let Some(r) = unquoted(d, p, false) {
            assert(entries(h) =~= seq![(h[0], false)] + entries(h.skip(1)));
            assert(entries(h) + r =~= seq![(h[0], false)] + (entries(h.skip(1)) + r));
        }
    }
}

/// The first characters of a text that is read stand as they are.
pub proof fn lemma_head_chars(d: Dialect, w: Text, n: nat, q: Quoted)
    requires
        w.len() >= n,
        forall|i: int| 0 <= i < n ==> w[i] != '\\',
        unquoted(d, w, false) == Some(q),
    ensures
        q.len() >= n,
        forall|i: int| 0 <= i < n ==> #[trigger] q[i] == (w[i], false),
{
    let h = w.take(n as int);
    let p = w.skip(n as int);
    assert(w =~= h + p);
    assert forall|i: int| 0 <= i < h.len() implies h[i] != '\\' by {}
    lemma_unquoted_head(d, h, p);
    let r = unquoted(d, p, false)->0;
    assert(q =~= entries(h) + r);
    assert forall|i: int| 0 <= i < n implies #[trigger] q[i] == (w[i], false) by {
        assert(q[i] == entries(h)[i]);
    }
}

/// The flags that `read_pattern` starts from.
pub open spec fn reader_flags(flags: Text, case: Case) -> Flags {
    Flags {
        case,
        dot: flags.contains('s'),
        lines: flags.contains('m'),
        spaced: flags.contains('x'),
        swapped: false,
    }
}

/// Whether the group of `^(?:…)`, which stands at the start of the characters
/// read, is closed by the last one.
pub open spec fn closes_at_end(w: Text, f: Flags) -> bool {
    match unquoted(Dialect::Kusto, w, false) {
        Some(q) => enclosed(Dialect::Kusto, q, 4, f, no_met()) matches Some((_, k, _)) && k
            == q.len(),
        None => false,
    }
}

/// Whether the group of `(?:…)$` is closed by the character before the last,
/// which is `$`.
pub open spec fn closes_before_end(w: Text, f: Flags) -> bool {
    match unquoted(Dialect::Kusto, w, false) {
        Some(q) => q.len() >= 1 && (enclosed(Dialect::Kusto, q, 3, f, no_met()) matches Some(
            (_, k, _),
        ) && k + 1 == q.len() && at(q, k) == Some('$')),
        None => false,
    }
}

/// The groups' numbers change nothing of where a row starts.
proof fn lemma_keeping_row_start(of: Kept, names: Seq<(Text, nat)>, t: Tree)
    requires
        starts_row(t),
    ensures
        starts_row(keeping(of, names, t)),
{
    if let Tree::Row(x, y) = t {
        assert(*x == Tree::At(Place::Start));
        let kx = keeping(of, names, *x);
        assert(kx == Tree::At(Place::Start));
        assert(keeping(of, names, t) == Tree::Row(Box::new(kx), Box::new(keeping(of, names, *y))));
    }
}

/// So of where a tree's first alternative does.
proof fn lemma_keeping_starts(of: Kept, names: Seq<(Text, nat)>, t: Tree)
    requires
        first_starts(t),
    ensures
        first_starts(keeping(of, names, t)),
{
    match t {
        Tree::Either(a, b) => {
            lemma_keeping_row_start(of, names, *a);
            assert(keeping(of, names, t) == Tree::Either(
                Box::new(keeping(of, names, *a)),
                Box::new(keeping(of, names, *b)),
            ));
        },
        _ => {
            lemma_keeping_row_start(of, names, t);
        },
    }
}

/// Nor of where a row ends.
proof fn lemma_keeping_ends(of: Kept, names: Seq<(Text, nat)>, t: Tree)
    requires
        ends_row(t),
    ensures
        ends_row(keeping(of, names, t)),
{
    if let Tree::Row(c, b) = t {
        let e = Tree::Row(Box::new(Tree::At(Place::End)), Box::new(Tree::Empty));
        assert(*b == e);
        assert(keeping(of, names, Tree::At(Place::End)) == Tree::At(Place::End));
        assert(keeping(of, names, Tree::Empty) == Tree::Empty);
        assert(keeping(of, names, e) == e);
        assert(keeping(of, names, t) == Tree::Row(
            Box::new(keeping(of, names, *c)),
            Box::new(keeping(of, names, *b)),
        ));
    }
}

/// A pattern that starts with `^` and a parenthesis starts its first alternative
/// with the start of the text.
pub proof fn lemma_read_starts(w: Text, f: Flags, seen: bool)
    requires
        !f.lines,
        w.len() >= 2,
        w[0] == '^',
        w[1] == '(',
    ensures
        read_perl(Dialect::Kusto, w, f, seen) matches Some(pat) ==> first_starts(pat.tree),
{
    if let Some(q) = unquoted(Dialect::Kusto, w, false) {
        lemma_head_chars(Dialect::Kusto, w, 2, q);
        assert(at(q, 0) == Some('^'));
        assert(at(q, 1) == Some('('));
        lemma_start_read(q, f, no_met());
        if let Some((t, _, met)) = alternatives(Dialect::Kusto, q, 0, f, no_met()) {
            assert(first_starts(t));
            lemma_keeping_starts(Kept::None, met.names, t);
            lemma_keeping_starts(Kept::Named, met.names, t);
            lemma_keeping_starts(Kept::All, met.names, t);
        }
    }
}

/// For a group that its own parenthesis closes at the end, the reader reads `^`
/// and the group.
pub proof fn lemma_read_starts_closed(w: Text, f: Flags, seen: bool)
    requires
        !f.lines,
        w.len() >= 4,
        w[0] == '^',
        w[1] == '(',
        w[2] == '?',
        w[3] == ':',
        closes_at_end(w, f),
    ensures
        read_perl(Dialect::Kusto, w, f, seen) matches Some(pat) ==> starts_row(pat.tree),
{
    let q = unquoted(Dialect::Kusto, w, false)->0;
    lemma_head_chars(Dialect::Kusto, w, 4, q);
    let r = enclosed(Dialect::Kusto, q, 4, f, no_met());
    let (t, _, m) = r->0;
    assert(r == Some((t, q.len(), m)));
    lemma_start_closes(q, f, no_met(), t, m);
    let tree = after_start(Tree::Row(Box::new(t), Box::new(Tree::Empty)));
    lemma_keeping_row_start(Kept::None, m.names, tree);
    lemma_keeping_row_start(Kept::Named, m.names, tree);
    lemma_keeping_row_start(Kept::All, m.names, tree);
}

/// And for one that closes before the last `$`, the group and the end of the text.
pub proof fn lemma_read_ends_closed(w: Text, f: Flags, seen: bool)
    requires
        !f.lines,
        w.len() >= 3,
        w[0] == '(',
        w[1] == '?',
        w[2] == ':',
        closes_before_end(w, f),
    ensures
        read_perl(Dialect::Kusto, w, f, seen) matches Some(pat) ==> ends_row(pat.tree),
{
    let q = unquoted(Dialect::Kusto, w, false)->0;
    lemma_head_chars(Dialect::Kusto, w, 3, q);
    let r = enclosed(Dialect::Kusto, q, 3, f, no_met());
    let (t, _, m) = r->0;
    assert(r == Some((t, (q.len() - 1) as nat, m)));
    lemma_end_read(q, f, no_met(), t, m);
    let tree = before_end(t);
    lemma_keeping_ends(Kept::None, m.names, tree);
    lemma_keeping_ends(Kept::Named, m.names, tree);
    lemma_keeping_ends(Kept::All, m.names, tree);
}

/// What a pattern of one alternative that starts with `^` and a parenthesis is.
pub proof fn lemma_read_starts_single(w: Text, f: Flags, seen: bool)
    requires
        !f.lines,
        w.len() >= 2,
        w[0] == '^',
        w[1] == '(',
    ensures
        read_perl(Dialect::Kusto, w, f, seen) matches Some(pat) ==> (!(pat.tree is Either)
            ==> starts_row(pat.tree)),
{
    lemma_read_starts(w, f, seen);
}

// ----------------------------------------------------------- the matches of a text
/// (a) Every match of `^(?:p)`, where the group closes at its own parenthesis,
/// starts at 0, and there is one at most.
pub proof fn lemma_anchored_start(w: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
        w.len() >= 4,
        w[0] == '^',
        w[1] == '(',
        w[2] == '?',
        w[3] == ':',
        closes_at_end(w, reader_flags(flags, case)),
    ensures
        regex_matches(Dialect::Kusto, w, flags, case, asks, s) matches Some(ms) ==> (forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).start == 0) && ms.len() <= 1,
{
    reveal(regex_matches);
    reveal(read_pattern);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    if let Some(of) = read_pattern(Dialect::Kusto, w, flags, case, asks) {
        lemma_read_starts_closed(w, f, asks is First || asks is Groups);
        if let Tree::Row(a, x) = of.tree {
            assert(*a == Tree::At(Place::Start));
            assert(of.tree == after_start(*x));
            lemma_start_matches(Dialect::Kusto, *x, s, of.groups, asks is Whole);
        }
    }
}

/// (a) With one alternative, whatever the group holds.
pub proof fn lemma_anchored_start_single(w: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
        w.len() >= 2,
        w[0] == '^',
        w[1] == '(',
        read_pattern(Dialect::Kusto, w, flags, case, asks) matches Some(pat) && !(
        pat.tree is Either),
    ensures
        regex_matches(Dialect::Kusto, w, flags, case, asks, s) matches Some(ms) ==> (forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).start == 0) && ms.len() <= 1,
{
    reveal(regex_matches);
    reveal(read_pattern);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    if let Some(of) = read_pattern(Dialect::Kusto, w, flags, case, asks) {
        lemma_read_starts(w, f, asks is First || asks is Groups);
        if let Tree::Row(a, x) = of.tree {
            assert(*a == Tree::At(Place::Start));
            assert(of.tree == after_start(*x));
            lemma_start_matches(Dialect::Kusto, *x, s, of.groups, asks is Whole);
        }
    }
}

/// (b) Every match of `(?:p)$`, where the group closes at its own parenthesis,
/// ends at the end of the text.
pub proof fn lemma_anchored_end(w: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
        w.len() >= 3,
        w[0] == '(',
        w[1] == '?',
        w[2] == ':',
        closes_before_end(w, reader_flags(flags, case)),
    ensures
        regex_matches(Dialect::Kusto, w, flags, case, asks, s) matches Some(ms) ==> forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).end == s.len(),
{
    reveal(regex_matches);
    reveal(read_pattern);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    if let Some(of) = read_pattern(Dialect::Kusto, w, flags, case, asks) {
        lemma_read_ends_closed(w, f, asks is First || asks is Groups);
        if let Tree::Row(c, b) = of.tree {
            assert(of.tree == before_end(*c));
            lemma_end_matches(Dialect::Kusto, *c, s, of.groups, asks is Whole);
        }
    }
}

// ------------------------------------------------- a pattern without `)` inside
/// Whether a text has a `\Q` or a `\E`, however it is read.
pub open spec fn has_quote_escape(w: Text) -> bool {
    exists|i: int|
        0 <= i < w.len() - 1 && #[trigger] w[i] == '\\' && (w[i + 1] == 'Q' || w[i + 1] == 'E')
}

/// A text with none reads as its characters, none of them quoted.
pub proof fn lemma_unquoted_plain(w: Text)
    requires
        !has_quote_escape(w),
    ensures
        unquoted(Dialect::Kusto, w, false) == Some(entries(w)),
    decreases w.len(),
{
    let d = Dialect::Kusto;
    if w.len() > 0 {
        let more = w.len() > 1 && w[0] == '\\';
        if more {
            assert(w[1] != 'Q' && w[1] != 'E') by {
                if w[1] == 'Q' || w[1] == 'E' {
                    assert(has_quote_escape(w));
                }
            }
            assert forall|i: int| 0 <= i < w.skip(2).len() - 1 implies !(#[trigger] w.skip(2)[i]
                == '\\' && (w.skip(2)[i + 1] == 'Q' || w.skip(2)[i + 1] == 'E')) by {
                assert(w.skip(2)[i] == w[i + 2]);
                assert(w.skip(2)[i + 1] == w[i + 3]);
                if w[i + 2] == '\\' && (w[i + 3] == 'Q' || w[i + 3] == 'E') {
                    assert(has_quote_escape(w));
                }
            }
            lemma_unquoted_plain(w.skip(2));
            assert(entries(w) =~= seq![(w[0], false), (w[1], false)] + entries(w.skip(2)));
        } else {
            assert forall|i: int| 0 <= i < w.skip(1).len() - 1 implies !(#[trigger] w.skip(1)[i]
                == '\\' && (w.skip(1)[i + 1] == 'Q' || w.skip(1)[i + 1] == 'E')) by {
                assert(w.skip(1)[i] == w[i + 1]);
                assert(w.skip(1)[i + 1] == w[i + 2]);
                if w[i + 1] == '\\' && (w[i + 2] == 'Q' || w[i + 2] == 'E') {
                    assert(has_quote_escape(w));
                }
            }
            lemma_unquoted_plain(w.skip(1));
            assert(entries(w) =~= seq![(w[0], false)] + entries(w.skip(1)));
        }
    }
}

/// The place behind a group's `)` is behind a `)`.
proof fn lemma_enclosed_paren(q: Quoted, i: nat, f: Flags, met: Met)
    ensures
        enclosed(Dialect::Kusto, q, i, f, met) matches Some((_, k, _)) ==> k >= 1 && at(
            q,
            (k - 1) as nat,
        ) == Some(')'),
{
    enclosed_is(Dialect::Kusto, q, i, f, met);
}

/// A pattern `^(?:…` that is read has a group that is closed.
proof fn lemma_start_enclosed(q: Quoted, f: Flags, met: Met)
    requires
        !f.lines,
        at(q, 0) == Some('^'),
        at(q, 1) == Some('('),
        at(q, 2) == Some('?'),
        at(q, 3) == Some(':'),
        alternatives(Dialect::Kusto, q, 0, f, met) is Some,
    ensures
        enclosed(Dialect::Kusto, q, 4, f, met) is Some,
{
    let d = Dialect::Kusto;
    reveal(among);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    part_is(d, q, 0, f, met);
    then_is(d, q, 1, f, met, Tree::At(Place::Start));
    row_is(d, q, 1, f, met, false);
    part_is(d, q, 1, f, met);
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(!starts_flags(q, 0));
    assert(item(d, q, 0, f, met) == Some((Tree::At(Place::Start), 1nat, met)));
    assert(passed(d, q, 1, f) == Some(1nat));
    assert(sign(q, 1) is None);
    assert(repeated(d, q, 1, f, Tree::At(Place::Start)) == Some((Tree::At(Place::Start), 1nat)));
    assert(!starts_flags(q, 1));
    assert(opened(d, q, 1) == Some((Opened::Plain, 4nat)));
    assert(opening(Opened::Plain, met) == Some(met));
}

/// A pattern `(?:…` that is read has a group that is closed.
proof fn lemma_end_enclosed(q: Quoted, f: Flags, met: Met)
    requires
        at(q, 0) == Some('('),
        at(q, 1) == Some('?'),
        at(q, 2) == Some(':'),
        alternatives(Dialect::Kusto, q, 0, f, met) is Some,
    ensures
        enclosed(Dialect::Kusto, q, 3, f, met) is Some,
{
    let d = Dialect::Kusto;
    reveal(among);
    alternatives_is(d, q, 0, f, met);
    row_is(d, q, 0, f, met, true);
    part_is(d, q, 0, f, met);
    assert(passed(d, q, 0, f) == Some(0nat));
    assert(!starts_flags(q, 0));
    assert(opened(d, q, 0) == Some((Opened::Plain, 3nat)));
    assert(opening(Opened::Plain, met) == Some(met));
}

/// (a) For a `p` with no `)`, no `\Q` and no `\E`: every match of `^(?:p)` starts
/// at 0, and there is one at most. Here `w` is `^(?:p)`.
pub proof fn lemma_anchored_start_plain(w: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
        w.len() >= 5,
        w[0] == '^',
        w[1] == '(',
        w[2] == '?',
        w[3] == ':',
        w[w.len() - 1] == ')',
        forall|n: int| 0 <= n < w.len() - 1 ==> #[trigger] w[n] != ')',
        !has_quote_escape(w),
    ensures
        regex_matches(Dialect::Kusto, w, flags, case, asks, s) matches Some(ms) ==> (forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).start == 0) && ms.len() <= 1,
{
    reveal(regex_matches);
    reveal(read_pattern);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    if read_pattern(Dialect::Kusto, w, flags, case, asks) is Some {
        lemma_unquoted_plain(w);
        let q = entries(w);
        assert(at(q, 0) == Some('^'));
        assert(at(q, 1) == Some('('));
        assert(at(q, 2) == Some('?'));
        assert(at(q, 3) == Some(':'));
        lemma_start_enclosed(q, f, no_met());
        lemma_enclosed_paren(q, 4, f, no_met());
        let (_, k, _) = enclosed(Dialect::Kusto, q, 4, f, no_met())->0;
        assert(at(q, (k - 1) as nat) == Some(w[k - 1]));
        assert(k == q.len());
        lemma_anchored_start(w, flags, case, asks, s);
    }
}

/// (b) For a `p` with no `)`, no `\Q` and no `\E`: every match of `(?:p)$` ends
/// at the end of the text. Here `w` is `(?:p)$`.
pub proof fn lemma_anchored_end_plain(w: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
        w.len() >= 5,
        w[0] == '(',
        w[1] == '?',
        w[2] == ':',
        w[w.len() - 2] == ')',
        w[w.len() - 1] == '$',
        forall|n: int| 0 <= n < w.len() - 2 ==> #[trigger] w[n] != ')',
        !has_quote_escape(w),
    ensures
        regex_matches(Dialect::Kusto, w, flags, case, asks, s) matches Some(ms) ==> forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).end == s.len(),
{
    reveal(regex_matches);
    reveal(read_pattern);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    if read_pattern(Dialect::Kusto, w, flags, case, asks) is Some {
        lemma_unquoted_plain(w);
        let q = entries(w);
        assert(at(q, 0) == Some('('));
        assert(at(q, 1) == Some('?'));
        assert(at(q, 2) == Some(':'));
        lemma_end_enclosed(q, f, no_met());
        lemma_enclosed_paren(q, 3, f, no_met());
        let (_, k, _) = enclosed(Dialect::Kusto, q, 3, f, no_met())->0;
        assert(at(q, (k - 1) as nat) == Some(w[k - 1]));
        assert(k + 1 == q.len());
        assert(at(q, k) == Some('$'));
        lemma_anchored_end(w, flags, case, asks, s);
    }
}

} // verus!
