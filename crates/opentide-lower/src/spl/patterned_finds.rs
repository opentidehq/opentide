//! What a [`Pat`] finds in a text is what [`fits`] and [`walk`] say.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Found, Part, State, Tree, Want, all_matches, among, and_go_on, and_hold, and_then, each,
    first_of, fresh, from_here, is_in, is_place, matches_from, outcomes, outcomes_in, passes,
    takes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, match_of, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::patterned::{
    Item, Pat, Sign, all_have, ascii_digit, fits, from_start, groups, has, is_one, is_read,
    item_fits, item_has, items_have, leads, middle, part_of, run_to, signed, tree, walk, written,
};
#[cfg(verus_keep_ghost)]
use super::patterned_reads::lemma_read;

verus! {

/// The matches of a pattern in a text.
pub open spec fn matches_of(p: Pat, asks: Asks, s: Text) -> Option<Seq<Match>> {
    regex_matches(Dialect::Pcre, written(p), Seq::empty(), Case::Exact, asks, s)
}

/// Whether one of some outcomes ends at a place.
spec fn ends(of: Seq<State>, j: nat) -> bool {
    exists|k: int| 0 <= k < of.len() && (#[trigger] of[k]).at == j
}

proof fn lemma_ends_single(x: State, j: nat)
    ensures
        ends(seq![x], j) == (j == x.at),
{
    assert(seq![x][0] == x);
}

proof fn lemma_ends_add(a: Seq<State>, b: Seq<State>, j: nat)
    ensures
        ends(a + b, j) == (ends(a, j) || ends(b, j)),
{
    if ends(a, j) {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).at == j;
        assert((a + b)[k] == a[k]);
    }
    if ends(b, j) {
        let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]).at == j;
        assert((a + b)[a.len() + k] == b[k]);
    }
    if ends(a + b, j) {
        let k = choose|k: int| 0 <= k < (a + b).len() && (#[trigger] (a + b)[k]).at == j;
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            assert((a + b)[k] == b[k - a.len()]);
        }
    }
}

/// Whether what one of some states leads to ends at a place.
spec fn some_ends(of: Seq<State>, then: spec_fn(State) -> Seq<State>, j: nat) -> bool {
    exists|k: int| 0 <= k < of.len() && ends(#[trigger] then(of[k]), j)
}

proof fn lemma_ends_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>, j: nat)
    ensures
        ends(each(of, then), j) == some_ends(of, then, j),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.skip(1);
        lemma_ends_each(rest, then, j);
        lemma_ends_add(then(of[0]), each(rest, then), j);
        if some_ends(rest, then, j) {
            let k = choose|k: int| 0 <= k < rest.len() && ends(#[trigger] then(rest[k]), j);
            assert(rest[k] == of[k + 1]);
        }
        if some_ends(of, then, j) {
            let k = choose|k: int| 0 <= k < of.len() && ends(#[trigger] then(of[k]), j);
            if k > 0 {
                assert(rest[k - 1] == of[k]);
            }
        }
    }
}

/// The first behind the first, where that leads anywhere.
proof fn lemma_each_first(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        of.len() > 0,
        then(of[0]).len() > 0,
    ensures
        each(of, then).len() > 0,
        each(of, then)[0] == then(of[0])[0],
{
}

/// Each that leads to itself alone leads to all of them.
proof fn lemma_each_same(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        forall|k: int| 0 <= k < of.len() ==> #[trigger] then(of[k]) == seq![of[k]],
    ensures
        each(of, then) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.skip(1);
        assert forall|k: int| 0 <= k < rest.len() implies #[trigger] then(rest[k]) == seq![
            rest[k],
        ] by {
            assert(rest[k] == of[k + 1]);
        }
        lemma_each_same(rest, then);
        assert(then(of[0]) == seq![of[0]]);
        assert(seq![of[0]] + rest =~= of);
    }
}

proof fn lemma_items(items: Seq<Item>, c: char)
    ensures
        items_have(items, c) == exists|i: int|
            0 <= i < items.len() && item_has(#[trigger] items[i], c),
    decreases items.len(),
{
    if items.len() > 0 {
        let rest = items.skip(1);
        lemma_items(rest, c);
        if exists|i: int| 0 <= i < rest.len() && item_has(#[trigger] rest[i], c) {
            let i = choose|i: int| 0 <= i < rest.len() && item_has(#[trigger] rest[i], c);
            assert(rest[i] == items[i + 1]);
        }
        if exists|i: int| 0 <= i < items.len() && item_has(#[trigger] items[i], c) {
            let i = choose|i: int| 0 <= i < items.len() && item_has(#[trigger] items[i], c);
            if i > 0 {
                assert(rest[i - 1] == items[i]);
            }
        }
    }
}

proof fn lemma_part(of: Item, c: char)
    ensures
        opentide_semantics::pattern::in_part(part_of(of), c) == item_has(of, c),
{
    let part = part_of(of);
    assert(opentide_semantics::pattern::alike(part.case, c, c));
    assert(opentide_semantics::pattern::holds(part.of, c) == item_has(of, c));
    assert forall|x: char| #[trigger]
        opentide_semantics::pattern::holds(part.of, x) && opentide_semantics::pattern::alike(
            part.case,
            c,
            x,
        ) implies item_has(of, c) by {
        assert(x == c);
    }
}

/// The parts of a class of one part.
proof fn lemma_single(part: Part, c: char)
    ensures
        takes(seq![part], false, c) == opentide_semantics::pattern::in_part(part, c),
{
    assert(seq![part][0] == part);
}

/// What takes one character takes those that `has` says.
proof fn lemma_one(p: Pat, n: nat, seen: bool, s: Text, st: State)
    requires
        is_one(p),
    ensures
        outcomes(tree(p, n, seen), s, st) == if st.at < s.len() && has(p, s[st.at as int]) {
            seq![State { at: st.at + 1, groups: st.groups }]
        } else {
            Seq::<State>::empty()
        },
{
    if st.at < s.len() {
        let c = s[st.at as int];
        match p {
            Pat::One(d) | Pat::Escaped(d) => {
                lemma_part(Item::One(d), c);
                lemma_single(part_of(Item::One(d)), c);
            },
            Pat::Digit => {
                reveal(among);
                let part = Part {
                    of: opentide_semantics::pattern::Chars::Of(
                        opentide_semantics::pattern::Named::Digit,
                    ),
                    negated: false,
                    case: Case::Exact,
                };
                lemma_single(part, c);
                assert(opentide_semantics::pattern::alike(part.case, c, c));
                assert(opentide_semantics::pattern::holds(part.of, c) == ascii_digit(c));
                assert forall|x: char| #[trigger]
                    opentide_semantics::pattern::holds(part.of, x)
                        && opentide_semantics::pattern::alike(part.case, c, x) implies ascii_digit(
                    c,
                ) by {
                    assert(x == c);
                }
            },
            Pat::Class(negated, items) => {
                let parts = items.map_values(|i: Item| part_of(i));
                lemma_items(items, c);
                assert forall|i: int| 0 <= i < items.len() implies
                    opentide_semantics::pattern::in_part(#[trigger] parts[i], c) == item_has(
                    items[i],
                    c,
                ) by {
                    lemma_part(items[i], c);
                }
                if items_have(items, c) {
                    let i = choose|i: int| 0 <= i < items.len() && item_has(#[trigger] items[i], c);
                    assert(opentide_semantics::pattern::in_part(parts[i], c));
                }
                assert(takes(parts, negated, c) == (negated != items_have(items, c)));
            },
            _ => {},
        }
    }
}

proof fn lemma_run(p: Pat, s: Text, i: nat)
    requires
        i <= s.len(),
    ensures
        i <= run_to(p, s, i) <= s.len(),
        forall|k: int| i <= k < run_to(p, s, i) ==> has(p, #[trigger] s[k]),
        run_to(p, s, i) < s.len() ==> has(p, s[run_to(p, s, i) as int]) == false,
    decreases s.len() - i,
{
    if i < s.len() && has(p, s[i as int]) {
        lemma_run(p, s, i + 1);
    }
}

proof fn lemma_all_have(p: Pat, s: Text, i: nat, j: nat)
    requires
        i <= s.len(),
    ensures
        all_have(p, s, i, j) == (i <= j <= run_to(p, s, i)),
{
    lemma_run(p, s, i);
    let end = run_to(p, s, i);
    if all_have(p, s, i, j) && j > end {
        assert(has(p, s[end as int]));
    }
}

/// The places from `end` down to `from`.
spec fn down(groups: Seq<Option<(nat, nat)>>, from: nat, end: nat) -> Seq<State>
    decreases end - from,
{
    if from < end {
        down(groups, from + 1, end).push(State { at: from, groups })
    } else {
        seq![State { at: from, groups }]
    }
}

proof fn lemma_down(groups: Seq<Option<(nat, nat)>>, from: nat, end: nat, j: nat)
    requires
        from <= end,
    ensures
        down(groups, from, end).len() > 0,
        down(groups, from, end)[0].at == end,
        down(groups, from, end)[0].groups == groups,
        ends(down(groups, from, end), j) == (from <= j <= end),
    decreases end - from,
{
    let x = State { at: from, groups };
    lemma_ends_single(x, j);
    if from < end {
        lemma_down(groups, from + 1, end, j);
        let rest = down(groups, from + 1, end);
        assert(rest.push(x) =~= rest + seq![x]);
        lemma_ends_add(rest, seq![x], j);
    }
}

/// A run with no bound leads to each place it passes, the longest first.
proof fn lemma_many(p: Pat, n: nat, seen: bool, s: Text, later: bool, st: State)
    requires
        is_one(p),
        st.at <= s.len(),
    ensures
        passes(tree(p, n, seen), s, 0, None, false, false, later, st) == down(
            st.groups,
            st.at,
            run_to(p, s, st.at),
        ),
    decreases s.len() - st.at,
{
    let t = tree(p, n, seen);
    let then = and_go_on(t, s, 0, None, false, false, later, st.at);
    lemma_one(p, n, seen, s, st);
    if st.at < s.len() && has(p, s[st.at as int]) {
        let next = State { at: st.at + 1, groups: st.groups };
        lemma_many(p, n, seen, s, true, next);
        lemma_run(p, s, st.at + 1);
        assert(then(next) == passes(t, s, 0, None, false, false, true, next));
        assert(seq![next].skip(1) =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(each(seq![next], then) =~= then(next));
        assert(passes(t, s, 0, None, false, false, later, st) =~= down(
            st.groups,
            st.at + 1,
            run_to(p, s, st.at + 1),
        ).push(st));
    } else {
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(passes(t, s, 0, None, false, false, later, st) =~= seq![st]);
    }
}

/// The same of `+`: none where not one character is taken.
proof fn lemma_some(p: Pat, n: nat, seen: bool, s: Text, st: State)
    requires
        is_one(p),
        st.at <= s.len(),
    ensures
        outcomes(signed(tree(p, n, seen), Sign::Some), s, st) == if st.at < run_to(p, s, st.at) {
            down(st.groups, st.at + 1, run_to(p, s, st.at))
        } else {
            Seq::<State>::empty()
        },
{
    let t = tree(p, n, seen);
    let then = and_go_on(t, s, 1, None, false, false, false, st.at);
    lemma_one(p, n, seen, s, st);
    lemma_run(p, s, st.at);
    assert(outcomes(signed(t, Sign::Some), s, st) == passes(
        t,
        s,
        1,
        None,
        false,
        false,
        false,
        st,
    ));
    if st.at < s.len() && has(p, s[st.at as int]) {
        let next = State { at: st.at + 1, groups: st.groups };
        lemma_run(p, s, st.at + 1);
        lemma_many(p, n, seen, s, true, next);
        assert(then(next) == passes(t, s, 0, None, false, false, true, next));
        assert(seq![next].skip(1) =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(each(seq![next], then) =~= then(next));
    } else {
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    }
}

/// `?` leads to what its item leads to, and then stays.
proof fn lemma_maybe(t: Tree, s: Text, st: State)
    requires
        is_in(st, s, 0, st.groups.len()),
    ensures
        outcomes(signed(t, Sign::Maybe), s, st) == outcomes(t, s, st) + seq![st],
{
    let then = and_go_on(t, s, 0, Some(1nat), false, false, false, st.at);
    let of = outcomes(t, s, st);
    assert forall|k: int| 0 <= k < of.len() implies #[trigger] then(of[k]) == seq![of[k]] by {
        let x = of[k];
        assert(then(x) == opentide_semantics::pattern::behind_pass(
            t,
            s,
            0,
            Some(1nat),
            false,
            false,
            false,
            st.at,
            x,
        ));
        if st.at < x.at && x.at <= s.len() {
            assert(passes(t, s, 0, Some(0nat), false, false, true, x) == seq![x]);
        }
    }
    lemma_each_same(of, then);
    assert(outcomes(signed(t, Sign::Maybe), s, st) == passes(
        t,
        s,
        0,
        Some(1nat),
        false,
        false,
        false,
        st,
    ));
}

/// An item with its sign ends where [`item_fits`] says.
#[verifier::spinoff_prover]
proof fn lemma_item_ends(a: Pat, sign: Sign, n: nat, seen: bool, s: Text, st: State, j: nat)
    requires
        is_read(a, 0),
        sign is Once || is_one(a) || (sign is Maybe && a is Plain),
        is_in(st, s, 0, st.groups.len()),
    ensures
        ends(outcomes(signed(tree(a, n, seen), sign), s, st), j) == item_fits(
            a,
            sign,
            s,
            st.at,
            j,
        ),
    decreases a, 1nat,
{
    let t = tree(a, n, seen);
    match sign {
        Sign::Once => {
            lemma_fits(a, n, seen, s, st, j);
        },
        Sign::Maybe => {
            lemma_fits(a, n, seen, s, st, j);
            lemma_maybe(t, s, st);
            lemma_ends_add(outcomes(t, s, st), seq![st], j);
            lemma_ends_single(st, j);
        },
        Sign::Many => {
            lemma_many(a, n, seen, s, false, st);
            lemma_run(a, s, st.at);
            lemma_down(st.groups, st.at, run_to(a, s, st.at), j);
            lemma_all_have(a, s, st.at, j);
            assert(outcomes(signed(t, sign), s, st) == passes(
                t,
                s,
                0,
                None,
                false,
                false,
                false,
                st,
            ));
        },
        Sign::Some => {
            lemma_some(a, n, seen, s, st);
            lemma_run(a, s, st.at);
            lemma_all_have(a, s, st.at, j);
            if st.at < run_to(a, s, st.at) {
                lemma_down(st.groups, st.at + 1, run_to(a, s, st.at), j);
            }
        },
    }
}

/// What a row of an item and a rest [`fits`].
proof fn lemma_then(a: Pat, sign: Sign, b: Pat, s: Text, i: nat, j: nat)
    ensures
        fits(Pat::Then(Box::new(a), sign, Box::new(b)), s, i, j) == exists|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, s, i, m) && fits(b, s, m, j),
{
    let p = Pat::Then(Box::new(a), sign, Box::new(b));
    if fits(p, s, i, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, s, i, m) && fits(b, s, m, j);
        assert(middle(m) && item_fits(a, sign, s, i, m) && fits(b, s, m, j));
    }
    if exists|m: nat| #[trigger]
        middle(m) && item_fits(a, sign, s, i, m) && fits(b, s, m, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, s, i, m) && fits(b, s, m, j);
        assert(fits(p, s, i, j));
    }
}

/// The tree of a pattern ends where the pattern [`fits`].
#[verifier::spinoff_prover]
proof fn lemma_fits(p: Pat, n: nat, seen: bool, s: Text, st: State, j: nat)
    requires
        exists|level: nat| is_read(p, level),
        is_in(st, s, 0, st.groups.len()),
    ensures
        ends(outcomes(tree(p, n, seen), s, st), j) == fits(p, s, st.at, j),
    decreases p, 0nat,
{
    let level = choose|level: nat| is_read(p, level);
    let t = tree(p, n, seen);
    let of = outcomes(t, s, st);
    match p {
        Pat::Start | Pat::End => {
            reveal(is_place);
            lemma_ends_single(st, j);
        },
        Pat::One(_) | Pat::Escaped(_) | Pat::Digit | Pat::Class(..) => {
            lemma_one(p, n, seen, s, st);
            lemma_ends_single(State { at: st.at + 1, groups: st.groups }, j);
        },
        Pat::Nothing => {
            lemma_ends_single(st, j);
        },
        Pat::Plain(a) => {
            assert(is_read(*a, 2));
            lemma_fits(*a, n, seen, s, st, j);
        },
        Pat::Held(a) => {
            assert(is_read(*a, 2));
            lemma_fits(*a, n + 1, seen, s, st, j);
            if seen {
                let inner = outcomes(tree(*a, n + 1, seen), s, st);
                let then = and_hold(n + 1, st.at);
                assert(of == each(inner, then));
                lemma_ends_each(inner, then, j);
                assert forall|k: int| 0 <= k < inner.len() implies ends(
                    #[trigger] then(inner[k]),
                    j,
                ) == (inner[k].at == j) by {
                    let y = opentide_semantics::pattern::holding(inner[k], n + 1, st.at);
                    assert(then(inner[k]) == seq![y]);
                    lemma_ends_single(y, j);
                }
                if some_ends(inner, then, j) {
                    let k = choose|k: int|
                        0 <= k < inner.len() && ends(#[trigger] then(inner[k]), j);
                    assert(inner[k].at == j);
                }
                if ends(inner, j) {
                    let k = choose|k: int| 0 <= k < inner.len() && (#[trigger] inner[k]).at == j;
                    assert(ends(then(inner[k]), j));
                }
            }
        },
        Pat::Either(a, b) => {
            assert(is_read(*a, 1) && is_read(*b, 2));
            lemma_fits(*a, n, seen, s, st, j);
            lemma_fits(*b, n + groups(*a), seen, s, st, j);
            lemma_ends_add(
                outcomes(tree(*a, n, seen), s, st),
                outcomes(tree(*b, n + groups(*a), seen), s, st),
                j,
            );
        },
        Pat::Then(a, sign, b) => {
            assert(is_read(*a, 0) && is_read(*b, 1));
            let item = signed(tree(*a, n, seen), sign);
            let rest = tree(*b, n + groups(*a), seen);
            let first = outcomes(item, s, st);
            let then = and_then(rest, s);
            assert(of == each(first, then));
            lemma_ends_each(first, then, j);
            outcomes_in(item, s, st, st.groups.len());
            if some_ends(first, then, j) {
                let k = choose|k: int| 0 <= k < first.len() && ends(#[trigger] then(first[k]), j);
                let x = first[k];
                assert(is_in(x, s, st.at, st.groups.len()));
                lemma_item_ends(*a, sign, n, seen, s, st, x.at);
                assert(ends(first, x.at));
                lemma_fits(*b, n + groups(*a), seen, s, x, j);
                assert(middle(x.at) && item_fits(*a, sign, s, st.at, x.at) && fits(*b, s, x.at, j));
            }
            lemma_then(*a, sign, *b, s, st.at, j);
            if fits(p, s, st.at, j) {
                let m = choose|m: nat| #[trigger]
                    middle(m) && item_fits(*a, sign, s, st.at, m) && fits(*b, s, m, j);
                lemma_item_ends(*a, sign, n, seen, s, st, m);
                assert(ends(first, m));
                let k = choose|k: int| 0 <= k < first.len() && (#[trigger] first[k]).at == m;
                let x = first[k];
                assert(is_in(x, s, st.at, st.groups.len()));
                lemma_fits(*b, n + groups(*a), seen, s, x, j);
                assert(ends(then(first[k]), j));
            }
        },
    }
}

/// There is an outcome exactly where the pattern leads anywhere.
proof fn lemma_leads(p: Pat, n: nat, seen: bool, s: Text, st: State)
    requires
        exists|level: nat| is_read(p, level),
        is_in(st, s, 0, st.groups.len()),
    ensures
        outcomes(tree(p, n, seen), s, st).len() > 0 <==> leads(p, s, st.at),
{
    let of = outcomes(tree(p, n, seen), s, st);
    if of.len() > 0 {
        let j = of[0].at;
        assert(ends(of, j));
        lemma_fits(p, n, seen, s, st, j);
    }
    if leads(p, s, st.at) {
        let j = choose|j: nat| #[trigger] fits(p, s, st.at, j);
        lemma_fits(p, n, seen, s, st, j);
    }
}

/// Where [`walk`] tells a state, that is the first outcome.
#[verifier::spinoff_prover]
proof fn lemma_walk(p: Pat, n: nat, s: Text, st: State)
    requires
        exists|level: nat| is_read(p, level),
        is_in(st, s, 0, st.groups.len()),
        n + groups(p) <= st.groups.len(),
        walk(p, n, s, st) is Some,
    ensures
        outcomes(tree(p, n, true), s, st).len() > 0,
        outcomes(tree(p, n, true), s, st)[0] == walk(p, n, s, st)->0,
    decreases p,
{
    let level = choose|level: nat| is_read(p, level);
    let t = tree(p, n, true);
    match p {
        Pat::Start | Pat::End => {
            reveal(is_place);
        },
        Pat::One(_) | Pat::Escaped(_) | Pat::Digit | Pat::Class(..) => {
            lemma_one(p, n, true, s, st);
        },
        Pat::Nothing => {},
        Pat::Plain(a) => {
            assert(is_read(*a, 2));
            lemma_walk(*a, n, s, st);
        },
        Pat::Held(a) => {
            assert(is_read(*a, 2));
            lemma_walk(*a, n + 1, s, st);
            let inner = outcomes(tree(*a, n + 1, true), s, st);
            let then = and_hold(n + 1, st.at);
            outcomes_in(tree(*a, n + 1, true), s, st, st.groups.len());
            assert(is_in(inner[0], s, st.at, st.groups.len()));
            assert(then(inner[0]) == seq![
                opentide_semantics::pattern::holding(inner[0], n + 1, st.at),
            ]);
            lemma_each_first(inner, then);
        },
        Pat::Either(a, b) => {
            assert(is_read(*a, 1) && is_read(*b, 2));
            lemma_leads(*a, n, true, s, st);
            if leads(*a, s, st.at) {
                lemma_walk(*a, n, s, st);
            } else {
                lemma_walk(*b, n + groups(*a), s, st);
                assert(outcomes(tree(*a, n, true), s, st) + outcomes(
                    tree(*b, n + groups(*a), true),
                    s,
                    st,
                ) =~= outcomes(tree(*b, n + groups(*a), true), s, st));
            }
        },
        Pat::Then(a, sign, b) => {
            assert(is_read(*a, 0) && is_read(*b, 1));
            let item = signed(tree(*a, n, true), sign);
            let rest = tree(*b, n + groups(*a), true);
            let first = outcomes(item, s, st);
            let then = and_then(rest, s);
            let next = match sign {
                Sign::Once => walk(*a, n, s, st),
                Sign::Maybe => if leads(*a, s, st.at) {
                    walk(*a, n, s, st)
                } else {
                    Some(st)
                },
                _ => {
                    let end = run_to(*a, s, st.at);
                    if sign is Some && end == st.at {
                        None
                    } else {
                        Some(State { at: end, groups: st.groups })
                    }
                },
            };
            assert(next is Some);
            let x = next->0;
            assert(walk(p, n, s, st) == walk(*b, n + groups(*a), s, x));
            match sign {
                Sign::Once => {
                    lemma_walk(*a, n, s, st);
                },
                Sign::Maybe => {
                    lemma_maybe(tree(*a, n, true), s, st);
                    lemma_leads(*a, n, true, s, st);
                    if leads(*a, s, st.at) {
                        lemma_walk(*a, n, s, st);
                    } else {
                        assert(outcomes(tree(*a, n, true), s, st) + seq![st] =~= seq![st]);
                    }
                },
                Sign::Many => {
                    lemma_many(*a, n, true, s, false, st);
                    lemma_run(*a, s, st.at);
                    lemma_down(st.groups, st.at, run_to(*a, s, st.at), 0);
                    assert(first == passes(
                        tree(*a, n, true),
                        s,
                        0,
                        None,
                        false,
                        false,
                        false,
                        st,
                    ));
                },
                Sign::Some => {
                    lemma_some(*a, n, true, s, st);
                    lemma_run(*a, s, st.at);
                    lemma_down(st.groups, st.at + 1, run_to(*a, s, st.at), 0);
                },
            }
            assert(first.len() > 0 && first[0] == x);
            outcomes_in(item, s, st, st.groups.len());
            assert(is_in(first[0], s, st.at, st.groups.len()));
            lemma_walk(*b, n + groups(*a), s, x);
            assert(then(x) == outcomes(rest, s, x));
            assert(t == Tree::Row(Box::new(item), Box::new(rest)));
            lemma_each_first(first, then);
        },
    }
}

/// A pattern that starts with `^` leads nowhere from a later place.
proof fn lemma_later(p: Pat, seen: bool, s: Text, count: nat, at: nat, last: Option<nat>)
    requires
        is_read(p, 2),
        from_start(p),
        0 < at,
    ensures
        matches_from(Dialect::Pcre, tree(p, 0, seen), s, count, at, last) == Seq::<Found>::empty(),
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        let t = tree(p, 0, seen);
        let st = fresh(at, count);
        assert(is_in(st, s, 0, st.groups.len()));
        lemma_leads(p, 0, seen, s, st);
        if leads(p, s, at) {
            let j = choose|j: nat| #[trigger] fits(p, s, at, j);
            if let Pat::Then(a, sign, b) = p {
                lemma_then(*a, sign, *b, s, at, j);
                let m = choose|m: nat| #[trigger]
                    middle(m) && item_fits(*a, sign, s, at, m) && fits(*b, s, m, j);
                assert(item_fits(*a, sign, s, at, m) == fits(*a, s, at, m));
                assert(fits(*a, s, at, m) == false);
            }
        }
        assert(outcomes(t, s, st).len() == 0);
        assert(from_here(t, s, count, at, Want::Any) is None);
        lemma_later(p, seen, s, count, at + 1, last);
    }
}

/// The matches of a pattern that starts with `^`: none without an outcome from the start, and
/// else the first is the first outcome.
proof fn lemma_matches(p: Pat, seen: bool, s: Text, count: nat)
    requires
        is_read(p, 2),
        from_start(p),
    ensures
        ({
            let of = outcomes(tree(p, 0, seen), s, fresh(0, count));
            let found = all_matches(Dialect::Pcre, tree(p, 0, seen), s, count, false);
            &&& found.len() > 0 <==> of.len() > 0
            &&& of.len() > 0 ==> found[0] == (Found { start: 0, end: of[0] })
        }),
{
    let t = tree(p, 0, seen);
    let st = fresh(0, count);
    let of = outcomes(t, s, st);
    assert(is_in(st, s, 0, count));
    outcomes_in(t, s, st, count);
    if of.len() > 0 {
        assert(is_in(of[0], s, 0, count));
        assert(from_here(t, s, count, 0, Want::Any) == Some(of[0]));
        if of[0].at == 0 {
        }
    } else {
        assert(from_here(t, s, count, 0, Want::Any) is None);
        lemma_later(p, seen, s, count, 1, None);
    }
}

/// A pattern that starts with `^` is found in a text exactly where it leads anywhere from the start.
pub(in crate::spl) proof fn lemma_finds(p: Pat, s: Text, asks: Asks)
    requires
        is_read(p, 2),
        from_start(p),
        asks is Part || asks is First,
    ensures
        matches_of(p, asks, s) matches Some(ms) && (ms.len() > 0 <==> leads(p, s, 0)),
{
    reveal(regex_matches);
    lemma_read(p, asks);
    let seen = asks is First;
    let count = if asks is First {
        groups(p)
    } else {
        0
    };
    let st = fresh(0, count);
    assert(is_in(st, s, 0, st.groups.len()));
    lemma_matches(p, seen, s, count);
    lemma_leads(p, 0, seen, s, st);
}

/// What the groups of the first match hold, where [`walk`] tells it.
pub(in crate::spl) proof fn lemma_caught(p: Pat, s: Text)
    requires
        is_read(p, 2),
        from_start(p),
        walk(p, 0, s, fresh(0, groups(p))) is Some,
    ensures
        ({
            let end = walk(p, 0, s, fresh(0, groups(p)))->0;
            &&& matches_of(p, Asks::First, s) matches Some(ms) && ms.len() > 0
            &&& matches_of(p, Asks::First, s)->0[0].groups.len() == groups(p) + 1
            &&& end.groups.len() == groups(p)
            &&& forall|k: int|
                0 <= k < groups(p) ==> (#[trigger] matches_of(p, Asks::First, s)->0[0].groups[k + 1])
                    == match end.groups[k] {
                    Some((from, to)) => Some(s.subrange(from as int, to as int)),
                    None => None,
                }
        }),
{
    reveal(regex_matches);
    lemma_read(p, Asks::First);
    let count = groups(p);
    let st = fresh(0, count);
    let t = tree(p, 0, true);
    assert(is_in(st, s, 0, st.groups.len()));
    lemma_walk(p, 0, s, st);
    outcomes_in(t, s, st, count);
    let of = outcomes(t, s, st);
    assert(is_in(of[0], s, 0, count));
    lemma_matches(p, true, s, count);
    let found = all_matches(Dialect::Pcre, t, s, count, false);
    let ms = matches_of(p, Asks::First, s)->0;
    assert(ms == found.map_values(|f: Found| match_of(s, f, Seq::empty())));
    assert(ms[0] == match_of(s, found[0], Seq::empty()));
}

} // verus!
