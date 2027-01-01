//! The first outcome of the tree of a list of bits is the list's first split.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// `((?:TOKEN))` leads to each place behind a token, the furthest first, the group holding
/// what lies between.
proof fn lemma_token(kind: Kind, s: Text, st: State, number: Option<nat>)
    requires
        st.at <= s.len(),
    ensures
        outcomes(token_tree(kind, number), s, st) == met_down(
            Bit::Token(kind),
            s,
            st,
            match number {
                Some(number) => Some((number, st.at)),
                None => None,
            },
            s.len() as int,
        ),
{
    let body = before(token_row(kind), Tree::Empty);
    match kind {
        Kind::Whole => lemma_whole_places(s, st),
        Kind::Bool => lemma_bool_places(s, st),
        Kind::Guid => lemma_guid_places(s, st),
        Kind::Real => lemma_real_places(s, st),
    }
    assert(outcomes(body, s, st) == each(
        outcomes(token_row(kind), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(token_row(kind), s, st), s);
    if let Some(number) = number {
        lemma_met_held(Bit::Token(kind), s, st, s.len() as int, number, st.at);
    }
}

/// What the groups of a state are behind a part of this length that starts at `from`.
pub(super) open spec fn groups_behind(st: State, number: nat, from: nat, to: nat) -> Seq<
    Option<(nat, nat)>,
> {
    if 0 < number <= st.groups.len() {
        st.groups.update(number - 1, Some((from, to)))
    } else {
        st.groups
    }
}

/// Whether what a tree leads to first is what the first split says.
pub(super) open spec fn is_told(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    r: Option<State>,
) -> bool {
    match r {
        None => forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of),
        Some(x) => exists|of: Seq<Text>| #[trigger]
            is_first(bits, closed, s, st.at, of) && x.groups == if seen {
                holds_of(bits, n, st.at, of, st.groups)
            } else {
                st.groups
            },
    }
}

proof fn lemma_first_letters(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        bits.len() > 0,
        bits[0] is Letters,
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len() - 1, 2nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    let more = bits.skip(1);
    let text = bits[0]->Letters_0;
    let rest = tree_of(more, n, seen, closed);
    lemma_letters(text, rest, s, st);
    let x = moved(st, text.len());
    if x.at <= s.len() && s.subrange(st.at as int, x.at as int) == text {
        lemma_first(more, n, seen, closed, s, x);
        lemma_one_part(bits, n, seen, closed, s, st, text, r);
    } else {
        assert forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of) by {}
    }
}

proof fn lemma_first_solid(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        bits.len() > 0,
        bits[0] == Bit::Held(Must::HasSolid),
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len() - 1, 2nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    let more = bits.skip(1);
    let number = if seen {
        Some(n + 1)
    } else {
        None
    };
    let rest = tree_of(more, n + 1, seen, closed);
    let to = st.at + blanks(s, st.at);
    lemma_blanks(s, st.at);
    lemma_solid(s, st, number);
    assert forall|of: Seq<Text>| #[trigger] reaches(bits, closed, s, st.at, of) implies to < s.len()
        && of[0].len() >= blanks(s, st.at) + 1 by {
        let k = choose|k: int| 0 <= k < of[0].len() && #[trigger] of[0][k] != ' ';
        assert(of[0][k] == s[st.at + k]);
    }
    if to < s.len() {
        let part = s.subrange(st.at as int, (to + 1) as int);
        assert(part[to - st.at] != ' ');
        assert(has_solid(part));
        lemma_run(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            blanks(s, st.at) + 1,
            if seen {
                Some((n + 1, st.at))
            } else {
                None
            },
        );
    } else {
        lemma_each_none(and_then(rest, s));
    }
}

proof fn lemma_first_ends(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        bits.len() > 0,
        bits[0] == Bit::Held(Must::EndsSolid),
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len() - 1, 2nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    let more = bits.skip(1);
    let number = if seen {
        Some(n + 1)
    } else {
        None
    };
    lemma_ends(s, st, number);
    lemma_run_ends(
        bits,
        n,
        seen,
        closed,
        s,
        st,
        0,
        if seen {
            Some((n + 1, st.at))
        } else {
            None
        },
    );
    assert(moved(st, 0) == st);
}

proof fn lemma_first_held(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        bits.len() > 0,
        bits[0] == Bit::Held(Must::Any),
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len() - 1, 2nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    let more = bits.skip(1);
    let number = if seen {
        Some(n + 1)
    } else {
        None
    };
    lemma_held(s, st, number);
    lemma_run(
        bits,
        n,
        seen,
        closed,
        s,
        st,
        0,
        if seen {
            Some((n + 1, st.at))
        } else {
            None
        },
    );
    assert(moved(st, 0) == st);
}

proof fn lemma_first_token(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        bits.len() > 0,
        bits[0] is Token,
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len() - 1, 2nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    let more = bits.skip(1);
    let kind = bits[0]->Token_0;
    let number = if seen {
        Some(n + 1)
    } else {
        None
    };
    lemma_token(kind, s, st, number);
    lemma_run_down(
        bits,
        n,
        seen,
        closed,
        s,
        st,
        s.len() as int,
        if seen {
            Some((n + 1, st.at))
        } else {
            None
        },
    );
}

/// The first outcome of such a tree is the first split.
pub(super) proof fn lemma_first(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
)
    requires
        st.at <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len(), 0nat,
{
    hide(is_token);
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    if bits.len() == 0 {
        lemma_at_end(s, st);
        let none = Seq::<Text>::empty();
        if closed ==> st.at == s.len() {
            assert(outcomes(t, s, st) == seq![st]);
            assert(r == Some(st));
            assert(reaches(bits, closed, s, st.at, none));
            assert(is_first(bits, closed, s, st.at, none));
        } else {
            assert(outcomes(t, s, st) == Seq::<State>::empty());
        }
    } else {
        let more = bits.skip(1);
        match bits[0] {
            Bit::Letters(_) => lemma_first_letters(bits, n, seen, closed, s, st),
            Bit::Any => {
                let rest = tree_of(more, n, seen, closed);
                lemma_held(s, st, None);
                lemma_run(bits, n, seen, closed, s, st, 0, None);
                assert(moved(st, 0) == st);
            },
            Bit::Held(Must::HasSolid) => lemma_first_solid(bits, n, seen, closed, s, st),
            Bit::Held(Must::EndsSolid) => lemma_first_ends(bits, n, seen, closed, s, st),
            Bit::Held(Must::Any) => lemma_first_held(bits, n, seen, closed, s, st),
            Bit::Blank => {
                lemma_blank(s, st);
                lemma_run_down(bits, n, seen, closed, s, st, s.len() as int, None);
            },
            Bit::Token(_) => lemma_first_token(bits, n, seen, closed, s, st),
            Bit::Gap(but_space) => {
                lemma_gap(but_space, s, st);
                lemma_run_up(bits, n, seen, closed, s, st, st.at as int);
            },
        }
    }
}

/// `$` leads on at the end alone.
proof fn lemma_at_end(s: Text, st: State)
    ensures
        outcomes(before(Tree::At(Place::End), Tree::Empty), s, st) == if st.at == s.len() {
            seq![st]
        } else {
            Seq::<State>::empty()
        },
{
    reveal(is_place);
    let then = and_then(Tree::Empty, s);
    assert(then(st) == seq![st]);
    if st.at == s.len() {
        assert(outcomes(Tree::At(Place::End), s, st) == seq![st]);
        lemma_each_one(st, then);
    } else {
        assert(outcomes(Tree::At(Place::End), s, st) == Seq::<State>::empty());
        lemma_each_none(then);
    }
}

/// A split with one part more in front.
proof fn lemma_in_front(bits: Seq<Bit>, closed: bool, s: Text, at: nat, part: Text, of: Seq<Text>)
    requires
        bits.len() > 0,
        at + part.len() <= s.len(),
        part == s.subrange(at as int, (at + part.len()) as int),
        bits[0] matches Bit::Letters(t) ==> part == t,
        meets(bits[0], part),
        reaches(bits.skip(1), closed, s, at + part.len(), of),
    ensures
        reaches(bits, closed, s, at, seq![part] + of),
        (seq![part] + of).skip(1) == of,
        (seq![part] + of)[0] == part,
{
    assert((seq![part] + of).skip(1) =~= of);
}

/// Where the text that a pattern starts with stands, what comes behind it decides.
proof fn lemma_one_part(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    text: Text,
    r: Option<State>,
)
    requires
        bits.len() > 0,
        bits[0] == Bit::Letters(text),
        st.at + text.len() <= s.len(),
        s.subrange(st.at as int, (st.at + text.len()) as int) == text,
        is_told(bits.skip(1), n, seen, closed, s, moved(st, text.len()), r),
    ensures
        is_told(bits, n, seen, closed, s, st, r),
{
    let more = bits.skip(1);
    let to = st.at + text.len();
    match r {
        None => {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies false by {
                assert(of[0] == text);
                assert(reaches(more, closed, s, moved(st, text.len()).at, of.skip(1)));
            }
        },
        Some(x) => {
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && x.groups == if seen {
                    holds_of(more, n, to, o, st.groups)
                } else {
                    st.groups
                };
            let of = seq![text] + o;
            lemma_in_front(bits, closed, s, st.at, text, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(bits, p, of) by {
                assert(reaches(more, closed, s, to, p.skip(1)));
            }
            assert(is_first(bits, closed, s, st.at, of));
        },
    }
}

/// What a part of anything leads to: the first place, `k` behind the state or further, from
/// which the rest goes on.
proof fn lemma_run(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    k: nat,
    group: Option<(nat, nat)>,
)
    requires
        bits.len() > 0,
        bits[0] is Any || bits[0] is Held,
        bits[0] != Bit::Held(Must::EndsSolid),
        group == if seen && bits[0] is Held {
            Some((n + 1, st.at))
        } else {
            None
        },
        st.at + k <= s.len(),
        bits[0] == Bit::Held(Must::HasSolid) ==> has_solid(
            s.subrange(st.at as int, (st.at + k) as int),
        ),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger] reaches(bits, closed, s, st.at, of) ==> of[0].len() >= k,
    ensures
        ({
            let m = if bits[0] is Held {
                n + 1
            } else {
                n
            };
            let rest = tree_of(bits.skip(1), m, seen, closed);
            is_told(
                bits,
                n,
                seen,
                closed,
                s,
                st,
                first(each(run(s, moved(st, k), group), and_then(rest, s))),
            )
        }),
    decreases bits.len() - 1, 1nat, s.len() - st.at - k,
{
    let more = bits.skip(1);
    let m = if bits[0] is Held {
        n + 1
    } else {
        n
    };
    let rest = tree_of(more, m, seen, closed);
    let then = and_then(rest, s);
    let places = run(s, moved(st, k), group);
    let x = marked(moved(st, k), group);
    let to = st.at + k;
    let part = s.subrange(st.at as int, to as int);
    assert(part.len() == k);
    assert(x.at == to);
    assert(places[0] == x);
    lemma_first(more, m, seen, closed, s, x);
    lemma_first_each(places, then);
    let r = first(outcomes(rest, s, x));
    assert(then(x) == outcomes(rest, s, x));
    match r {
        Some(y) => {
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && y.groups == if seen {
                    holds_of(more, m, to, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(bits, p, of) by {
                if p[0].len() == k {
                    assert(reaches(more, closed, s, to, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        },
        None => {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies of[0].len() >= k + 1 by {
                if of[0].len() == k {
                    assert(reaches(more, closed, s, to, of.skip(1)));
                }
            }
            if to < s.len() {
                assert(moved(moved(st, k), 1) == moved(st, k + 1));
                assert(places.skip(1) =~= run(s, moved(st, k + 1), group));
                if bits[0] == Bit::Held(Must::HasSolid) {
                    let i = choose|i: int| 0 <= i < part.len() && #[trigger] part[i] != ' ';
                    assert(s.subrange(st.at as int, (to + 1) as int)[i] == part[i]);
                }
                lemma_run(bits, n, seen, closed, s, st, k + 1, group);
            } else {
                assert(places.skip(1) =~= Seq::<State>::empty());
                lemma_each_none(then);
            }
        },
    }
}

/// The same for a part that ends in a character that is no space: of the places `k` behind
/// the state or further, only those where such a one stands.
proof fn lemma_run_ends(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    k: nat,
    group: Option<(nat, nat)>,
)
    requires
        bits.len() > 0,
        bits[0] == Bit::Held(Must::EndsSolid),
        group == if seen {
            Some((n + 1, st.at))
        } else {
            None
        },
        st.at + k <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger]
            reaches(bits, closed, s, st.at, of) ==> of[0].len() >= k + 1,
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(
                each(
                    ends_run(s, moved(st, k), group),
                    and_then(tree_of(bits.skip(1), n + 1, seen, closed), s),
                ),
            ),
        ),
    decreases bits.len() - 1, 1nat, s.len() - st.at - k,
{
    let more = bits.skip(1);
    let m = n + 1;
    let rest = tree_of(more, m, seen, closed);
    let then = and_then(rest, s);
    let here = moved(st, k);
    if here.at == s.len() {
        assert(ends_run(s, here, group) =~= Seq::<State>::empty());
        lemma_each_none(then);
        assert forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of) by {}
    } else {
        let next = ends_run(s, moved(here, 1), group);
        assert(moved(here, 1) == moved(st, k + 1));
        let solid = s[here.at as int] != ' ';
        let x = marked(moved(here, 1), group);
        let to = st.at + k + 1;
        let part = s.subrange(st.at as int, to as int);
        assert(part.len() == k + 1);
        assert(part[k as int] == s[here.at as int]);
        assert(x.at == to);
        if solid {
            lemma_first(more, m, seen, closed, s, x);
            assert(ends_run(s, here, group) =~= seq![x] + next);
            lemma_each_joined(seq![x], next, then);
            lemma_each_one(x, then);
        } else {
            assert(ends_run(s, here, group) =~= next);
        }
        let all = each(ends_run(s, here, group), then);
        let r = first(outcomes(rest, s, x));
        assert(then(x) == outcomes(rest, s, x));
        if solid && r is Some {
            let y = r->0;
            assert(all == outcomes(rest, s, x) + each(next, then));
            assert(first(all) == r);
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && y.groups == if seen {
                    holds_of(more, m, to, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(bits, p, of) by {
                if p[0].len() == k + 1 {
                    assert(reaches(more, closed, s, to, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        } else {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies of[0].len() >= k + 2 by {
                if of[0].len() == k + 1 {
                    assert(of[0][k as int] == s[here.at as int]);
                    assert(reaches(more, closed, s, to, of.skip(1)));
                }
            }
            if solid {
                assert(outcomes(rest, s, x) =~= Seq::<State>::empty());
                assert(all =~= each(next, then));
            }
            assert(all == each(next, then));
            lemma_run_ends(bits, n, seen, closed, s, st, k + 1, group);
        }
    }
}

/// The same for a part that is tried from long to short: of the places from `to` back to the
/// state's, the first from which the rest goes on.
proof fn lemma_run_down(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    to: int,
    group: Option<(nat, nat)>,
)
    requires
        bits.len() > 0,
        longer_first(bits[0]),
        group == if seen && bits[0] is Token {
            Some((n + 1, st.at))
        } else {
            None
        },
        st.at <= s.len(),
        to <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger]
            reaches(bits, closed, s, st.at, of) ==> st.at + of[0].len() <= to,
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(
                each(
                    met_down(bits[0], s, st, group, to),
                    and_then(
                        tree_of(
                            bits.skip(1),
                            if is_group(bits[0]) {
                                n + 1
                            } else {
                                n
                            },
                            seen,
                            closed,
                        ),
                        s,
                    ),
                ),
            ),
        ),
    decreases bits.len() - 1, 1nat, to - st.at + 1,
{
    let more = bits.skip(1);
    let m = if is_group(bits[0]) {
        n + 1
    } else {
        n
    };
    let rest = tree_of(more, m, seen, closed);
    let then = and_then(rest, s);
    let places = met_down(bits[0], s, st, group, to);
    if to < st.at {
        assert(places =~= Seq::<State>::empty());
        lemma_each_none(then);
        assert forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of) by {}
    } else {
        let next = met_down(bits[0], s, st, group, to - 1);
        let part = s.subrange(st.at as int, to);
        let x = there(st, to, group);
        let good = meets(bits[0], part);
        assert(x.at == to);
        if good {
            lemma_first(more, m, seen, closed, s, x);
            assert(places =~= seq![x] + next);
            lemma_each_joined(seq![x], next, then);
            lemma_each_one(x, then);
        } else {
            assert(places =~= next);
        }
        let all = each(places, then);
        let r = first(outcomes(rest, s, x));
        assert(then(x) == outcomes(rest, s, x));
        if good && r is Some {
            let y = r->0;
            assert(all == outcomes(rest, s, x) + each(next, then));
            assert(first(all) == r);
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, x.at, o) && y.groups == if seen {
                    holds_of(more, m, x.at, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(bits, p, of) by {
                if st.at + p[0].len() == to {
                    assert(reaches(more, closed, s, x.at, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        } else {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies st.at + of[0].len() <= to - 1 by {
                if st.at + of[0].len() == to {
                    assert(of[0] == part);
                    assert(reaches(more, closed, s, x.at, of.skip(1)));
                }
            }
            if good {
                assert(outcomes(rest, s, x) =~= Seq::<State>::empty());
                assert(all =~= each(next, then));
            }
            assert(all == each(next, then));
            lemma_run_down(bits, n, seen, closed, s, st, to - 1, group);
        }
    }
}

/// And for a lazy gap: of the places from `from` on.
proof fn lemma_run_up(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    from: int,
)
    requires
        bits.len() > 0,
        bits[0] is Gap,
        st.at <= from,
        st.at <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger]
            reaches(bits, closed, s, st.at, of) ==> st.at + of[0].len() >= from,
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(
                each(
                    met_up(bits[0], s, st, None, from),
                    and_then(tree_of(bits.skip(1), n, seen, closed), s),
                ),
            ),
        ),
    decreases bits.len() - 1, 1nat, s.len() - from + 1,
{
    let more = bits.skip(1);
    let rest = tree_of(more, n, seen, closed);
    let then = and_then(rest, s);
    let places = met_up(bits[0], s, st, None, from);
    if from > s.len() {
        assert(places =~= Seq::<State>::empty());
        lemma_each_none(then);
        assert forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of) by {}
    } else {
        let next = met_up(bits[0], s, st, None, from + 1);
        let part = s.subrange(st.at as int, from);
        let x = there(st, from, None);
        let good = meets(bits[0], part);
        assert(x.at == from);
        if good {
            lemma_first(more, n, seen, closed, s, x);
            assert(places =~= seq![x] + next);
            lemma_each_joined(seq![x], next, then);
            lemma_each_one(x, then);
        } else {
            assert(places =~= next);
        }
        let all = each(places, then);
        let r = first(outcomes(rest, s, x));
        assert(then(x) == outcomes(rest, s, x));
        if good && r is Some {
            let y = r->0;
            assert(all == outcomes(rest, s, x) + each(next, then));
            assert(first(all) == r);
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, x.at, o) && y.groups == if seen {
                    holds_of(more, n, x.at, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(bits, p, of) by {
                if st.at + p[0].len() == from {
                    assert(reaches(more, closed, s, x.at, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        } else {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies st.at + of[0].len() >= from + 1 by {
                if st.at + of[0].len() == from {
                    assert(of[0] == part);
                    assert(reaches(more, closed, s, x.at, of.skip(1)));
                }
            }
            if good {
                assert(outcomes(rest, s, x) =~= Seq::<State>::empty());
                assert(all =~= each(next, then));
            }
            assert(all == each(next, then));
            lemma_run_up(bits, n, seen, closed, s, st, from + 1);
        }
    }
}

} // verus!
