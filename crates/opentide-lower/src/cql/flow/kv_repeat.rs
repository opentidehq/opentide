//! The part of `kvParse()`'s expression that stands before the key,
//! `(?:{part}[\s,]+)*` (`strings.rs`, `kv_value`, with `keepLast`), and what follows it:
//! on a text that is tokens apart by separators, the first outcome is what follows at
//! the last token where it matches. So the expression takes the last pair of the key.
//!
//! Nothing here says what `part` or the rest are, only what they have to do
//! ([`stops`], [`reaches`], [`dead`]). That the lowering's `part` does it on the texts
//! that the meaning reads is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{How, State, Tree, and_go_on, and_then, each, outcomes, passes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::kv_regex::{Class, down, lemma_run_end, lemma_some, many, row, run_end, taken};

verus! {

/// The first of some outcomes, which is the one a match takes; none where there is no outcome.
pub open spec fn first(of: Seq<State>) -> Option<State> {
    if of.len() == 0 {
        None
    } else {
        Some(of[0])
    }
}

/// The state at the place `at` that holds the groups of `st`.
pub open spec fn place(at: nat, st: State) -> State {
    State { at, groups: st.groups }
}

/// `{part}[\s,]+`.
pub open spec fn body(part: Tree, sep: Class, once: bool) -> Tree {
    row(part, many(sep, 1, once))
}

/// Everything from a place on: the repetition from there, and the rest behind it.
pub open spec fn from(
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
) -> Seq<State> {
    each(passes(body(part, sep, once), s, 0, None, false, once, later, st), and_then(rest, s))
}

/// Every outcome of `part` from the token's start holds what was held, and stops at the
/// token's end or where no separator stands.
pub open spec fn stops(part: Tree, sep: Class, s: Text, st: State, end: nat) -> bool {
    forall|i: int|
        0 <= i < outcomes(part, s, st).len() ==> {
            let x = #[trigger] outcomes(part, s, st)[i];
            &&& x.groups == st.groups
            &&& x.at <= s.len()
            &&& st.at < x.at
            &&& x.at == end || !(x.at < s.len() && taken(sep, s[x.at as int]))
        }
}

/// One outcome of `part` stops at the token's end.
pub open spec fn reaches(part: Tree, s: Text, st: State, end: nat) -> bool {
    exists|i: int|
        0 <= i < outcomes(part, s, st).len() && (#[trigger] outcomes(part, s, st)[i]).at == end
}

/// Neither `part` nor the rest begins at a separator, or at the text's end.
pub open spec fn dead(part: Tree, sep: Class, rest: Tree, s: Text, st: State) -> bool {
    forall|q: nat|
        q <= s.len() && (q == s.len() || taken(sep, s[q as int])) ==> #[trigger] outcomes(
            part,
            s,
            place(q, st),
        ).len() == 0 && outcomes(rest, s, place(q, st)).len() == 0
}

/// What follows each of two runs of outcomes, joined, is what follows the first run and then
/// what follows the second.
pub proof fn lemma_each_joined(a: Seq<State>, b: Seq<State>, then: spec_fn(State) -> Seq<State>)
    ensures
        each(a + b, then) == each(a, then) + each(b, then),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(each(a, then) =~= Seq::empty());
        assert(each(a, then) + each(b, then) =~= each(b, then));
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_each_joined(a.skip(1), b, then);
        assert(each(a + b, then) =~= each(a, then) + each(b, then));
    }
}

proof fn lemma_each_head(a: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        a.len() > 0,
    ensures
        each(a, then) == then(a[0]) + each(a.skip(1), then),
{
}

/// From a separator, or the end, there is nothing.
pub proof fn lemma_dead(
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
    q: nat,
)
    requires
        dead(part, sep, rest, s, st),
        q <= s.len(),
        q == s.len() || taken(sep, s[q as int]),
    ensures
        passes(body(part, sep, once), s, 0, None, false, once, later, place(q, st)) == seq![
            place(q, st),
        ],
        and_then(rest, s)(place(q, st)) == Seq::<State>::empty(),
{
    let here = place(q, st);
    let all = body(part, sep, once);
    let go = and_go_on(all, s, 0, None, false, once, later, q);
    assert(outcomes(part, s, here).len() == 0);
    assert(outcomes(rest, s, here).len() == 0);
    assert(each(outcomes(part, s, here), and_then(many(sep, 1, once), s)) =~= Seq::empty());
    assert(outcomes(all, s, here) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
    assert(passes(all, s, 0, None, false, once, later, here) =~= seq![here]);
    assert(and_then(rest, s)(here) =~= Seq::empty());
}

/// Behind the places of a separator run, only the longest leads on.
proof fn lemma_behind_run(
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
    start: nat,
    low: nat,
    end: nat,
)
    requires
        dead(part, sep, rest, s, st),
        start < low <= end <= s.len(),
        forall|q: int| low <= q < end ==> taken(sep, #[trigger] s[q]),
    ensures
        each(
            each(
                down(st.groups, low, end),
                and_go_on(body(part, sep, once), s, 0, None, false, once, later, start),
            ),
            and_then(rest, s),
        ) == from(part, sep, rest, s, once, true, place(end, st)),
    decreases end - low,
{
    let all = body(part, sep, once);
    let go = and_go_on(all, s, 0, None, false, once, later, start);
    let then = and_then(rest, s);
    let whole = from(part, sep, rest, s, once, true, place(end, st));
    if low >= end {
        let one = down(st.groups, low, end);
        assert(one =~= seq![place(end, st)]);
        lemma_each_head(one, go);
        assert(one.skip(1) =~= Seq::empty());
        assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
        assert(go(place(end, st)) == passes(all, s, 0, None, false, once, true, place(end, st)));
        assert(each(one, go) =~= go(place(end, st)));
    } else {
        let more = down(st.groups, low + 1, end);
        let here = place(low, st);
        assert(down(st.groups, low, end) =~= more + seq![here]);
        lemma_behind_run(part, sep, rest, s, once, later, st, start, (low + 1) as nat, end);
        lemma_each_joined(more, seq![here], go);
        lemma_each_joined(each(more, go), each(seq![here], go), then);
        assert(taken(sep, s[low as int]));
        lemma_dead(part, sep, rest, s, once, true, st, low);
        lemma_each_head(seq![here], go);
        assert(seq![here].skip(1) =~= Seq::empty());
        assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
        assert(go(here) == passes(all, s, 0, None, false, once, true, here));
        assert(each(seq![here], go) =~= seq![here]);
        lemma_each_head(seq![here], then);
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(each(seq![here], then) =~= Seq::empty());
        assert(whole + Seq::<State>::empty() =~= whole);
    }
}

/// What the outcomes of `part` lead to: what is behind the token, once for each that
/// reaches its end.
proof fn lemma_behind_part(
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
    end: nat,
    found: Seq<State>,
)
    requires
        dead(part, sep, rest, s, st),
        st.at < end <= s.len(),
        forall|i: int|
            0 <= i < found.len() ==> {
                let x = #[trigger] found[i];
                &&& x.groups == st.groups
                &&& x.at <= s.len()
                &&& x.at == end || !(x.at < s.len() && taken(sep, s[x.at as int]))
            },
    ensures
        ({
            let next = run_end(s, end, sep);
            let on = each(
                each(
                    each(found, and_then(many(sep, 1, once), s)),
                    and_go_on(body(part, sep, once), s, 0, None, false, once, later, st.at),
                ),
                and_then(rest, s),
            );
            first(on) == if end < next && exists|i: int|
                0 <= i < found.len() && (#[trigger] found[i]).at == end {
                first(from(part, sep, rest, s, once, true, place(next, st)))
            } else {
                None
            }
        }),
    decreases found.len(),
{
    let next = run_end(s, end, sep);
    let sepa = and_then(many(sep, 1, once), s);
    let go = and_go_on(body(part, sep, once), s, 0, None, false, once, later, st.at);
    let then = and_then(rest, s);
    let on = each(each(each(found, sepa), go), then);
    if found.len() == 0 {
        assert(each(found, sepa) =~= Seq::empty());
        assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    } else {
        let x = found[0];
        let others = found.skip(1);
        assert forall|i: int| 0 <= i < others.len() implies {
            let y = #[trigger] others[i];
            &&& y.groups == st.groups
            &&& y.at <= s.len()
            &&& y.at == end || !(y.at < s.len() && taken(sep, s[y.at as int]))
        } by {
            assert(others[i] == found[i + 1]);
        }
        lemma_behind_part(part, sep, rest, s, once, later, st, end, others);
        lemma_each_head(found, sepa);
        lemma_each_joined(sepa(x), each(others, sepa), go);
        lemma_each_joined(each(sepa(x), go), each(each(others, sepa), go), then);
        let mine = each(each(sepa(x), go), then);
        let theirs = each(each(each(others, sepa), go), then);
        assert(on == mine + theirs);
        assert(x == place(x.at, st));
        lemma_some(sep, s, once, x);
        assert(sepa(x) == outcomes(many(sep, 1, once), s, x));
        lemma_run_end(s, end, sep);
        if x.at == end && end < next {
            assert(taken(sep, s[end as int]));
            lemma_run_end(s, (end + 1) as nat, sep);
            assert(run_end(s, (end + 1) as nat, sep) == next);
            lemma_behind_run(part, sep, rest, s, once, later, st, st.at, (end + 1) as nat, next);
            assert(mine == from(part, sep, rest, s, once, true, place(next, st)));
        } else {
            assert(!(x.at < s.len() && taken(sep, s[x.at as int])));
            assert(sepa(x) =~= Seq::empty());
            assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
            assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
            assert(mine =~= Seq::empty());
        }
        if exists|i: int| 0 <= i < others.len() && (#[trigger] others[i]).at == end {
            let i = choose|i: int| 0 <= i < others.len() && (#[trigger] others[i]).at == end;
            assert(found[i + 1] == others[i]);
        }
        if exists|i: int| 0 <= i < found.len() && (#[trigger] found[i]).at == end {
            let i = choose|i: int| 0 <= i < found.len() && (#[trigger] found[i]).at == end;
            if i > 0 {
                assert(others[i - 1] == found[i]);
            }
        }
        assert(x.at == end ==> found[0].at == end);
        if mine.len() == 0 {
            assert(on =~= theirs);
        } else {
            assert(on[0] == mine[0]);
        }
    }
}

/// One token: what is behind it if that finds anything, or else the rest at it.
pub proof fn lemma_token(
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
    end: nat,
)
    requires
        st.at < end <= s.len(),
        dead(part, sep, rest, s, st),
        stops(part, sep, s, st, end),
        end < run_end(s, end, sep) ==> reaches(part, s, st, end),
    ensures
        ({
            let next = run_end(s, end, sep);
            let behind = first(from(part, sep, rest, s, once, true, place(next, st)));
            first(from(part, sep, rest, s, once, later, st)) == if end < next && behind is Some {
                behind
            } else {
                first(outcomes(rest, s, st))
            }
        }),
{
    let all = body(part, sep, once);
    let go = and_go_on(all, s, 0, None, false, once, later, st.at);
    let then = and_then(rest, s);
    let found = outcomes(part, s, st);
    let on = each(outcomes(all, s, st), go);
    assert(outcomes(all, s, st) == each(found, and_then(many(sep, 1, once), s)));
    assert(passes(all, s, 0, None, false, once, later, st) == on + seq![st]);
    lemma_each_joined(on, seq![st], then);
    lemma_each_head(seq![st], then);
    assert(seq![st].skip(1) =~= Seq::empty());
    assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    assert(each(seq![st], then) =~= then(st));
    assert(then(st) == outcomes(rest, s, st));
    lemma_behind_part(part, sep, rest, s, once, later, st, end, found);
    let ahead = each(on, then);
    assert(from(part, sep, rest, s, once, later, st) == ahead + then(st));
    if ahead.len() == 0 {
        assert(ahead + then(st) =~= then(st));
    } else {
        assert((ahead + then(st))[0] == ahead[0]);
    }
}

/// The rest at the last of some tokens where it matches, from one of them on.
pub open spec fn picked_at(
    tokens: Seq<(nat, nat)>,
    rest: Tree,
    s: Text,
    st: State,
    i: int,
) -> Option<State>
    decreases tokens.len() - i,
{
    if !(0 <= i < tokens.len()) {
        None
    } else {
        match picked_at(tokens, rest, s, st, i + 1) {
            Some(x) => Some(x),
            None => first(outcomes(rest, s, place(tokens[i].0, st))),
        }
    }
}

/// Whether a text is these tokens, apart by separators, as `part` takes them.
pub open spec fn tokens_of(
    tokens: Seq<(nat, nat)>,
    part: Tree,
    sep: Class,
    s: Text,
    st: State,
) -> bool {
    forall|i: int|
        0 <= i < tokens.len() ==> {
            let (start, end) = #[trigger] tokens[i];
            let next = run_end(s, end, sep);
            &&& start < end <= s.len()
            &&& stops(part, sep, s, place(start, st), end)
            &&& end < next ==> reaches(part, s, place(start, st), end)
            &&& if i + 1 < tokens.len() {
                end < next && tokens[i + 1].0 == next
            } else {
                next == s.len()
            }
        }
}

/// The expression finds what follows the key at the last token where it does.
pub proof fn lemma_last(
    tokens: Seq<(nat, nat)>,
    part: Tree,
    sep: Class,
    rest: Tree,
    s: Text,
    once: bool,
    later: bool,
    st: State,
    i: int,
)
    requires
        tokens_of(tokens, part, sep, s, st),
        dead(part, sep, rest, s, st),
        0 <= i < tokens.len(),
    ensures
        first(from(part, sep, rest, s, once, later, place(tokens[i].0, st))) == picked_at(
            tokens,
            rest,
            s,
            st,
            i,
        ),
    decreases tokens.len() - i,
{
    let (start, end) = tokens[i];
    let here = place(start, st);
    let next = run_end(s, end, sep);
    assert(dead(part, sep, rest, s, here)) by {
        assert forall|q: nat|
            q <= s.len() && (q == s.len() || taken(sep, s[q as int])) implies #[trigger] outcomes(
            part,
            s,
            place(q, here),
        ).len() == 0 && outcomes(rest, s, place(q, here)).len() == 0 by {
            assert(place(q, here) == place(q, st));
            assert(outcomes(part, s, place(q, st)).len() == 0);
        }
    }
    lemma_token(part, sep, rest, s, once, later, here, end);
    assert(place(next, here) == place(next, st));
    if i + 1 < tokens.len() {
        lemma_last(tokens, part, sep, rest, s, once, true, st, i + 1);
    } else {
        assert(next == s.len());
        lemma_dead(part, sep, rest, s, once, true, st, next);
        let whole = from(part, sep, rest, s, once, true, place(next, st));
        let one = seq![place(next, st)];
        lemma_each_head(one, and_then(rest, s));
        assert(one.skip(1) =~= Seq::empty());
        assert(each(Seq::<State>::empty(), and_then(rest, s)) =~= Seq::empty());
        assert(whole =~= Seq::empty());
        assert(picked_at(tokens, rest, s, st, i + 1) is None);
    }
}

} // verus!
