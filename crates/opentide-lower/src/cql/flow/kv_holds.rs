//! The test by which `kvParse()` takes a text (`strings.rs`, `Pairs::new` with the
//! defaults) holds of every text that
//! [`super::super::stages::parsed::kv_read`] reads
//! ([`lemma_holds`]): `read_perl` reads [`pattern`] into a tree that has an outcome on
//! the text.
//!
//! That the module builds this text is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Place, State, Tree, and_go_on, and_then, behind_pass, captures, each, is_place, outcomes,
    passes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Kept, Met, Quoted, agreed, alternatives, alternatives_is, at, keeping, read_perl,
    row as read_row, row_is, unquoted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{kv_plain, kv_read};
#[cfg(verus_keep_ghost)]
use super::kv_classes::{lemma_fits, more_classes, value_classes};
#[cfg(verus_keep_ghost)]
use super::kv_found::{chain, good, lemma_tokens, tokens};
#[cfg(verus_keep_ghost)]
use super::kv_lean::lemma_lean;
#[cfg(verus_keep_ghost)]
use super::kv_part::{lemma_pair, lemma_word, part as meant_part};
#[cfg(verus_keep_ghost)]
use super::kv_reads::{
    class_text, exactly, fl, has_at, jv, lemma_alternative, lemma_at, lemma_class, lemma_cut,
    lemma_end, lemma_last_alternative, lemma_place, lemma_plain_group, lemma_repeat, lemma_step,
    lemma_unrepeated, repetition,
};
#[cfg(verus_keep_ghost)]
use super::kv_regex::{
    down, lemma_down_first, lemma_greedy, lemma_run_end, lemma_some, many, run_end, taken,
};
#[cfg(verus_keep_ghost)]
use super::kv_text::{
    either, given_flags, known, lemma_classes_marked, lemma_front, lemma_join, lemma_kept,
    lemma_known_either, lemma_known_leaf, lemma_known_part, lemma_known_repeat, lemma_known_row,
    lemma_known_single, lemma_part_marked, lemma_part_part, lemma_same_classes, lemma_same_part,
    lemma_sound, lemma_unquoted, marked, nothing_met, one_of, part_text, part_tree, row, single,
    space_ms,
};

verus! {

/// `(?:part(?:[\s,]+|$))`.
pub open spec fn body_text() -> Text {
    seq!['(', '?', ':'] + (part_text() + (seq!['(', '?', ':'] + (class_text(false, space_ms()) + (
    seq!['+'] + (seq!['|'] + (seq!['$'] + (seq![')'] + seq![')'])))))))
}

/// `(?s)^[\s,]*(?:part(?:[\s,]+|$))*$`.
pub open spec fn pattern() -> Text {
    seq!['(', '?', 's', ')'] + (seq!['^'] + (class_text(false, space_ms()) + (seq!['*'] + (
    body_text() + (seq!['*'] + seq!['$'])))))
}

/// `[\s,]` at least `least` times: `[\s,]*` with 0, `[\s,]+` with 1.
pub open spec fn sep_tree(least: nat) -> Tree {
    repetition(one_of(space_ms(), false), least)
}

/// The `$` of the expression.
pub open spec fn end_tree() -> Tree {
    Tree::At(Place::LastLineEnd)
}

/// `(?:[\s,]+|$)`, what follows a part.
pub open spec fn after_part() -> Tree {
    either(single(sep_tree(1)), single(end_tree()))
}

/// `(?:part(?:[\s,]+|$))`, what the expression repeats.
pub open spec fn body_tree() -> Tree {
    row(part_tree(), single(after_part()))
}

/// What `read_perl` makes of [`pattern`].
pub open spec fn tree() -> Tree {
    row(
        Tree::At(Place::Start),
        row(sep_tree(0), row(repetition(body_tree(), 0), single(end_tree()))),
    )
}

proof fn lemma_body(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, body_text()),
    ensures
        opentide_semantics::perl::part(jv(), q, i, fl(), met) == Some(
            (body_tree(), i + body_text().len(), met),
        ),
        i + body_text().len() <= q.len(),
        at(q, i) == Some('('),
        !opentide_semantics::perl::starts_flags(q, i),
{
    hide(part_text);
    hide(class_text);
    hide(part_tree);
    lemma_sound(space_ms());
    let cs = class_text(false, space_ms());
    let t6 = seq![')'] + seq![')'];
    let t5 = seq!['$'] + t6;
    let t4 = seq!['|'] + t5;
    let t3 = seq!['+'] + t4;
    let t2 = cs + t3;
    let t1 = seq!['(', '?', ':'] + t2;
    let j = i + 3;
    let g = j + part_text().len();
    let c = g + 3;
    let plus = c + cs.len();
    let bar = plus + 1;
    let dollar = bar + 1;
    let close = dollar + 1;
    lemma_cut(q, i, seq!['(', '?', ':'], part_text() + t1);
    lemma_cut(q, j, part_text(), t1);
    lemma_cut(q, g, seq!['(', '?', ':'], t2);
    lemma_cut(q, c, cs, t3);
    lemma_cut(q, plus, seq!['+'], t4);
    lemma_cut(q, bar, seq!['|'], t5);
    lemma_cut(q, dollar, seq!['$'], t6);
    lemma_cut(q, close, seq![')'], seq![')']);
    lemma_at(q, plus, seq!['+'], 0);
    lemma_at(q, bar, seq!['|'], 0);
    lemma_at(q, close, seq![')'], 0);
    lemma_at(q, close + 1, seq![')'], 0);
    let spaces = one_of(space_ms(), false);
    // `$`.
    lemma_place(q, dollar, '$', met);
    lemma_unrepeated(q, close, end_tree());
    lemma_end(q, close, met, false);
    lemma_step(
        q,
        dollar,
        met,
        true,
        end_tree(),
        close,
        met,
        end_tree(),
        close,
        Tree::Empty,
        close,
        met,
    );
    lemma_last_alternative(q, dollar, met, single(end_tree()), close, met);
    // `[\s,]+`.
    lemma_class(q, c, false, space_ms(), met);
    lemma_repeat(q, plus, spaces, 1);
    lemma_end(q, bar, met, false);
    lemma_step(q, c, met, true, spaces, plus, met, sep_tree(1), bar, Tree::Empty, bar, met);
    lemma_alternative(q, c, met, single(sep_tree(1)), bar, met, single(end_tree()), close, met);
    lemma_plain_group(q, g, met, after_part(), close, met);
    // The part and what follows it.
    lemma_unrepeated(q, close + 1, after_part());
    lemma_end(q, close + 1, met, false);
    lemma_step(
        q,
        g,
        met,
        false,
        after_part(),
        close + 1,
        met,
        after_part(),
        close + 1,
        Tree::Empty,
        close + 1,
        met,
    );
    lemma_part_part(q, j, met);
    lemma_unrepeated(q, g, part_tree());
    lemma_step(
        q,
        j,
        met,
        true,
        part_tree(),
        g,
        met,
        part_tree(),
        g,
        single(after_part()),
        close + 1,
        met,
    );
    lemma_last_alternative(q, j, met, body_tree(), close + 1, met);
    lemma_plain_group(q, i, met, body_tree(), close + 1, met);
}

proof fn lemma_alternatives(q: Quoted)
    requires
        has_at(q, 0, pattern()),
        q.len() == pattern().len(),
    ensures
        alternatives(jv(), q, 0, given_flags(), nothing_met()) == Some(
            (tree(), q.len() as nat, nothing_met()),
        ),
{
    hide(body_text);
    hide(class_text);
    hide(body_tree);
    lemma_sound(space_ms());
    let met = nothing_met();
    let cs = class_text(false, space_ms());
    let t3 = seq!['*'] + seq!['$'];
    let t2 = body_text() + t3;
    let t1 = seq!['*'] + t2;
    let t0 = cs + t1;
    let c = 5nat;
    let star = c + cs.len();
    let b = star + 1;
    let again = b + body_text().len();
    let dollar = again + 1;
    let end = dollar + 1;
    lemma_cut(q, 0, seq!['(', '?', 's', ')'], seq!['^'] + t0);
    lemma_cut(q, 4, seq!['^'], t0);
    lemma_cut(q, c, cs, t1);
    lemma_cut(q, star, seq!['*'], t2);
    lemma_cut(q, b, body_text(), t3);
    lemma_cut(q, again, seq!['*'], seq!['$']);
    lemma_at(q, star, seq!['*'], 0);
    lemma_at(q, again, seq!['*'], 0);
    lemma_at(q, dollar, seq!['$'], 0);
    assert(end == q.len());
    lemma_place(q, dollar, '$', met);
    lemma_unrepeated(q, end, end_tree());
    lemma_end(q, end, met, false);
    lemma_step(q, dollar, met, false, end_tree(), end, met, end_tree(), end, Tree::Empty, end, met);
    lemma_body(q, b, met);
    lemma_repeat(q, again, body_tree(), 0);
    let r2 = row(repetition(body_tree(), 0), single(end_tree()));
    lemma_step(
        q,
        b,
        met,
        false,
        body_tree(),
        again,
        met,
        repetition(body_tree(), 0),
        dollar,
        single(end_tree()),
        end,
        met,
    );
    let spaces = one_of(space_ms(), false);
    lemma_class(q, c, false, space_ms(), met);
    assert(at(q, b) == Some('(')) by {
        reveal(has_at);
        reveal(body_text);
        assert(body_text()[0] == '(');
    }
    lemma_repeat(q, star, spaces, 0);
    lemma_step(q, c, met, false, spaces, star, met, sep_tree(0), b, r2, end, met);
    let r1 = row(sep_tree(0), r2);
    let start = Tree::At(Place::Start);
    lemma_place(q, 4, '^', met);
    assert(at(q, c) == Some('[')) by {
        lemma_class(q, c, false, space_ms(), met);
    }
    lemma_unrepeated(q, c, start);
    lemma_step(q, 4, met, true, start, c, met, start, c, r1, end, met);
    let w = seq!['(', '?', 's', ')'];
    lemma_at(q, 0, w, 0);
    lemma_at(q, 0, w, 1);
    lemma_at(q, 0, w, 2);
    lemma_at(q, 0, w, 3);
    reveal_with_fuel(opentide_semantics::perl::flags, 3);
    row_is(jv(), q, 0, given_flags(), met, true);
    alternatives_is(jv(), q, 0, given_flags(), met);
}

proof fn lemma_pattern_marked()
    ensures
        marked(pattern()),
{
    hide(part_text);
    hide(class_text);
    lemma_classes_marked();
    lemma_part_marked();
    let cs = class_text(false, space_ms());
    let t6 = seq![')'] + seq![')'];
    lemma_front(')', seq![')']);
    let t5 = seq!['$'] + t6;
    lemma_front('$', t6);
    let t4 = seq!['|'] + t5;
    lemma_front('|', t5);
    let t3 = seq!['+'] + t4;
    lemma_front('+', t4);
    let t2 = cs + t3;
    lemma_join(cs, t3);
    let t1 = seq!['(', '?', ':'] + t2;
    lemma_join(seq!['(', '?', ':'], t2);
    lemma_join(part_text(), t1);
    lemma_join(seq!['(', '?', ':'], part_text() + t1);
    let s3 = seq!['*'] + seq!['$'];
    lemma_front('*', seq!['$']);
    let s2 = body_text() + s3;
    lemma_join(body_text(), s3);
    let s1 = seq!['*'] + s2;
    lemma_front('*', s2);
    let s0 = cs + s1;
    lemma_join(cs, s1);
    lemma_front('^', s0);
    lemma_join(seq!['(', '?', 's', ')'], seq!['^'] + s0);
}

/// One of some states.
pub open spec fn among_them(of: Seq<State>, x: State) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == x
}

proof fn lemma_in_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>, x: State, y: State)
    requires
        among_them(of, x),
        among_them(then(x), y),
    ensures
        among_them(each(of, then), y),
    decreases of.len(),
{
    let i = choose|i: int| 0 <= i < of.len() && #[trigger] of[i] == x;
    let all = each(of, then);
    let head = then(of[0]);
    let tail = each(of.skip(1), then);
    assert(all == head + tail);
    if i == 0 {
        let j = choose|j: int| 0 <= j < then(x).len() && #[trigger] then(x)[j] == y;
        assert(all[j] == y);
    } else {
        assert(of.skip(1)[i - 1] == x);
        lemma_in_each(of.skip(1), then, x, y);
        let j = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j] == y;
        assert(all[head.len() + j] == y);
    }
}

proof fn lemma_either_side(a: Seq<State>, b: Seq<State>, x: State)
    requires
        among_them(a, x) || among_them(b, x),
    ensures
        among_them(a + b, x),
{
    if among_them(a, x) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == x;
        assert((a + b)[i] == x);
    } else {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == x;
        assert((a + b)[a.len() + i] == x);
    }
}

/// A row of one tree leads where the tree leads.
proof fn lemma_through(a: Tree, s: Text, st: State, x: State)
    requires
        among_them(outcomes(a, s, st), x),
    ensures
        among_them(outcomes(single(a), s, st), x),
{
    let then = and_then(Tree::Empty, s);
    assert(then(x) == outcomes(Tree::Empty, s, x));
    assert(then(x)[0] == x);
    lemma_in_each(outcomes(a, s, st), then, x, x);
}

proof fn lemma_in_row(a: Tree, b: Tree, s: Text, st: State, x: State, y: State)
    requires
        among_them(outcomes(a, s, st), x),
        among_them(outcomes(b, s, x), y),
    ensures
        among_them(outcomes(row(a, b), s, st), y),
{
    let then = and_then(b, s);
    assert(then(x) == outcomes(b, s, x));
    lemma_in_each(outcomes(a, s, st), then, x, y);
}

/// The repetition of the parts from a place.
pub open spec fn on_from(s: Text, later: bool, st: State) -> Seq<State> {
    passes(body_tree(), s, 0, None, false, false, later, st)
}

/// A repetition can stop where it is.
proof fn lemma_stop(s: Text, later: bool, st: State)
    ensures
        among_them(on_from(s, later, st), st),
{
    let found = outcomes(body_tree(), s, st);
    let go = and_go_on(body_tree(), s, 0, None, false, false, later, st.at);
    let on = each(found, go);
    assert(on_from(s, later, st) == on + seq![st]);
    assert(seq![st][0] == st);
    lemma_either_side(on, seq![st], st);
}

/// One more pass.
proof fn lemma_pass(s: Text, later: bool, st: State, z: State, y: State)
    requires
        among_them(outcomes(body_tree(), s, st), z),
        st.at < z.at <= s.len(),
        among_them(on_from(s, true, z), y),
    ensures
        among_them(on_from(s, later, st), y),
{
    let go = and_go_on(body_tree(), s, 0, None, false, false, later, st.at);
    assert(go(z) == behind_pass(body_tree(), s, 0, None, false, false, later, st.at, z));
    assert(go(z) == on_from(s, true, z));
    lemma_in_each(outcomes(body_tree(), s, st), go, z, y);
    let on = each(outcomes(body_tree(), s, st), go);
    assert(on_from(s, later, st) == on + seq![st]);
    lemma_either_side(on, seq![st], y);
}

proof fn lemma_part_reaches(s: Text, x: State, end: nat)
    requires
        super::kv_repeat::stops(
            meant_part(value_classes(), more_classes(), false),
            value_classes().ends,
            s,
            x,
            end,
        ),
        super::kv_repeat::reaches(meant_part(value_classes(), more_classes(), false), s, x, end),
    ensures
        among_them(outcomes(part_tree(), s, x), State { at: end, groups: x.groups }),
{
    let meant = meant_part(value_classes(), more_classes(), false);
    lemma_same_part();
    lemma_lean(part_tree(), s, x);
    lemma_lean(meant, s, x);
    let found = outcomes(meant, s, x);
    let i = choose|i: int| 0 <= i < found.len() && (#[trigger] found[i]).at == end;
    assert(found[i].groups == x.groups);
    assert(found[i] == (State { at: end, groups: x.groups }));
}

/// What follows a part leads over the separators behind it, or stops at the text's end.
proof fn lemma_after_part(s: Text, p: State, next: nat)
    requires
        p.at <= s.len(),
        next == run_end(s, p.at, value_classes().ends),
        p.at < next || (p.at == next && next == s.len()),
    ensures
        among_them(outcomes(single(after_part()), s, p), State { at: next, groups: p.groups }),
{
    let k = value_classes();
    let stop = p.at;
    let z = State { at: next, groups: p.groups };
    lemma_run_end(s, stop, k.ends);
    let seps = outcomes(single(sep_tree(1)), s, p);
    let ended = outcomes(single(end_tree()), s, p);
    if stop < next {
        lemma_same_classes();
        assert(outcomes(sep_tree(1), s, p) == outcomes(many(k.ends, 1, false), s, p));
        assert(taken(k.ends, s[stop as int]));
        lemma_some(k.ends, s, false, p);
        lemma_run_end(s, stop + 1, k.ends);
        assert(run_end(s, stop + 1, k.ends) == next);
        lemma_down_first(p.groups, stop + 1, next);
        assert(down(p.groups, stop + 1, next)[0] == z);
        lemma_through(sep_tree(1), s, p, z);
    } else {
        reveal(is_place);
        assert(outcomes(end_tree(), s, p) =~= seq![p]);
        assert(seq![p][0] == p);
        lemma_through(end_tree(), s, p, z);
    }
    lemma_either_side(seps, ended, z);
    assert(outcomes(after_part(), s, p) == seps + ended);
    lemma_through(after_part(), s, p, z);
}

/// From a token's start, the repetition can reach the text's end.
proof fn lemma_to_end(s: Text, t: Seq<super::kv_found::Token>, i: int, later: bool, st: State)
    requires
        kv_plain(s),
        forall|k: int| 0 <= k < t.len() ==> good(s, #[trigger] t[k]),
        chain(s, value_classes().ends, t),
        0 <= i < t.len(),
    ensures
        among_them(
            on_from(s, later, State { at: t[i].start, groups: st.groups }),
            State { at: s.len(), groups: st.groups },
        ),
    decreases t.len() - i,
{
    hide(part_tree);
    hide(after_part);
    let k = value_classes();
    let m = more_classes();
    lemma_fits();
    let token = t[i];
    assert(good(s, token));
    let x = State { at: token.start, groups: st.groups };
    let stop = token.end;
    if token.pair {
        lemma_pair(k, m, false, s, x, token.key_end, stop);
    } else {
        lemma_word(k, m, false, s, x, stop);
    }
    assert(token.start < stop <= s.len());
    lemma_part_reaches(s, x, stop);
    let p = State { at: stop, groups: st.groups };
    let next = run_end(s, stop, k.ends);
    lemma_run_end(s, stop, k.ends);
    let z = State { at: next, groups: st.groups };
    let last = State { at: s.len(), groups: st.groups };
    if stop < next {
        assert(taken(k.ends, s[stop as int]));
    } else {
        assert(next == s.len()) by {
            if i + 1 < t.len() {
                assert(t[i].end < next);
            }
        }
    }
    lemma_after_part(s, p, next);
    lemma_in_row(part_tree(), single(after_part()), s, x, p, z);
    if i + 1 < t.len() {
        assert(t[i].end < next && t[i + 1].start == next);
        assert(good(s, t[i + 1]));
        lemma_to_end(s, t, i + 1, true, st);
    } else {
        assert(next == s.len());
        lemma_stop(s, true, z);
    }
    lemma_pass(s, later, x, z, last);
}

/// The tree has an outcome on every text that the meaning reads.
proof fn lemma_outcome(s: Text, st: State, pairs: Seq<(Text, Text)>)
    requires
        kv_plain(s),
        kv_read(s, '=') == Some(pairs),
        st.at == 0,
    ensures
        outcomes(tree(), s, st).len() > 0,
{
    hide(body_tree);
    hide(sep_tree);
    hide(end_tree);
    let k = value_classes();
    let m = more_classes();
    lemma_fits();
    lemma_same_classes();
    assert(s.skip(0) =~= s);
    lemma_tokens(k, m, s, 0, pairs);
    let t = tokens(s, 0);
    let first = run_end(s, 0, k.ends);
    lemma_run_end(s, 0, k.ends);
    let x = State { at: first, groups: st.groups };
    let last = State { at: s.len(), groups: st.groups };
    // The parts.
    if t.len() == 0 {
        lemma_stop(s, false, x);
    } else {
        assert(t[0].start == first);
        lemma_to_end(s, t, 0, false, st);
    }
    let parts = repetition(body_tree(), 0);
    assert(outcomes(parts, s, x) == on_from(s, false, x));
    reveal(is_place);
    reveal(end_tree);
    assert(outcomes(end_tree(), s, last) =~= seq![last]);
    assert(seq![last][0] == last);
    lemma_through(end_tree(), s, last, last);
    lemma_in_row(parts, single(end_tree()), s, x, last, last);
    lemma_led(s, st, row(parts, single(end_tree())), last);
}

/// `^` and the separators lead to what follows them.
proof fn lemma_led(s: Text, st: State, after: Tree, y: State)
    requires
        st.at == 0,
        among_them(
            outcomes(
                after,
                s,
                State { at: run_end(s, 0, value_classes().ends), groups: st.groups },
            ),
            y,
        ),
    ensures
        among_them(outcomes(row(Tree::At(Place::Start), row(sep_tree(0), after)), s, st), y),
{
    let k = value_classes();
    let first = run_end(s, 0, k.ends);
    let x = State { at: first, groups: st.groups };
    lemma_run_end(s, 0, k.ends);
    lemma_same_classes();
    let seps = sep_tree(0);
    assert(outcomes(seps, s, st) == outcomes(many(k.ends, 0, false), s, st));
    lemma_greedy(k.ends, s, false, false, st);
    assert(outcomes(many(k.ends, 0, false), s, st) == passes(
        super::kv_regex::one(k.ends),
        s,
        0,
        None,
        false,
        false,
        false,
        st,
    ));
    lemma_down_first(st.groups, 0, first);
    assert(down(st.groups, 0, first)[0] == x);
    lemma_in_row(seps, after, s, st, x, y);
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) =~= seq![st]);
    assert(seq![st][0] == st);
    lemma_in_row(Tree::At(Place::Start), row(seps, after), s, st, st, y);
}

proof fn lemma_agreed()
    ensures
        agreed(jv(), tree()),
        captures(tree()) == 0,
{
    hide(part_tree);
    let spaces = one_of(space_ms(), false);
    lemma_known_leaf(spaces);
    lemma_known_repeat(spaces, 1, 0);
    lemma_known_repeat(spaces, 1, 1);
    lemma_known_part();
    let last = end_tree();
    lemma_known_leaf(last);
    lemma_known_single(last, 0, 0);
    lemma_known_single(sep_tree(1), 0, 1);
    lemma_known_either(single(sep_tree(1)), single(last), 0, 1, 0, 0);
    lemma_known_single(after_part(), 0, 0);
    lemma_known_row(part_tree(), single(after_part()), 0, 1, 0, 0);
    lemma_known_repeat(body_tree(), 1, 0);
    assert(1nat * 0nat == 0nat);
    lemma_known_row(repetition(body_tree(), 0), single(last), 0, 0, 0, 0);
    let r2 = row(repetition(body_tree(), 0), single(last));
    assert(1nat * 0nat == 0nat);
    lemma_known_row(sep_tree(0), r2, 0, 0, 0, 0);
    lemma_known_leaf(Tree::At(Place::Start));
    lemma_known_row(Tree::At(Place::Start), row(sep_tree(0), r2), 0, 0, 0, 0);
}

/// A tree without a group with a number and without a reference.
pub open spec fn bare(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => bare(*a) && bare(*b),
        Tree::Repeat(a, _, _, _, _) => bare(*a),
        Tree::Group(number, a) => number is None && bare(*a),
        Tree::Atomic(a) | Tree::Ahead(a, _) | Tree::Behind(a, _, _, _) => bare(*a),
        Tree::Back(_, _) => false,
        _ => true,
    }
}

proof fn lemma_bare(of: Kept, names: Seq<(Text, nat)>, t: Tree)
    requires
        bare(t),
    ensures
        keeping(of, names, t) == t,
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => {
            lemma_bare(of, names, *a);
            lemma_bare(of, names, *b);
        },
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _) => {
            lemma_bare(of, names, *a);
        },
        _ => {},
    }
}

proof fn lemma_tree_bare()
    ensures
        bare(tree()),
{
    reveal_with_fuel(bare, 24);
}

/// `read_perl` reads the `text` test's expression, and it has an outcome on every text
/// that the meaning reads.
pub proof fn lemma_holds(seen: bool)
    ensures
        read_perl(jv(), pattern(), given_flags(), seen) matches Some(p) && (forall|
            s: Text,
            st: State,
        |
            kv_plain(s) && kv_read(s, '=') is Some && st.at == 0 ==> #[trigger] outcomes(
                p.tree,
                s,
                st,
            ).len() > 0),
{
    hide(pattern);
    hide(tree);
    let t = pattern();
    let q = t.map_values(|c: char| (c, false));
    lemma_pattern_marked();
    lemma_unquoted(t);
    assert(has_at(q, 0, pattern())) by {
        reveal(has_at);
    }
    lemma_alternatives(q);
    let met = nothing_met();
    lemma_tree_bare();
    lemma_bare(Kept::All, met.names, tree());
    lemma_bare(Kept::None, met.names, tree());
    lemma_agreed();
    assert forall|s: Text, st: State|
        kv_plain(s) && kv_read(s, '=') is Some && st.at == 0 implies #[trigger] outcomes(
        tree(),
        s,
        st,
    ).len() > 0 by {
        lemma_outcome(s, st, kv_read(s, '=')->0);
    }
}

} // verus!
