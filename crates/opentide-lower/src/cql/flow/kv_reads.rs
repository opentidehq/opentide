//! How `opentide_semantics::perl` reads the constructs of `kvParse()`'s expression,
//! in `java`: a class, a character, a group, a repetition and the step of a row. Each
//! lemma is said of a place in the pattern, so that the text around it is free.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{How, Named, Part, Place, Tree, among, narrowest, widest};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Met, Opened, Quoted, alternatives, alternatives_is, at, character, class, closing,
    doubtful_brace, enclosed, enclosed_is, item, letter_set, member, opened, opening, part,
    part_is, passed, piece, pieces, repeated, row, row_is, set, set_escape, sign, starts_flags,
    then_is,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::kv_classes::{blank, item as only};

verus! {

/// The flags behind `(?s)`.
pub open spec fn fl() -> Flags {
    Flags { case: Case::Exact, dot: true, lines: false, spaced: false, swapped: false }
}

/// The dialect in which the expression is read.
pub open spec fn jv() -> Dialect {
    Dialect::Java
}

/// A text stands at a place.
#[verifier::opaque]
pub open spec fn has_at(q: Quoted, i: nat, w: Text) -> bool {
    &&& i + w.len() <= q.len()
    &&& forall|k: int| 0 <= k < w.len() ==> q[i + k] == (#[trigger] w[k], false)
}

/// Where `a` and then `b` stand at a place, `a` stands there and `b` behind it.
pub proof fn lemma_cut(q: Quoted, i: nat, a: Text, b: Text)
    requires
        has_at(q, i, a + b),
    ensures
        has_at(q, i, a),
        has_at(q, i + a.len(), b),
{
    reveal(has_at);
    assert forall|k: int| 0 <= k < a.len() implies q[i + k] == (#[trigger] a[k], false) by {
        assert((a + b)[k] == a[k]);
    }
    assert forall|k: int| 0 <= k < b.len() implies q[i + a.len() + k] == (#[trigger]
        b[k],
        false,
    ) by {
        assert((a + b)[a.len() + k] == b[k]);
    }
}

/// The character at `k` of a text that stands at `i` is the pattern's at `i + k`, not quoted.
pub proof fn lemma_at(q: Quoted, i: nat, w: Text, k: nat)
    requires
        has_at(q, i, w),
        k < w.len(),
    ensures
        at(q, i + k) == Some(w[k as int]),
        i + k < q.len(),
        q[i + k as int] == (w[k as int], false),
{
    reveal(has_at);
    assert(q[i + k as int] == (w[k as int], false));
}

/// A character that may follow an item without repeating it.
pub open spec fn calm(c: char) -> bool {
    c != '*' && c != '+' && c != '?' && c != '{'
}

/// An item that no repetition sign follows is read as it is.
pub proof fn lemma_unrepeated(q: Quoted, k: nat, t: Tree)
    requires
        at(q, k) matches Some(c) ==> calm(c),
    ensures
        repeated(jv(), q, k, fl(), t) == Some((t, k)),
{
}

/// The tree of `t` repeated `least` or more times, greedy.
pub open spec fn repetition(t: Tree, least: nat) -> Tree {
    Tree::Repeat(Box::new(t), least, None, How::Greedy, false)
}

/// `*` and `+`.
pub proof fn lemma_repeat(q: Quoted, k: nat, t: Tree, least: nat)
    requires
        least <= 1,
        at(q, k) == Some(
            if least == 1 {
                '+'
            } else {
                '*'
            },
        ),
        at(q, k + 1) matches Some(c) ==> calm(c),
    ensures
        repeated(jv(), q, k, fl(), t) == Some((repetition(t, least), k + 1)),
{
}

/// At the pattern's end, a `|` or a `)`, the rest of a row is empty.
pub proof fn lemma_end(q: Quoted, i: nat, met: Met, first: bool)
    requires
        i >= q.len() || at(q, i) == Some('|') || at(q, i) == Some(')'),
    ensures
        row(jv(), q, i, fl(), met, first) == Some((Tree::Empty, i, fl(), met)),
{
    row_is(jv(), q, i, fl(), met, first);
}

/// An item, its repetition, and the rest of its row.
pub proof fn lemma_step(
    q: Quoted,
    i: nat,
    met: Met,
    first: bool,
    t: Tree,
    k: nat,
    met1: Met,
    t2: Tree,
    j: nat,
    rest: Tree,
    e: nat,
    met2: Met,
)
    requires
        i < q.len(),
        at(q, i) != Some('|'),
        at(q, i) != Some(')'),
        !starts_flags(q, i),
        part(jv(), q, i, fl(), met) == Some((t, k, met1)),
        i < k <= q.len(),
        repeated(jv(), q, k, fl(), t) == Some((t2, j)),
        k <= j <= q.len(),
        row(jv(), q, j, fl(), met1, false) == Some((rest, e, fl(), met2)),
    ensures
        row(jv(), q, i, fl(), met, first) == Some(
            (Tree::Row(Box::new(t2), Box::new(rest)), e, fl(), met2),
        ),
{
    row_is(jv(), q, i, fl(), met, first);
    then_is(jv(), q, k, fl(), met1, t);
}

/// A character that stands for itself.
pub open spec fn ordinary(c: char) -> bool {
    c != '(' && c != ')' && c != '|' && c != '[' && c != '\\' && c != '.' && c != '^' && c != '$'
        && calm(c)
}

/// The tree of the one character `c`, which stands for itself.
pub open spec fn exactly(c: char) -> Tree {
    Tree::One(seq![only(c)], false)
}

/// An ordinary character is read as itself.
pub proof fn lemma_char(q: Quoted, i: nat, c: char, met: Met)
    requires
        has_at(q, i, seq![c]),
        ordinary(c),
    ensures
        part(jv(), q, i, fl(), met) == Some((exactly(c), i + 1, met)),
        i < q.len(),
        at(q, i) == Some(c),
        !starts_flags(q, i),
{
    lemma_at(q, i, seq![c], 0);
    part_is(jv(), q, i, fl(), met);
}

/// `\_` and `\.` are read as `_` and `.`.
pub proof fn lemma_escaped(q: Quoted, i: nat, c: char, met: Met)
    requires
        has_at(q, i, seq!['\\', c]),
        c == '_' || c == '.',
    ensures
        part(jv(), q, i, fl(), met) == Some((exactly(c), i + 2, met)),
        i + 1 < q.len(),
        at(q, i) == Some('\\'),
        !starts_flags(q, i),
{
    lemma_at(q, i, seq!['\\', c], 0);
    lemma_at(q, i, seq!['\\', c], 1);
    part_is(jv(), q, i, fl(), met);
    reveal(among);
}

/// A member of a class: a character, or behind `\` one of a few.
pub open spec fn spell(m: (bool, char)) -> Text {
    if m.0 {
        seq!['\\', m.1]
    } else {
        seq![m.1]
    }
}

/// The text of a class's members, one behind the other.
pub open spec fn spelled(ms: Seq<(bool, char)>) -> Text
    decreases ms.len(),
{
    if ms.len() == 0 {
        Seq::empty()
    } else {
        spell(ms[0]) + spelled(ms.skip(1))
    }
}

/// The part of a class that a member stands for: `\s`, or its character.
pub open spec fn meant(m: (bool, char)) -> Part {
    if m.0 && m.1 == 's' {
        blank()
    } else {
        only(m.1)
    }
}

/// The parts of a class that its members stand for, in their order.
pub open spec fn members(ms: Seq<(bool, char)>) -> Seq<Part>
    decreases ms.len(),
{
    if ms.len() == 0 {
        Seq::empty()
    } else {
        seq![meant(ms[0])] + members(ms.skip(1))
    }
}

/// A member that the lemmas on classes can read: one of `\s \\ \[ \]`, or not special.
pub open spec fn sound(m: (bool, char)) -> bool {
    if m.0 {
        m.1 == 's' || m.1 == '\\' || m.1 == '[' || m.1 == ']'
    } else {
        m.1 != '-' && m.1 != '[' && m.1 != ']' && m.1 != '\\' && m.1 != '~' && m.1 != '^'
    }
}

/// Every member is [`sound`], and no bare `&` stands before another.
pub open spec fn all_sound(ms: Seq<(bool, char)>) -> bool
    decreases ms.len(),
{
    ms.len() == 0 || (sound(ms[0]) && (ms.len() > 1 && ms[0] == (false, '&') ==> ms[1] != (
        false,
        '&',
    )) && all_sound(ms.skip(1)))
}

proof fn lemma_member(q: Quoted, i: nat, m: (bool, char), next: char)
    requires
        has_at(q, i, spell(m)),
        at(q, i + spell(m).len()) == Some(next),
        sound(m),
        m == (false, '&') ==> next != '&',
        next != '-',
    ensures
        piece(jv(), q, i, fl()) == Some((meant(m), i + spell(m).len())),
{
    lemma_at(q, i, spell(m), 0);
    if m.0 {
        lemma_at(q, i, spell(m), 1);
        reveal(among);
        assert(set_escape(jv(), q, i + 1, fl()) == if m.1 == 's' {
            Some(Some((set(Named::SpacePerl, false), i + 2)))
        } else {
            Some(None::<(Part, nat)>)
        });
        if m.1 != 's' {
            assert(character(jv(), q, i + 1, true) == Some((m.1, i + 2)));
        }
    }
}

/// The members of a class, up to its `]`.
proof fn lemma_pieces(q: Quoted, i: nat, ms: Seq<(bool, char)>, first: bool)
    requires
        has_at(q, i, spelled(ms) + seq![']']),
        all_sound(ms),
        first ==> ms.len() > 0,
    ensures
        pieces(jv(), q, i, fl(), first) == Some((members(ms), false, i + spelled(ms).len() + 1)),
    decreases ms.len(),
{
    lemma_cut(q, i, spelled(ms), seq![']']);
    if ms.len() == 0 {
        lemma_at(q, i, seq![']'], 0);
    } else {
        let m = ms[0];
        let more = ms.skip(1);
        assert(spelled(ms) + seq![']'] =~= spell(m) + (spelled(more) + seq![']']));
        lemma_cut(q, i, spell(m), spelled(more) + seq![']']);
        let j = i + spell(m).len();
        let tail = spelled(more) + seq![']'];
        let next = tail[0];
        lemma_at(q, j, tail, 0);
        if more.len() > 0 {
            assert(more[0] == ms[1]);
            assert(all_sound(more));
            assert(sound(more[0]));
            assert(next == spell(more[0])[0]);
        } else {
            assert(next == ']');
        }
        lemma_member(q, i, m, next);
        lemma_pieces(q, j, more, false);
        lemma_at(q, i, spell(m), 0);
    }
}

/// The text of a class: `[…]`, or with `negated` `[^…]`.
pub open spec fn class_text(negated: bool, ms: Seq<(bool, char)>) -> Text {
    seq!['['] + if negated {
        seq!['^'] + (spelled(ms) + seq![']'])
    } else {
        spelled(ms) + seq![']']
    }
}

/// A class of sound members is read as one character of them, or with `^` of none.
pub proof fn lemma_class(q: Quoted, i: nat, negated: bool, ms: Seq<(bool, char)>, met: Met)
    requires
        has_at(q, i, class_text(negated, ms)),
        all_sound(ms),
        ms.len() > 0,
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (Tree::One(members(ms), negated), i + class_text(negated, ms).len(), met),
        ),
        i < q.len(),
        at(q, i) == Some('['),
        !starts_flags(q, i),
{
    let tail = spelled(ms) + seq![']'];
    let inner = if negated {
        seq!['^'] + tail
    } else {
        tail
    };
    lemma_cut(q, i, seq!['['], inner);
    lemma_at(q, i, seq!['['], 0);
    if negated {
        lemma_cut(q, i + 1, seq!['^'], tail);
        lemma_at(q, i + 1, seq!['^'], 0);
    }
    let start: nat = if negated {
        i + 2
    } else {
        i + 1
    };
    assert(has_at(q, start, tail));
    assert(sound(ms[0]));
    assert(tail[0] == spell(ms[0])[0]);
    lemma_at(q, start, tail, 0);
    lemma_pieces(q, start, ms, true);
    assert(class(jv(), q, i + 1, fl()) == Some(
        (Tree::One(members(ms), negated), start + spelled(ms).len() + 1),
    ));
    part_is(jv(), q, i, fl(), met);
}

/// `(?:…)`.
pub proof fn lemma_plain_group(q: Quoted, i: nat, met: Met, t: Tree, k: nat, met1: Met)
    requires
        has_at(q, i, seq!['(', '?', ':']),
        alternatives(jv(), q, i + 3, fl(), met) == Some((t, k, met1)),
        at(q, k) == Some(')'),
    ensures
        part(jv(), q, i, fl(), met) == Some((t, k + 1, met1)),
        i < q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let w = seq!['(', '?', ':'];
    lemma_at(q, i, w, 0);
    lemma_at(q, i, w, 1);
    lemma_at(q, i, w, 2);
    part_is(jv(), q, i, fl(), met);
    enclosed_is(jv(), q, i + 3, fl(), met);
}

/// What was met once one more group is opened.
pub open spec fn opened_one(met: Met) -> Met {
    Met { groups: met.groups + 1, ..met }
}

/// What was met once the group `number` is closed.
pub open spec fn closed_one(met: Met, number: nat) -> Met {
    Met { closed: met.closed.push(number), ..met }
}

/// What was met behind one more group.
pub open spec fn after(met: Met) -> Met {
    closed_one(opened_one(met), met.groups + 1)
}

/// `(…)`.
pub proof fn lemma_group(q: Quoted, i: nat, met: Met, t: Tree, k: nat, met1: Met)
    requires
        has_at(q, i, seq!['(']),
        at(q, i + 1) matches Some(c) && c != '?' && c != '*',
        alternatives(jv(), q, i + 1, fl(), opened_one(met)) == Some((t, k, met1)),
        at(q, k) == Some(')'),
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (
                Tree::Group(Some(met.groups + 1), Box::new(t)),
                k + 1,
                closed_one(met1, met.groups + 1),
            ),
        ),
        i < q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    lemma_at(q, i, seq!['('], 0);
    part_is(jv(), q, i, fl(), met);
    enclosed_is(jv(), q, i + 1, fl(), opened_one(met));
}

/// `(?=…)` is read as a look ahead at what it encloses.
pub proof fn lemma_ahead(q: Quoted, i: nat, met: Met, t: Tree, k: nat, met1: Met)
    requires
        has_at(q, i, seq!['(', '?', '=']),
        alternatives(jv(), q, i + 3, fl(), met) == Some((t, k, met1)),
        at(q, k) == Some(')'),
    ensures
        part(jv(), q, i, fl(), met) == Some((Tree::Ahead(Box::new(t), false), k + 1, met1)),
        i < q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let w = seq!['(', '?', '='];
    lemma_at(q, i, w, 0);
    lemma_at(q, i, w, 1);
    lemma_at(q, i, w, 2);
    part_is(jv(), q, i, fl(), met);
    enclosed_is(jv(), q, i + 3, fl(), met);
}

/// `(?<!…)` around what has one width is read as a negated look behind of that width.
pub proof fn lemma_behind(q: Quoted, i: nat, met: Met, t: Tree, k: nat, met1: Met, width: nat)
    requires
        has_at(q, i, seq!['(', '?', '<', '!']),
        alternatives(jv(), q, i + 4, fl(), met) == Some((t, k, met1)),
        at(q, k) == Some(')'),
        widest(t) == Some(width),
        narrowest(t) == width,
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (Tree::Behind(Box::new(t), true, width, width), k + 1, met1),
        ),
        i < q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let w = seq!['(', '?', '<', '!'];
    lemma_at(q, i, w, 0);
    lemma_at(q, i, w, 1);
    lemma_at(q, i, w, 2);
    lemma_at(q, i, w, 3);
    part_is(jv(), q, i, fl(), met);
    enclosed_is(jv(), q, i + 4, fl(), met);
}

/// `^` and `$`.
pub proof fn lemma_place(q: Quoted, i: nat, c: char, met: Met)
    requires
        has_at(q, i, seq![c]),
        c == '^' || c == '$',
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (
                Tree::At(
                    if c == '^' {
                        Place::Start
                    } else {
                        Place::LastLineEnd
                    },
                ),
                i + 1,
                met,
            ),
        ),
        i < q.len(),
        at(q, i) == Some(c),
        !starts_flags(q, i),
{
    lemma_at(q, i, seq![c], 0);
    part_is(jv(), q, i, fl(), met);
}

/// A row that is the last alternative.
pub proof fn lemma_last_alternative(q: Quoted, i: nat, met: Met, a: Tree, j: nat, met1: Met)
    requires
        row(jv(), q, i, fl(), met, true) == Some((a, j, fl(), met1)),
        at(q, j) != Some('|'),
    ensures
        alternatives(jv(), q, i, fl(), met) == Some((a, j, met1)),
{
    alternatives_is(jv(), q, i, fl(), met);
}

/// A row, `|` and the alternatives behind it are read as either of the two.
pub proof fn lemma_alternative(
    q: Quoted,
    i: nat,
    met: Met,
    a: Tree,
    j: nat,
    met1: Met,
    b: Tree,
    k: nat,
    met2: Met,
)
    requires
        row(jv(), q, i, fl(), met, true) == Some((a, j, fl(), met1)),
        at(q, j) == Some('|'),
        i <= j,
        alternatives(jv(), q, j + 1, fl(), met1) == Some((b, k, met2)),
    ensures
        alternatives(jv(), q, i, fl(), met) == Some(
            (Tree::Either(Box::new(a), Box::new(b)), k, met2),
        ),
{
    alternatives_is(jv(), q, i, fl(), met);
}

} // verus!
