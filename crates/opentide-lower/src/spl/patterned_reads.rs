//! `opentide-semantics` reads the text of a [`Pat`] into its tree ([`lemma_read`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Part, Tree};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Kept, Met, Pattern, Quoted, agreed, alternatives, alternatives_is, at, enclosed_is,
    keeping, part, part_is, passed, read_perl, row, row_is, starts_flags, then, then_is, unquoted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, read_pattern};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::patterned::{
    Item, Pat, Sign, ascii_digit, ascii_letter, groups, is_one, is_read, item_text, items_read,
    items_text, part_of, plain_member, sign_text, signed, spelled, tree, written,
};

verus! {

/// The flags of a pattern that has none.
pub open spec fn fl() -> Flags {
    Flags { case: Case::Exact, dot: false, lines: false, spaced: false, swapped: false }
}

/// The dialect in which the patterns are read.
pub open spec fn pc() -> Dialect {
    Dialect::Pcre
}

// ---- A text at a place
/// A text stands at a place.
#[verifier::opaque]
pub open spec fn has_at(q: Quoted, i: nat, w: Text) -> bool {
    &&& i + w.len() <= q.len()
    &&& forall|k: int| 0 <= k < w.len() ==> q[i + k] == (#[trigger] w[k], false)
}

/// Where `a` and then `b` stand at a place, `a` stands there and `b` behind it.
proof fn lemma_cut(q: Quoted, i: nat, a: Text, b: Text)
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

/// The character at `k` of a text that stands at `i` is the pattern's at `i + k`.
proof fn lemma_at(q: Quoted, i: nat, w: Text, k: nat)
    requires
        has_at(q, i, w),
        k < w.len(),
    ensures
        at(q, i + k) == Some(w[k as int]),
        i + k < q.len(),
{
    reveal(has_at);
    assert(q[i + k as int] == (w[k as int], false));
}

/// A text that stands at a place ends within the pattern.
proof fn lemma_within(q: Quoted, i: nat, w: Text)
    requires
        has_at(q, i, w),
    ensures
        i + w.len() <= q.len(),
{
    reveal(has_at);
}

// ---- Nothing is quoted
/// Every `\` stands before a character that is neither `Q` nor `E`.
spec fn marked(t: Text) -> bool {
    forall|i: int|
        0 <= i < t.len() && #[trigger] t[i] == '\\' ==> i + 1 < t.len() && t[i + 1] != 'Q' && t[i
            + 1] != 'E'
}

proof fn lemma_join(a: Text, b: Text)
    requires
        marked(a),
        marked(b),
    ensures
        marked(a + b),
{
    let t = a + b;
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == '\\' implies i + 1 < t.len() && t[i
        + 1] != 'Q' && t[i + 1] != 'E' by {
        if i < a.len() {
            assert(a[i] == '\\');
            assert(t[i + 1] == a[i + 1]);
        } else {
            assert(b[i - a.len()] == '\\');
            assert(t[i + 1] == b[i - a.len() + 1]);
        }
    }
}

proof fn lemma_unquoted(t: Text)
    requires
        marked(t),
    ensures
        unquoted(pc(), t, false) == Some(t.map_values(|c: char| (c, false))),
    decreases t.len(),
{
    let plain = |c: char| (c, false);
    if t.len() == 0 {
        assert(t.map_values(plain) =~= Seq::empty());
    } else {
        let two = t.len() > 1 && t[0] == '\\';
        let k: int = if two {
            2
        } else {
            1
        };
        if two {
            assert(t[1] != 'Q' && t[1] != 'E');
        }
        let rest = t.skip(k);
        assert forall|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == '\\' implies i + 1
            < rest.len() && rest[i + 1] != 'Q' && rest[i + 1] != 'E' by {
            assert(t[i + k] == '\\');
            assert(rest[i + 1] == t[i + k + 1]);
        }
        lemma_unquoted(rest);
        if two {
            assert(seq![(t[0], false), (t[1], false)] + rest.map_values(plain) =~= t.map_values(
                plain,
            ));
        } else {
            assert(t[0] != '\\') by {
                if t[0] == '\\' {
                    assert(t.len() > 1);
                }
            }
            assert(seq![(t[0], false)] + rest.map_values(plain) =~= t.map_values(plain));
        }
    }
}

// ---- The members of a class
/// A member of a class that is read as it is, `last` where none stands behind it.
spec fn fine(of: Item, last: bool) -> bool {
    match of {
        Item::One(c) => plain_member(c) || (c == '-' && last),
        Item::Range(low, high) => low <= high && (low == '\t' && high == '\r' || (ascii_digit(low)
            || ascii_letter(low)) && (ascii_digit(high) || ascii_letter(high))),
    }
}

spec fn all_fine(ms: Seq<Item>) -> bool {
    forall|i: int| 0 <= i < ms.len() ==> fine(#[trigger] ms[i], i == ms.len() - 1)
}

proof fn lemma_fine(ms: Seq<Item>)
    requires
        items_read(ms),
    ensures
        all_fine(ms),
{
    assert forall|i: int| 0 <= i < ms.len() implies fine(#[trigger] ms[i], i == ms.len() - 1) by {
        match ms[i] {
            Item::One(c) => {},
            Item::Range(low, high) => {},
        }
    }
}

proof fn lemma_fine_skip(ms: Seq<Item>)
    requires
        all_fine(ms),
        ms.len() > 0,
    ensures
        all_fine(ms.skip(1)),
{
    let more = ms.skip(1);
    assert forall|i: int| 0 <= i < more.len() implies fine(
        #[trigger] more[i],
        i == more.len() - 1,
    ) by {
        assert(more[i] == ms[i + 1]);
    }
}

/// The first character of a member.
proof fn lemma_item_head(of: Item, last: bool)
    requires
        fine(of, last),
    ensures
        item_text(of).len() > 0,
        item_text(of)[0] != '[',
        item_text(of)[0] != ']',
        item_text(of)[0] != '^',
        item_text(of)[0] == '-' ==> of == Item::One('-') && last,
        marked(item_text(of)),
{
}

proof fn lemma_items_marked(ms: Seq<Item>)
    requires
        all_fine(ms),
    ensures
        marked(items_text(ms)),
    decreases ms.len(),
{
    if ms.len() > 0 {
        assert(fine(ms[0], 0 == ms.len() - 1));
        lemma_item_head(ms[0], ms.len() == 1);
        lemma_fine_skip(ms);
        lemma_items_marked(ms.skip(1));
        lemma_join(item_text(ms[0]), items_text(ms.skip(1)));
    }
}

/// One character of a class, as it is written.
#[verifier::spinoff_prover]
proof fn lemma_single(q: Quoted, i: nat, c: char)
    requires
        has_at(q, i, spelled(c)),
        plain_member(c) || c == '-' || c == '\t' || c == '\r',
    ensures
        opentide_semantics::perl::member(pc(), q, i, fl()) == Some(
            (opentide_semantics::perl::Member::Is(c), i + spelled(c).len()),
        ),
{
    lemma_at(q, i, spelled(c), 0);
    if c == '\t' || c == '\r' {
        lemma_at(q, i, spelled(c), 1);
        assert(opentide_semantics::perl::set_escape(pc(), q, i + 1, fl()) == Some(
            None::<(Part, nat)>,
        ));
        assert(opentide_semantics::perl::character(pc(), q, i + 1, true) == Some((c, i + 2)));
    }
}

/// A member of a class is read as its part.
#[verifier::spinoff_prover]
proof fn lemma_member(q: Quoted, i: nat, of: Item, last: bool)
    requires
        has_at(q, i, item_text(of)),
        fine(of, last),
        of is One ==> (at(q, i + item_text(of).len()) == Some('-') ==> at(
            q,
            i + item_text(of).len() + 1,
        ) == Some(']')),
    ensures
        opentide_semantics::perl::piece(pc(), q, i, fl()) == Some(
            (part_of(of), i + item_text(of).len()),
        ),
{
    match of {
        Item::One(c) => {
            lemma_single(q, i, c);
        },
        Item::Range(low, high) => {
            lemma_range(q, i, low, high);
        },
    }
}

/// A range is read as its part.
#[verifier::spinoff_prover]
proof fn lemma_range(q: Quoted, i: nat, low: char, high: char)
    requires
        has_at(q, i, item_text(Item::Range(low, high))),
        fine(Item::Range(low, high), false),
    ensures
        opentide_semantics::perl::piece(pc(), q, i, fl()) == Some(
            (part_of(Item::Range(low, high)), i + item_text(Item::Range(low, high)).len()),
        ),
{
    let dash = seq!['-'];
    lemma_cut(q, i, spelled(low) + dash, spelled(high));
    lemma_cut(q, i, spelled(low), dash);
    lemma_single(q, i, low);
    let j = i + spelled(low).len();
    lemma_at(q, j, dash, 0);
    lemma_single(q, j + 1, high);
    lemma_at(q, j + 1, spelled(high), 0);
}

/// The members of a class, up to its `]`.
#[verifier::spinoff_prover]
proof fn lemma_pieces(q: Quoted, i: nat, ms: Seq<Item>, first: bool)
    requires
        has_at(q, i, items_text(ms) + seq![']']),
        all_fine(ms),
        first ==> ms.len() > 0,
    ensures
        opentide_semantics::perl::pieces(pc(), q, i, fl(), first) == Some(
            (ms.map_values(|m: Item| part_of(m)), false, i + items_text(ms).len() + 1),
        ),
    decreases ms.len(),
{
    let f = |m: Item| part_of(m);
    let close = seq![']'];
    lemma_cut(q, i, items_text(ms), close);
    if ms.len() == 0 {
        lemma_at(q, i, close, 0);
        assert(ms.map_values(f) =~= Seq::empty());
    } else {
        let m = ms[0];
        let more = ms.skip(1);
        let last = ms.len() == 1;
        assert(fine(ms[0], 0 == ms.len() - 1));
        lemma_item_head(m, last);
        lemma_fine_skip(ms);
        let tail = items_text(more) + close;
        assert(items_text(ms) + close =~= item_text(m) + tail);
        lemma_cut(q, i, item_text(m), tail);
        let j = i + item_text(m).len();
        lemma_at(q, j, tail, 0);
        lemma_at(q, i, item_text(m), 0);
        if more.len() > 0 {
            assert(fine(more[0], 0 == more.len() - 1));
            lemma_item_head(more[0], more.len() == 1);
            assert(tail[0] == item_text(more[0])[0]);
            if tail[0] == '-' {
                assert(more.skip(1) =~= Seq::empty());
                assert(items_text(more.skip(1)) =~= Seq::<char>::empty());
                assert(item_text(more[0]) =~= seq!['-']);
                assert(tail =~= seq!['-', ']']);
                lemma_at(q, j, tail, 1);
            }
        } else {
            assert(tail[0] == ']');
        }
        if m == Item::One('-') {
            assert(more.len() == 0);
            assert(item_text(m) =~= seq!['-']);
            lemma_at(q, j, tail, 0);
        }
        lemma_member(q, i, m, last);
        lemma_pieces(q, j, more, false);
        assert(seq![part_of(m)] + more.map_values(f) =~= ms.map_values(f));
    }
}

/// `[…]` and `[^…]`.
#[verifier::spinoff_prover]
proof fn lemma_class(q: Quoted, i: nat, negated: bool, ms: Seq<Item>, met: Met)
    requires
        has_at(q, i, written(Pat::Class(negated, ms))),
        items_read(ms),
    ensures
        part(pc(), q, i, fl(), met) == Some(
            (
                Tree::One(ms.map_values(|m: Item| part_of(m)), negated),
                i + written(Pat::Class(negated, ms)).len(),
                met,
            ),
        ),
        at(q, i) == Some('['),
        i < q.len(),
        !starts_flags(q, i),
{
    lemma_fine(ms);
    let open = seq!['['];
    let close = seq![']'];
    let tail = items_text(ms) + close;
    let inner = if negated {
        seq!['^'] + tail
    } else {
        tail
    };
    assert(written(Pat::Class(negated, ms)) =~= open + inner);
    lemma_cut(q, i, open, inner);
    lemma_at(q, i, open, 0);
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
    assert(fine(ms[0], 0 == ms.len() - 1));
    lemma_item_head(ms[0], ms.len() == 1);
    assert(tail[0] == item_text(ms[0])[0]);
    lemma_at(q, start, tail, 0);
    lemma_pieces(q, start, ms, true);
    assert(opentide_semantics::perl::class(pc(), q, i + 1, fl()) == Some(
        (
            Tree::One(ms.map_values(|m: Item| part_of(m)), negated),
            start + items_text(ms).len() + 1,
        ),
    ));
    part_is(pc(), q, i, fl(), met);
}

// ---- The written pattern
/// A character that may follow an item without repeating it, and closes no group.
spec fn calm(c: char) -> bool {
    c != '*' && c != '+' && c != '?' && c != '{' && c != ')'
}

/// The first character of a pattern.
proof fn lemma_head(p: Pat, level: nat)
    requires
        is_read(p, level),
    ensures
        !(p is Nothing) && !(p is Either) ==> written(p).len() > 0 && written(p)[0] != '|',
        written(p).len() > 0 ==> calm(written(p)[0]),
    decreases p,
{
    match p {
        Pat::Then(a, sign, b) => {
            assert(is_read(*a, 0));
            assert(!(*a is Nothing) && !(*a is Either));
            lemma_head(*a, 0);
            assert(written(p)[0] == written(*a)[0]);
        },
        Pat::Either(a, b) => {
            assert(is_read(*a, 1));
            assert(!(*a is Either));
            lemma_head(*a, 1);
            if *a is Nothing {
                assert(written(*a) =~= Seq::<char>::empty());
                assert(written(p)[0] == '|');
            } else {
                assert(written(p)[0] == written(*a)[0]);
            }
        },
        Pat::Class(negated, items) => {
            assert(written(p)[0] == '[');
        },
        Pat::Plain(a) => {
            assert(written(p)[0] == '(');
        },
        Pat::Held(a) => {
            assert(written(p)[0] == '(');
        },
        _ => {},
    }
}

proof fn lemma_marked(p: Pat, level: nat)
    requires
        is_read(p, level),
    ensures
        marked(written(p)),
    decreases p,
{
    match p {
        Pat::Class(negated, items) => {
            lemma_fine(items);
            lemma_items_marked(items);
            let open = if negated {
                seq!['[', '^']
            } else {
                seq!['[']
            };
            lemma_join(open, items_text(items));
            lemma_join(open + items_text(items), seq![']']);
        },
        Pat::Plain(a) => {
            lemma_marked(*a, 2);
            lemma_join(seq!['(', '?', ':'], written(*a));
            lemma_join(seq!['(', '?', ':'] + written(*a), seq![')']);
        },
        Pat::Held(a) => {
            lemma_marked(*a, 2);
            lemma_join(seq!['('], written(*a));
            lemma_join(seq!['('] + written(*a), seq![')']);
        },
        Pat::Then(a, sign, b) => {
            lemma_marked(*a, 0);
            lemma_marked(*b, 1);
            lemma_join(written(*a), sign_text(sign));
            lemma_join(written(*a) + sign_text(sign), written(*b));
        },
        Pat::Either(a, b) => {
            lemma_marked(*a, 1);
            lemma_marked(*b, 2);
            lemma_join(written(*a), seq!['|']);
            lemma_join(written(*a) + seq!['|'], written(*b));
        },
        _ => {},
    }
}

// ---- As it is read
/// What was met behind `n` more groups, in a pattern that names none and refers to none.
spec fn grown(before: Met, after: Met, n: nat) -> bool {
    after.groups == before.groups + n && after.names == before.names && after.refers
        == before.refers
}

/// Where a row may end.
spec fn ends(q: Quoted, e: nat) -> bool {
    e >= q.len() || at(q, e) == Some('|') || at(q, e) == Some(')')
}

/// What takes one character, `^` and `\z`.
#[verifier::spinoff_prover]
proof fn lemma_leaf(p: Pat, q: Quoted, i: nat, met: Met)
    requires
        is_read(p, 0),
        p is Start || p is End || p is One || p is Escaped || p is Digit,
        has_at(q, i, written(p)),
    ensures
        part(pc(), q, i, fl(), met) == Some(
            (tree(p, met.groups, true), i + written(p).len(), met),
        ),
        i < q.len(),
        at(q, i) != Some('|'),
        at(q, i) != Some(')'),
        !starts_flags(q, i),
{
    lemma_at(q, i, written(p), 0);
    if p is End || p is Escaped || p is Digit {
        lemma_at(q, i, written(p), 1);
    }
    part_is(pc(), q, i, fl(), met);
    match p {
        Pat::Escaped(c) => {
            reveal(opentide_semantics::pattern::among);
            assert(c == '.');
            assert(opentide_semantics::perl::set_escape(pc(), q, i + 1, fl()) == Some(
                None::<(Part, nat)>,
            ));
            assert(opentide_semantics::perl::character(pc(), q, i + 1, false) == Some((c, i + 2)));
        },
        _ => {},
    }
}

/// An item is read into its tree.
#[verifier::spinoff_prover]
proof fn lemma_item(p: Pat, q: Quoted, i: nat, met: Met)
    requires
        is_read(p, 0),
        has_at(q, i, written(p)),
    ensures
        part(pc(), q, i, fl(), met) matches Some(r) && r.0 == tree(p, met.groups, true) && r.1 == i
            + written(p).len() && grown(met, r.2, groups(p)),
        written(p).len() > 0,
        i < q.len(),
        at(q, i) != Some('|'),
        at(q, i) != Some(')'),
        !starts_flags(q, i),
    decreases p, 0nat,
{
    lemma_head(p, 0);
    match p {
        Pat::Class(negated, items) => {
            lemma_class(q, i, negated, items, met);
        },
        Pat::Plain(a) => {
            let open = seq!['(', '?', ':'];
            let close = seq![')'];
            lemma_cut(q, i, open + written(*a), close);
            lemma_cut(q, i, open, written(*a));
            lemma_at(q, i, open, 0);
            lemma_at(q, i, open, 1);
            lemma_at(q, i, open, 2);
            let k = i + 3 + written(*a).len();
            lemma_at(q, k, close, 0);
            lemma_alt(*a, q, i + 3, met);
            part_is(pc(), q, i, fl(), met);
            enclosed_is(pc(), q, i + 3, fl(), met);
        },
        Pat::Held(a) => {
            let open = seq!['('];
            let close = seq![')'];
            lemma_cut(q, i, open + written(*a), close);
            lemma_cut(q, i, open, written(*a));
            lemma_at(q, i, open, 0);
            let k = i + 1 + written(*a).len();
            lemma_at(q, k, close, 0);
            lemma_head(*a, 2);
            if written(*a).len() > 0 {
                lemma_at(q, i + 1, written(*a), 0);
            }
            let within = Met { groups: met.groups + 1, ..met };
            lemma_alt(*a, q, i + 1, within);
            part_is(pc(), q, i, fl(), met);
            enclosed_is(pc(), q, i + 1, fl(), within);
        },
        _ => {
            lemma_leaf(p, q, i, met);
        },
    }
}

/// A row is read into its tree.
#[verifier::spinoff_prover]
proof fn lemma_row(p: Pat, q: Quoted, i: nat, met: Met, first: bool)
    requires
        is_read(p, 1),
        has_at(q, i, written(p)),
        ends(q, i + written(p).len()),
    ensures
        row(pc(), q, i, fl(), met, first) matches Some(r) && r.0 == tree(p, met.groups, true) && r.1
            == i + written(p).len() && r.2 == fl() && grown(met, r.3, groups(p)),
    decreases p, 1nat,
{
    row_is(pc(), q, i, fl(), met, first);
    match p {
        Pat::Then(a, sign, b) => {
            let wa = written(*a);
            let ws = sign_text(sign);
            let wb = written(*b);
            lemma_cut(q, i, wa + ws, wb);
            lemma_cut(q, i, wa, ws);
            lemma_item(*a, q, i, met);
            lemma_within(q, i + (wa + ws).len(), wb);
            let k = i + wa.len();
            let j = k + ws.len();
            let (t, _, met1) = part(pc(), q, i, fl(), met)->0;
            lemma_head(*b, 1);
            if wb.len() > 0 {
                lemma_at(q, j, wb, 0);
            }
            assert(at(q, j) != Some('*') && at(q, j) != Some('+') && at(q, j) != Some('?') && at(
                q,
                j,
            ) != Some('{'));
            if ws.len() > 0 {
                lemma_at(q, k, ws, 0);
            }
            assert(opentide_semantics::perl::repeated(pc(), q, k, fl(), t) == Some(
                (signed(t, sign), j),
            ));
            lemma_row(*b, q, j, met1, false);
            then_is(pc(), q, k, fl(), met1, t);
            let (rest, e, _, met2) = row(pc(), q, j, fl(), met1, false)->0;
            assert(passed(pc(), q, i, fl()) == Some(i));
            assert(then(pc(), q, k, fl(), met1, t) == Some(
                (Tree::Row(Box::new(signed(t, sign)), Box::new(rest)), e, fl(), met2),
            ));
            assert(row(pc(), q, i, fl(), met, first) == then(pc(), q, k, fl(), met1, t));
        },
        _ => {
            assert(p is Nothing);
            assert(written(p).len() == 0);
            assert(passed(pc(), q, i, fl()) == Some(i));
        },
    }
}

/// Rows with `|` between them are read into their tree.
#[verifier::spinoff_prover]
proof fn lemma_alt(p: Pat, q: Quoted, i: nat, met: Met)
    requires
        is_read(p, 2),
        has_at(q, i, written(p)),
        i + written(p).len() >= q.len() || at(q, i + written(p).len()) == Some(')'),
    ensures
        alternatives(pc(), q, i, fl(), met) matches Some(r) && r.0 == tree(p, met.groups, true)
            && r.1 == i + written(p).len() && grown(met, r.2, groups(p)),
    decreases p, 2nat,
{
    alternatives_is(pc(), q, i, fl(), met);
    match p {
        Pat::Either(a, b) => {
            let wa = written(*a);
            let bar = seq!['|'];
            let wb = written(*b);
            lemma_cut(q, i, wa + bar, wb);
            lemma_cut(q, i, wa, bar);
            let j = i + wa.len();
            lemma_at(q, j, bar, 0);
            lemma_row(*a, q, i, met, true);
            let (_, _, _, met1) = row(pc(), q, i, fl(), met, true)->0;
            lemma_alt(*b, q, j + 1, met1);
        },
        _ => {
            lemma_row(p, q, i, met, true);
        },
    }
}

// ---- What is kept of it
/// What is kept of a signed item is what is kept of the item, signed.
proof fn lemma_kept_signed(of: Kept, names: Seq<(Text, nat)>, t: Tree, sign: Sign)
    ensures
        keeping(of, names, signed(t, sign)) == signed(keeping(of, names, t), sign),
{
}

/// Where no group is asked for, the tree that is kept is the one with no numbers; else all is.
proof fn lemma_kept(p: Pat, n: nat, names: Seq<(Text, nat)>)
    ensures
        keeping(Kept::None, names, tree(p, n, true)) == tree(p, n, false),
        keeping(Kept::All, names, tree(p, n, true)) == tree(p, n, true),
    decreases p,
{
    match p {
        Pat::Plain(a) => {
            lemma_kept(*a, n, names);
        },
        Pat::Held(a) => {
            lemma_kept(*a, n + 1, names);
        },
        Pat::Then(a, sign, b) => {
            lemma_kept(*a, n, names);
            lemma_kept(*b, n + groups(*a), names);
            lemma_kept_signed(Kept::None, names, tree(*a, n, true), sign);
            lemma_kept_signed(Kept::All, names, tree(*a, n, true), sign);
        },
        Pat::Either(a, b) => {
            lemma_kept(*a, n, names);
            lemma_kept(*b, n + groups(*a), names);
        },
        _ => {},
    }
}

/// A tree that is no place, which may stand under any sign.
spec fn may_repeat_any(t: Tree) -> bool {
    !(t is At) && !(t is Ahead) && !(t is Behind)
}

/// The engines agree on every tree of a pattern.
proof fn lemma_agreed(p: Pat, level: nat, n: nat, seen: bool)
    requires
        is_read(p, level),
    ensures
        agreed(pc(), tree(p, n, seen)),
        level == 2 ==> !(tree(p, n, seen) is At) && !(tree(p, n, seen) is Ahead) && !(tree(
            p,
            n,
            seen,
        ) is Behind),
    decreases p,
{
    match p {
        Pat::Plain(a) => {
            lemma_agreed(*a, 2, n, seen);
        },
        Pat::Held(a) => {
            lemma_agreed(*a, 2, n + 1, seen);
        },
        Pat::Then(a, sign, b) => {
            lemma_agreed(*a, 0, n, seen);
            lemma_agreed(*b, 1, n + groups(*a), seen);
            let x = tree(*a, n, seen);
            if !(sign is Once) {
                assert(is_one(*a) || *a is Plain);
                match *a {
                    Pat::Plain(c) => {
                        assert(is_read(*a, 0));
                        assert(is_read(*c, 2));
                        lemma_agreed(*c, 2, n, seen);
                        assert(x == tree(*c, n, seen));
                    },
                    _ => {
                        assert(x is One);
                    },
                }
                assert(may_repeat_any(x));
            }
            assert(agreed(pc(), signed(x, sign)));
        },
        Pat::Either(a, b) => {
            lemma_agreed(*a, 1, n, seen);
            lemma_agreed(*b, 2, n + groups(*a), seen);
        },
        _ => {},
    }
}

/// A pattern is read into its tree.
pub(in crate::spl) proof fn lemma_read(p: Pat, asks: Asks)
    requires
        is_read(p, 2),
        asks is Part || asks is First,
    ensures
        read_pattern(Dialect::Pcre, written(p), Seq::empty(), Case::Exact, asks) == Some(
            Pattern {
                tree: tree(p, 0, asks is First),
                groups: if asks is First {
                    groups(p)
                } else {
                    0
                },
                names: Seq::empty(),
            },
        ),
{
    reveal(read_pattern);
    let t = written(p);
    let q = t.map_values(|c: char| (c, false));
    let seen = asks is First;
    lemma_marked(p, 2);
    lemma_unquoted(t);
    assert(has_at(q, 0, t)) by {
        reveal(has_at);
    }
    let met = Met {
        groups: 0,
        closed: Seq::empty(),
        names: Seq::empty(),
        refers: false,
        by_number: false,
    };
    lemma_alt(p, q, 0, met);
    lemma_kept(p, 0, Seq::empty());
    lemma_agreed(p, 2, 0, seen);
    assert(!Seq::<char>::empty().contains('s'));
    assert(!Seq::<char>::empty().contains('m'));
    assert(!Seq::<char>::empty().contains('x'));
    assert(read_perl(pc(), t, fl(), seen) == Some(
        Pattern {
            tree: tree(p, 0, seen),
            groups: if seen {
                groups(p)
            } else {
                0
            },
            names: Seq::empty(),
        },
    ));
}

} // verus!
