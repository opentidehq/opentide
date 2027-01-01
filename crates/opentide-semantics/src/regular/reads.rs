//! The text of a regular expression is read as its tree: [`lemma_read`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::anchors::{entries, lemma_unquoted_head, no_met};
use crate::pattern::Tree;
#[cfg(verus_keep_ghost)]
use crate::pattern::{Chars, How, Named, Part, among, narrowest};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
use crate::text::Asks;
#[cfg(verus_keep_ghost)]
use crate::text::{are_flags, read_pattern};
use crate::value::Text;
use crate::words::{Case, Dialect};

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// The trees.
/// The part of a class that a range is.
pub open spec fn part_of(of: Span, case: Case) -> Part {
    Part { of: Chars::Range(of.low.of, of.high.of), negated: false, case }
}

/// The parts of a class that its ranges are.
pub open spec fn parts_of(of: Seq<Span>, case: Case) -> Seq<Part> {
    of.map_values(|x: Span| part_of(x, case))
}

/// The tree that a part is read as.
pub open spec fn bit_tree(of: Bit, case: Case) -> Tree
    decreases of, 0nat,
{
    match of {
        Bit::Sign(c) => one(c, case),
        Bit::Any => Tree::One(Seq::empty(), true),
        Bit::Class(negated, spans) => Tree::One(parts_of(spans, case), negated),
        Bit::Many(item, some) => Tree::Repeat(
            Box::new(bit_tree(*item, case)),
            if some {
                1nat
            } else {
                0nat
            },
            None,
            How::Greedy,
            true,
        ),
        Bit::Either(rows) => rows_tree(rows, case),
        Bit::Maybe(row) => Tree::Repeat(
            Box::new(Tree::Group(None, Box::new(row_tree(row, case)))),
            0,
            Some(1nat),
            How::Greedy,
            true,
        ),
    }
}

/// The tree of some parts.
pub open spec fn row_tree(of: Seq<Bit>, case: Case) -> Tree
    decreases of, of.len(),
{
    if of.len() == 0 {
        Tree::Empty
    } else {
        Tree::Row(Box::new(bit_tree(of[0], case)), Box::new(row_tree(of.skip(1), case)))
    }
}

/// The tree of some rows.
pub open spec fn rows_tree(of: Seq<Seq<Bit>>, case: Case) -> Tree
    decreases of, of.len(),
{
    if of.len() == 0 {
        Tree::Empty
    } else if of.len() == 1 {
        row_tree(of[0], case)
    } else {
        Tree::Either(Box::new(row_tree(of[0], case)), Box::new(rows_tree(of.skip(1), case)))
    }
}

// Nothing is quoted: no `\` stands before `Q` or `E`.
/// What `\Q…\E` makes of a text is all of it.
spec fn kept_whole(t: Text) -> bool {
    unquoted(Dialect::Re2, t, false) == Some(entries(t))
}

/// Characters that are no `\`.
proof fn lemma_kept_head(head: Text, rest: Text)
    requires
        forall|i: int| 0 <= i < head.len() ==> head[i] != '\\',
        kept_whole(rest),
    ensures
        kept_whole(head + rest),
{
    lemma_unquoted_head(Dialect::Re2, head, rest);
    assert(entries(head) + entries(rest) =~= entries(head + rest));
}

/// A `\` and a character that is neither `Q` nor `E`.
proof fn lemma_kept_escape(c: char, rest: Text)
    requires
        c != 'Q',
        c != 'E',
        kept_whole(rest),
    ensures
        kept_whole(seq!['\\', c] + rest),
{
    let whole = seq!['\\', c] + rest;
    assert(whole[0] == '\\' && whole[1] == c);
    assert(whole.skip(2) =~= rest);
    assert(entries(whole) =~= seq![('\\', false), (c, false)] + entries(rest));
}

proof fn lemma_kept_bound(of: Bound, rest: Text)
    requires
        of.hex ==> of.of < '\u{80}',
        kept_whole(rest),
    ensures
        kept_whole(bound_text(of) + rest),
{
    let c = of.of;
    if of.hex {
        let digits = seq![hex_digit(c as nat / 16), hex_digit(c as nat % 16)];
        lemma_kept_head(digits, rest);
        lemma_kept_escape('x', digits + rest);
        assert(bound_text(of) + rest =~= seq!['\\', 'x'] + (digits + rest));
    } else if c == '\\' || c == ']' || c == '^' || c == '-' || c == '[' || c == '&' || c == '~' || c
        == '|' {
        lemma_kept_escape(c, rest);
    } else {
        lemma_kept_head(seq![c], rest);
    }
}

proof fn lemma_kept_spans(of: Seq<Span>, rest: Text)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_span(#[trigger] of[i]),
        kept_whole(rest),
    ensures
        kept_whole(spans_text(of) + rest),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(spans_text(of) + rest =~= rest);
    } else {
        let more = spans_text(of.skip(1)) + rest;
        assert(is_span(of[0]));
        assert forall|i: int| 0 <= i < of.skip(1).len() implies is_span(
            #[trigger] of.skip(1)[i],
        ) by {
            assert(of.skip(1)[i] == of[i + 1]);
        }
        lemma_kept_spans(of.skip(1), rest);
        if of[0].low == of[0].high {
            lemma_kept_bound(of[0].low, more);
            assert(spans_text(of) + rest =~= bound_text(of[0].low) + more);
        } else {
            let high = bound_text(of[0].high) + more;
            lemma_kept_bound(of[0].high, more);
            lemma_kept_head(seq!['-'], high);
            lemma_kept_bound(of[0].low, seq!['-'] + high);
            assert(spans_text(of) + rest =~= bound_text(of[0].low) + (seq!['-'] + high));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_kept_bit(of: Bit, rest: Text)
    requires
        is_bit(of),
        kept_whole(rest),
    ensures
        kept_whole(bit_text(of) + rest),
    decreases of, 0nat,
{
    match of {
        Bit::Sign(c) => {
            if sign_text(c).len() == 2 {
                lemma_kept_escape(c, rest);
            } else {
                lemma_kept_head(seq![c], rest);
            }
        },
        Bit::Any => lemma_kept_head(seq!['.'], rest),
        Bit::Class(negated, spans) => {
            let open = if negated {
                seq!['[', '^']
            } else {
                seq!['[']
            };
            let back = seq![']'] + rest;
            lemma_kept_head(seq![']'], rest);
            lemma_kept_spans(spans, back);
            lemma_kept_head(open, spans_text(spans) + back);
            assert(bit_text(of) + rest =~= open + (spans_text(spans) + back));
        },
        Bit::Many(item, some) => {
            let sign = seq![
                if some {
                    '+'
                } else {
                    '*'
                },
            ];
            lemma_kept_head(sign, rest);
            lemma_kept_bit(*item, sign + rest);
            assert(bit_text(of) + rest =~= bit_text(*item) + (sign + rest));
        },
        Bit::Either(rows) => {
            let back = seq![')'] + rest;
            lemma_kept_head(seq![')'], rest);
            lemma_kept_rows(rows, back);
            lemma_kept_head(seq!['(', '?', ':'], rows_text(rows) + back);
            assert(bit_text(of) + rest =~= seq!['(', '?', ':'] + (rows_text(rows) + back));
        },
        Bit::Maybe(row) => {
            let back = seq![')', '?'] + rest;
            lemma_kept_head(seq![')', '?'], rest);
            lemma_kept_row(row, back);
            lemma_kept_head(seq!['('], row_text(row) + back);
            assert(bit_text(of) + rest =~= seq!['('] + (row_text(row) + back));
        },
    }
}

proof fn lemma_kept_row(of: Seq<Bit>, rest: Text)
    requires
        is_row(of),
        kept_whole(rest),
    ensures
        kept_whole(row_text(of) + rest),
    decreases of, of.len(),
{
    if of.len() == 0 {
        assert(row_text(of) + rest =~= rest);
    } else {
        let more = row_text(of.skip(1)) + rest;
        lemma_kept_row(of.skip(1), rest);
        lemma_kept_bit(of[0], more);
        assert(row_text(of) + rest =~= bit_text(of[0]) + more);
    }
}

proof fn lemma_kept_rows(of: Seq<Seq<Bit>>, rest: Text)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_row(#[trigger] of[i]),
        kept_whole(rest),
    ensures
        kept_whole(rows_text(of) + rest),
    decreases of, of.len(),
{
    if of.len() == 0 {
        assert(rows_text(of) + rest =~= rest);
    } else if of.len() == 1 {
        assert(is_row(of[0]));
        lemma_kept_row(of[0], rest);
    } else {
        assert(is_row(of[0]));
        assert forall|i: int| 0 <= i < of.skip(1).len() implies is_row(
            #[trigger] of.skip(1)[i],
        ) by {
            assert(of.skip(1)[i] == of[i + 1]);
        }
        let more = rows_text(of.skip(1)) + rest;
        lemma_kept_rows(of.skip(1), rest);
        lemma_kept_head(seq!['|'], more);
        lemma_kept_row(of[0], seq!['|'] + more);
        assert(rows_text(of) + rest =~= row_text(of[0]) + (seq!['|'] + more));
    }
}

// Where a text stands in a pattern that quotes nothing.
/// A text stands at a place.
spec fn lies(p: Quoted, i: nat, t: Text) -> bool {
    &&& i + t.len() <= p.len()
    &&& p.subrange(i as int, (i + t.len()) as int) == entries(t)
}

/// The two halves of a text stand one behind the other.
proof fn lemma_lies(p: Quoted, i: nat, a: Text, b: Text)
    requires
        lies(p, i, a + b),
    ensures
        lies(p, i, a),
        lies(p, i + a.len(), b),
{
    let whole = p.subrange(i as int, (i + (a + b).len()) as int);
    assert(p.subrange(i as int, (i + a.len()) as int) =~= whole.subrange(0, a.len() as int));
    assert(entries(a) =~= entries(a + b).subrange(0, a.len() as int));
    assert(p.subrange((i + a.len()) as int, (i + a.len() + b.len()) as int) =~= whole.subrange(
        a.len() as int,
        (a + b).len() as int,
    ));
    assert(entries(b) =~= entries(a + b).subrange(a.len() as int, (a + b).len() as int));
}

/// The character at a place of such a text.
proof fn lemma_at(p: Quoted, i: nat, t: Text, k: nat)
    requires
        lies(p, i, t),
        k < t.len(),
    ensures
        at(p, i + k) == Some(t[k as int]),
        p[(i + k) as int] == (t[k as int], false),
{
    assert(p.subrange(i as int, (i + t.len()) as int)[k as int] == entries(t)[k as int]);
}

/// What starts no repetition.
spec fn no_sign(c: char) -> bool {
    c != '*' && c != '+' && c != '?' && c != '{'
}

/// No repetition starts at a place.
spec fn calm(p: Quoted, j: nat) -> bool {
    at(p, j) matches Some(c) ==> no_sign(c)
}

/// A row ends at a place.
spec fn stops(p: Quoted, j: nat) -> bool {
    j >= p.len() || at(p, j) == Some(')') || at(p, j) == Some('|')
}

/// The flags under `s`.
spec fn dot_flags(case: Case) -> Flags {
    Flags { case, dot: true, lines: false, spaced: false, swapped: false }
}

/// How a part starts.
proof fn lemma_head(of: Bit)
    requires
        is_bit(of),
    ensures
        bit_text(of).len() > 0,
        no_sign(bit_text(of)[0]),
        bit_text(of)[0] != ')',
        bit_text(of)[0] != '|',
    decreases of,
{
    match of {
        Bit::Many(item, some) => lemma_head(*item),
        _ => {},
    }
}

/// No repetition starts where a row goes on or ends.
proof fn lemma_calm(of: Seq<Bit>, p: Quoted, j: nat)
    requires
        is_row(of),
        lies(p, j, row_text(of)),
        stops(p, j + row_text(of).len()),
    ensures
        calm(p, j),
{
    if of.len() > 0 {
        lemma_head(of[0]);
        assert(row_text(of)[0] == bit_text(of[0])[0]);
        lemma_at(p, j, row_text(of), 0);
    }
}

// What takes one character.
/// The number of a digit as it is written.
proof fn lemma_hex_digit(n: nat)
    requires
        n < 16,
    ensures
        among(Named::Xdigit, hex_digit(n)),
        hex(hex_digit(n)) == n,
{
    reveal(among);
}

/// A bound is read as its character.
proof fn lemma_member(of: Bound, case: Case, p: Quoted, i: nat)
    requires
        of.hex ==> of.of < '\u{80}',
        lies(p, i, bound_text(of)),
    ensures
        member(Dialect::Re2, p, i, dot_flags(case)) == Some(
            (Member::Is(of.of), i + bound_text(of).len()),
        ),
        bound_text(of).len() > 0,
        at(p, i) matches Some(c) && c != ']' && c != '-' && c != '^' && c != '[',
{
    let c = of.of;
    let t = bound_text(of);
    lemma_at(p, i, t, 0);
    if of.hex {
        let a = c as nat / 16;
        let b = c as nat % 16;
        assert(a < 16);
        lemma_at(p, i, t, 1);
        lemma_at(p, i, t, 2);
        lemma_at(p, i, t, 3);
        lemma_hex_digit(a);
        lemma_hex_digit(b);
        assert(at(p, i + 2) == Some(hex_digit(a)));
        assert(at(p, i + 3) == Some(hex_digit(b)));
        assert(hex_here(p, i + 3) >= 1);
        assert(hex_here(p, i + 2) >= 2);
        let s = plain(p, i + 2, i + 4);
        assert(s =~= seq![hex_digit(a), hex_digit(b)]);
        assert(s.drop_last() =~= seq![hex_digit(a)]);
        assert(s.drop_last().drop_last() =~= Seq::<char>::empty());
        reveal_with_fuel(hex_value, 3);
        assert(hex_value(s) == c as nat);
        assert(hex_digit(a) != '{');
        assert(c as nat as u32 as char == c);
        assert(set_escape(Dialect::Re2, p, i + 1, dot_flags(case)) == Some(None::<(Part, nat)>));
        assert(character(Dialect::Re2, p, i + 1, true) == Some((c, i + 4)));
    } else if t.len() == 2 {
        lemma_at(p, i, t, 1);
        reveal(among);
        assert(set_escape(Dialect::Re2, p, i + 1, dot_flags(case)) == Some(None::<(Part, nat)>));
        assert(character(Dialect::Re2, p, i + 1, true) == Some((c, i + 2)));
    }
}

/// The ranges of a class up to its `]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_pieces(of: Seq<Span>, case: Case, p: Quoted, i: nat, first: bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> is_span(#[trigger] of[k]),
        lies(p, i, spans_text(of) + seq![']']),
        first ==> of.len() > 0,
    ensures
        pieces(Dialect::Re2, p, i, dot_flags(case), first) == Some(
            (parts_of(of, case), false, i + spans_text(of).len() + 1),
        ),
        at(p, i) matches Some(c) && c != '-' && c != '^' && c != '[' && (of.len() > 0 ==> c != ']'),
    decreases of.len(),
{
    let d = Dialect::Re2;
    let f = dot_flags(case);
    if of.len() == 0 {
        lemma_at(p, i, spans_text(of) + seq![']'], 0);
        assert(parts_of(of, case) =~= Seq::<Part>::empty());
    } else {
        let span = of[0];
        let tail = of.skip(1);
        assert(is_span(of[0]));
        assert forall|k: int| 0 <= k < tail.len() implies is_span(#[trigger] tail[k]) by {
            assert(tail[k] == of[k + 1]);
        }
        let low = bound_text(span.low);
        let mid = if span.low == span.high {
            Seq::<char>::empty()
        } else {
            seq!['-'] + bound_text(span.high)
        };
        let back = spans_text(tail) + seq![']'];
        assert(spans_text(of) + seq![']'] =~= low + (mid + back));
        lemma_lies(p, i, low, mid + back);
        let j = i + low.len();
        lemma_lies(p, j, mid, back);
        let k = j + mid.len();
        lemma_member(span.low, case, p, i);
        lemma_pieces(tail, case, p, k, false);
        if span.low == span.high {
            assert(k == j);
        } else {
            lemma_at(p, j, mid, 0);
            lemma_lies(p, j, seq!['-'], bound_text(span.high));
            lemma_member(span.high, case, p, j + 1);
            assert(span.low.of != span.high.of);
        }
        assert(piece(d, p, i, f) == Some((part_of(span, case), k)));
        assert(seq![part_of(span, case)] + parts_of(tail, case) =~= parts_of(of, case));
    }
}

/// A part that takes one character is read as its tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_single(of: Bit, case: Case, p: Quoted, i: nat, met: Met)
    requires
        is_single(of),
        is_bit(of),
        lies(p, i, bit_text(of)),
    ensures
        part(Dialect::Re2, p, i, dot_flags(case), met) == Some(
            (bit_tree(of, case), i + bit_text(of).len(), met),
        ),
{
    let d = Dialect::Re2;
    let f = dot_flags(case);
    let t = bit_text(of);
    lemma_head(of);
    lemma_at(p, i, t, 0);
    part_is(d, p, i, f, met);
    match of {
        Bit::Sign(c) => {
            if t.len() == 2 {
                lemma_at(p, i, t, 1);
                reveal(among);
                assert(set_escape(d, p, i + 1, f) == Some(None::<(Part, nat)>));
                assert(character(d, p, i + 1, false) == Some((c, i + 2)));
            }
        },
        Bit::Any => {},
        Bit::Class(negated, spans) => {
            let open = if negated {
                seq!['[', '^']
            } else {
                seq!['[']
            };
            let back = spans_text(spans) + seq![']'];
            assert(t =~= open + back);
            lemma_lies(p, i, open, back);
            lemma_pieces(spans, case, p, i + open.len(), true);
            if negated {
                lemma_at(p, i, t, 1);
            }
            assert(!has_other(parts_of(spans, case)) || d is Re2);
            assert(class(d, p, i + 1, f) == Some(
                (Tree::One(parts_of(spans, case), negated), i + t.len()),
            ));
        },
        _ => {},
    }
}

// A row, what is in it, and rows with `|` between them.
/// What a part is read as: an item, and then its repetition.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_atom(of: Bit, case: Case, p: Quoted, i: nat, met: Met) -> (r: (Tree, nat, Tree, Met))
    requires
        is_bit(of),
        lies(p, i, bit_text(of)),
        calm(p, i + bit_text(of).len()),
    ensures
        part(Dialect::Re2, p, i, dot_flags(case), met) == Some((r.0, r.1, r.3)),
        i < r.1 <= p.len(),
        repeated(Dialect::Re2, p, r.1, dot_flags(case), r.0) == Some((r.2, i + bit_text(of).len())),
        keeping(Kept::None, met.names, r.2) == bit_tree(of, case),
        r.3.names == met.names,
        r.3.refers == met.refers,
    decreases of, 0nat,
{
    let d = Dialect::Re2;
    let f = dot_flags(case);
    let t = bit_text(of);
    let end = i + t.len();
    lemma_head(of);
    lemma_at(p, i, t, 0);
    match of {
        Bit::Many(item, some) => {
            let sign = seq![
                if some {
                    '+'
                } else {
                    '*'
                },
            ];
            assert(t =~= bit_text(*item) + sign);
            lemma_lies(p, i, bit_text(*item), sign);
            lemma_head(*item);
            lemma_single(*item, case, p, i, met);
            let j = i + bit_text(*item).len();
            lemma_at(p, j, sign, 0);
            let tree = bit_tree(*item, case);
            let whole = Tree::Repeat(
                Box::new(tree),
                if some {
                    1nat
                } else {
                    0nat
                },
                None,
                How::Greedy,
                true,
            );
            assert(keeping(Kept::None, met.names, tree) == tree);
            (tree, j, whole, met)
        },
        Bit::Either(rows) => {
            let open = seq!['(', '?', ':'];
            assert(t =~= (open + rows_text(rows)) + seq![')']);
            lemma_lies(p, i, open + rows_text(rows), seq![')']);
            lemma_lies(p, i, open, rows_text(rows));
            lemma_at(p, (i + open.len() + rows_text(rows).len()) as nat, seq![')'], 0);
            lemma_at(p, i, open, 0);
            lemma_at(p, i, open, 1);
            lemma_at(p, i, open, 2);
            let (tree, after) = lemma_alternatives(rows, case, p, i + 3, met);
            enclosed_is(d, p, i + 3, f, met);
            part_is(d, p, i, f, met);
            assert(opened(d, p, i) == Some((Opened::Plain, i + 3)));
            (tree, end, tree, after)
        },
        Bit::Maybe(row) => {
            let front = seq!['('] + row_text(row);
            let back = seq![')', '?'];
            assert(t =~= front + back);
            lemma_lies(p, i, front, back);
            lemma_lies(p, i, seq!['('], row_text(row));
            let k = i + 1 + row_text(row).len();
            lemma_at(p, k, back, 0);
            lemma_at(p, k, back, 1);
            assert(is_row(row));
            lemma_head(row[0]);
            assert(row_text(row)[0] == bit_text(row[0])[0]);
            lemma_at(p, i + 1, row_text(row), 0);
            let within = Met { groups: met.groups + 1, ..met };
            let (tree, after) = lemma_row(row, case, p, i + 1, within, true);
            alternatives_is(d, p, i + 1, f, within);
            enclosed_is(d, p, i + 1, f, within);
            part_is(d, p, i, f, met);
            assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
            let group = Tree::Group(Some(met.groups + 1), Box::new(tree));
            let closed = Met { closed: after.closed.push(met.groups + 1), ..after };
            let whole = Tree::Repeat(Box::new(group), 0, Some(1nat), How::Greedy, true);
            assert(keeping(Kept::None, met.names, group) == Tree::Group(
                None,
                Box::new(row_tree(row, case)),
            ));
            (group, k + 1, whole, closed)
        },
        _ => {
            lemma_single(of, case, p, i, met);
            let tree = bit_tree(of, case);
            assert(keeping(Kept::None, met.names, tree) == tree);
            (tree, end, tree, met)
        },
    }
}

proof fn lemma_row(of: Seq<Bit>, case: Case, p: Quoted, i: nat, met: Met, first: bool) -> (r: (
    Tree,
    Met,
))
    requires
        is_row(of),
        lies(p, i, row_text(of)),
        stops(p, i + row_text(of).len()),
    ensures
        row(Dialect::Re2, p, i, dot_flags(case), met, first) == Some(
            (r.0, i + row_text(of).len(), dot_flags(case), r.1),
        ),
        keeping(Kept::None, met.names, r.0) == row_tree(of, case),
        r.1.names == met.names,
        r.1.refers == met.refers,
    decreases of, of.len(),
{
    let d = Dialect::Re2;
    let f = dot_flags(case);
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    if of.len() == 0 {
        (Tree::Empty, met)
    } else {
        let head = bit_text(of[0]);
        let rest = row_text(of.skip(1));
        lemma_lies(p, i, head, rest);
        let j = i + head.len();
        lemma_calm(of.skip(1), p, j);
        lemma_head(of[0]);
        lemma_at(p, i, head, 0);
        let (item, k, whole, met1) = lemma_atom(of[0], case, p, i, met);
        assert(!starts_flags(p, i)) by {
            if at(p, i) == Some('(') {
                lemma_group_head(of[0], p, i);
            }
        }
        let (more, met2) = lemma_row(of.skip(1), case, p, j, met1, false);
        then_is(d, p, k, f, met1, item);
        (Tree::Row(Box::new(whole), Box::new(more)), met2)
    }
}

/// A part that starts with `(` starts no flags.
proof fn lemma_group_head(of: Bit, p: Quoted, i: nat)
    requires
        is_bit(of),
        lies(p, i, bit_text(of)),
        at(p, i) == Some('('),
    ensures
        !starts_flags(p, i),
    decreases of,
{
    let t = bit_text(of);
    lemma_head(of);
    lemma_at(p, i, t, 0);
    match of {
        Bit::Many(item, some) => {
            let sign = seq![
                if some {
                    '+'
                } else {
                    '*'
                },
            ];
            assert(t =~= bit_text(*item) + sign);
            lemma_lies(p, i, bit_text(*item), sign);
            lemma_head(*item);
        },
        Bit::Either(rows) => {
            lemma_at(p, i, t, 2);
        },
        Bit::Maybe(row) => {
            assert(is_row(row));
            lemma_head(row[0]);
            assert(t[1] == row_text(row)[0]);
            assert(row_text(row)[0] == bit_text(row[0])[0]);
            lemma_at(p, i, t, 1);
        },
        _ => {},
    }
}

proof fn lemma_alternatives(of: Seq<Seq<Bit>>, case: Case, p: Quoted, i: nat, met: Met) -> (r: (
    Tree,
    Met,
))
    requires
        of.len() > 0,
        forall|k: int| 0 <= k < of.len() ==> is_row(#[trigger] of[k]),
        lies(p, i, rows_text(of)),
        at(p, i + rows_text(of).len()) == Some(')'),
    ensures
        alternatives(Dialect::Re2, p, i, dot_flags(case), met) == Some(
            (r.0, i + rows_text(of).len(), r.1),
        ),
        keeping(Kept::None, met.names, r.0) == rows_tree(of, case),
        r.1.names == met.names,
        r.1.refers == met.refers,
    decreases of, of.len(),
{
    let d = Dialect::Re2;
    let f = dot_flags(case);
    alternatives_is(d, p, i, f, met);
    assert(is_row(of[0]));
    if of.len() == 1 {
        let (tree, after) = lemma_row(of[0], case, p, i, met, true);
        (tree, after)
    } else {
        let head = row_text(of[0]);
        let tail = of.skip(1);
        let more = rows_text(tail);
        assert(rows_text(of) =~= head + (seq!['|'] + more));
        lemma_lies(p, i, head, seq!['|'] + more);
        let j = i + head.len();
        lemma_at(p, j, seq!['|'] + more, 0);
        lemma_lies(p, j, seq!['|'], more);
        let (a, met1) = lemma_row(of[0], case, p, i, met, true);
        assert forall|k: int| 0 <= k < tail.len() implies is_row(#[trigger] tail[k]) by {
            assert(tail[k] == of[k + 1]);
        }
        let (b, met2) = lemma_alternatives(tail, case, p, j + 1, met1);
        (Tree::Either(Box::new(a), Box::new(b)), met2)
    }
}

// What is read is what engines agree on.
proof fn lemma_agreed_bit(of: Bit, case: Case)
    requires
        is_bit(of),
    ensures
        agreed(Dialect::Re2, bit_tree(of, case)),
    decreases of, 0nat,
{
    match of {
        Bit::Many(item, some) => {
            lemma_agreed_bit(*item, case);
            assert(bit_tree(*item, case) is One);
            assert(narrowest(bit_tree(*item, case)) == 1);
        },
        Bit::Either(rows) => lemma_agreed_rows(rows, case),
        Bit::Maybe(row) => {
            lemma_agreed_row(row, case);
            let group = Tree::Group(None, Box::new(row_tree(row, case)));
            assert(agreed(Dialect::Re2, group));
        },
        _ => {},
    }
}

proof fn lemma_agreed_row(of: Seq<Bit>, case: Case)
    requires
        is_row(of),
    ensures
        agreed(Dialect::Re2, row_tree(of, case)),
    decreases of, of.len(),
{
    if of.len() > 0 {
        lemma_agreed_bit(of[0], case);
        lemma_agreed_row(of.skip(1), case);
    }
}

proof fn lemma_agreed_rows(of: Seq<Seq<Bit>>, case: Case)
    requires
        forall|k: int| 0 <= k < of.len() ==> is_row(#[trigger] of[k]),
    ensures
        agreed(Dialect::Re2, rows_tree(of, case)),
    decreases of, of.len(),
{
    if of.len() > 0 {
        assert(is_row(of[0]));
        lemma_agreed_row(of[0], case);
    }
    if of.len() > 1 {
        assert forall|k: int| 0 <= k < of.skip(1).len() implies is_row(
            #[trigger] of.skip(1)[k],
        ) by {
            assert(of.skip(1)[k] == of[k + 1]);
        }
        lemma_agreed_rows(of.skip(1), case);
    }
}

/// The text of some parts is read, as their tree and with no group.
pub(super) proof fn lemma_read(of: Seq<Bit>, case: Case)
    requires
        is_row(of),
        case is Exact || case is Ascii,
    ensures
        read_pattern(Dialect::Re2, row_text(of), "s"@, case, Asks::Whole) == Some(
            Pattern { tree: row_tree(of, case), groups: 0, names: Seq::empty() },
        ),
{
    let d = Dialect::Re2;
    let text = row_text(of);
    reveal_strlit("s");
    assert("s"@ =~= seq!['s']);
    assert("s"@.contains('s')) by {
        assert("s"@[0] == 's');
    }
    assert(are_flags(d, "s"@));
    assert(!"s"@.contains('m'));
    assert(!"s"@.contains('x'));
    let f = dot_flags(case);
    assert(kept_whole(Seq::<char>::empty())) by {
        assert(entries(Seq::<char>::empty()) =~= Seq::empty());
    }
    lemma_kept_row(of, Seq::empty());
    assert(text + Seq::<char>::empty() =~= text);
    let q = entries(text);
    assert(lies(q, 0, text)) by {
        assert(q.subrange(0, text.len() as int) =~= q);
    }
    alternatives_is(d, q, 0, f, no_met());
    let (tree, met) = lemma_row(of, case, q, 0, no_met(), true);
    assert(alternatives(d, q, 0, f, no_met()) == Some((tree, q.len(), met)));
    lemma_agreed_row(of, case);
    reveal(read_pattern);
}

} // verus!
