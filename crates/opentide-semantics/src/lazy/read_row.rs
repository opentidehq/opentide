//! Bits in a row are read as their trees in a row, and no group that is asked for goes.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// An item before a `)`.
pub(super) proof fn lemma_then_last(p: Quoted, i: nat, met: Met, t: Tree)
    requires
        at(p, i) == Some(')'),
    ensures
        then(Dialect::Kusto, p, i, all_lines(), met, t) == Some(
            (before(t, Tree::Empty), i, all_lines(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    then_is(d, p, i, f, met, t);
    assert(passed(d, p, i, f) == Some(i));
    assert(sign(p, i) is None);
    row_is(d, p, i, f, met, false);
}

/// What was met behind some bits.
pub open spec fn met_behind(bits: Seq<Bit>, met: Met) -> Met
    decreases bits.len(),
{
    if bits.len() == 0 {
        met
    } else if is_group(bits[0]) {
        met_behind(bits.skip(1), one_met(met))
    } else {
        met_behind(bits.skip(1), met)
    }
}

/// How many groups, and nothing else.
pub(super) proof fn lemma_met_behind(bits: Seq<Bit>, met: Met)
    ensures
        met_behind(bits, met).groups == met.groups + held(bits),
        met_behind(bits, met).names == met.names,
        met_behind(bits, met).refers == met.refers,
        met_behind(bits, met).by_number == met.by_number,
    decreases bits.len(),
{
    if bits.len() > 0 {
        lemma_met_behind(
            bits.skip(1),
            if is_group(bits[0]) {
                one_met(met)
            } else {
                met
            },
        );
    }
}

/// A text is read letter by letter.
proof fn lemma_letters_row(
    p: Quoted,
    i: nat,
    met: Met,
    t: Text,
    rest: Text,
    first: bool,
    tree: Tree,
    after: Met,
)
    requires
        ends_in(p, i, escaped(t) + rest),
        starts_well(rest),
        forall|first: bool| #[trigger]
            row(Dialect::Kusto, p, i + escaped(t).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == Some(
            (letters_then(t, tree), p.len(), all_lines(), after),
        ),
    decreases t.len(),
{
    let d = Dialect::Kusto;
    if t.len() > 0 {
        let more = escaped(t.skip(1)) + rest;
        let head = sign_of(t[0]);
        assert(escaped(t) + rest =~= head + more);
        assert(escaped(t).len() == head.len() + escaped(t.skip(1)).len());
        lemma_starts_well(t.skip(1), rest);
        lemma_sign_read(p, i, met, t[0], more, first);
        lemma_behind(p, i, head, more);
        let j = i + head.len();
        assert(j + escaped(t.skip(1)).len() == i + escaped(t).len());
        assert forall|first: bool| #[trigger]
            row(d, p, j + escaped(t.skip(1)).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ) by {
            assert(row(d, p, i + escaped(t).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ));
        }
        lemma_letters_row(p, j, met, t.skip(1), rest, false, tree, after);
    } else {
        assert(i + escaped(t).len() == i);
        assert(row(d, p, i + escaped(t).len(), all_lines(), met, first) == Some(
            (tree, p.len(), all_lines(), after),
        ));
    }
}

/// A `whole` token and what stands behind it.
proof fn lemma_whole_in_row(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, whole_text() + rest),
        starts_well(rest),
    ensures
        whole_text().len() == 39,
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 39,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(token_tree(Kind::Whole, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let inside = sign_text() + either_text();
    let text = wrapped(inside);
    assert(text =~= whole_text());
    assert(inside.len() == 33);
    assert(text.len() == 39);
    lemma_behind(p, i, text, rest);
    assert(stands_in(p, i, text));
    lemma_stands(p, i, seq!['(', '(', '?', ':'] + inside, seq![')', ')']);
    lemma_stands(p, i, seq!['(', '(', '?', ':'], inside);
    assert(p[(i + 37 + 0) as int] == (seq![')', ')'][0], false));
    let within = Met { groups: met.groups + 1, ..met };
    lemma_whole_row_read(p, i + 4, within);
    alternatives_is(Dialect::Kusto, p, i + 4, all_lines(), within);
    lemma_wrapped_read(p, i, met, inside, whole_row(), rest, first);
}

/// A `bool` token and what stands behind it.
proof fn lemma_bool_in_row(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, wrapped(bool_inside()) + rest),
        starts_well(rest),
    ensures
        wrapped(bool_inside()).len() == 77,
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 77,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(token_tree(Kind::Bool, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let inside = bool_inside();
    let text = wrapped(inside);
    reveal_with_fuel(word_text, 6);
    assert(inside.len() == 71);
    assert(text.len() == 77);
    lemma_behind(p, i, text, rest);
    assert(stands_in(p, i, text));
    lemma_stands(p, i, seq!['(', '(', '?', ':'] + inside, seq![')', ')']);
    lemma_stands(p, i, seq!['(', '(', '?', ':'], inside);
    assert(p[(i + 75 + 0) as int] == (seq![')', ')'][0], false));
    lemma_bool_read(p, i + 4, Met { groups: met.groups + 1, ..met });
    lemma_wrapped_read(p, i, met, inside, bool_row(), rest, first);
}

/// A `guid` token and what stands behind it.
proof fn lemma_guid_in_row(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, wrapped(guid_inside()) + rest),
        starts_well(rest),
    ensures
        wrapped(guid_inside()).len() == 29,
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 29,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(token_tree(Kind::Guid, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let inside = guid_inside();
    let text = wrapped(inside);
    assert(inside.len() == 23);
    assert(text.len() == 29);
    lemma_behind(p, i, text, rest);
    assert(stands_in(p, i, text));
    lemma_stands(p, i, seq!['(', '(', '?', ':'] + inside, seq![')', ')']);
    lemma_stands(p, i, seq!['(', '(', '?', ':'], inside);
    assert(p[(i + 27 + 0) as int] == (seq![')', ')'][0], false));
    lemma_guid_read(p, i + 4, Met { groups: met.groups + 1, ..met });
    lemma_wrapped_read(p, i, met, inside, guid_row(), rest, first);
}

/// A `real` token and what stands behind it.
proof fn lemma_real_in_row(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, wrapped(real_inside()) + rest),
        starts_well(rest),
    ensures
        wrapped(real_inside()).len() == 98,
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 98,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(token_tree(Kind::Real, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let inside = real_inside();
    let text = wrapped(inside);
    reveal_with_fuel(word_text, 4);
    assert(inside.len() == 92);
    assert(text.len() == 98);
    lemma_behind(p, i, text, rest);
    assert(stands_in(p, i, text));
    lemma_stands(p, i, seq!['(', '(', '?', ':'] + inside, seq![')', ')']);
    lemma_stands(p, i, seq!['(', '(', '?', ':'], inside);
    assert(p[(i + 96 + 0) as int] == (seq![')', ')'][0], false));
    lemma_real_read(p, i + 4, Met { groups: met.groups + 1, ..met });
    lemma_wrapped_read(p, i, met, inside, real_row(), rest, first);
}

/// Such a pattern is read as its tree.
proof fn lemma_row(p: Quoted, i: nat, met: Met, bits: Seq<Bit>, closed: bool, first: bool)
    requires
        ends_in(p, i, body(bits, closed)),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == Some(
            (tree_of(bits, met.groups, true, closed), p.len(), all_lines(), met_behind(bits, met)),
        ),
    decreases bits.len(),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    if bits.len() == 0 {
        row_is(d, p, i, f, met, first);
        assert(passed(d, p, i, f) == Some(i));
        if closed {
            let t = Tree::At(Place::End);
            assert(body(bits, closed)[0] == '$');
            assert(p[(i + 0) as int] == ('$', false));
            part_is(d, p, i, f, met);
            assert(part(d, p, i, f, met) == Some((t, i + 1, met)));
            lemma_then_plain(p, i + 1, f, met, t, Seq::empty());
            row_is(d, p, i + 1, f, met, false);
            assert(passed(d, p, i + 1, f) == Some(i + 1));
        }
    } else {
        let more = bits.skip(1);
        let rest = body(more, closed);
        let head = bit_text(bits[0]);
        lemma_behind(p, i, head, rest);
        lemma_body_starts_well(more, closed);
        match bits[0] {
            Bit::Letters(t) => {
                lemma_row(p, i + head.len(), met, more, closed, true);
                lemma_row(p, i + head.len(), met, more, closed, false);
                lemma_letters_row(
                    p,
                    i,
                    met,
                    t,
                    rest,
                    first,
                    tree_of(more, met.groups, true, closed),
                    met_behind(more, met),
                );
            },
            Bit::Any => {
                lemma_row(p, i + 3, met, more, closed, false);
                lemma_any_read(p, i, met, rest, first);
            },
            Bit::Held(Must::HasSolid) => {
                lemma_row(p, i + 11, one_met(met), more, closed, false);
                lemma_solid_read(p, i, met, rest, first);
            },
            Bit::Held(Must::EndsSolid) => {
                lemma_row(p, i + 9, one_met(met), more, closed, false);
                lemma_ends_read(p, i, met, rest, first);
            },
            Bit::Held(Must::Any) => {
                lemma_row(p, i + 5, one_met(met), more, closed, false);
                lemma_held_read(p, i, met, rest, first);
            },
            Bit::Blank => {
                lemma_row(p, i + 3, met, more, closed, false);
                lemma_blank_read(p, i, met, rest, first);
            },
            Bit::Token(Kind::Whole) => {
                lemma_whole_in_row(p, i, met, rest, first);
                lemma_row(p, i + 39, one_met(met), more, closed, false);
            },
            Bit::Token(Kind::Bool) => {
                lemma_bool_in_row(p, i, met, rest, first);
                lemma_row(p, i + 77, one_met(met), more, closed, false);
            },
            Bit::Token(Kind::Guid) => {
                lemma_guid_in_row(p, i, met, rest, first);
                lemma_row(p, i + 29, one_met(met), more, closed, false);
            },
            Bit::Token(Kind::Real) => {
                lemma_real_in_row(p, i, met, rest, first);
                lemma_row(p, i + 98, one_met(met), more, closed, false);
            },
            Bit::Gap(false) => {
                lemma_row(p, i + 4, met, more, closed, false);
                lemma_gap_read(p, i, met, rest, first);
            },
            Bit::Gap(true) => {
                lemma_row(p, i + 8, met, more, closed, false);
                lemma_but_space_read(p, i, met, rest, first);
            },
        }
    }
}

/// Engines agree on a text and what stands behind it, and no group of it goes.
proof fn lemma_kept_letters(t: Text, rest: Tree, of: Kept)
    ensures
        agreed(Dialect::Kusto, letters_then(t, rest)) == agreed(Dialect::Kusto, rest),
        keeping(of, Seq::empty(), letters_then(t, rest)) == letters_then(
            t,
            keeping(of, Seq::empty(), rest),
        ),
    decreases t.len(),
{
    if t.len() > 0 {
        let item = one(t[0], Case::Exact);
        assert(agreed(Dialect::Kusto, item));
        assert(keeping(of, Seq::empty(), item) == item);
        lemma_kept_letters(t.skip(1), rest, of);
    }
}

/// Engines agree on such a tree, and what a group holds is kept where it is asked for.
pub(super) proof fn lemma_kept(bits: Seq<Bit>, n: nat, seen: bool, closed: bool)
    ensures
        agreed(Dialect::Kusto, tree_of(bits, n, seen, closed)),
        keeping(
            if seen {
                Kept::All
            } else {
                Kept::None
            },
            Seq::empty(),
            tree_of(bits, n, true, closed),
        ) == tree_of(bits, n, seen, closed),
    decreases bits.len(),
{
    let of = if seen {
        Kept::All
    } else {
        Kept::None
    };
    let all = Tree::One(Seq::empty(), true);
    let inner = before(any_lazy(), Tree::Empty);
    let none = Seq::<(Text, nat)>::empty();
    assert(agreed(Dialect::Kusto, all));
    assert(agreed(Dialect::Kusto, any_lazy()));
    assert(agreed(Dialect::Kusto, Tree::Empty));
    assert(agreed(Dialect::Kusto, inner));
    assert(keeping(of, none, all) == all);
    assert(keeping(of, none, any_lazy()) == any_lazy());
    assert(keeping(of, none, Tree::Empty) == Tree::Empty);
    assert(keeping(of, none, inner) == inner);
    let end = Tree::At(Place::End);
    assert(agreed(Dialect::Kusto, end));
    assert(keeping(of, none, end) == end);
    if bits.len() > 0 {
        let m = if is_group(bits[0]) {
            n + 1
        } else {
            n
        };
        lemma_kept(bits.skip(1), m, seen, closed);
        if let Bit::Letters(t) = bits[0] {
            lemma_kept_letters(t, tree_of(bits.skip(1), n, true, closed), of);
            lemma_kept_letters(t, tree_of(bits.skip(1), n, seen, closed), of);
        }
        if bits[0] is Blank {
            lemma_kept_class(white_one(), of, 0, None, How::Greedy);
        }
        if let Bit::Gap(but_space) = bits[0] {
            lemma_kept_class(gap_one(but_space), of, 0, None, How::Lazy);
        }
        if let Bit::Token(kind) = bits[0] {
            lemma_kept_token(
                kind,
                of,
                n + 1,
                if seen {
                    Some(n + 1)
                } else {
                    None
                },
            );
        }
        if bits[0] is Held {
            let number = if seen {
                Some(n + 1)
            } else {
                None
            };
            assert(agreed(Dialect::Kusto, held_any(number)));
            assert(kept(of, none, n + 1) == number);
            assert(keeping(of, none, held_any(Some(n + 1))) == held_any(number));
            if bits[0] == Bit::Held(Must::EndsSolid) {
                let last = before(no_space(), Tree::Empty);
                assert(agreed(Dialect::Kusto, no_space()));
                assert(keeping(of, none, no_space()) == no_space());
                assert(agreed(Dialect::Kusto, last) && keeping(of, none, last) == last);
                assert(agreed(Dialect::Kusto, to_solid()));
                assert(keeping(of, none, to_solid()) == to_solid());
                assert(agreed(Dialect::Kusto, group_tree(Must::EndsSolid, number)));
                assert(keeping(of, none, group_tree(Must::EndsSolid, Some(n + 1))) == group_tree(
                    Must::EndsSolid,
                    number,
                ));
            }
            if bits[0] == Bit::Held(Must::HasSolid) {
                let item = one(' ', Case::Exact);
                let solid = before(spaces(), behind_spaces());
                assert(agreed(Dialect::Kusto, item) && keeping(of, none, item) == item);
                assert(captures(item) == 0 && narrowest(item) == 1);
                assert(may_repeat(Dialect::Kusto, item, 0, None, How::Greedy));
                assert(agreed(Dialect::Kusto, spaces()) && keeping(of, none, spaces()) == spaces());
                assert(agreed(Dialect::Kusto, no_space()));
                assert(keeping(of, none, no_space()) == no_space());
                assert(agreed(Dialect::Kusto, behind_spaces()));
                assert(keeping(of, none, behind_spaces()) == behind_spaces());
                assert(agreed(Dialect::Kusto, solid) && keeping(of, none, solid) == solid);
                assert(agreed(Dialect::Kusto, group_tree(Must::HasSolid, number)));
                assert(keeping(of, none, group_tree(Must::HasSolid, Some(n + 1))) == group_tree(
                    Must::HasSolid,
                    number,
                ));
            }
        }
    }
}

/// Engines agree on a class repeated, and it holds no group.
pub(super) proof fn lemma_kept_class(item: Tree, of: Kept, least: nat, most: Option<nat>, how: How)
    requires
        item is One,
    ensures
        agreed(Dialect::Kusto, item),
        keeping(of, Seq::empty(), item) == item,
        agreed(Dialect::Kusto, Tree::Repeat(Box::new(item), least, most, how, true)),
        keeping(of, Seq::empty(), Tree::Repeat(Box::new(item), least, most, how, true))
            == Tree::Repeat(Box::new(item), least, most, how, true),
{
    assert(captures(item) == 0 && narrowest(item) == 1);
    assert(may_repeat(Dialect::Kusto, item, least, most, how));
    let all = Tree::Repeat(Box::new(item), least, most, how, true);
    assert(agreed(Dialect::Kusto, item) && keeping(of, Seq::empty(), item) == item);
    assert(agreed(Dialect::Kusto, all));
    assert(keeping(of, Seq::empty(), all) == all);
}

/// The same for a token, whose group captures where it is asked for.
proof fn lemma_kept_token(kind: Kind, of: Kept, n: nat, number: Option<nat>)
    requires
        number == kept(of, Seq::empty(), n),
    ensures
        agreed(Dialect::Kusto, token_tree(kind, number)),
        keeping(of, Seq::empty(), token_tree(kind, Some(n))) == token_tree(kind, number),
{
    let d = Dialect::Kusto;
    let none = Seq::<(Text, nat)>::empty();
    let empty = Tree::Empty;
    assert(agreed(d, empty) && keeping(of, none, empty) == empty);
    lemma_kept_class(Tree::One(sign_class(), false), of, 0, Some(1), How::Greedy);
    lemma_kept_class(Tree::One(hex_class(), false), of, 0, None, How::Greedy);
    lemma_kept_class(Tree::One(digit_class(), false), of, 1, None, How::Greedy);
    let zero = one('0', Case::Exact);
    let x_one = Tree::One(x_class(), false);
    assert(agreed(d, zero) && keeping(of, none, zero) == zero);
    assert(agreed(d, x_one) && keeping(of, none, x_one) == x_one);
    let tail = before(hex_digits(), empty);
    assert(agreed(d, tail) && keeping(of, none, tail) == tail);
    let second = before(x_one, tail);
    assert(agreed(d, second) && keeping(of, none, second) == second);
    assert(agreed(d, hex_row()) && keeping(of, none, hex_row()) == hex_row());
    assert(agreed(d, digit_row()) && keeping(of, none, digit_row()) == digit_row());
    let either = either_number();
    assert(agreed(d, either) && keeping(of, none, either) == either);
    let after = before(either, empty);
    assert(agreed(d, after) && keeping(of, none, after) == after);
    assert(agreed(d, whole_row()) && keeping(of, none, whole_row()) == whole_row());
    if kind == Kind::Bool {
        lemma_kept_word(true_word(), of);
        lemma_kept_word(false_word(), of);
        let either = Tree::Either(Box::new(word_row(false_word())), Box::new(whole_row()));
        assert(agreed(d, either) && keeping(of, none, either) == either);
        assert(agreed(d, bool_row()) && keeping(of, none, bool_row()) == bool_row());
    }
    if kind == Kind::Guid {
        let open = one('{', Case::Exact);
        let close = one('}', Case::Exact);
        let run = Tree::One(guid_class(), false);
        lemma_kept_class(open, of, 0, Some(1), How::Greedy);
        lemma_kept_class(close, of, 0, Some(1), How::Greedy);
        lemma_kept_class(run, of, 32, None, How::Greedy);
        assert(agreed(d, guid_back()) && keeping(of, none, guid_back()) == guid_back());
        let after = before(guid_run(), guid_back());
        assert(agreed(d, after) && keeping(of, none, after) == after);
        assert(agreed(d, guid_row()) && keeping(of, none, guid_row()) == guid_row());
    }
    if kind == Kind::Real {
        lemma_kept_real(of);
    }
    let body = before(token_row(kind), empty);
    assert(agreed(d, body) && keeping(of, none, body) == body);
}

/// The same for a real's row.
proof fn lemma_kept_real(of: Kept)
    ensures
        agreed(Dialect::Kusto, real_row()),
        keeping(of, Seq::empty(), real_row()) == real_row(),
{
    let d = Dialect::Kusto;
    let none = Seq::<(Text, nat)>::empty();
    let empty = Tree::Empty;
    assert(agreed(d, empty) && keeping(of, none, empty) == empty);
    // The sign and the hexadecimal digits.
    lemma_kept_class(Tree::One(sign_class(), false), of, 0, Some(1), How::Greedy);
    lemma_kept_class(Tree::One(hex_class(), false), of, 0, None, How::Greedy);
    let zero = one('0', Case::Exact);
    let x_one = Tree::One(x_class(), false);
    assert(agreed(d, zero) && keeping(of, none, zero) == zero);
    assert(agreed(d, x_one) && keeping(of, none, x_one) == x_one);
    let tail = before(hex_digits(), empty);
    assert(agreed(d, tail) && keeping(of, none, tail) == tail);
    let second = before(x_one, tail);
    assert(agreed(d, second) && keeping(of, none, second) == second);
    assert(agreed(d, hex_row()) && keeping(of, none, hex_row()) == hex_row());
    // The digits before the `.`.
    let digit = Tree::One(digit_class(), false);
    lemma_kept_class(digit, of, 0, None, How::Greedy);
    lemma_kept_class(digit, of, 1, None, How::Greedy);
    let dot = one('.', Case::Exact);
    assert(agreed(d, dot) && keeping(of, none, dot) == dot);
    let last = before(dot, empty);
    assert(agreed(d, last) && keeping(of, none, last) == last);
    assert(agreed(d, dot_row()) && keeping(of, none, dot_row()) == dot_row());
    assert(captures(dot_row()) == 0 && narrowest(dot_row()) >= 1) by {
        reveal_with_fuel(captures, 4);
        reveal_with_fuel(narrowest, 4);
    }
    assert(may_repeat(d, dot_row(), 0, Some(1), How::Greedy));
    assert(agreed(d, maybe(dot_row())) && keeping(of, none, maybe(dot_row())) == maybe(dot_row()));
    // The exponent.
    let e = Tree::One(e_class(), false);
    assert(agreed(d, e) && keeping(of, none, e) == e);
    let digits_then = before(any_digits(), empty);
    assert(agreed(d, digits_then) && keeping(of, none, digits_then) == digits_then);
    let signed = before(maybe_sign(), digits_then);
    assert(agreed(d, signed) && keeping(of, none, signed) == signed);
    assert(agreed(d, exponent_row()) && keeping(of, none, exponent_row()) == exponent_row());
    assert(captures(exponent_row()) == 0 && narrowest(exponent_row()) >= 1) by {
        reveal_with_fuel(captures, 5);
        reveal_with_fuel(narrowest, 5);
    }
    assert(may_repeat(d, exponent_row(), 0, Some(1), How::Greedy));
    let exp = maybe(exponent_row());
    assert(agreed(d, exp) && keeping(of, none, exp) == exp);
    let behind = before(exp, empty);
    assert(agreed(d, behind) && keeping(of, none, behind) == behind);
    assert(agreed(d, number_tail()) && keeping(of, none, number_tail()) == number_tail());
    assert(agreed(d, mantissa_row()) && keeping(of, none, mantissa_row()) == mantissa_row());
    // The names, and all of it.
    lemma_kept_word(inf_word(), of);
    lemma_kept_word(nan_word(), of);
    assert(agreed(d, name_row()) && keeping(of, none, name_row()) == name_row());
    let both = Tree::Either(Box::new(mantissa_row()), Box::new(name_row()));
    assert(agreed(d, both) && keeping(of, none, both) == both);
    assert(agreed(d, real_either()) && keeping(of, none, real_either()) == real_either());
    let after = before(real_either(), empty);
    assert(agreed(d, after) && keeping(of, none, after) == after);
    assert(agreed(d, real_row()) && keeping(of, none, real_row()) == real_row());
}

/// The same for a word.
pub(super) proof fn lemma_kept_word(w: Seq<(char, char)>, of: Kept)
    ensures
        agreed(Dialect::Kusto, word_row(w)),
        keeping(of, Seq::empty(), word_row(w)) == word_row(w),
    decreases w.len(),
{
    let d = Dialect::Kusto;
    let none = Seq::<(Text, nat)>::empty();
    if w.len() == 0 {
        assert(agreed(d, Tree::Empty) && keeping(of, none, Tree::Empty) == Tree::Empty);
    } else {
        lemma_kept_word(w.skip(1), of);
        let item = Tree::One(pair_class(w[0].0, w[0].1), false);
        assert(agreed(d, item) && keeping(of, none, item) == item);
    }
}

/// `(?s)^` is read as its flag and the start of the text, and a row behind it.
proof fn lemma_head_read(p: Quoted, rest: Text, f0: Flags)
    requires
        ends_in(p, 0, seq!['(', '?', 's', ')', '^'] + rest),
        starts_well(rest),
        f0 == (Flags { dot: false, ..all_lines() }),
    ensures
        row(Dialect::Kusto, p, 0, f0, no_met(), true) == match row(
            Dialect::Kusto,
            p,
            5,
            all_lines(),
            no_met(),
            false,
        ) {
            Some((rest, k, f, met)) => Some((after_start(rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let met = no_met();
    let head = seq!['(', '?', 's', ')', '^'];
    lemma_behind(p, 0, head, rest);
    assert(p[0int] == (head[0], false));
    assert(p[1int] == (head[1], false));
    assert(p[2int] == (head[2], false));
    assert(p[3int] == (head[3], false));
    assert(p[4int] == (head[4], false));
    row_is(d, p, 0, f0, met, true);
    assert(passed(d, p, 0, f0) == Some(0nat));
    assert(starts_flags(p, 0));
    assert(flags(d, p, 3, f, true, true) == Some((f, 3nat)));
    assert(flags(d, p, 2, f0, true, false) == Some((f, 3nat)));
    row_is(d, p, 4, f, met, true);
    part_is(d, p, 4, f, met);
    assert(passed(d, p, 4, f) == Some(4nat));
    assert(part(d, p, 4, f, met) == Some((Tree::At(Place::Start), 5nat, met)));
    lemma_then_plain(p, 5, f, met, Tree::At(Place::Start), rest);
}

/// The whole text is read as the tree.
pub(super) proof fn lemma_whole_read(bits: Seq<Bit>, closed: bool, f0: Flags)
    requires
        f0 == (Flags { dot: false, ..all_lines() }),
    ensures
        ({
            let p = entries(lazy_text(bits, closed));
            &&& unquoted(Dialect::Kusto, lazy_text(bits, closed), false) == Some(p)
            &&& alternatives(Dialect::Kusto, p, 0, f0, no_met()) == Some(
                (after_start(tree_of(bits, 0, true, closed)), p.len(), met_behind(bits, no_met())),
            )
        }),
{
    let d = Dialect::Kusto;
    let text = lazy_text(bits, closed);
    let rest = body(bits, closed);
    reveal_strlit("(?s)^");
    let head = "(?s)^"@;
    assert(head =~= seq!['(', '?', 's', ')', '^']);
    lemma_body_read(bits, closed);
    lemma_unquoted_head(d, head, rest);
    let p = entries(text);
    assert(entries(head) + entries(rest) =~= p);
    assert(ends_in(p, 0, head + rest));
    lemma_behind(p, 0, head, rest);
    lemma_body_starts_well(bits, closed);
    lemma_head_read(p, rest, f0);
    lemma_row(p, 5, no_met(), bits, closed, false);
    alternatives_is(d, p, 0, f0, no_met());
}

} // verus!
