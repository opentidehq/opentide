//! The tree that the reader reads a list of bits as: one for each bit, and those of the
//! tokens' patterns.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// `.*?`, where `.` takes every character.
pub open spec fn any_lazy() -> Tree {
    Tree::Repeat(Box::new(Tree::One(Seq::empty(), true)), 0, None, How::Lazy, true)
}

/// One item and what stands behind it.
pub open spec fn before(a: Tree, b: Tree) -> Tree {
    Tree::Row(Box::new(a), Box::new(b))
}

/// A text and what stands behind it.
pub open spec fn letters_then(t: Text, rest: Tree) -> Tree
    decreases t.len(),
{
    if t.len() == 0 {
        rest
    } else {
        before(one(t[0], Case::Exact), letters_then(t.skip(1), rest))
    }
}

/// `(.*?)` as the group of a number, or of none.
pub open spec fn held_any(number: Option<nat>) -> Tree {
    Tree::Group(number, Box::new(before(any_lazy(), Tree::Empty)))
}

/// ` *`.
pub open spec fn spaces() -> Tree {
    Tree::Repeat(Box::new(one(' ', Case::Exact)), 0, None, How::Greedy, true)
}

/// `[^ ]`.
pub open spec fn no_space() -> Tree {
    Tree::One(seq![Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact }], true)
}

/// `[^ ].*?`.
pub open spec fn behind_spaces() -> Tree {
    before(no_space(), before(any_lazy(), Tree::Empty))
}

/// `.*?[^ ]`.
pub open spec fn to_solid() -> Tree {
    before(any_lazy(), before(no_space(), Tree::Empty))
}

/// `(.*?)`, `( *[^ ].*?)` or `(.*?[^ ])`.
pub open spec fn group_tree(must: Must, number: Option<nat>) -> Tree {
    match must {
        Must::Any => held_any(number),
        Must::HasSolid => Tree::Group(number, Box::new(before(spaces(), behind_spaces()))),
        Must::EndsSolid => Tree::Group(number, Box::new(to_solid())),
    }
}

/// `\s`.
pub open spec fn white_one() -> Tree {
    Tree::One(seq![set(Named::UnicodeSpace, false)], false)
}

/// `[^\S ]`.
pub open spec fn white_but_space() -> Tree {
    Tree::One(
        seq![
            set(Named::UnicodeSpace, true),
            Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact },
        ],
        true,
    )
}

/// `\s*`.
pub open spec fn blank_tree() -> Tree {
    Tree::Repeat(Box::new(white_one()), 0, None, How::Greedy, true)
}

/// What one pass of `\s*?` or `[^\S ]*?` takes.
pub open spec fn gap_one(but_space: bool) -> Tree {
    if but_space {
        white_but_space()
    } else {
        white_one()
    }
}

/// `\s*?` or `[^\S ]*?`.
pub open spec fn gap_tree(but_space: bool) -> Tree {
    Tree::Repeat(Box::new(gap_one(but_space)), 0, None, How::Lazy, true)
}

/// A range of characters, as a class has it.
pub open spec fn range(low: char, high: char) -> Part {
    Part { of: Chars::Range(low, high), negated: false, case: Case::Exact }
}

/// `[-+]`.
pub open spec fn sign_class() -> Seq<Part> {
    seq![range('-', '-'), range('+', '+')]
}

/// `[xX]`.
pub open spec fn x_class() -> Seq<Part> {
    seq![range('x', 'x'), range('X', 'X')]
}

/// `[0-9a-fA-F]`.
pub open spec fn hex_class() -> Seq<Part> {
    seq![range('0', '9'), range('a', 'f'), range('A', 'F')]
}

/// `[0-9]`.
pub open spec fn digit_class() -> Seq<Part> {
    seq![range('0', '9')]
}

/// `[-+]?`.
pub open spec fn maybe_sign() -> Tree {
    Tree::Repeat(Box::new(Tree::One(sign_class(), false)), 0, Some(1), How::Greedy, true)
}

/// `[0-9a-fA-F]*`.
pub open spec fn hex_digits() -> Tree {
    Tree::Repeat(Box::new(Tree::One(hex_class(), false)), 0, None, How::Greedy, true)
}

/// `[0-9]+`.
pub open spec fn digits() -> Tree {
    Tree::Repeat(Box::new(Tree::One(digit_class(), false)), 1, None, How::Greedy, true)
}

/// `0[xX][0-9a-fA-F]*`.
pub open spec fn hex_row() -> Tree {
    before(
        one('0', Case::Exact),
        before(Tree::One(x_class(), false), before(hex_digits(), Tree::Empty)),
    )
}

/// `[0-9]+`, as an alternative.
pub open spec fn digit_row() -> Tree {
    before(digits(), Tree::Empty)
}

/// `0[xX][0-9a-fA-F]*|[0-9]+`.
pub open spec fn either_number() -> Tree {
    Tree::Either(Box::new(hex_row()), Box::new(digit_row()))
}

/// `[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)`.
pub open spec fn whole_row() -> Tree {
    before(maybe_sign(), before(either_number(), Tree::Empty))
}

/// A class of a letter's two forms.
pub open spec fn pair_class(a: char, b: char) -> Seq<Part> {
    seq![range(a, a), range(b, b)]
}

/// A word, a class for each letter.
pub open spec fn word_row(w: Seq<(char, char)>) -> Tree
    decreases w.len(),
{
    if w.len() == 0 {
        Tree::Empty
    } else {
        before(Tree::One(pair_class(w[0].0, w[0].1), false), word_row(w.skip(1)))
    }
}

/// `true`, `false` or a whole number.
pub open spec fn bool_row() -> Tree {
    Tree::Either(
        Box::new(word_row(true_word())),
        Box::new(Tree::Either(Box::new(word_row(false_word())), Box::new(whole_row()))),
    )
}

/// `[-0-9A-Fa-f]`.
pub open spec fn guid_class() -> Seq<Part> {
    seq![range('-', '-'), range('0', '9'), range('A', 'F'), range('a', 'f')]
}

/// A character or none: `\{?` and `\}?`.
pub open spec fn maybe_char(c: char) -> Tree {
    Tree::Repeat(Box::new(one(c, Case::Exact)), 0, Some(1), How::Greedy, true)
}

/// `[-0-9A-Fa-f]{32,}`.
pub open spec fn guid_run() -> Tree {
    Tree::Repeat(Box::new(Tree::One(guid_class(), false)), 32, None, How::Greedy, true)
}

/// `\}?`.
pub open spec fn guid_back() -> Tree {
    before(maybe_char('}'), Tree::Empty)
}

/// `\{?[-0-9A-Fa-f]{32,}\}?`.
pub open spec fn guid_row() -> Tree {
    before(maybe_char('{'), before(guid_run(), guid_back()))
}

/// `.` behind digits: `[0-9]*\.`.
pub open spec fn dot_row() -> Tree {
    before(
        Tree::Repeat(Box::new(Tree::One(digit_class(), false)), 0, None, How::Greedy, true),
        before(one('.', Case::Exact), Tree::Empty),
    )
}

/// `[eE]`.
pub open spec fn e_class() -> Seq<Part> {
    seq![range('e', 'e'), range('E', 'E')]
}

/// `[0-9]*`.
pub open spec fn any_digits() -> Tree {
    Tree::Repeat(Box::new(Tree::One(digit_class(), false)), 0, None, How::Greedy, true)
}

/// `[eE][-+]?[0-9]*`.
pub open spec fn exponent_row() -> Tree {
    before(Tree::One(e_class(), false), before(maybe_sign(), before(any_digits(), Tree::Empty)))
}

/// An item or none: `(?:…)?`.
pub open spec fn maybe(item: Tree) -> Tree {
    Tree::Repeat(Box::new(item), 0, Some(1), How::Greedy, true)
}

/// `[0-9]+(?:[eE][-+]?[0-9]*)?`.
pub open spec fn number_tail() -> Tree {
    before(digits(), before(maybe(exponent_row()), Tree::Empty))
}

/// `(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?`.
pub open spec fn mantissa_row() -> Tree {
    before(maybe(dot_row()), number_tail())
}

/// `inf|nan`.
pub open spec fn name_row() -> Tree {
    Tree::Either(Box::new(word_row(inf_word())), Box::new(word_row(nan_word())))
}

/// What stands behind a real's sign.
pub open spec fn real_either() -> Tree {
    Tree::Either(
        Box::new(hex_row()),
        Box::new(Tree::Either(Box::new(mantissa_row()), Box::new(name_row()))),
    )
}

/// `[-+]?(?:…)`.
pub open spec fn real_row() -> Tree {
    before(maybe_sign(), before(real_either(), Tree::Empty))
}

/// What stands inside `(?:` and `)`.
pub open spec fn token_row(kind: Kind) -> Tree {
    match kind {
        Kind::Whole => whole_row(),
        Kind::Bool => bool_row(),
        Kind::Guid => guid_row(),
        Kind::Real => real_row(),
    }
}

/// `((?:TOKEN))` as the group of a number, or of none.
pub open spec fn token_tree(kind: Kind, number: Option<nat>) -> Tree {
    Tree::Group(number, Box::new(before(token_row(kind), Tree::Empty)))
}

/// What such a pattern is read as behind its `^`, `n` groups being before it. Where nobody asks
/// what a group holds, none captures (`seen`).
pub open spec fn tree_of(bits: Seq<Bit>, n: nat, seen: bool, closed: bool) -> Tree
    decreases bits.len(),
{
    if bits.len() == 0 {
        if closed {
            before(Tree::At(Place::End), Tree::Empty)
        } else {
            Tree::Empty
        }
    } else {
        match bits[0] {
            Bit::Letters(t) => letters_then(t, tree_of(bits.skip(1), n, seen, closed)),
            Bit::Any => before(any_lazy(), tree_of(bits.skip(1), n, seen, closed)),
            Bit::Held(must) => before(
                group_tree(
                    must,
                    if seen {
                        Some(n + 1)
                    } else {
                        None
                    },
                ),
                tree_of(bits.skip(1), n + 1, seen, closed),
            ),
            Bit::Blank => before(blank_tree(), tree_of(bits.skip(1), n, seen, closed)),
            Bit::Token(kind) => before(
                token_tree(
                    kind,
                    if seen {
                        Some(n + 1)
                    } else {
                        None
                    },
                ),
                tree_of(bits.skip(1), n + 1, seen, closed),
            ),
            Bit::Gap(but_space) => before(
                gap_tree(but_space),
                tree_of(bits.skip(1), n, seen, closed),
            ),
        }
    }
}

} // verus!
