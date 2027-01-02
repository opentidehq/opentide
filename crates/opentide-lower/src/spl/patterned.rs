//! The patterns of `sort`'s keys as data: how one is written ([`written`]), the tree it is read
//! into ([`tree`]), which texts it finds something in ([`fits`]), and where the first match ends
//! and what its groups hold ([`walk`]).
//!
//! [`patterned_reads`](super::patterned_reads) proves that `opentide-semantics` reads the written
//! pattern into the tree, and [`patterned_finds`](super::patterned_finds) that what the tree finds
//! is what `fits` and `walk` say. So a pattern is understood by comparing its text with `written`
//! of a [`Pat`], and its matches by unfolding `fits`, with no step through the engine.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Chars, How, Named, Part, Place, State, Tree, takes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

/// A member of a class: a character, or the characters from one to another.
pub ghost enum Item {
    One(char),
    Range(char, char),
}

/// How often an item stands: once, `?`, `*`, `+`.
pub ghost enum Sign {
    Once,
    Maybe,
    Many,
    Some,
}

/// A pattern.
pub ghost enum Pat {
    /// `^`.
    Start,
    /// `\z`.
    End,
    /// A letter, a digit, a blank or a `-`, which stands for itself.
    One(char),
    /// `\.` and its like.
    Escaped(char),
    /// `\d`.
    Digit,
    /// `[…]`, or with `true` `[^…]`.
    Class(bool, Seq<Item>),
    /// `(?:…)`.
    Plain(Box<Pat>),
    /// `(…)`.
    Held(Box<Pat>),
    /// The end of a row.
    Nothing,
    /// An item, how often it stands, and the rest of the row.
    Then(Box<Pat>, Sign, Box<Pat>),
    /// A row, `|`, and more rows.
    Either(Box<Pat>, Box<Pat>),
}

// ---- As it is written
/// A character of a class as it is written.
pub open spec fn spelled(c: char) -> Text {
    if c == '\t' {
        seq!['\\', 't']
    } else if c == '\r' {
        seq!['\\', 'r']
    } else {
        seq![c]
    }
}

pub open spec fn item_text(of: Item) -> Text {
    match of {
        Item::One(c) => spelled(c),
        Item::Range(low, high) => spelled(low) + seq!['-'] + spelled(high),
    }
}

pub open spec fn items_text(of: Seq<Item>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        item_text(of[0]) + items_text(of.skip(1))
    }
}

pub open spec fn sign_text(of: Sign) -> Text {
    match of {
        Sign::Once => Seq::empty(),
        Sign::Maybe => seq!['?'],
        Sign::Many => seq!['*'],
        Sign::Some => seq!['+'],
    }
}

/// The text of a pattern.
pub open spec fn written(p: Pat) -> Text
    decreases p,
{
    match p {
        Pat::Start => seq!['^'],
        Pat::End => seq!['\\', 'z'],
        Pat::One(c) => seq![c],
        Pat::Escaped(c) => seq!['\\', c],
        Pat::Digit => seq!['\\', 'd'],
        Pat::Class(negated, items) => (if negated {
            seq!['[', '^']
        } else {
            seq!['[']
        }) + items_text(items) + seq![']'],
        Pat::Plain(a) => seq!['(', '?', ':'] + written(*a) + seq![')'],
        Pat::Held(a) => seq!['('] + written(*a) + seq![')'],
        Pat::Nothing => Seq::empty(),
        Pat::Then(a, sign, b) => written(*a) + sign_text(sign) + written(*b),
        Pat::Either(a, b) => written(*a) + seq!['|'] + written(*b),
    }
}

// ---- What is a pattern
pub open spec fn ascii_letter(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z'
}

pub open spec fn ascii_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// A character that is itself in a class, wherever it stands there.
pub open spec fn plain_member(c: char) -> bool {
    ascii_letter(c) || ascii_digit(c) || c == ' ' || c == '+' || c == '.'
}

/// Whether the members of a class are read as they are: a `-` stands first or last.
pub open spec fn items_read(of: Seq<Item>) -> bool {
    &&& of.len() > 0
    &&& forall|i: int|
        0 <= i < of.len() ==> match #[trigger] of[i] {
            Item::One(c) => plain_member(c) || (c == '-' && (i == of.len() - 1)),
            Item::Range(low, high) => low <= high && (low == '\t' && high == '\r' || (ascii_digit(
                low,
            ) || ascii_letter(low)) && (ascii_digit(high) || ascii_letter(high))),
        }
}

/// What takes one character.
pub open spec fn is_one(p: Pat) -> bool {
    p is One || p is Escaped || p is Digit || p is Class
}

/// Whether a pattern of one of these shapes is read: 0 for an item, 1 for a row, 2 for rows with
/// `|` between them. A sign stands behind what takes one character; `?` also behind `(?:…)`.
pub open spec fn is_read(p: Pat, level: nat) -> bool
    decreases p,
{
    match p {
        Pat::Start | Pat::End | Pat::Digit => level == 0,
        Pat::One(c) => level == 0 && (ascii_letter(c) || ascii_digit(c) || c == ' ' || c == '-'),
        Pat::Escaped(c) => level == 0 && c == '.',
        Pat::Class(_, items) => level == 0 && items_read(items),
        Pat::Plain(a) | Pat::Held(a) => level == 0 && is_read(*a, 2),
        Pat::Nothing => level == 1 || level == 2,
        Pat::Then(a, sign, b) => {
            &&& level == 1 || level == 2
            &&& is_read(*a, 0) && is_read(*b, 1)
            &&& sign is Once || is_one(*a) || (sign is Maybe && *a is Plain)
        },
        Pat::Either(a, b) => level == 2 && is_read(*a, 1) && is_read(*b, 2),
    }
}

// ---- The tree
pub open spec fn part_of(of: Item) -> Part {
    match of {
        Item::One(c) => Part { of: Chars::Range(c, c), negated: false, case: Case::Exact },
        Item::Range(low, high) => Part {
            of: Chars::Range(low, high),
            negated: false,
            case: Case::Exact,
        },
    }
}

/// How many groups a pattern has.
pub open spec fn groups(p: Pat) -> nat
    decreases p,
{
    match p {
        Pat::Plain(a) => groups(*a),
        Pat::Held(a) => 1 + groups(*a),
        Pat::Then(a, _, b) => groups(*a) + groups(*b),
        Pat::Either(a, b) => groups(*a) + groups(*b),
        _ => 0,
    }
}

pub open spec fn signed(of: Tree, sign: Sign) -> Tree {
    match sign {
        Sign::Once => of,
        Sign::Maybe => Tree::Repeat(Box::new(of), 0, Some(1nat), How::Greedy, false),
        Sign::Many => Tree::Repeat(Box::new(of), 0, None, How::Greedy, false),
        Sign::Some => Tree::Repeat(Box::new(of), 1, None, How::Greedy, false),
    }
}

/// What a pattern is read into, `n` groups being opened before it; `seen` where what a group
/// holds is asked for.
pub open spec fn tree(p: Pat, n: nat, seen: bool) -> Tree
    decreases p,
{
    match p {
        Pat::Start => Tree::At(Place::Start),
        Pat::End => Tree::At(Place::End),
        Pat::One(c) | Pat::Escaped(c) => Tree::One(seq![part_of(Item::One(c))], false),
        Pat::Digit => Tree::One(
            seq![Part { of: Chars::Of(Named::Digit), negated: false, case: Case::Exact }],
            false,
        ),
        Pat::Class(negated, items) => Tree::One(items.map_values(|i: Item| part_of(i)), negated),
        Pat::Plain(a) => tree(*a, n, seen),
        Pat::Held(a) => Tree::Group(
            if seen {
                Some(n + 1)
            } else {
                None
            },
            Box::new(tree(*a, n + 1, seen)),
        ),
        Pat::Nothing => Tree::Empty,
        Pat::Then(a, sign, b) => Tree::Row(
            Box::new(signed(tree(*a, n, seen), sign)),
            Box::new(tree(*b, n + groups(*a), seen)),
        ),
        Pat::Either(a, b) => Tree::Either(
            Box::new(tree(*a, n, seen)),
            Box::new(tree(*b, n + groups(*a), seen)),
        ),
    }
}

// ---- What it finds
pub open spec fn item_has(of: Item, c: char) -> bool {
    match of {
        Item::One(d) => c == d,
        Item::Range(low, high) => low <= c <= high,
    }
}

/// Whether some member of a class has a character.
pub open spec fn items_have(of: Seq<Item>, c: char) -> bool
    decreases of.len(),
{
    of.len() > 0 && (item_has(of[0], c) || items_have(of.skip(1), c))
}

/// Whether what takes one character takes this one.
pub open spec fn has(p: Pat, c: char) -> bool {
    match p {
        Pat::One(d) | Pat::Escaped(d) => c == d,
        Pat::Digit => ascii_digit(c),
        Pat::Class(negated, items) => negated != items_have(items, c),
        _ => false,
    }
}

/// Whether each character from `i` to `j` is one that `p` takes.
pub open spec fn all_have(p: Pat, s: Text, i: nat, j: nat) -> bool {
    i <= j <= s.len() && forall|k: int| i <= k < j ==> has(p, #[trigger] s[k])
}

/// Whether an item with its sign leads from one place of a text to another.
pub open spec fn item_fits(p: Pat, sign: Sign, s: Text, i: nat, j: nat) -> bool
    decreases p, 1nat,
{
    match sign {
        Sign::Once => fits(p, s, i, j),
        Sign::Maybe => i == j || fits(p, s, i, j),
        Sign::Many => all_have(p, s, i, j),
        Sign::Some => all_have(p, s, i, j) && i < j,
    }
}

/// A place where an item ends and the rest of its row starts. It says nothing: it is a name by
/// which a proof takes the place out of [`fits`], whose own calls of itself no proof can name.
pub open spec fn middle(m: nat) -> bool {
    true
}

/// Whether a pattern leads from one place of a text to another.
pub open spec fn fits(p: Pat, s: Text, i: nat, j: nat) -> bool
    decreases p, 0nat,
{
    match p {
        Pat::Start => i == j && i == 0,
        Pat::End => i == j && i == s.len(),
        Pat::One(_) | Pat::Escaped(_) | Pat::Digit | Pat::Class(..) => i < s.len() && j == i + 1
            && has(p, s[i as int]),
        Pat::Plain(a) | Pat::Held(a) => fits(*a, s, i, j),
        Pat::Nothing => i == j,
        Pat::Then(a, sign, b) => exists|m: nat|
            #![trigger middle(m)]
            #![trigger item_fits(*a, sign, s, i, m), fits(*b, s, m, j)]
            middle(m) && item_fits(*a, sign, s, i, m) && fits(*b, s, m, j),
        Pat::Either(a, b) => fits(*a, s, i, j) || fits(*b, s, i, j),
    }
}

/// Whether a pattern leads anywhere from a place.
pub open spec fn leads(p: Pat, s: Text, i: nat) -> bool {
    exists|j: nat| #[trigger] fits(p, s, i, j)
}

/// Whether a pattern is a row that starts with `^`.
pub open spec fn from_start(p: Pat) -> bool {
    p matches Pat::Then(a, sign, _) && *a is Start && sign is Once
}

/// Where the run of characters that `p` takes ends.
pub open spec fn run_to(p: Pat, s: Text, i: nat) -> nat
    decreases s.len() - i,
{
    if i < s.len() && has(p, s[i as int]) {
        run_to(p, s, i + 1)
    } else {
        i
    }
}

/// Where a pattern leads first, without a step back: none where that is not enough to tell.
/// `n` groups were opened before it.
pub open spec fn walk(p: Pat, n: nat, s: Text, st: State) -> Option<State>
    decreases p,
{
    match p {
        Pat::Start | Pat::End | Pat::Nothing => if fits(p, s, st.at, st.at) {
            Some(st)
        } else {
            None
        },
        Pat::One(_) | Pat::Escaped(_) | Pat::Digit | Pat::Class(..) => if st.at < s.len() && has(
            p,
            s[st.at as int],
        ) {
            Some(State { at: st.at + 1, groups: st.groups })
        } else {
            None
        },
        Pat::Plain(a) => walk(*a, n, s, st),
        Pat::Held(a) => match walk(*a, n + 1, s, st) {
            Some(x) => Some(
                State { at: x.at, groups: x.groups.update(n as int, Some((st.at, x.at))) },
            ),
            None => None,
        },
        Pat::Then(a, sign, b) => {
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
            match next {
                Some(x) => walk(*b, n + groups(*a), s, x),
                None => None,
            }
        },
        Pat::Either(a, b) => if leads(*a, s, st.at) {
            walk(*a, n, s, st)
        } else {
            walk(*b, n + groups(*a), s, st)
        },
    }
}

} // verus!
