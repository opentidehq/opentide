//! A regular expression once it is read (specs/mir.md, "Regular expressions"):
//! its parts in one list, each behind those it is made of, so that nothing here
//! goes as deep as a pattern nests.

use vstd::prelude::*;

use opentide_semantics::pattern::{Chars, How, Named, Part, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Tree, alike, among, holds, in_part, takes, word_character};
use opentide_semantics::unicode::Property;
use opentide_semantics::words::Case;

use crate::unicode::{category, fellows, has};

/// A part of a pattern. A number is the place of the part it is made of.
#[verus_verify]
pub enum Node {
    /// Nothing.
    Empty,
    /// One character: of some parts of a class, or of none of them.
    One(Vec<Part>, bool),
    /// A place.
    At(Place),
    /// What a group holds.
    Back(usize, Case),
    /// One behind the other.
    Row(usize, usize),
    /// Alternatives.
    Either(usize, usize),
    /// A group.
    Group(Option<usize>, usize),
    /// A repetition.
    Repeat(usize, u32, Option<u32>, How, bool),
    /// `(?>…)`.
    Atomic(usize),
    /// A look ahead.
    Ahead(usize, bool),
    /// A look behind.
    Behind(usize, bool, usize, usize),
    /// Lucene's `&`.
    Both(usize, usize),
    /// Lucene's `~`.
    Not(usize),
    /// Lucene's `<n-m>`.
    Number(u64, u64, usize),
}

verus! {

/// A number that may not be there, as the definition has it.
pub open spec fn count_of(n: Option<u32>) -> Option<nat> {
    match n {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// The same of a group's number.
pub open spec fn number_of(n: Option<usize>) -> Option<nat> {
    match n {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// One that another is made of.
pub open spec fn part_of(of: Seq<Node>, i: nat, j: usize) -> Box<Tree>
    decreases i, 0nat,
{
    if j < i {
        Box::new(tree_of(of, j as nat))
    } else {
        Box::new(Tree::Empty)
    }
}

/// The tree of the part at a place.
pub open spec fn tree_of(of: Seq<Node>, i: nat) -> Tree
    decreases i, 1nat,
{
    if i >= of.len() {
        Tree::Empty
    } else {
        match of[i as int] {
            Node::Empty => Tree::Empty,
            Node::One(parts, negated) => Tree::One(parts@, negated),
            Node::At(place) => Tree::At(place),
            Node::Back(n, case) => Tree::Back(n as nat, case),
            Node::Row(a, b) => Tree::Row(part_of(of, i, a), part_of(of, i, b)),
            Node::Either(a, b) => Tree::Either(part_of(of, i, a), part_of(of, i, b)),
            Node::Group(n, a) => Tree::Group(number_of(n), part_of(of, i, a)),
            Node::Repeat(a, least, most, how, once) => Tree::Repeat(
                part_of(of, i, a),
                least as nat,
                count_of(most),
                how,
                once,
            ),
            Node::Atomic(a) => Tree::Atomic(part_of(of, i, a)),
            Node::Ahead(a, negated) => Tree::Ahead(part_of(of, i, a), negated),
            Node::Behind(a, negated, least, most) => Tree::Behind(
                part_of(of, i, a),
                negated,
                least as nat,
                most as nat,
            ),
            Node::Both(a, b) => Tree::Both(part_of(of, i, a), part_of(of, i, b)),
            Node::Not(a) => Tree::Not(part_of(of, i, a)),
            Node::Number(low, high, wide) => Tree::Number(low as nat, high as nat, wide as nat),
        }
    }
}

/// Whether the parts that one is made of stand before it.
pub open spec fn is_behind(of: Node, i: nat) -> bool {
    match of {
        Node::Row(a, b) | Node::Either(a, b) | Node::Both(a, b) => a < i && b < i,
        Node::Group(_, a)
        | Node::Repeat(a, _, _, _, _)
        | Node::Atomic(a)
        | Node::Ahead(a, _)
        | Node::Behind(a, _, _, _)
        | Node::Not(a) => a < i,
        _ => true,
    }
}

/// Whether each part stands behind those it is made of.
pub open spec fn in_order(of: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_behind(#[trigger] of[i], i as nat)
}

/// More parts do not change the ones before them.
pub(crate) proof fn lemma_prefix(a: Seq<Node>, b: Seq<Node>, i: nat)
    requires
        a.is_prefix_of(b),
        i < a.len(),
    ensures
        tree_of(a, i) == tree_of(b, i),
    decreases i,
{
    assert(a[i as int] == b[i as int]);
    assert forall|j: usize| #[trigger] part_of(a, i, j) == part_of(b, i, j) by {
        if j < i {
            lemma_prefix(a, b, j as nat);
        }
    }
    match a[i as int] {
        Node::Row(x, y) | Node::Either(x, y) | Node::Both(x, y) => {
            assert(part_of(a, i, x) == part_of(b, i, x));
            assert(part_of(a, i, y) == part_of(b, i, y));
        },
        Node::Group(_, x)
        | Node::Repeat(x, _, _, _, _)
        | Node::Atomic(x)
        | Node::Ahead(x, _)
        | Node::Behind(x, _, _, _)
        | Node::Not(x) => {
            assert(part_of(a, i, x) == part_of(b, i, x));
        },
        _ => {},
    }
}

} // verus!

/// Whether a set with a name has a character.
#[verus_spec(r =>
    ensures
        r == among(of, c),
)]
pub(crate) fn is_among(of: Named, c: char) -> bool {
    proof! {
        reveal(among);
        reveal(opentide_semantics::unicode::unicode_space);
    }
    let n = c as u32;
    let digit = '0' <= c && c <= '9';
    let upper = 'A' <= c && c <= 'Z';
    let lower = 'a' <= c && c <= 'z';
    let line_end = n == 0x0A || n == 0x0D || n == 0x85 || n == 0x2028 || n == 0x2029;
    match of {
        Named::Any => true,
        Named::Digit => digit,
        Named::Word => digit || upper || lower || c == '_',
        Named::WordFolded => digit || upper || lower || c == '_' || n == 0x17F || n == 0x212A,
        Named::SpaceRe2 => n == 0x09 || n == 0x0A || n == 0x0C || n == 0x0D || n == 0x20,
        Named::SpacePerl => (0x09 <= n && n <= 0x0D) || n == 0x20,
        Named::SpaceLucene => n == 0x09 || n == 0x0A || n == 0x0D || n == 0x20,
        Named::Horizontal => {
            n == 0x09
                || n == 0x20
                || n == 0xA0
                || n == 0x1680
                || n == 0x180E
                || (0x2000 <= n && n <= 0x200A)
                || n == 0x202F
                || n == 0x205F
                || n == 0x3000
        }
        Named::Vertical => line_end || n == 0x0B || n == 0x0C,
        Named::LineEnd => line_end,
        Named::Alpha => upper || lower,
        Named::Alnum => digit || upper || lower,
        Named::Upper => upper,
        Named::Lower => lower,
        Named::Blank => n == 0x09 || n == 0x20,
        Named::Punct => {
            ('!' <= c && c <= '/')
                || (':' <= c && c <= '@')
                || ('[' <= c && c <= '`')
                || ('{' <= c && c <= '~')
        }
        Named::Xdigit => digit || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f'),
        Named::Cntrl => n <= 0x1F || n == 0x7F,
        Named::Graph => '!' <= c && c <= '~',
        Named::Print => ' ' <= c && c <= '~',
        Named::UnicodeDigit => is_digit(c),
        Named::UnicodeSpace => has(Property::Space, c),
        Named::UnicodeWord => is_word_character(c) || n == 0x200C || n == 0x200D,
        Named::Category(first, second) => {
            let (a, b) = category(c);
            a == first
                && match second {
                    Some(second) => b == second,
                    None => true,
                }
        }
    }
}

/// Whether a character has the category `Nd`.
#[verus_spec(r =>
    ensures
        r == (opentide_semantics::unicode::category(c) == ('N', 'd')),
)]
pub(crate) fn is_digit(c: char) -> bool {
    let (a, b) = category(c);
    a == 'N' && b == 'd'
}

/// Whether it is a word character that is no joiner.
#[verus_spec(r =>
    ensures
        r == word_character(c),
)]
pub(crate) fn is_word_character(c: char) -> bool {
    let (a, b) = category(c);
    a == 'M' || (a == 'N' && b == 'd') || (a == 'P' && b == 'c') || has(Property::Alphabetic, c)
}

/// Whether a part's characters are these, before letter case.
#[verus_spec(r =>
    ensures
        r == holds(of, c),
)]
fn has_char(of: Chars, c: char) -> bool {
    match of {
        Chars::Range(low, high) => low <= c && c <= high,
        Chars::Of(name) => is_among(name, c),
    }
}

/// The characters that are the same under a letter case.
#[verus_spec(r =>
    ensures
        forall|x: char| r@.contains(x) <==> #[trigger] alike(case, c, x),
)]
pub(crate) fn same_as(case: Case, c: char) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    match case {
        Case::Simple => return fellows(c),
        Case::Ascii => {
            out.push(c);
            let other = if 'A' <= c && c <= 'Z' {
                crate::matching::lower(c)
            } else if 'a' <= c && c <= 'z' {
                (c as u8 - 32) as char
            } else {
                c
            };
            out.push(other);
            proof! {
                assert(out@[0] == c && out@[1] == other);
                assert forall|x: char| out@.contains(x) <==> #[trigger] alike(case, c, x) by {
                    if out@.contains(x) {
                        let k = choose|k: int| 0 <= k < out@.len() && out@[k] == x;
                        assert(k == 0 || k == 1);
                    }
                }
            }
        }
        _ => {
            out.push(c);
            proof! {
                assert(out@[0] == c);
            }
        }
    }
    out
}

/// Whether a character of the text is in a class.
#[verus_spec(r =>
    ensures
        r == takes(parts@, negated, c),
)]
#[inline(always)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::inline_always,
        reason = "a search asks it at each character, and is 2% slower with a call (#5371)"
    )
)]
pub(crate) fn is_taken(parts: &Vec<Part>, negated: bool, c: char) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|j: int| 0 <= j < i ==> !in_part(#[trigger] parts@[j], c),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        if is_in_part(parts[i], c) {
            return !negated;
        }
        i += 1;
    }
    negated
}

/// Whether it is in a part of one.
#[verus_spec(r =>
    ensures
        r == in_part(of, c),
)]
fn is_in_part(of: Part, c: char) -> bool {
    if matches!(of.case, Case::Exact | Case::Full) {
        let found = has_char(of.of, c);
        proof! { assert(alike(of.case, c, c)); }
        return of.negated != found;
    }
    let same = same_as(of.case, c);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= same@.len(),
            forall|x: char| same@.contains(x) <==> #[trigger] alike(of.case, c, x),
            forall|j: int| 0 <= j < i ==> !holds(of.of, #[trigger] same@[j]),
        decreases same@.len() - i,
    ))]
    while i < same.len() {
        if has_char(of.of, same[i]) {
            proof! { assert(same@.contains(same@[i as int])); }
            return !of.negated;
        }
        i += 1;
    }
    of.negated
}
