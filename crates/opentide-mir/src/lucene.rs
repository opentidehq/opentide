//! How a regular expression of Lucene is read (specs/mir.md, "Lucene's
//! syntax").
//!
//! Each function does what the one with its name does in the definition: it
//! takes the place it reads from and gives the one behind what it read, or
//! `None` for a pattern that is not read. What stands in a row, and what stands
//! between `|` or `&`, is read in a loop: only a group goes one deeper.

#![cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::many_single_char_names,
        reason = "a pattern `p`, a dialect `d`, flags `f` and places `i`, `j`, `k`, as the definition has them"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::lucene as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::Tree;
use opentide_semantics::pattern::{Chars, How, Named, Part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::words::Case;

use crate::budget::MOST_NESTED;
use crate::built::{add, alone, as_both, as_either, as_row, one};
#[cfg(verus_keep_ghost)]
use crate::built::{
    are_in, both_of, either_of, is_leaf, leaf, lemma_both, lemma_either, lemma_row, lemma_trees,
    row_of, trees,
};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::leads::is_short;
use crate::perl::{LONGEST, set};
use crate::tree::{Node, is_among};
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, in_order, is_behind, lemma_prefix, tree_of};

verus! {

/// Whether a place is one of a pattern that is read, or just behind it.
spec fn fits(p: Seq<char>, i: nat) -> bool {
    p.len() <= 0x1_0000 && i <= p.len() + 16
}

/// Whether what is read from a place ends behind it.
spec fn is_on(p: Seq<char>, i: nat, j: nat) -> bool {
    i < j <= p.len()
}

/// Whether parts were added, and none was changed.
spec fn grows(a: Seq<Node>, b: Seq<Node>) -> bool {
    a.is_prefix_of(b) && in_order(b)
}

/// Whether it is known of the first parts if they may match nothing at all.
spec fn are_known(of: Seq<Node>, none: Seq<bool>) -> bool {
    &&& none.len() <= of.len()
    &&& forall|i: int|
        0 <= i < none.len() ==> #[trigger] none[i] == formal::may_be_none(tree_of(of, i as nat))
}

/// It stays so.
proof fn lemma_known(a: Seq<Node>, b: Seq<Node>, none: Seq<bool>)
    requires
        a.is_prefix_of(b),
        are_known(a, none),
    ensures
        are_known(b, none),
{
    assert forall|i: int| 0 <= i < none.len() implies #[trigger] none[i] == formal::may_be_none(
        tree_of(b, i as nat),
    ) by {
        lemma_prefix(a, b, i as nat);
    }
}

} // verus!

/// The character at a place, where one stands.
#[verus_spec(r =>
    ensures
        r == formal::here(p@, i as nat),
        r is Some ==> i < p@.len(),
)]
fn here(p: &[char], i: usize) -> Option<char> {
    if i < p.len() { Some(p[i]) } else { None }
}

/// Whether this character stands at a place.
#[verus_spec(r =>
    ensures
        r == (formal::here(p@, i as nat) == Some(c)),
        r ==> i < p@.len(),
)]
fn stands(p: &[char], i: usize, c: char) -> bool {
    i < p.len() && p[i] == c
}

/// Learns of the parts that were added if they may match nothing at all.
#[verus_spec(
    requires
        in_order(of@),
        are_known(of@, old(none)@),
    ensures
        are_known(of@, final(none)@),
        final(none)@.len() == of@.len(),
)]
fn learn(of: &Vec<Node>, none: &mut Vec<bool>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_order(of@),
            are_known(of@, none@),
        decreases of@.len() - none@.len(),
    ))]
    while none.len() < of.len() {
        let i = none.len();
        proof! { assert(is_behind(of@[i as int], i as nat)); }
        let next = match &of[i] {
            Node::Both(..) | Node::Not(_) => true,
            Node::One(parts, negated) => parts.is_empty() && !*negated,
            Node::Row(a, b) | Node::Either(a, b) => {
                proof! {
                    assert(none@[*a as int] == formal::may_be_none(tree_of(of@, *a as nat)));
                    assert(none@[*b as int] == formal::may_be_none(tree_of(of@, *b as nat)));
                }
                none[*a] || none[*b]
            }
            Node::Repeat(a, _, _, _, _) => {
                proof! { assert(none@[*a as int] == formal::may_be_none(tree_of(of@, *a as nat))); }
                none[*a]
            }
            _ => false,
        };
        none.push(next);
    }
}

/// One to nine digits, how many, and the place behind them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((n, many, j)) => formal::number(p@, i as nat) == Some((n as nat, many as nat, j as nat))
                && is_on(p@, i as nat, j as nat) && n <= 999_999_999,
            None => formal::number(p@, i as nat) is None,
        },
)]
fn number(p: &[char], i: usize) -> Option<(u64, usize, usize)> {
    if i >= p.len() {
        proof! {
            if i == p@.len() {
                assert(p@.skip(i as int) =~= Seq::empty());
            }
        }
        return None;
    }
    let mut n: u64 = 0;
    let mut j = i;
    proof! { assert(p@.subrange(i as int, i as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= p@.len() <= 0x1_0000,
            i < p@.len(),
            j - i <= 9,
            n < tens((j - i) as usize),
            n == digits_value(p@.subrange(i as int, j as int)),
            leading(p@.skip(i as int)) == j - i + leading(p@.skip(j as int)),
        decreases p@.len() - j,
    ))]
    while j < p.len() && '0' <= p[j] && p[j] <= '9' {
        proof! {
            let next = p@.subrange(i as int, j + 1);
            assert(next.drop_last() =~= p@.subrange(i as int, j as int));
            assert(next.last() == p@[j as int]);
            assert(p@.skip(j as int).skip(1) =~= p@.skip(j + 1));
            assert(p@.skip(j as int)[0] == p@[j as int]);
        }
        if j - i == 9 {
            return None;
        }
        n = n * 10 + (p[j] as u64 - 48);
        j += 1;
    }
    proof! {
        if j < p@.len() {
            assert(p@.skip(j as int)[0] == p@[j as int]);
        }
        assert(leading(p@.skip(j as int)) == 0);
    }
    if j == i { None } else { Some((n, j - i, j)) }
}

verus! {

/// How many numbers so many digits write.
spec fn tens(k: usize) -> int {
    match k {
        0 => 1,
        1 => 10,
        2 => 100,
        3 => 1_000,
        4 => 10_000,
        5 => 100_000,
        6 => 1_000_000,
        7 => 10_000_000,
        8 => 100_000_000,
        _ => 1_000_000_000,
    }
}

} // verus!

/// "`\d`, `\w`, `\s` and their negations", at their `\`.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::set_of(p@, i as nat),
        r is Some ==> i + 2 <= p@.len(),
)]
fn set_of(p: &[char], i: usize) -> Option<Part> {
    if !stands(p, i, '\\') {
        return None;
    }
    match here(p, i + 1) {
        Some('d') => Some(set(Named::Digit, false)),
        Some('D') => Some(set(Named::Digit, true)),
        Some('w') => Some(set(Named::Word, false)),
        Some('W') => Some(set(Named::Word, true)),
        Some('s') => Some(set(Named::SpaceLucene, false)),
        Some('S') => Some(set(Named::SpaceLucene, true)),
        _ => None,
    }
}

/// "A character, which `\` may stand before unless it is a letter or a digit."
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((c, j)) => formal::character(p@, i as nat) == Some((c, j as nat)) && is_on(
                p@,
                i as nat,
                j as nat,
            ),
            None => formal::character(p@, i as nat) is None,
        },
)]
fn character(p: &[char], i: usize) -> Option<(char, usize)> {
    let c = here(p, i)?;
    if c != '\\' {
        return Some((c, i + 1));
    }
    let c = here(p, i + 1)?;
    if is_among(Named::Alnum, c) {
        None
    } else {
        Some((c, i + 2))
    }
}

/// A member of a class, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((part, j)) => formal::piece(p@, i as nat, case, negated) == Some((part, j as nat))
                && is_on(p@, i as nat, j as nat),
            None => formal::piece(p@, i as nat, case, negated) is None,
        },
)]
fn piece(p: &[char], i: usize, case: Case, negated: bool) -> Option<(Part, usize)> {
    if let Some(part) = set_of(p, i) {
        return if negated && part.negated {
            None
        } else {
            Some((part, i + 2))
        };
    }
    let (low, j) = character(p, i)?;
    if low == '\\' || !stands(p, j, '-') {
        return Some((
            Part {
                of: Chars::Range(low, low),
                negated: false,
                case,
            },
            j,
        ));
    }
    // Lucene 9 starts a range at an escaped character, and Lucene 10 does not.
    if stands(p, i, '\\') {
        return None;
    }
    let (high, k) = character(p, j + 1)?;
    if low > high || low == '\0' {
        return None;
    }
    let case = if matches!(case, Case::Ascii) {
        Case::Exact
    } else {
        case
    };
    Some((
        Part {
            of: Chars::Range(low, high),
            negated: false,
            case,
        },
        k,
    ))
}

/// The members of a class up to its `]`, one at least, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((parts, j)) => formal::pieces(p@, i as nat, case, negated) == Some((parts@, j as nat))
                && is_on(p@, i as nat, j as nat),
            None => formal::pieces(p@, i as nat, case, negated) is None,
        },
)]
fn pieces(p: &[char], i: usize, case: Case, negated: bool) -> Option<(Vec<Part>, usize)> {
    let mut parts: Vec<Part> = Vec::new();
    let mut j = i;
    proof_decl! { let ghost all = formal::pieces(p@, i as nat, case, negated); }
    proof! { assert forall|b: Seq<Part>| parts@ + b =~= b by {} }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j == i || j <= p@.len(),
            all == formal::pieces(p@, i as nat, case, negated),
            all == match formal::pieces(p@, j as nat, case, negated) {
                Some((rest, k)) => Some((parts@ + rest, k)),
                None => None,
            },
        decreases p@.len() + 16 - j,
    ))]
    loop {
        let (part, k) = piece(p, j, case, negated)?;
        proof_decl! { let ghost was = parts@; }
        parts.push(part);
        proof! {
            assert(was + seq![part] =~= parts@);
            assert forall|b: Seq<Part>| was + (seq![part] + b) =~= #[trigger] (parts@ + b) by {}
        }
        if stands(p, k, ']') {
            return Some((parts, k + 1));
        }
        j = k;
    }
}

/// Some characters in a row, each a part.
#[verus_spec(r =>
    requires
        in_order(old(nodes)@),
        from <= to <= p@.len(),
    ensures
        grows(old(nodes)@, final(nodes)@),
        r < final(nodes)@.len(),
        tree_of(final(nodes)@, r as nat) == formal::spelled(p@.subrange(from as int, to as int), case),
)]
fn spelled(p: &[char], from: usize, to: usize, case: Case, nodes: &mut Vec<Node>) -> usize {
    let mut t = add(nodes, Node::Empty);
    let mut i = to;
    proof! { assert(p@.subrange(to as int, to as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= p@.len(),
            grows(old(nodes)@, nodes@),
            t < nodes@.len(),
            tree_of(nodes@, t as nat) == formal::spelled(p@.subrange(i as int, to as int), case),
        decreases i,
    ))]
    while i > from {
        i -= 1;
        proof_decl! {
            let ghost rest = p@.subrange(i as int, to as int);
            let ghost behind = tree_of(nodes@, t as nat);
        }
        proof! {
            assert(rest.skip(1) =~= p@.subrange(i + 1, to as int));
            assert(rest[0] == p@[i as int]);
        }
        let c = add(nodes, one(p[i], case));
        proof! { assert(tree_of(nodes@, t as nat) == behind); }
        proof_decl! { let ghost was = nodes@; }
        t = {
            let r = add(nodes, Node::Row(c, t));
            proof! {
                assert(tree_of(nodes@, c as nat) == tree_of(was, c as nat));
                assert(tree_of(nodes@, t as nat) == tree_of(was, t as nat));
            }
            r
        };
    }
    t
}

/// The first `"` from a place on.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some(j) => formal::quote(p@, i as nat) == Some(j as nat) && i <= j < p@.len(),
            None => formal::quote(p@, i as nat) is None,
        },
)]
fn quote(p: &[char], i: usize) -> Option<usize> {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j == i || j <= p@.len(),
            formal::quote(p@, i as nat) == formal::quote(p@, j as nat),
        decreases p@.len() - j,
    ))]
    while j < p.len() {
        if p[j] == '"' {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// Two numbers between `<` and `>`, at the `<`.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        formal::here(p@, i as nat) == Some('<'),
    ensures
        match r {
            Some((node, j)) => is_on(p@, i as nat, j as nat) && node is Number && (node matches Node::Number(
                low,
                high,
                wide,
            ) && formal::item(p@, i as nat, case) == Some(
                (Tree::Number(low as nat, high as nat, wide as nat), j as nat),
            )),
            None => formal::item(p@, i as nat, case) is None,
        },
)]
fn numbers(p: &[char], i: usize, case: Case) -> Option<(Node, usize)> {
    let _ = case;
    let (low, wide, j) = number(p, i + 1)?;
    if !stands(p, j, '-') {
        return None;
    }
    let (high, wider, k) = number(p, j + 1)?;
    if !stands(p, k, '>') {
        return None;
    }
    let (least, most) = if low <= high {
        (low, high)
    } else {
        (high, low)
    };
    Some((
        Node::Number(least, most, if wide == wider { wide } else { 0 }),
        k + 1,
    ))
}

/// An item that is no group.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
    ensures
        grows(old(nodes)@, final(nodes)@),
        match r {
            Some((t, j)) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::item(
                p@,
                i as nat,
                case,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat)),
            None => formal::item(p@, i as nat, case) is None,
        },
)]
fn item(p: &[char], i: usize, case: Case, nodes: &mut Vec<Node>) -> Option<(usize, usize)> {
    if let Some(part) = set_of(p, i) {
        return Some((add(nodes, alone(part, false)), i + 2));
    }
    let c = here(p, i)?;
    if c == '[' {
        let negated = stands(p, i + 1, '^');
        let (parts, j) = pieces(p, if negated { i + 2 } else { i + 1 }, case, negated)?;
        return Some((add(nodes, Node::One(parts, negated)), j));
    }
    if c == '.' || c == '#' || c == '@' {
        let none: Vec<Part> = Vec::new();
        proof! { assert(none@ =~= Seq::empty()); }
        let t = add(nodes, Node::One(none, c != '#'));
        if c != '@' {
            return Some((t, i + 1));
        }
        proof_decl! { let ghost was = nodes@; }
        let r = add(nodes, Node::Repeat(t, 0, None, How::Greedy, false));
        proof! { assert(tree_of(nodes@, t as nat) == tree_of(was, t as nat)); }
        return Some((r, i + 1));
    }
    if c == '"' {
        let j = quote(p, i + 1)?;
        return Some((spelled(p, i + 1, j, case, nodes), j + 1));
    }
    if c == '<' {
        let (node, j) = numbers(p, i, case)?;
        return Some((add(nodes, node), j));
    }
    let (c, j) = character(p, i)?;
    Some((add(nodes, one(c, case)), j))
}

/// A repetition's counts, and the place behind it: `Some(None)` where none
/// starts.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some(Some((least, most, j))) => formal::sign(p@, i as nat) == Some(
                Some((least as nat, count_of(most), j as nat)),
            ) && is_on(p@, i as nat, j as nat),
            Some(None) => formal::sign(p@, i as nat) == Some(None::<(nat, Option<nat>, nat)>),
            None => formal::sign(p@, i as nat) is None,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::option_option,
        reason = "`None` is a pattern that is not read, `Some(None)` nothing of the kind here"
    )
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::cast_possible_truncation, reason = "both are 1000 at most")
)]
fn sign(p: &[char], i: usize) -> Option<Option<(u32, Option<u32>, usize)>> {
    match here(p, i) {
        Some('?') => return Some(Some((0, Some(1), i + 1))),
        Some('*') => return Some(Some((0, None, i + 1))),
        Some('+') => return Some(Some((1, None, i + 1))),
        Some('{') => {}
        _ => return Some(None),
    }
    let (least, _, j) = number(p, i + 1)?;
    let (most, k) = if stands(p, j, ',') {
        match here(p, j + 1) {
            Some(c) if '0' <= c && c <= '9' => {
                let (most, _, k) = number(p, j + 1)?;
                (Some(most), k)
            }
            _ => (None, j + 1),
        }
    } else {
        (Some(least), j)
    };
    if !stands(p, k, '}') || least > 1000 {
        return None;
    }
    let most = match most {
        Some(most) => {
            if least > most || most > 1000 {
                return None;
            }
            Some(most as u32)
        }
        None => None,
    };
    Some(Some((least as u32, most, k + 1)))
}

/// An item with its repetitions, and the place behind them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
        are_known(old(nodes)@, old(none)@),
        t < old(nodes)@.len(),
    ensures
        grows(old(nodes)@, final(nodes)@),
        are_known(final(nodes)@, final(none)@),
        match r {
            Some((r, j)) => r < final(nodes)@.len() && i <= j && (j == i || j <= p@.len()) && formal::repeated(
                p@,
                i as nat,
                tree_of(old(nodes)@, t as nat),
            ) == Some((tree_of(final(nodes)@, r as nat), j as nat)),
            None => formal::repeated(p@, i as nat, tree_of(old(nodes)@, t as nat)) is None,
        },
)]
fn repeated(
    p: &[char],
    i: usize,
    t: usize,
    nodes: &mut Vec<Node>,
    none: &mut Vec<bool>,
) -> Option<(usize, usize)> {
    let mut r = t;
    let mut j = i;
    proof_decl! { let ghost all = formal::repeated(p@, i as nat, tree_of(old(nodes)@, t as nat)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            grows(old(nodes)@, nodes@),
            are_known(nodes@, none@),
            r < nodes@.len(),
            i <= j,
            j == i || j <= p@.len(),
            all == formal::repeated(p@, i as nat, tree_of(old(nodes)@, t as nat)),
            all == formal::repeated(p@, j as nat, tree_of(nodes@, r as nat)),
        decreases p@.len() + 16 - j,
    ))]
    loop {
        let Some((least, most, k)) = sign(p, j)? else {
            return Some((r, j));
        };
        learn(nodes, none);
        proof! { assert(none@[r as int] == formal::may_be_none(tree_of(nodes@, r as nat))); }
        if none[r] {
            return None;
        }
        proof_decl! {
            let ghost was = nodes@;
            let ghost inner = r;
        }
        r = add(nodes, Node::Repeat(r, least, most, How::Greedy, false));
        proof! {
            lemma_known(was, nodes@, none@);
            assert(tree_of(nodes@, inner as nat) == tree_of(was, inner as nat));
        }
        j = k;
    }
}

/// How many `~` stand at a place.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::tildes(p@, i as nat),
        i + r <= p@.len() || r == 0,
)]
fn tildes(p: &[char], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j == i || j <= p@.len(),
            i + formal::tildes(p@, i as nat) == j + formal::tildes(p@, j as nat),
        decreases p@.len() + 16 - j,
    ))]
    while stands(p, j, '~') {
        j += 1;
    }
    j - i
}

/// An item with as many `~` before it.
#[verus_spec(r =>
    requires
        in_order(old(nodes)@),
        t < old(nodes)@.len(),
    ensures
        grows(old(nodes)@, final(nodes)@),
        r < final(nodes)@.len(),
        tree_of(final(nodes)@, r as nat) == formal::complements(tree_of(old(nodes)@, t as nat), not as nat),
)]
fn complements(nodes: &mut Vec<Node>, t: usize, not: usize) -> usize {
    let mut r = t;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= not,
            grows(old(nodes)@, nodes@),
            r < nodes@.len(),
            tree_of(nodes@, r as nat) == formal::complements(tree_of(old(nodes)@, t as nat), k as nat),
        decreases not - k,
    ))]
    while k < not {
        proof_decl! {
            let ghost was = nodes@;
            let ghost inner = r;
        }
        r = add(nodes, Node::Not(r));
        proof! { assert(tree_of(nodes@, inner as nat) == tree_of(was, inner as nat)); }
        k += 1;
    }
    r
}

/// A group or another item.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
        are_known(old(nodes)@, old(none)@),
    ensures
        grows(old(nodes)@, final(nodes)@),
        are_known(final(nodes)@, final(none)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::part(
                p@,
                i as nat,
                case,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat)),
            Ok(None) => formal::part(p@, i as nat, case) is None,
            Err(why) => is_short(why),
        },
    decreases room, 0nat,
)]
fn part(
    p: &[char],
    i: usize,
    case: Case,
    nodes: &mut Vec<Node>,
    none: &mut Vec<bool>,
    room: usize,
) -> Result<Option<(usize, usize)>, Ended> {
    proof! { formal::part_is(p@, i as nat, case); }
    if !stands(p, i, '(') {
        let found = item(p, i, case, nodes);
        proof! { lemma_known(old(nodes)@, nodes@, none@); }
        return Ok(found);
    }
    if stands(p, i + 1, ')') {
        let t = add(nodes, Node::Empty);
        proof! { lemma_known(old(nodes)@, nodes@, none@); }
        return Ok(Some((t, i + 2)));
    }
    if room == 0 {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    let Some((t, j)) = union(p, i + 1, case, nodes, none, room - 1)? else {
        return Ok(None);
    };
    if stands(p, j, ')') {
        Ok(Some((t, j + 1)))
    } else {
        Ok(None)
    }
}

/// A row of one item or more.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
        are_known(old(nodes)@, old(none)@),
    ensures
        grows(old(nodes)@, final(nodes)@),
        are_known(final(nodes)@, final(none)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::row(
                p@,
                i as nat,
                case,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat)),
            Ok(None) => formal::row(p@, i as nat, case) is None,
            Err(why) => is_short(why),
        },
    decreases room, 1nat,
)]
fn row(
    p: &[char],
    i: usize,
    case: Case,
    nodes: &mut Vec<Node>,
    none: &mut Vec<bool>,
    room: usize,
) -> Result<Option<(usize, usize)>, Ended> {
    let mut items: Vec<usize> = Vec::new();
    let mut j = i;
    proof_decl! { let ghost all = formal::row(p@, i as nat, case); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            grows(old(nodes)@, nodes@),
            are_known(nodes@, none@),
            are_in(nodes@, items@),
            i <= j,
            j == i || j <= p@.len(),
            all == formal::row(p@, i as nat, case),
            all == match formal::row(p@, j as nat, case) {
                Some((t, k)) => Some((row_of(trees(nodes@, items@), t), k)),
                None => None,
            },
        decreases p@.len() + 16 - j,
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost done = trees(was, items@);
        }
        proof! { formal::row_is(p@, j as nat, case); }
        let not = tildes(p, j);
        if here(p, j + not).is_none() {
            return Ok(None);
        }
        let Some((t, k)) = part(p, j + not, case, nodes, none, room)? else {
            return Ok(None);
        };
        proof_decl! { let ghost between = nodes@; }
        let t = complements(nodes, t, not);
        proof! { lemma_known(between, nodes@, none@); }
        let Some((t, k)) = repeated(p, k, t, nodes, none) else {
            return Ok(None);
        };
        proof! {
            lemma_trees(was, nodes@, items@);
            lemma_row(done, tree_of(nodes@, t as nat));
            assert(trees(nodes@, items@.push(t)) =~= done.push(tree_of(nodes@, t as nat)));
        }
        items.push(t);
        if k >= p.len() || p[k] == ')' || p[k] == '|' || p[k] == '&' {
            proof_decl! { let ghost last = nodes@; }
            let end = add(nodes, Node::Empty);
            proof! { lemma_trees(last, nodes@, items@); }
            let t = as_row(nodes, items, end);
            proof! { lemma_known(last, nodes@, none@); }
            return Ok(Some((t, k)));
        }
        j = k;
    }
}

/// Rows with `&` between them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
        are_known(old(nodes)@, old(none)@),
    ensures
        grows(old(nodes)@, final(nodes)@),
        are_known(final(nodes)@, final(none)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::both(
                p@,
                i as nat,
                case,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat)),
            Ok(None) => formal::both(p@, i as nat, case) is None,
            Err(why) => is_short(why),
        },
    decreases room, 2nat,
)]
fn both(
    p: &[char],
    i: usize,
    case: Case,
    nodes: &mut Vec<Node>,
    none: &mut Vec<bool>,
    room: usize,
) -> Result<Option<(usize, usize)>, Ended> {
    let mut rows: Vec<usize> = Vec::new();
    let mut j = i;
    proof_decl! { let ghost all = formal::both(p@, i as nat, case); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            grows(old(nodes)@, nodes@),
            are_known(nodes@, none@),
            are_in(nodes@, rows@),
            i <= j,
            j == i || j <= p@.len(),
            all == formal::both(p@, i as nat, case),
            all == match formal::both(p@, j as nat, case) {
                Some((t, k)) => Some((both_of(trees(nodes@, rows@), t), k)),
                None => None,
            },
        decreases p@.len() + 16 - j,
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost done = trees(was, rows@);
        }
        proof! { formal::both_is(p@, j as nat, case); }
        let Some((t, k)) = row(p, j, case, nodes, none, room)? else {
            return Ok(None);
        };
        proof! { lemma_trees(was, nodes@, rows@); }
        if !stands(p, k, '&') {
            proof_decl! { let ghost last = nodes@; }
            let t = as_both(nodes, rows, t);
            proof! { lemma_known(last, nodes@, none@); }
            return Ok(Some((t, k)));
        }
        proof! {
            lemma_both(done, tree_of(nodes@, t as nat));
            assert(trees(nodes@, rows@.push(t)) =~= done.push(tree_of(nodes@, t as nat)));
        }
        rows.push(t);
        j = k + 1;
    }
}

/// Alternatives.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        in_order(old(nodes)@),
        are_known(old(nodes)@, old(none)@),
    ensures
        grows(old(nodes)@, final(nodes)@),
        are_known(final(nodes)@, final(none)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::union(
                p@,
                i as nat,
                case,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat)),
            Ok(None) => formal::union(p@, i as nat, case) is None,
            Err(why) => is_short(why),
        },
    decreases room, 3nat,
)]
fn union(
    p: &[char],
    i: usize,
    case: Case,
    nodes: &mut Vec<Node>,
    none: &mut Vec<bool>,
    room: usize,
) -> Result<Option<(usize, usize)>, Ended> {
    let mut rows: Vec<usize> = Vec::new();
    let mut j = i;
    proof_decl! { let ghost all = formal::union(p@, i as nat, case); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            grows(old(nodes)@, nodes@),
            are_known(nodes@, none@),
            are_in(nodes@, rows@),
            i <= j,
            j == i || j <= p@.len(),
            all == formal::union(p@, i as nat, case),
            all == match formal::union(p@, j as nat, case) {
                Some((t, k)) => Some((either_of(trees(nodes@, rows@), t), k)),
                None => None,
            },
        decreases p@.len() + 16 - j,
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost done = trees(was, rows@);
        }
        proof! { formal::union_is(p@, j as nat, case); }
        let Some((t, k)) = both(p, j, case, nodes, none, room)? else {
            return Ok(None);
        };
        proof! { lemma_trees(was, nodes@, rows@); }
        if !stands(p, k, '|') {
            proof_decl! { let ghost last = nodes@; }
            let t = as_either(nodes, rows, t);
            proof! { lemma_known(last, nodes@, none@); }
            return Ok(Some((t, k)));
        }
        proof! {
            lemma_either(done, tree_of(nodes@, t as nat));
            assert(trees(nodes@, rows@.push(t)) =~= done.push(tree_of(nodes@, t as nat)));
        }
        rows.push(t);
        j = k + 1;
    }
}

/// A pattern of Lucene: its parts, and the one that is all of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(Some((nodes, root))) => in_order(nodes@) && root < nodes@.len() && formal::read_lucene(p@, case)
                == Some(tree_of(nodes@, root as nat)),
            Ok(None) => formal::read_lucene(p@, case) is None,
            Err(why) => is_short(why),
        },
)]
pub(crate) fn read_lucene(p: &[char], case: Case) -> Result<Option<(Vec<Node>, usize)>, Ended> {
    if p.len() > LONGEST {
        return Err(Ended::Lacks(Lacks::Budget));
    }
    let mut nodes: Vec<Node> = Vec::new();
    if p.is_empty() {
        let root = add(&mut nodes, Node::Empty);
        return Ok(Some((nodes, root)));
    }
    let mut none: Vec<bool> = Vec::new();
    let Some((root, end)) = union(p, 0, case, &mut nodes, &mut none, MOST_NESTED)? else {
        return Ok(None);
    };
    if end < p.len() {
        Ok(None)
    } else {
        Ok(Some((nodes, root)))
    }
}
