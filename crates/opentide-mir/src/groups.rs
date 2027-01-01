//! How the items, the rows, the alternatives and the groups of a regular
//! expression are read (specs/mir.md, "Regular expressions", "What is read"),
//! in the six dialects that descend from Perl's.
//!
//! What stands in a row and what stands between `|` is read in a loop: only a
//! group goes one deeper.

#![cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::many_single_char_names,
        reason = "a pattern `p`, a dialect `d`, flags `f` and places `i`, `j`, `k`, as the definition has them"
    )
)]

use vstd::prelude::*;

use opentide_semantics::pattern::{Chars, Named, Part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Place, Tree};
use opentide_semantics::perl::Flags;
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{self as formal, Met};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, Dialect};

use crate::budget::Budget;
use crate::built::{add, alone, as_either, as_row, one};
#[cfg(verus_keep_ghost)]
use crate::built::{
    all_plain, are_in, either_of, is_leaf, leaf, lemma_either, lemma_row, lemma_trees, row_of,
    trees,
};
use crate::facts::facts_of;
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::leads::is_short;
use crate::matching::is_same;
use crate::perl::{
    at, character, class, doubtful_brace, end_of, flags, is_backtracking, name, passed,
    place_escape, repeated, set, set_escape, stands, start_of, starts_flags,
};
#[cfg(verus_keep_ghost)]
use crate::perl::{fits, is_on};
use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, in_order, is_behind, lemma_prefix, number_of, part_of, tree_of};

/// What was met so far.
#[verus_verify]
pub(crate) struct Seen {
    /// How many groups were opened.
    pub groups: usize,
    /// The numbers of those that were closed.
    pub closed: Vec<usize>,
    /// The names, with their groups' numbers.
    pub names: Vec<(Vec<char>, usize)>,
    /// Whether the pattern refers back to a group.
    pub refers: bool,
    /// Whether it does by its number.
    pub by_number: bool,
}

/// What a parenthesis opens.
#[verus_verify]
enum Opened {
    /// `(?:`.
    Plain,
    /// `(?=`, `(?!`.
    Ahead(bool),
    /// `(?<=`, `(?<!`.
    Behind(bool),
    /// `(?>`.
    Atomic,
    /// `(`, `(?<name>`.
    Group(Option<Vec<char>>),
}

verus! {

/// The names, as the definition has them.
pub(crate) open(crate) spec fn names_of(of: Seq<(Vec<char>, usize)>) -> Seq<(Text, nat)> {
    of.map_values(|x: (Vec<char>, usize)| (x.0@, x.1 as nat))
}

/// What was met, as the definition has it.
pub(crate) open(crate) spec fn met_of(of: Seen) -> Met {
    Met {
        groups: of.groups as nat,
        closed: of.closed@.map_values(|n: usize| n as nat),
        names: names_of(of.names@),
        refers: of.refers,
        by_number: of.by_number,
    }
}

/// What is opened, as the definition has it.
spec fn opened_of(of: Opened) -> formal::Opened {
    match of {
        Opened::Plain => formal::Opened::Plain,
        Opened::Ahead(negated) => formal::Opened::Ahead(negated),
        Opened::Behind(negated) => formal::Opened::Behind(negated),
        Opened::Atomic => formal::Opened::Atomic,
        Opened::Group(None) => formal::Opened::Group(None),
        Opened::Group(Some(name)) => formal::Opened::Group(Some(name@)),
    }
}

/// Whether these are the parts of a pattern of these dialects.
pub(crate) open(crate) spec fn is_perl(of: Seq<Node>) -> bool {
    &&& in_order(of)
    &&& all_plain(of)
}

/// Whether parts were added, and none was changed.
pub(crate) open(crate) spec fn adds(a: Seq<Node>, b: Seq<Node>) -> bool {
    a.is_prefix_of(b) && is_perl(b)
}

/// What a row reads.
#[cfg(verus_keep_ghost)]
type Rowed = Option<(Tree, nat, Flags, Met)>;

/// What alternatives read.
#[cfg(verus_keep_ghost)]
type Read = Option<(Tree, nat, Met)>;

/// Some items before the rest of their row.
spec fn in_row(items: Seq<Tree>, rest: Rowed) -> Rowed {
    match rest {
        Some((t, k, f, met)) => Some((row_of(items, t), k, f, met)),
        None => None,
    }
}

/// Some rows before the other alternatives.
spec fn in_either(rows: Seq<Tree>, rest: Read) -> Read {
    match rest {
        Some((t, k, met)) => Some((either_of(rows, t), k, met)),
        None => None,
    }
}

} // verus!

/// Whether a group was closed.
#[verus_spec(r =>
    ensures
        r == met_of(*seen).closed.contains(number as nat),
)]
fn is_closed(seen: &Seen, number: usize) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= seen.closed@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] seen.closed@[k] != number,
        decreases seen.closed@.len() - i,
    ))]
    while i < seen.closed.len() {
        if seen.closed[i] == number {
            proof! { assert(met_of(*seen).closed[i as int] == number); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < met_of(*seen).closed.len() implies #[trigger] met_of(*seen).closed[k]
            != number by {
            assert(seen.closed@[k] != number);
        }
    }
    false
}

/// The number of the group with a name.
#[verus_spec(r =>
    ensures
        number_of(r) == formal::number_of(names_of(all@), name@),
)]
pub(crate) fn number_among(all: &Vec<(Vec<char>, usize)>, name: &[char]) -> Option<usize> {
    let mut i: usize = 0;
    proof_decl! { let ghost names = names_of(all@); }
    proof! { assert(names.skip(0) =~= names); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            names == names_of(all@),
            formal::number_of(names, name@) == formal::number_of(names.skip(i as int), name@),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            assert(names.skip(i as int)[0] == names[i as int]);
            assert(names.skip(i as int).skip(1) =~= names.skip(i + 1));
        }
        if is_same(&all[i].0, name) {
            return Some(all[i].1);
        }
        i += 1;
    }
    None
}

/// The group that `\1` or `\k<name>` refers to, `i` behind the `\`:
/// `Some(None)` when it is no reference.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some(Some((number, j))) => formal::reference(d, p@, i as nat, met_of(*seen)) == Some(
                Some((number as nat, j as nat)),
            ) && is_on(p@, i as nat, j as nat),
            Some(None) => formal::reference(d, p@, i as nat, met_of(*seen)) == Some(None::<(nat, nat)>),
            None => formal::reference(d, p@, i as nat, met_of(*seen)) is None,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::option_option,
        reason = "`None` is a pattern that is not read, `Some(None)` nothing of the kind here"
    )
)]
fn reference(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    seen: &Seen,
) -> Option<Option<(usize, usize)>> {
    let Some(c) = at(p, i) else {
        return Some(None);
    };
    if !is_backtracking(d) {
        return Some(None);
    }
    if '1' <= c && c <= '9' {
        let number = (c as u32 - 48) as usize;
        if let Some(next) = at(p, i + 1) {
            if '0' <= next && next <= '9' {
                return None;
            }
        }
        return if is_closed(seen, number) {
            Some(Some((number, i + 1)))
        } else {
            None
        };
    }
    if c == 'k' && stands(p, i + 1, '<') {
        let (name, j) = name(d, p, i + 2)?;
        let number = number_among(&seen.names, &name)?;
        return if is_closed(seen, number) {
            Some(Some((number, j)))
        } else {
            None
        };
    }
    Some(None)
}

/// An item that starts with `\`, `i` behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some((node, j)) => is_leaf(node) && is_on(p@, i as nat, j as nat) && formal::escape(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
            ) == Some((leaf(node), j as nat, met_of(*final(seen)))),
            None => formal::escape(d, p@, i as nat, f, met_of(*old(seen))) is None,
        },
)]
fn escape(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    seen: &mut Seen,
) -> Option<(Node, usize)> {
    if let Some((part, j)) = set_escape(d, p, i, f)? {
        return Some((alone(part, false), j));
    }
    if let Some(place) = place_escape(d, p, i) {
        return Some((Node::At(place), i + 1));
    }
    if let Some((number, j)) = reference(d, p, i, seen)? {
        seen.refers = true;
        if !stands(p, i, 'k') {
            seen.by_number = true;
        }
        return Some((Node::Back(number, f.case), j));
    }
    let (c, j) = character(d, p, i, false)?;
    Some((one(c, f.case), j))
}

/// An item that is no group.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some((node, j)) => is_leaf(node) && is_on(p@, i as nat, j as nat) && formal::item(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
            ) == Some((leaf(node), j as nat, met_of(*final(seen)))),
            None => formal::item(d, p@, i as nat, f, met_of(*old(seen))) is None,
        },
)]
fn item(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    seen: &mut Seen,
) -> Option<(Node, usize)> {
    if i >= p.len() {
        return None;
    }
    let Some(c) = at(p, i) else {
        return Some((one(p[i].0, f.case), i + 1));
    };
    if c == '[' {
        let (parts, negated, j) = class(d, p, i + 1, f)?;
        return Some((Node::One(parts, negated), j));
    }
    if c == '\\' {
        return escape(d, p, i + 1, f, seen);
    }
    if c == '.' {
        let node = if f.dot {
            let none: Vec<Part> = Vec::new();
            proof! { assert(none@ =~= Seq::empty()); }
            Node::One(none, true)
        } else if matches!(d, Dialect::Java) {
            alone(set(Named::LineEnd, false), true)
        } else {
            alone(
                Part {
                    of: Chars::Range('\n', '\n'),
                    negated: false,
                    case: Case::Exact,
                },
                true,
            )
        };
        return Some((node, i + 1));
    }
    if c == '^' {
        return Some((Node::At(start_of(d, f)), i + 1));
    }
    if c == '$' {
        return Some((Node::At(end_of(d, f)), i + 1));
    }
    if c == '*' || c == '+' || c == '?' {
        return None;
    }
    if c == '{' && (matches!(d, Dialect::Java | Dialect::Rust) || doubtful_brace(p, i)) {
        return None;
    }
    Some((one(c, f.case), i + 1))
}

/// What the parenthesis at a place opens, and the place behind that.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        formal::at(p@, i as nat) == Some('('),
    ensures
        match r {
            Some((of, j)) => formal::opened(d, p@, i as nat) == Some((opened_of(of), j as nat)) && is_on(
                p@,
                i as nat,
                j as nat,
            ),
            None => formal::opened(d, p@, i as nat) is None,
        },
)]
fn opened(d: Dialect, p: &[(char, bool)], i: usize) -> Option<(Opened, usize)> {
    if stands(p, i + 1, '*') {
        return None;
    }
    if !stands(p, i + 1, '?') {
        return Some((Opened::Group(None), i + 1));
    }
    if stands(p, i + 2, ':') {
        return Some((Opened::Plain, i + 3));
    }
    let looks = is_backtracking(d);
    if looks && stands(p, i + 2, '=') {
        return Some((Opened::Ahead(false), i + 3));
    }
    if looks && stands(p, i + 2, '!') {
        return Some((Opened::Ahead(true), i + 3));
    }
    if looks && stands(p, i + 2, '>') {
        return Some((Opened::Atomic, i + 3));
    }
    if looks && stands(p, i + 2, '<') && stands(p, i + 3, '=') {
        return Some((Opened::Behind(false), i + 4));
    }
    if looks && stands(p, i + 2, '<') && stands(p, i + 3, '!') {
        return Some((Opened::Behind(true), i + 4));
    }
    let start = if stands(p, i + 2, '<') {
        i + 3
    } else if stands(p, i + 2, 'P')
        && stands(p, i + 3, '<')
        && matches!(
            d,
            Dialect::Re2 | Dialect::Kusto | Dialect::Pcre | Dialect::Rust
        )
    {
        i + 4
    } else {
        return None;
    };
    let (name, j) = name(d, p, start)?;
    Some((Opened::Group(Some(name)), j))
}

/// Meets what is opened: whether it may be.
#[verus_spec(r =>
    requires
        old(seen).groups < usize::MAX,
    ensures
        r ==> formal::opening(opened_of(*of), met_of(*old(seen))) == Some(met_of(*final(seen))),
        !r ==> formal::opening(opened_of(*of), met_of(*old(seen))) is None,
)]
fn opening(of: &Opened, seen: &mut Seen) -> bool {
    if let Opened::Group(name) = of {
        if let Some(name) = name {
            if number_among(&seen.names, name).is_some() {
                return false;
            }
            let number = seen.groups + 1;
            let mut copy: Vec<char> = Vec::new();
            copy.extend_from_slice(name);
            proof! { assert(copy@ =~= name@); }
            seen.names.push((copy, number));
            proof! {
                assert(names_of(seen.names@) =~= names_of(old(seen).names@).push((name@, number as nat)));
            }
        }
        seen.groups += 1;
    }
    true
}

/// Closes a group, `number` being how many were opened before it.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        t < old(nodes)@.len(),
        number < usize::MAX,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Ok(Some(r)) => r < final(nodes)@.len() && formal::closing(
                opened_of(of),
                number as nat,
                tree_of(old(nodes)@, t as nat),
                met_of(*old(seen)),
            ) == Some((tree_of(final(nodes)@, r as nat), met_of(*final(seen)))),
            Ok(None) => formal::closing(
                opened_of(of),
                number as nat,
                tree_of(old(nodes)@, t as nat),
                met_of(*old(seen)),
            ) is None,
            Err(why) => is_short(why),
        },
)]
fn closing(
    d: Dialect,
    of: Opened,
    number: usize,
    t: usize,
    nodes: &mut Vec<Node>,
    seen: &mut Seen,
    budget: &Budget,
) -> Result<Option<usize>, Ended> {
    let node = match of {
        Opened::Plain => return Ok(Some(t)),
        Opened::Ahead(negated) => Node::Ahead(t, negated),
        Opened::Behind(negated) => {
            budget.spend(nodes.len() as u64)?;
            let Some(facts) = facts_of(d, nodes) else {
                return Err(Ended::Lacks(Lacks::Budget));
            };
            let x = &facts[t];
            proof! { assert(crate::facts::describes(d, tree_of(nodes@, t as nat), *x)); }
            match x.most {
                Some(most) => Node::Behind(t, negated, x.least, most),
                None => return Ok(None),
            }
        }
        Opened::Atomic => Node::Atomic(t),
        Opened::Group(_) => {
            seen.closed.push(number + 1);
            proof! {
                assert(met_of(*seen).closed =~= met_of(*old(seen)).closed.push((number + 1) as nat));
            }
            Node::Group(Some(number + 1), t)
        }
    };
    let r = add(nodes, node);
    proof! { lemma_prefix(old(nodes)@, nodes@, t as nat); }
    Ok(Some(r))
}

/// An item or a group, where no flag starts, and the place behind it.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        i < p@.len() <= 0x1_0000,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::part(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat, met_of(*final(seen)))),
            Ok(None) => formal::part(d, p@, i as nat, f, met_of(*old(seen))) is None,
            Err(why) => is_short(why),
        },
    decreases room, 1nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_arguments, reason = "each is one of the reader's")
)]
fn part(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    nodes: &mut Vec<Node>,
    seen: &mut Seen,
    room: usize,
    budget: &Budget,
) -> Result<Option<(usize, usize)>, Ended> {
    proof! { formal::part_is(d, p@, i as nat, f, met_of(*seen)); }
    if !stands(p, i, '(') {
        let Some((node, j)) = item(d, p, i, f, seen) else {
            return Ok(None);
        };
        return Ok(Some((add(nodes, node), j)));
    }
    let Some((of, j)) = opened(d, p, i) else {
        return Ok(None);
    };
    if seen.groups == usize::MAX {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    let number = seen.groups;
    if !opening(&of, seen) {
        return Ok(None);
    }
    let Some((t, k)) = enclosed(d, p, j, f, nodes, seen, room, budget)? else {
        return Ok(None);
    };
    match closing(d, of, number, t, nodes, seen, budget)? {
        Some(t) => Ok(Some((t, k))),
        None => Ok(None),
    }
}

/// An item with the repetition behind it, and the place behind that.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        t < old(nodes)@.len(),
        i <= p@.len() <= 0x1_0000,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Some((r, j)) => r < final(nodes)@.len() && i <= j <= p@.len() && formal::repeated(
                d,
                p@,
                i as nat,
                f,
                tree_of(old(nodes)@, t as nat),
            ) == Some((tree_of(final(nodes)@, r as nat), j as nat)),
            None => formal::repeated(d, p@, i as nat, f, tree_of(old(nodes)@, t as nat)) is None,
        },
)]
fn with_sign(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    nodes: &mut Vec<Node>,
    t: usize,
) -> Option<(usize, usize)> {
    let (sign, j) = repeated(d, p, i, f)?;
    let Some(sign) = sign else {
        return Some((t, j));
    };
    let once = matches!(d, Dialect::Re2 | Dialect::Kusto | Dialect::Rust);
    let r = add(
        nodes,
        Node::Repeat(t, sign.least, sign.most, sign.how, once),
    );
    proof! { lemma_prefix(old(nodes)@, nodes@, t as nat); }
    Some((r, j))
}

/// What stands before the `)` of a group, and the place behind that.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        i <= p@.len() <= 0x1_0000,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && is_on(p@, i as nat, j as nat) && formal::enclosed(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat, met_of(*final(seen)))),
            Ok(None) => formal::enclosed(d, p@, i as nat, f, met_of(*old(seen))) is None,
            Err(why) => is_short(why),
        },
    decreases room, 0nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_arguments, reason = "each is one of the reader's")
)]
fn enclosed(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    nodes: &mut Vec<Node>,
    seen: &mut Seen,
    room: usize,
    budget: &Budget,
) -> Result<Option<(usize, usize)>, Ended> {
    proof! { formal::enclosed_is(d, p@, i as nat, f, met_of(*seen)); }
    if room == 0 {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    let Some((t, k)) = alternatives(d, p, i, f, nodes, seen, room - 1, budget)? else {
        return Ok(None);
    };
    if stands(p, k, ')') {
        Ok(Some((t, k + 1)))
    } else {
        Ok(None)
    }
}

/// A row of items, and the flags at its end.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        i <= p@.len() <= 0x1_0000,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Ok(Some((t, j, g))) => t < final(nodes)@.len() && i <= j <= p@.len() && formal::row(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
                true,
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat, g, met_of(*final(seen)))),
            Ok(None) => formal::row(d, p@, i as nat, f, met_of(*old(seen)), true) is None,
            Err(why) => is_short(why),
        },
    decreases room, 2nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_arguments, reason = "each is one of the reader's")
)]
fn row(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    nodes: &mut Vec<Node>,
    seen: &mut Seen,
    room: usize,
    budget: &Budget,
) -> Result<Option<(usize, usize, Flags)>, Ended> {
    let mut items: Vec<usize> = Vec::new();
    let mut first = true;
    let mut g = f;
    let mut j = i;
    proof_decl! { let ghost all = formal::row(d, p@, i as nat, f, met_of(*old(seen)), true); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_perl(old(nodes)@),
            adds(old(nodes)@, nodes@),
            are_in(nodes@, items@),
            i <= j <= p@.len() <= 0x1_0000,
            all == formal::row(d, p@, i as nat, f, met_of(*old(seen)), true),
            all == in_row(trees(nodes@, items@), formal::row(d, p@, j as nat, g, met_of(*seen), first)),
        decreases p@.len() - j,
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost met = met_of(*seen);
            let ghost done = trees(was, items@);
        }
        proof! {
            formal::row_is(d, p@, j as nat, g, met, first);
        }
        let Some(at_item) = passed(d, p, j, g) else {
            return Ok(None);
        };
        if at_item >= p.len() || stands(p, at_item, '|') || stands(p, at_item, ')') {
            let end = add(nodes, Node::Empty);
            proof! { lemma_trees(was, nodes@, items@); }
            let t = as_row(nodes, items, end);
            return Ok(Some((t, at_item, g)));
        }
        let (t, k) = if starts_flags(p, at_item) {
            let Some((inner, end)) = flags(d, p, at_item + 2, g) else {
                return Ok(None);
            };
            if stands(p, end, ')') {
                if matches!(d, Dialect::Oniguruma) && !first {
                    return Ok(None);
                }
                g = inner;
                j = end + 1;
                continue;
            }
            let Some(found) = enclosed(d, p, end + 1, inner, nodes, seen, room, budget)? else {
                return Ok(None);
            };
            found
        } else {
            let Some(found) = part(d, p, at_item, g, nodes, seen, room, budget)? else {
                return Ok(None);
            };
            found
        };
        proof_decl! {
            let ghost between = nodes@;
            let ghost tree = tree_of(between, t as nat);
        }
        proof! {
            lemma_trees(was, between, items@);
            assert(formal::row(d, p@, j as nat, g, met, first) == formal::then(
                d,
                p@,
                k as nat,
                g,
                met_of(*seen),
                tree,
            ));
            formal::then_is(d, p@, k as nat, g, met_of(*seen), tree);
        }
        let Some((t, k)) = with_sign(d, p, k, g, nodes, t) else {
            return Ok(None);
        };
        proof! {
            lemma_trees(between, nodes@, items@);
            lemma_row(done, tree_of(nodes@, t as nat));
            assert(trees(nodes@, items@.push(t)) =~= done.push(tree_of(nodes@, t as nat)));
        }
        items.push(t);
        first = false;
        j = k;
    }
}

/// Alternatives, and the place behind them.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
        i <= p@.len() <= 0x1_0000,
    ensures
        adds(old(nodes)@, final(nodes)@),
        match r {
            Ok(Some((t, j))) => t < final(nodes)@.len() && i <= j <= p@.len() && formal::alternatives(
                d,
                p@,
                i as nat,
                f,
                met_of(*old(seen)),
            ) == Some((tree_of(final(nodes)@, t as nat), j as nat, met_of(*final(seen)))),
            Ok(None) => formal::alternatives(d, p@, i as nat, f, met_of(*old(seen))) is None,
            Err(why) => is_short(why),
        },
    decreases room, 3nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_arguments, reason = "each is one of the reader's")
)]
pub(crate) fn alternatives(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    nodes: &mut Vec<Node>,
    seen: &mut Seen,
    room: usize,
    budget: &Budget,
) -> Result<Option<(usize, usize)>, Ended> {
    let mut rows: Vec<usize> = Vec::new();
    let mut g = f;
    let mut j = i;
    proof_decl! { let ghost all = formal::alternatives(d, p@, i as nat, f, met_of(*old(seen))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_perl(old(nodes)@),
            adds(old(nodes)@, nodes@),
            are_in(nodes@, rows@),
            i <= j <= p@.len() <= 0x1_0000,
            all == formal::alternatives(d, p@, i as nat, f, met_of(*old(seen))),
            all == in_either(
                trees(nodes@, rows@),
                formal::alternatives(d, p@, j as nat, g, met_of(*seen)),
            ),
        decreases p@.len() - j,
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost done = trees(was, rows@);
        }
        proof! {
            formal::alternatives_is(d, p@, j as nat, g, met_of(*seen));
        }
        let Some((t, k, next)) = row(d, p, j, g, nodes, seen, room, budget)? else {
            return Ok(None);
        };
        proof! { lemma_trees(was, nodes@, rows@); }
        if !stands(p, k, '|') {
            let r = as_either(nodes, rows, t);
            return Ok(Some((r, k)));
        }
        proof! {
            lemma_either(done, tree_of(nodes@, t as nat));
            assert(trees(nodes@, rows@.push(t)) =~= done.push(tree_of(nodes@, t as nat)));
        }
        rows.push(t);
        g = next;
        j = k + 1;
    }
}
