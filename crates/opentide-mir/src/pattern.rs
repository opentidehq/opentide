//! How a regular expression is read, of whichever dialect (specs/mir.md,
//! "Regular expressions", "What is read").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::Tree;
use opentide_semantics::perl::Flags;
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{self as formal};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_pattern;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, Dialect};

use crate::budget::{Budget, DEFAULT_BUDGET, MOST_NESTED};
use crate::facts::facts_of;
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{is_unanswered, is_unread};
use crate::groups::{Seen, alternatives};
#[cfg(verus_keep_ghost)]
use crate::groups::{is_perl, met_of, names_of};
#[cfg(verus_keep_ghost)]
use crate::leads::{is_followed, is_short};
use crate::lucene::read_lucene;
use crate::perl::{LONGEST, unquoted};
use crate::read::characters;
use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{in_order, is_behind, number_of, part_of, tree_of};

/// A pattern that was read.
#[verus_verify]
pub(crate) struct Pattern {
    /// Its parts.
    pub nodes: Vec<Node>,
    /// The one that is all of it.
    pub root: usize,
    /// How many groups capture.
    pub groups: usize,
    /// The names, with their groups' numbers.
    pub names: Vec<(Vec<char>, usize)>,
}

/// Which groups of a pattern capture.
#[verus_verify]
#[derive(Clone, Copy)]
enum Kept {
    /// All.
    All,
    /// Those with a name.
    Named,
    /// None.
    None,
}

verus! {

/// A pattern as the definition has it.
pub(crate) open(crate) spec fn pattern_of(of: Pattern) -> formal::Pattern {
    formal::Pattern {
        tree: tree_of(of.nodes@, of.root as nat),
        groups: of.groups as nat,
        names: names_of(of.names@),
    }
}

/// Whether it can be followed.
pub(crate) open(crate) spec fn is_read(of: Pattern) -> bool {
    is_followed(of.nodes@, of.root)
}

/// Which groups capture, as the definition has it.
spec fn kept_of(of: Kept) -> formal::Kept {
    match of {
        Kept::All => formal::Kept::All,
        Kept::Named => formal::Kept::Named,
        Kept::None => formal::Kept::None,
    }
}

/// A part, where only some groups capture.
spec fn keeps(of: formal::Kept, names: Seq<(Text, nat)>, a: Node, b: Node) -> bool {
    match a {
        Node::Back(number, case) => b matches Node::Back(other, same) && same == case && other
            == match formal::kept(of, names, number as nat) {
            Some(n) => n,
            None => number as nat,
        },
        Node::Group(number, x) => b matches Node::Group(other, y) && x == y && number_of(other)
            == match number {
            Some(n) => formal::kept(of, names, n as nat),
            None => None,
        },
        _ => a == b,
    }
}

/// The tree of such parts.
proof fn lemma_keeps(of: formal::Kept, names: Seq<(Text, nat)>, a: Seq<Node>, b: Seq<Node>, i: nat)
    requires
        is_perl(a),
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> keeps(of, names, #[trigger] a[k], b[k]),
        i < a.len(),
    ensures
        tree_of(b, i) == formal::keeping(of, names, tree_of(a, i)),
    decreases i,
{
    assert(is_behind(a[i as int], i));
    assert(keeps(of, names, a[i as int], b[i as int]));
    match a[i as int] {
        Node::Row(x, y) | Node::Either(x, y) => {
            lemma_keeps(of, names, a, b, x as nat);
            lemma_keeps(of, names, a, b, y as nat);
        },
        Node::Group(_, x)
        | Node::Repeat(x, _, _, _, _)
        | Node::Atomic(x)
        | Node::Ahead(x, _)
        | Node::Behind(x, _, _, _) => {
            lemma_keeps(of, names, a, b, x as nat);
        },
        _ => {},
    }
}

} // verus!

/// The number under which a group captures.
#[verus_spec(r =>
    ensures
        number_of(r) == formal::kept(kept_of(of), names_of(names@), number as nat),
)]
fn kept(of: Kept, names: &Vec<(Vec<char>, usize)>, number: usize) -> Option<usize> {
    match of {
        Kept::All => Some(number),
        Kept::None => None,
        Kept::Named => {
            let mut i = names.len();
            proof! { assert(names_of(names@).take(i as int) =~= names_of(names@)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of is Named,
                    i <= names@.len(),
                    formal::named_place(names_of(names@), number as nat) == formal::named_place(
                        names_of(names@).take(i as int),
                        number as nat,
                    ),
                decreases i,
            ))]
            while i > 0 {
                proof! {
                    let left = names_of(names@).take(i as int);
                    assert(left.last() == names_of(names@)[i - 1]);
                    assert(left.drop_last() =~= names_of(names@).take(i - 1));
                }
                if names[i - 1].1 == number {
                    return Some(i);
                }
                i -= 1;
            }
            None
        }
    }
}

/// Lets only some groups capture.
#[verus_spec(r =>
    requires
        is_perl(old(nodes)@),
    ensures
        in_order(final(nodes)@),
        final(nodes)@.len() == old(nodes)@.len(),
        forall|i: nat|
            i < old(nodes)@.len() ==> #[trigger] tree_of(final(nodes)@, i) == formal::keeping(
                kept_of(of),
                names_of(names@),
                tree_of(old(nodes)@, i),
            ),
)]
fn keep(of: Kept, names: &Vec<(Vec<char>, usize)>, nodes: &mut Vec<Node>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_perl(old(nodes)@),
            i <= nodes@.len(),
            nodes@.len() == old(nodes)@.len(),
            forall|k: int| 0 <= k < i ==> keeps(kept_of(of), names_of(names@), #[trigger] old(nodes)@[k], nodes@[k]),
            forall|k: int| i <= k < nodes@.len() ==> #[trigger] nodes@[k] == old(nodes)@[k],
        decreases nodes@.len() - i,
    ))]
    while i < nodes.len() {
        proof! { assert(nodes@[i as int] == old(nodes)@[i as int]); }
        let new = match &nodes[i] {
            Node::Back(number, case) => match kept(of, names, *number) {
                Some(n) => Some(Node::Back(n, *case)),
                None => None,
            },
            Node::Group(Some(number), a) => Some(Node::Group(kept(of, names, *number), *a)),
            _ => None,
        };
        if let Some(new) = new {
            nodes.set(i, new);
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < nodes@.len() implies is_behind(#[trigger] nodes@[k], k as nat) by {
            assert(is_behind(old(nodes)@[k], k as nat));
            assert(keeps(kept_of(of), names_of(names@), old(nodes)@[k], nodes@[k]));
        }
        assert forall|k: nat| k < old(nodes)@.len() implies #[trigger] tree_of(nodes@, k) == formal::keeping(
            kept_of(of),
            names_of(names@),
            tree_of(old(nodes)@, k),
        ) by {
            lemma_keeps(kept_of(of), names_of(names@), old(nodes)@, nodes@, k);
        }
    }
}

/// The names, each with its place among them, from 1.
#[verus_spec(r =>
    ensures
        names_of(r@) == Seq::new(names@.len(), |i: int| (names_of(names@)[i].0, (i + 1) as nat)),
)]
fn renumbered(names: Vec<(Vec<char>, usize)>) -> Vec<(Vec<char>, usize)> {
    let mut names = names;
    let mut i: usize = 0;
    proof_decl! { let ghost was = names@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            names@.len() == was.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k]).0 == was[k].0 && names@[k].1 == k + 1,
            forall|k: int| i <= k < names@.len() ==> #[trigger] names@[k] == was[k],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        names[i].1 = i + 1;
        i += 1;
    }
    proof! {
        assert(names_of(names@) =~= Seq::new(was.len(), |i: int| (names_of(was)[i].0, (i + 1) as nat)));
    }
    names
}

/// A pattern of one of the six dialects that descend from Perl's.
#[verus_spec(r =>
    ensures
        match r {
            Ok(Some(of)) => is_read(of) && formal::read_perl(d, p@, f, seen) == Some(pattern_of(of)),
            Ok(None) => formal::read_perl(d, p@, f, seen) is None,
            Err(why) => is_short(why),
        },
)]
fn read_perl(
    d: Dialect,
    p: &[char],
    f: Flags,
    seen: bool,
    budget: &Budget,
) -> Result<Option<Pattern>, Ended> {
    if p.len() > LONGEST {
        return Err(Ended::Lacks(Lacks::Budget));
    }
    let Some(q) = unquoted(d, p) else {
        return Ok(None);
    };
    let mut nodes: Vec<Node> = Vec::new();
    let mut met = Seen {
        groups: 0,
        closed: Vec::new(),
        names: Vec::new(),
        refers: false,
        by_number: false,
    };
    proof! {
        assert(met_of(met).closed =~= Seq::empty());
        assert(met_of(met).names =~= Seq::empty());
    }
    let Some((root, end)) = alternatives(d, &q, 0, f, &mut nodes, &mut met, MOST_NESTED, budget)?
    else {
        return Ok(None);
    };
    if end < q.len() {
        return Ok(None);
    }
    let of = if !seen && !met.refers {
        Kept::None
    } else if matches!(d, Dialect::Oniguruma) && !met.names.is_empty() {
        Kept::Named
    } else {
        Kept::All
    };
    keep(of, &met.names, &mut nodes);
    if matches!(of, Kept::Named) && met.by_number {
        return Ok(None);
    }
    let Some(facts) = facts_of(d, &nodes) else {
        return Err(Ended::Lacks(Lacks::Budget));
    };
    proof! { assert(crate::facts::describes(d, tree_of(nodes@, root as nat), facts@[root as int])); }
    if !facts[root].agreed {
        return Ok(None);
    }
    Ok(Some(match of {
        Kept::None => {
            let names: Vec<(Vec<char>, usize)> = Vec::new();
            proof! { assert(names_of(names@) =~= Seq::empty()); }
            Pattern {
                nodes,
                root,
                groups: 0,
                names,
            }
        }
        Kept::Named => {
            let groups = met.names.len();
            Pattern {
                nodes,
                root,
                groups,
                names: renumbered(met.names),
            }
        }
        Kept::All => Pattern {
            nodes,
            root,
            groups: met.groups,
            names: met.names,
        },
    }))
}

/// Whether one of a pattern's flags is this.
#[verus_spec(r =>
    ensures
        r == flags@.contains(c),
)]
fn has_flag(flags: &[char], c: char) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= flags@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] flags@[k] != c,
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        if flags[i] == c {
            proof! { assert(flags@[i as int] == c); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a dialect has each of a pattern's flags.
#[verus_spec(r =>
    ensures
        r == opentide_semantics::text::are_flags(dialect, flags@),
)]
fn are_flags(dialect: Dialect, flags: &[char]) -> bool {
    let lucene = matches!(dialect, Dialect::Lucene);
    let re2 = matches!(dialect, Dialect::Re2 | Dialect::Kusto);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lucene == dialect is Lucene,
            re2 == (dialect is Re2 || dialect is Kusto),
            i <= flags@.len(),
            forall|k: int|
                0 <= k < i ==> {
                    let c = #[trigger] flags@[k];
                    c == 's' || (!(dialect is Lucene) && (c == 'm' || (c == 'x' && !(dialect is Re2 || dialect is Kusto))))
                },
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        let c = flags[i];
        if !(c == 's' || (!lucene && (c == 'm' || (c == 'x' && !re2)))) {
            proof! { assert(flags@[i as int] == c); }
            return false;
        }
        i += 1;
    }
    true
}

/// A pattern of a dialect; `None` for one that is not read.
#[verus_spec(r =>
    ensures
        match r {
            Ok(Some(of)) => is_read(of) && read_pattern(dialect, p@, flags@, case, asks) == Some(
                pattern_of(of),
            ),
            Ok(None) => read_pattern(dialect, p@, flags@, case, asks) is None,
            Err(why) => is_short(why),
        },
)]
pub(crate) fn read(
    dialect: Dialect,
    p: &[char],
    flags: &[char],
    case: Case,
    asks: Asks,
    budget: &Budget,
) -> Result<Option<Pattern>, Ended> {
    proof! { reveal(read_pattern); }
    budget.spend(p.len() as u64)?;
    if matches!(case, Case::Full) || !are_flags(dialect, flags) {
        return Ok(None);
    }
    if matches!(dialect, Dialect::Lucene) {
        let Some((nodes, root)) = read_lucene(p, case)? else {
            return Ok(None);
        };
        let names: Vec<(Vec<char>, usize)> = Vec::new();
        proof! { assert(names_of(names@) =~= Seq::empty()); }
        return Ok(Some(Pattern {
            nodes,
            root,
            groups: 0,
            names,
        }));
    }
    if matches!(dialect, Dialect::Oniguruma) && matches!(asks, Asks::Every | Asks::Groups) {
        return Ok(None);
    }
    let f = Flags {
        case,
        dot: has_flag(flags, 's'),
        lines: has_flag(flags, 'm'),
        spaced: has_flag(flags, 'x'),
        swapped: false,
    };
    let found = read_perl(
        dialect,
        p,
        f,
        matches!(asks, Asks::First | Asks::Groups),
        budget,
    )?;
    if let (Some(of), Dialect::Kusto, Asks::Every | Asks::Groups) = (&found, dialect, asks) {
        let Some(facts) = facts_of(dialect, &of.nodes) else {
            return Err(Ended::Lacks(Lacks::Budget));
        };
        proof! {
            assert(crate::facts::describes(
                dialect,
                tree_of(of.nodes@, of.root as nat),
                facts@[of.root as int],
            ));
        }
        if facts[of.root].least == 0 {
            return Ok(None);
        }
    }
    Ok(found)
}

/// A pattern of a dialect, which there must be.
#[verus_spec(r =>
    ensures
        match r {
            Ok(of) => is_read(of) && read_pattern(dialect, p@, flags@, case, asks) == Some(
                pattern_of(of),
            ),
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn needed(
    dialect: Dialect,
    p: &str,
    flags: &str,
    case: Case,
    asks: Asks,
    budget: &Budget,
) -> Result<Pattern, Ended> {
    let (of, with) = (characters(p), characters(flags));
    match read(dialect, &of, &with, case, asks, budget)? {
        Some(of) => Ok(of),
        None => {
            proof! { assert(is_unread(p@)); }
            Err(Ended::Lacks(Lacks::Pattern(p.to_owned())))
        }
    }
}

/// Whether a regular expression is read, so that a lowering makes a box of one
/// that is not (specs/mir.md, "Regular expressions"). One that takes more steps
/// than an evaluation has is said not to be.
#[must_use]
#[verus_spec(r =>
    ensures
        r ==> read_pattern(dialect, pattern@, flags@, case, asks) is Some,
)]
pub fn is_pattern_read(
    dialect: Dialect,
    pattern: &str,
    flags: &str,
    case: Case,
    asks: Asks,
) -> bool {
    let budget = Budget::new(DEFAULT_BUDGET);
    let (of, with) = (characters(pattern), characters(flags));
    matches!(read(dialect, &of, &with, case, asks, &budget), Ok(Some(_)))
}

/// How many groups a regular expression has that is read; `None` for one that is not,
/// or that takes more steps than an evaluation has.
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(many) ==> (read_pattern(dialect, pattern@, flags@, case, asks) matches Some(of)
            && of.groups == many),
)]
pub fn pattern_groups(
    dialect: Dialect,
    pattern: &str,
    flags: &str,
    case: Case,
    asks: Asks,
) -> Option<usize> {
    let budget = Budget::new(DEFAULT_BUDGET);
    let (of, with) = (characters(pattern), characters(flags));
    match read(dialect, &of, &with, case, asks, &budget) {
        Ok(Some(of)) => Some(of.groups),
        _ => None,
    }
}
