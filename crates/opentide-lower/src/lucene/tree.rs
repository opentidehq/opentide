//! A list of Lucene's clauses as `all`, `any` and `not`.
//!
//! What is proved: a tree holds, does not, or is no clause exactly when the query's
//! list is, as [`super::meaning::said`] defines that (`read`).

use opentide_core::ByteSpan;
use opentide_lucene::Dialect;
use opentide_lucene::reading::{Clause, Name, Part, Query, Role, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, clause, crowded, gone, lacking, list_shown, product_says, said, some_are, some_lack,
    unstated,
};
use super::{has_no_word, prefix, same};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::event;
use crate::seal::Connective;
use crate::session::Session;

/// A part of a query.
#[verus_verify]
pub struct Node<'p> {
    /// Its place.
    pub at: ByteSpan,
    /// What it is.
    pub is: Is<'p>,
}

/// What a part of a query is.
#[verus_verify]
pub enum Is<'p> {
    /// Every one of them.
    All(Vec<Node<'p>>),
    /// One of them, or more.
    Any(Vec<Node<'p>>),
    /// Not it.
    Not(Box<Node<'p>>),
    /// What is asked of a field.
    Asks(Option<&'p Name>, &'p Query),
    /// Clauses whose reading nobody states.
    Unstated(&'p Part),
}

verus! {

/// Whether a part of the tree holds. None where it is no clause.
pub open spec fn node_said(q: Asked, node: Node<'_>) -> Option<bool>
    decreases node,
{
    match node.is {
        Is::All(of) => if forall|i: int|
            0 <= i < of@.len() ==> node_said(q, #[trigger] of@[i]) is None {
            None
        } else {
            Some(
                forall|i: int|
                    0 <= i < of@.len() ==> node_said(q, #[trigger] of@[i]) != Some(false),
            )
        },
        Is::Any(of) => if forall|i: int|
            0 <= i < of@.len() ==> node_said(q, #[trigger] of@[i]) is None {
            None
        } else {
            Some(exists|i: int| 0 <= i < of@.len() && node_said(q, #[trigger] of@[i]) == Some(true))
        },
        Is::Not(of) => not(node_said(q, *of)),
        Is::Asks(name, query) => clause(q, named(name), *query),
        Is::Unstated(part) => Some(
            product_says(q, "AND, OR"@, seq![event(q.row), list_shown(*part)]),
        ),
    }
}

/// The name of a clause.
pub open spec fn named(name: Option<&Name>) -> Option<Name> {
    match name {
        Some(name) => Some(*name),
        None => None,
    }
}

/// What `not` makes of a part.
pub open spec fn not(of: Option<bool>) -> Option<bool> {
    match of {
        Some(is) => Some(!is),
        None => None,
    }
}

/// Two parts under one connective: one that is no clause changes nothing.
pub open spec fn with(all: bool, a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (None, _) => b,
        (_, None) => a,
        (Some(a), Some(b)) => Some(
            if all {
                a && b
            } else {
                a || b
            },
        ),
    }
}

/// All the parts of a connective.
pub open spec fn joined(all: bool, of: Seq<Option<bool>>) -> Option<bool>
    decreases of.len(),
{
    if of.len() == 0 {
        None
    } else {
        with(all, joined(all, of.drop_last()), of.last())
    }
}

/// What some parts of the tree say.
pub open spec fn saids(q: Asked, of: Seq<Node<'_>>) -> Seq<Option<bool>> {
    of.map_values(|node: Node<'_>| node_said(q, node))
}

/// A connective says what its parts say together.
pub proof fn lemma_node(q: Asked, node: Node<'_>)
    ensures
        node.is matches Is::All(of) ==> node_said(q, node) == joined(true, saids(q, of@)),
        node.is matches Is::Any(of) ==> node_said(q, node) == joined(false, saids(q, of@)),
{
    match node.is {
        Is::All(of) => {
            lemma_heard(q, true, of@);
        },
        Is::Any(of) => {
            lemma_heard(q, false, of@);
        },
        _ => {},
    }
}

/// What some parts say together, by the parts.
proof fn lemma_heard(q: Asked, all: bool, of: Seq<Node<'_>>)
    ensures
        joined(all, saids(q, of)) is None <==> forall|i: int|
            0 <= i < of.len() ==> node_said(q, #[trigger] of[i]) is None,
        all && joined(all, saids(q, of)) is Some ==> (joined(all, saids(q, of)) == Some(true)
            <==> forall|i: int|
            0 <= i < of.len() ==> node_said(q, #[trigger] of[i]) != Some(false)),
        !all && joined(all, saids(q, of)) is Some ==> (joined(all, saids(q, of)) == Some(true)
            <==> exists|i: int| 0 <= i < of.len() && node_said(q, #[trigger] of[i]) == Some(true)),
{
    let says = saids(q, of);
    lemma_joined(all, says);
    assert forall|i: int| 0 <= i < of.len() implies node_said(q, #[trigger] of[i]) == says[i] by {}
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] says[i] == node_said(q, of[i]) by {}
}

/// Parts in two runs are the two together.
proof fn lemma_runs(all: bool, a: Seq<Option<bool>>, b: Seq<Option<bool>>)
    ensures
        joined(all, a + b) == with(all, joined(all, a), joined(all, b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_runs(all, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// What some parts say, one by one.
pub proof fn lemma_joined(all: bool, of: Seq<Option<bool>>)
    ensures
        joined(all, of) is None <==> forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]) is None,
        all && joined(all, of) is Some ==> (joined(all, of) == Some(true) <==> forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] != Some(false)),
        !all && joined(all, of) is Some ==> (joined(all, of) == Some(true) <==> exists|i: int|
            0 <= i < of.len() && #[trigger] of[i] == Some(true)),
    decreases of.len(),
{
    if of.len() > 0 {
        let (rest, last) = (of.drop_last(), of.last());
        lemma_joined(all, rest);
        assert(of[of.len() - 1] == last);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == of[i] by {}
        assert(joined(all, of) == with(all, joined(all, rest), last));
        // Each side of the three statements, by whether the parts before say anything.
        if joined(all, rest) is Some {
            let k = choose|k: int| 0 <= k < rest.len() && !((#[trigger] rest[k]) is None);
            assert(of[k] == rest[k]);
        } else {
            assert forall|i: int| 0 <= i < of.len() - 1 implies (#[trigger] of[i]) is None by {
                assert(rest[i] == of[i]);
            }
        }
        if all && joined(all, of) is Some {
            if joined(all, of) == Some(true) {
                assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] != Some(false) by {
                    if i < rest.len() {
                        assert(rest[i] == of[i]);
                        if joined(all, rest) is None {
                            assert(rest[i] is None);
                        } else {
                            assert(rest[i] != Some(false));
                        }
                    }
                }
            } else {
                if joined(all, rest) == Some(false) {
                    let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k] == Some(false);
                    assert(of[k] == Some(false));
                } else {
                    assert(of[of.len() - 1] == Some(false));
                }
                assert(!(forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] != Some(false)));
            }
        }
        if !all && joined(all, of) is Some {
            if joined(all, of) == Some(true) {
                if joined(all, rest) == Some(true) {
                    let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k] == Some(true);
                    assert(of[k] == Some(true));
                } else {
                    assert(of[of.len() - 1] == Some(true));
                }
            } else {
                assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] != Some(true) by {
                    if i < rest.len() {
                        assert(rest[i] == of[i]);
                        if joined(all, rest) is None {
                            assert(rest[i] is None);
                        } else {
                            assert(rest[i] != Some(true));
                        }
                    }
                }
            }
        }
    }
}

/// The optional ones of the first clauses of a list, one of which is enough.
spec fn wanted(q: Asked, of: Seq<Clause>, n: nat) -> Option<bool>
    decreases n,
{
    if n == 0 {
        None
    } else {
        let (rest, last) = (wanted(q, of, (n - 1) as nat), of[n - 1]);
        if last.role is Should {
            with(false, rest, said(q, last.part, false))
        } else {
            rest
        }
    }
}

/// The others of them, that all count.
spec fn counted(q: Asked, of: Seq<Clause>, n: nat) -> Option<bool>
    decreases n,
{
    if n == 0 {
        None
    } else {
        let (rest, last) = (counted(q, of, (n - 1) as nat), of[n - 1]);
        match last.role {
            Role::Should => rest,
            Role::Must => with(true, rest, said(q, last.part, false)),
            Role::Not => with(true, rest, not(said(q, last.part, false))),
        }
    }
}

/// The optional ones, one by one.
proof fn lemma_wanted(q: Asked, of: Seq<Clause>, n: nat)
    requires
        n <= of.len(),
    ensures
        wanted(q, of, n) is None <==> forall|i: int|
            0 <= i < n && (#[trigger] of[i]).role is Should ==> said(q, of[i].part, false) is None,
        wanted(q, of, n) == Some(true) <==> exists|i: int|
            0 <= i < n && (#[trigger] of[i]).role is Should && said(q, of[i].part, false) == Some(
                true,
            ),
    decreases n,
{
    if n > 0 {
        lemma_wanted(q, of, (n - 1) as nat);
        let last = of[n - 1];
        if wanted(q, of, (n - 1) as nat) == Some(true) {
            let i = choose|i: int|
                0 <= i < n - 1 && (#[trigger] of[i]).role is Should && said(q, of[i].part, false)
                    == Some(true);
            assert(0 <= i < n && of[i].role is Should);
        }
        if last.role is Should && said(q, last.part, false) == Some(true) {
            assert(of[n - 1].role is Should);
        }
    }
}

/// Whether a clause that is not optional is met, or is none.
spec fn met(q: Asked, of: Clause) -> bool {
    match of.role {
        Role::Should => true,
        Role::Must => said(q, of.part, false) != Some(false),
        Role::Not => said(q, of.part, false) != Some(true),
    }
}

/// The others, one by one.
proof fn lemma_counted(q: Asked, of: Seq<Clause>, n: nat)
    requires
        n <= of.len(),
    ensures
        counted(q, of, n) is None <==> forall|i: int|
            0 <= i < n && !((#[trigger] of[i]).role is Should) ==> said(
                q,
                of[i].part,
                false,
            ) is None,
        counted(q, of, n) != Some(false) <==> forall|i: int|
            0 <= i < n ==> met(q, #[trigger] of[i]),
    decreases n,
{
    if n > 0 {
        lemma_counted(q, of, (n - 1) as nat);
        assert(of[n - 1] == of[n - 1]);
    }
}

/// A part that may not be gone is a clause.
proof fn lemma_lasting(q: Asked, part: Part)
    requires
        !gone(q.dialect, part),
    ensures
        said(q, part, false) is Some,
    decreases part,
{
    if let Says::List { of, .. } = part.says {
        let i = choose|i: int| 0 <= i < of@.len() && !gone(q.dialect, (#[trigger] of@[i]).part);
        lemma_lasting(q, of@[i].part);
    }
}

/// A list is its clauses, those that count and one of the optional ones.
proof fn lemma_list(q: Asked, part: Part, top: bool)
    requires
        part.says matches Says::List { of, mixed } && !unstated(q.dialect, of@, mixed, top),
    ensures
        part.says matches Says::List { of, .. } ==> said(q, part, top) == if some_are(
            of@,
            Role::Must,
        ) {
            counted(q, of@, of@.len())
        } else {
            with(true, wanted(q, of@, of@.len()), counted(q, of@, of@.len()))
        },
{
    if let Says::List { of, .. } = part.says {
        let (of, n) = (of@, of@.len());
        lemma_wanted(q, of, n);
        lemma_counted(q, of, n);
        let none = forall|i: int| 0 <= i < n ==> said(q, (#[trigger] of[i]).part, false) is None;
        let met_all = forall|i: int| 0 <= i < n ==> met(q, #[trigger] of[i]);
        if some_are(of, Role::Must) {
            if some_are(of, Role::Should) {
                let i = choose|i: int|
                    0 <= i < n && (#[trigger] of[i]).role is Must && !gone(q.dialect, of[i].part);
                lemma_lasting(q, of[i].part);
            }
            let k = choose|k: int| 0 <= k < n && (#[trigger] of[k]).role == Role::Must;
            assert(of[k].role is Must);
        }
        assert(none <==> wanted(q, of, n) is None && counted(q, of, n) is None);
    }
}

} // verus!

/// What a query's tree is, and the clauses that change no result.
///
/// The product decides which lists are a box, and which clauses may be none.
#[verus_spec(r =>
    ensures
        forall|q: Asked| q.dialect == dialect ==> #[trigger] node_said(q, r) == said(q, *part, true),
)]
pub fn read<'p>(part: &'p Part, dialect: Dialect, idle: &mut Vec<ByteSpan>) -> Node<'p> {
    let lacks = weigh(part, dialect);
    clauses(part, &lacks, dialect, true, idle)
}

#[verus_spec(r =>
    requires
        weighed(*lacks, dialect, *part),
    ensures
        forall|q: Asked| q.dialect == dialect ==> #[trigger] node_said(q, r) == said(q, *part, top),
    decreases *part
)]
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
fn clauses<'p>(
    part: &'p Part,
    lacks: &Lacks<'p>,
    dialect: Dialect,
    top: bool,
    idle: &mut Vec<ByteSpan>,
) -> Node<'p> {
    let (of, mixed) = match &part.says {
        Says::Asks(name, query) => {
            let name = match name {
                Some(name) => Some(name),
                None => None,
            };
            return Node {
                at: part.at,
                is: Is::Asks(name, query),
            };
        }
        Says::List { of, mixed } => (of, *mixed),
    };
    proof! { lemma_crowded(*lacks, dialect, *part); }
    if nobody_states(of, lacks, mixed, dialect, top) {
        return Node {
            at: part.at,
            is: Is::Unstated(part),
        };
    }
    let required = has(of, Role::Must);
    let (mut any, mut others): (Vec<Node<'p>>, Vec<Node<'p>>) = (Vec::new(), Vec::new());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            part.says matches Says::List { of: all, .. } && all == *of,
            weighed(*lacks, dialect, *part),
            required == some_are(of@, Role::Must),
            forall|q: Asked| q.dialect == dialect && !required ==> joined(false, #[trigger] saids(q, any@)) == wanted(q, of@, i as nat),
            forall|q: Asked| q.dialect == dialect ==> joined(true, #[trigger] saids(q, others@)) == counted(q, of@, i as nat),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let clause = &of[i];
        proof! { assert(weighed(lacks.of@[i as int], dialect, of@[i as int].part)); }
        proof_decl! { let ghost (some, rest) = (any@, others@); }
        match clause.role {
            Role::Should => {
                if required {
                    idle.push(clause.whole);
                } else {
                    let one = clauses(&clause.part, &lacks.of[i], dialect, false, idle);
                    proof_decl! { let ghost last = one; }
                    any.push(one);
                    proof! { lemma_more(false, some, last); }
                }
            }
            Role::Must => {
                let one = clauses(&clause.part, &lacks.of[i], dialect, false, idle);
                proof_decl! { let ghost last = one; }
                others.push(one);
                proof! { lemma_more(true, rest, last); }
            }
            Role::Not => {
                let of = clauses(&clause.part, &lacks.of[i], dialect, false, idle);
                proof_decl! { let ghost inner = of; }
                let one = Node {
                    at: clause.whole,
                    is: Is::Not(Box::new(of)),
                };
                proof_decl! { let ghost last = one; }
                others.push(one);
                proof! {
                    lemma_more(true, rest, last);
                    assert forall|q: Asked| #[trigger] node_said(q, last) == not(node_said(q, inner)) by {}
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|q: Asked| #![trigger said(q, *part, top)] q.dialect == dialect implies said(q, *part, top) == (if required {
            counted(q, of@, of@.len())
        } else {
            with(true, wanted(q, of@, of@.len()), counted(q, of@, of@.len()))
        }) by {
            lemma_list(q, *part, top);
        }
    }
    if required || any.is_empty() {
        proof! {
            assert forall|q: Asked| q.dialect == dialect implies #[trigger] said(q, *part, top) == joined(true, saids(q, others@)) by {
                assert(joined(true, saids(q, others@)) == counted(q, of@, of@.len()));
                if !required {
                    assert(joined(false, saids(q, any@)) == wanted(q, of@, of@.len()));
                }
            }
        }
        return chain(part.at, others, true);
    }
    if others.is_empty() {
        proof! {
            assert forall|q: Asked| q.dialect == dialect implies #[trigger] said(q, *part, top) == joined(false, saids(q, any@)) by {
                assert(joined(true, saids(q, others@)) == counted(q, of@, of@.len()));
                assert(joined(false, saids(q, any@)) == wanted(q, of@, of@.len()));
            }
        }
        return chain(part.at, any, false);
    }
    let at = across(&any);
    let some = chain(at, any, false);
    proof_decl! { let ghost (first, rest) = (some, others@); }
    let mut parts = vec![some];
    parts.append(&mut others);
    proof! {
        assert forall|q: Asked| joined(true, #[trigger] saids(q, parts@)) == with(true, node_said(q, first), joined(true, saids(q, rest))) by {
            assert(saids(q, parts@) =~= seq![node_said(q, first)] + saids(q, rest));
            lemma_runs(true, seq![node_said(q, first)], saids(q, rest));
            lemma_single(true, node_said(q, first));
        }
    }
    chain(part.at, parts, true)
}

verus! {

/// One more part.
proof fn lemma_more(all: bool, of: Seq<Node<'_>>, last: Node<'_>)
    ensures
        forall|q: Asked|
            joined(all, #[trigger] saids(q, of.push(last))) == with(
                all,
                joined(all, saids(q, of)),
                node_said(q, last),
            ),
{
    assert forall|q: Asked|
        joined(all, #[trigger] saids(q, of.push(last))) == with(
            all,
            joined(all, saids(q, of)),
            node_said(q, last),
        ) by {
        assert(saids(q, of.push(last)).drop_last() =~= saids(q, of));
    }
}

/// One part alone.
proof fn lemma_single(all: bool, of: Option<bool>)
    ensures
        joined(all, seq![of]) == of,
{
    reveal_with_fuel(joined, 2);
    assert(seq![of].drop_last() =~= Seq::empty());
    assert(seq![of].last() == of);
}

} // verus!

/// The place of some parts, from the first to the last.
// unproved(no-promise): a place, of which nothing is claimed here
#[verus_verify(external_body)]
fn across(of: &[Node<'_>]) -> ByteSpan {
    match (of.first(), of.last()) {
        (Some(first), Some(last)) => ByteSpan::new(first.at.start, last.at.end),
        _ => ByteSpan::new(0, 0),
    }
}

/// What a part may lack, worked out once, bottom up: whether it may be no clause,
/// the fields whose clause in it may be none, up to nine, and the same of the
/// clauses of a list.
#[verus_verify]
struct Lacks<'p> {
    gone: bool,
    fields: Vec<&'p str>,
    of: Vec<Lacks<'p>>,
}

verus! {

/// The names of some fields.
spec fn names(of: Seq<&str>) -> Seq<Seq<char>> {
    of.map_values(|name: &str| name@)
}

/// Whether this is what a part may lack.
spec fn weighed(it: Lacks<'_>, dialect: Dialect, part: Part) -> bool
    decreases part,
{
    &&& it.gone == gone(dialect, part)
    &&& names(it.fields@).no_duplicates()
    &&& it.fields@.len() <= 9
    &&& forall|k: int|
        0 <= k < it.fields@.len() ==> lacking(dialect, part, #[trigger] names(it.fields@)[k])
    &&& it.fields@.len() < 9 ==> forall|field: Seq<char>| #[trigger]
        lacking(dialect, part, field) ==> names(it.fields@).contains(field)
    &&& part.says matches Says::List { of, .. } ==> it.of@.len() == of@.len() && forall|i: int|
        0 <= i < of@.len() ==> weighed(#[trigger] it.of@[i], dialect, of@[i].part)
}

/// The same of each clause of a list.
spec fn each_weighed(it: Seq<Lacks<'_>>, dialect: Dialect, of: Seq<Clause>) -> bool {
    it.len() == of.len() && forall|i: int|
        0 <= i < of.len() ==> weighed(#[trigger] it[i], dialect, of[i].part)
}

/// Whether this is what a list may lack, for what `unstated` asks of it.
spec fn part_of(it: Lacks<'_>, dialect: Dialect, of: Seq<Clause>) -> bool {
    &&& each_weighed(it.of@, dialect, of)
    &&& crowded(dialect, of) == (it.fields@.len() > 8)
}

/// Different ones among others are no more than those.
proof fn lemma_fewer(a: Seq<Seq<char>>, b: Seq<Seq<char>>)
    requires
        a.no_duplicates(),
        forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i]),
    ensures
        a.len() <= b.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(b.contains(a[a.len() - 1]));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a.last();
        let (rest, others) = (a.drop_last(), b.remove(j));
        assert forall|i: int| 0 <= i < rest.len() implies others.contains(#[trigger] rest[i]) by {
            assert(b.contains(a[i]));
            let k = choose|k: int| 0 <= k < b.len() && b[k] == a[i];
            assert(a[i] != a[a.len() - 1]);
            if k < j {
                assert(others[k] == a[i]);
            } else {
                assert(others[k - 1] == a[i]);
            }
        }
        lemma_fewer(rest, others);
    }
}

/// A list is crowded where nine of its fields are.
proof fn lemma_crowded(it: Lacks<'_>, dialect: Dialect, part: Part)
    requires
        weighed(it, dialect, part),
        part.says is List,
    ensures
        part.says matches Says::List { of, .. } ==> crowded(dialect, of@) == (it.fields@.len() > 8),
{
    if let Says::List { of, .. } = part.says {
        let all = names(it.fields@);
        assert forall|field: Seq<char>| #[trigger]
            lacking(dialect, part, field) == some_lack(dialect, of@, field) by {}
        if it.fields@.len() > 8 {
            assert forall|k: int| 0 <= k < all.len() implies some_lack(
                dialect,
                of@,
                #[trigger] all[k],
            ) by {
                assert(lacking(dialect, part, all[k]));
            }
            assert(all.no_duplicates());
        } else if crowded(dialect, of@) {
            let fields = choose|fields: Seq<Seq<char>>|
                fields.len() > 8 && #[trigger] fields.no_duplicates() && forall|k: int|
                    0 <= k < fields.len() ==> some_lack(dialect, of@, #[trigger] fields[k]);
            assert forall|i: int| 0 <= i < fields.len() implies all.contains(
                #[trigger] fields[i],
            ) by {
                assert(lacking(dialect, part, fields[i]));
            }
            lemma_fewer(fields, all);
        }
    }
}

} // verus!

/// One more field, where there is room for it and it is not there.
#[verus_spec(
    requires
        names(old(of)@).no_duplicates(),
        old(of)@.len() <= 9,
    ensures
        names(final(of)@).no_duplicates(),
        old(of)@.len() <= final(of)@.len() <= 9,
        forall|k: int| 0 <= k < old(of)@.len() ==> #[trigger] final(of)@[k] == old(of)@[k],
        forall|k: int| old(of)@.len() <= k < final(of)@.len() ==> (#[trigger] final(of)@[k])@ == name@,
        final(of)@.len() < 9 ==> names(final(of)@).contains(name@),
)]
fn add<'p>(of: &mut Vec<&'p str>, name: &'p str) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            of@ == old(of)@,
            names(of@).no_duplicates(),
            of@.len() <= 9,
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k])@ != name@,
        decreases of.len() - i
    ))]
    while i < of.len() {
        if same(of[i], name) {
            proof! { assert(names(of@)[i as int] == name@); }
            return;
        }
        i += 1;
    }
    if of.len() < 9 {
        proof_decl! { let ghost before = of@; }
        of.push(name);
        proof! {
            assert(names(of@) =~= names(before).push(name@));
            assert(names(of@)[before.len() as int] == name@);
        }
    }
}

/// What a part may lack.
#[verus_spec(r =>
    ensures
        weighed(r, dialect, *part),
    decreases *part
)]
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
#[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
fn weigh<'p>(part: &'p Part, dialect: Dialect) -> Lacks<'p> {
    let mut fields: Vec<&'p str> = Vec::new();
    proof! { assert(names(fields@) =~= Seq::empty()); }
    let (of, name) = match &part.says {
        Says::Asks(name, _) => (None, name),
        Says::List { of, .. } => (Some(of), &None),
    };
    let Some(of) = of else {
        let gone = may_be_none(part, dialect);
        if gone {
            if let Some(name) = name {
                add(&mut fields, &name.text);
                proof! {
                    // All there is to it is the name, once.
                    let all = names(fields@);
                    if all.len() > 1 {
                        assert(fields@[0]@ == name.text@ && fields@[1]@ == name.text@);
                        assert(all[0] == all[1]);
                    }
                    assert(all.contains(name.text@));
                    assert(all[0] == fields@[0]@);
                }
            }
        }
        return Lacks {
            gone,
            fields,
            of: Vec::new(),
        };
    };
    let (mut parts, mut gone): (Vec<Lacks<'p>>, bool) = (Vec::new(), true);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            part.says matches Says::List { of: all, .. } && all == *of,
            parts@.len() == i,
            forall|k: int| 0 <= k < i ==> weighed(#[trigger] parts@[k], dialect, of@[k].part),
            gone == forall|k: int| 0 <= k < i ==> gone_is(dialect, #[trigger] of@[k]),
            names(fields@).no_duplicates(),
            fields@.len() <= 9,
            forall|k: int| 0 <= k < fields@.len() ==> some_lack(dialect, of@, #[trigger] names(fields@)[k]),
            fields@.len() < 9 ==> forall|k: int, field: Seq<char>| 0 <= k < i && #[trigger] lacking(dialect, of@[k].part, field) ==> names(fields@).contains(field),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { lemma_clause_within(*part, i as int); }
        let one = weigh(&of[i].part, dialect);
        proof_decl! { let ghost (before, was) = (names(fields@), gone); }
        let mut j = 0;
        proof! { assert(weighed(one, dialect, of@[i as int].part)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < of.len(),
                j <= one.fields.len(),
                weighed(one, dialect, of@[i as int].part),
                names(fields@).no_duplicates(),
                before.len() <= fields@.len() <= 9,
                forall|k: int| 0 <= k < before.len() ==> #[trigger] names(fields@)[k] == before[k],
                forall|k: int| 0 <= k < fields@.len() ==> some_lack(dialect, of@, #[trigger] names(fields@)[k]),
                fields@.len() < 9 ==> forall|k: int| 0 <= k < j ==> names(fields@).contains(#[trigger] names(one.fields@)[k]),
            decreases one.fields.len() - j
        ))]
        while j < one.fields.len() {
            proof_decl! { let ghost earlier = fields@; }
            add(&mut fields, one.fields[j]);
            proof! {
                let now = names(fields@);
                assert forall|k: int| 0 <= k < earlier.len() implies #[trigger] now[k] == names(earlier)[k] by {
                    assert(fields@[k] == earlier[k]);
                }
                assert forall|k: int| 0 <= k < fields@.len() implies some_lack(dialect, of@, #[trigger] now[k]) by {
                    if k < earlier.len() {
                        assert(now[k] == names(earlier)[k]);
                    } else {
                        assert(now[k] == names(one.fields@)[j as int]);
                        assert(lacking(dialect, of@[i as int].part, names(one.fields@)[j as int]));
                    }
                }
                if fields@.len() < 9 {
                    assert forall|k: int| 0 <= k < j + 1 implies now.contains(#[trigger] names(one.fields@)[k]) by {
                        if k < j {
                            let field = names(one.fields@)[k];
                            assert(names(earlier).contains(field));
                            let n = choose|n: int| 0 <= n < names(earlier).len() && names(earlier)[n] == field;
                            assert(now[n] == field);
                        }
                    }
                }
            }
            j += 1;
        }
        gone = gone && one.gone;
        proof! {
            assert(gone == forall|k: int| 0 <= k < i + 1 ==> gone_is(dialect, #[trigger] of@[k])) by {
                assert(one.gone == gone_is(dialect, of@[i as int]));
            }
            if fields@.len() < 9 {
                let now = names(fields@);
                assert forall|k: int, field: Seq<char>| 0 <= k < i + 1 && #[trigger] lacking(dialect, of@[k].part, field) implies now.contains(field) by {
                    if k < i {
                        assert(before.contains(field));
                        let n = choose|n: int| 0 <= n < before.len() && before[n] == field;
                        assert(now[n] == field);
                    } else {
                        let own = names(one.fields@);
                        assert forall|n: int| 0 <= n < own.len() implies now.contains(#[trigger] own[n]) by {}
                        lemma_fewer(own, now);
                        assert(own.contains(field));
                        let n = choose|n: int| 0 <= n < own.len() && own[n] == field;
                        assert(now.contains(own[n]));
                    }
                }
            }
        }
        parts.push(one);
        i += 1;
    }
    let r = Lacks {
        gone,
        fields,
        of: parts,
    };
    proof! {
        assert(gone == crate::lucene::meaning::gone(dialect, *part)) by {
            if gone {
                assert forall|k: int| 0 <= k < of@.len() implies crate::lucene::meaning::gone(dialect, (#[trigger] of@[k]).part) by {
                    assert(gone_is(dialect, of@[k]));
                }
            } else {
                let k = choose|k: int| 0 <= k < of@.len() && !gone_is(dialect, #[trigger] of@[k]);
                assert(!crate::lucene::meaning::gone(dialect, of@[k].part));
            }
        }
        assert forall|field: Seq<char>| #[trigger] lacking(dialect, *part, field) == some_lack(dialect, of@, field) by {}
        assert forall|k: int| 0 <= k < r.fields@.len() implies lacking(dialect, *part, #[trigger] names(r.fields@)[k]) by {
            assert(some_lack(dialect, of@, names(r.fields@)[k]));
        }
    }
    r
}

verus! {

/// Whether what a clause asks may be none.
spec fn gone_is(dialect: Dialect, clause: Clause) -> bool {
    gone(dialect, clause.part)
}

/// What a clause of a list asks is within the list's part.
proof fn lemma_clause_within(part: Part, i: int)
    requires
        part.says matches Says::List { of, .. } && 0 <= i < of@.len(),
    ensures
        part.says matches Says::List { of, .. } && is_smaller_than_lexicographic(
            (of@[i].part,),
            (part,),
        ),
{
}

} // verus!

/// Whether a list is one whose reading nobody states.
#[verus_spec(r =>
    requires
        part_of(*lacks, dialect, of@),
    ensures
        r == unstated(dialect, of@, mixed, top),
)]
fn nobody_states(
    of: &[Clause],
    lacks: &Lacks<'_>,
    mixed: bool,
    dialect: Dialect,
    top: bool,
) -> bool {
    let solr = matches!(dialect, Dialect::CarbonBlack);
    if solr && (mixed || !top && negative(of)) {
        return true;
    }
    if lacks.fields.len() > 8 {
        return true;
    }
    if has(of, Role::Must) && has(of, Role::Should) {
        proof_with! {Ghost(dialect)}
        let lasts = lasting(of, &lacks.of);
        if !lasts {
            return true;
        }
    }
    proof_with! {Ghost(dialect)}
    shifting(of, &lacks.of)
}

/// Whether a list has a clause of a role.
#[verus_spec(r =>
    ensures
        r == some_are(of@, role),
)]
fn has(of: &[Clause], role: Role) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).role != role,
        decreases of.len() - i
    ))]
    while i < of.len() {
        let same = match role {
            Role::Must => matches!(of[i].role, Role::Must),
            Role::Should => matches!(of[i].role, Role::Should),
            Role::Not => matches!(of[i].role, Role::Not),
        };
        if same {
            proof! { assert(of@[i as int].role == role); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a list is of nothing but `NOT`.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < of@.len() ==> (#[trigger] of@[i]).role is Not,
)]
fn negative(of: &[Clause]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).role is Not,
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !matches!(of[i].role, Role::Not) {
            proof! { assert(!(of@[i as int].role is Not)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a required clause is there whatever the field: one that may be none
/// leaves the others to count.
#[verus_spec(r =>
    with Ghost(dialect): Ghost<Dialect>
    requires
        each_weighed(lacks@, dialect, of@),
    ensures
        r == exists|i: int| 0 <= i < of@.len() && (#[trigger] of@[i]).role is Must && !gone(dialect, of@[i].part),
)]
fn lasting(of: &[Clause], lacks: &[Lacks<'_>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            each_weighed(lacks@, dialect, of@),
            forall|k: int| 0 <= k < i && (#[trigger] of@[k]).role is Must ==> gone(dialect, of@[k].part),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(weighed(lacks@[i as int], dialect, of@[i as int].part)); }
        if matches!(of[i].role, Role::Must) && !lacks[i].gone {
            proof! { assert(of@[i as int].role is Must); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether an optional clause has after it one that is not optional and may be
/// none, and another that is not optional after that: an `AND` may then require the
/// optional one.
#[verus_spec(r =>
    with Ghost(dialect): Ghost<Dialect>
    requires
        each_weighed(lacks@, dialect, of@),
    ensures
        r == exists|i: int, j: int, k: int| 0 <= i < j < k < of@.len() && (#[trigger] of@[i]).role is Should && !((#[trigger] of@[j]).role is Should) && gone(dialect, of@[j].part) && !((#[trigger] of@[k]).role is Should),
)]
fn shifting(of: &[Clause], lacks: &[Lacks<'_>]) -> bool {
    let (mut i, mut optional, mut dropped) = (0, false, false);
    proof_decl! { let ghost (mut first, mut then) = (0int, 0int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            each_weighed(lacks@, dialect, of@),
            optional ==> 0 <= first < i && of@[first].role is Should,
            !optional ==> forall|k: int| 0 <= k < i ==> !((#[trigger] of@[k]).role is Should),
            dropped ==> 0 <= first < then < i && of@[first].role is Should && !(of@[then].role is Should) && gone(dialect, of@[then].part),
            !dropped ==> forall|a: int, b: int| 0 <= a < b < i && (#[trigger] of@[a]).role is Should && !((#[trigger] of@[b]).role is Should) ==> !gone(dialect, of@[b].part),
            forall|a: int, b: int, c: int| 0 <= a < b < c < i && (#[trigger] of@[a]).role is Should && !((#[trigger] of@[b]).role is Should) && gone(dialect, of@[b].part) ==> (#[trigger] of@[c]).role is Should,
        decreases of.len() - i
    ))]
    while i < of.len() {
        if matches!(of[i].role, Role::Should) {
            proof! {
                assert(of@[i as int].role is Should);
                if !optional { first = i as int; }
            }
            optional = true;
        } else {
            proof! { assert(!(of@[i as int].role is Should)); }
            if dropped {
                proof! { assert(of@[first].role is Should && !(of@[then].role is Should) && !(of@[i as int].role is Should)); }
                return true;
            }
            proof! { assert(weighed(lacks@[i as int], dialect, of@[i as int].part)); }
            if optional && lacks[i].gone {
                proof! { then = i as int; }
                dropped = true;
            }
        }
        i += 1;
    }
    false
}

/// Whether what is asked may be none.
#[verus_spec(r =>
    requires
        part.says is Asks,
    ensures
        r == gone(dialect, *part),
)]
fn may_be_none(part: &Part, dialect: Dialect) -> bool {
    match &part.says {
        Says::Asks(_, Query::Text { text, quoted, near }) => {
            let fuzzed = near.is_some() && !*quoted;
            let kept = matches!(dialect, Dialect::CarbonBlack) || fuzzed;
            !kept && has_no_word(text)
        }
        Says::Asks(_, Query::Like(bits)) => {
            if !matches!(dialect, Dialect::Elastic) {
                return false;
            }
            match prefix(bits) {
                Some(text) => has_no_word(text),
                None => false,
            }
        }
        Says::Asks(..) | Says::List { .. } => false,
    }
}

/// Some parts as one: a chain of one connective is one list, whatever its
/// parentheses.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] node_said(q, r) == joined(all, saids(q, of@)),
)]
fn chain<'p>(at: ByteSpan, of: Vec<Node<'p>>, all: bool) -> Node<'p> {
    let mut parts: Vec<Node<'p>> = Vec::new();
    proof_decl! { let ghost given = of@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            forall|q: Asked| joined(all, #[trigger] saids(q, parts@)) == joined(all, saids(q, given.take(iter.index() as int))),
    ))]
    for node in of {
        proof_decl! { let ghost (n, before) = (iter.index() as int, parts@); }
        proof! {
            assert(given[n] == node);
            assert(given.take(n + 1) =~= given.take(n).push(node));
            lemma_more(all, given.take(n), node);
        }
        let Node { at, is } = node;
        match is {
            Is::All(mut inner) => {
                if all {
                    proof! { lemma_spliced(all, before, node, inner@); }
                    parts.append(&mut inner);
                } else {
                    proof! { lemma_more(all, before, node); }
                    parts.push(Node {
                        at,
                        is: Is::All(inner),
                    });
                }
            }
            Is::Any(mut inner) => {
                if all {
                    proof! { lemma_more(all, before, node); }
                    parts.push(Node {
                        at,
                        is: Is::Any(inner),
                    });
                } else {
                    proof! { lemma_spliced(all, before, node, inner@); }
                    parts.append(&mut inner);
                }
            }
            is => {
                proof! { lemma_more(all, before, node); }
                parts.push(Node { at, is });
            }
        }
    }
    proof! { assert(given.take(given.len() as int) =~= given); }
    if parts.len() == 1 {
        proof_decl! { let ghost whole = parts@; }
        if let Some(only) = parts.pop() {
            proof! {
                assert forall|q: Asked| #[trigger] node_said(q, only) == joined(all, saids(q, given)) by {
                    assert(saids(q, whole) =~= seq![node_said(q, only)]);
                    lemma_single(all, node_said(q, only));
                }
            }
            return only;
        }
    }
    let is = if all { Is::All(parts) } else { Is::Any(parts) };
    let r = Node { at, is };
    proof! {
        assert forall|q: Asked| #[trigger] node_said(q, r) == joined(all, saids(q, given)) by {
            lemma_node(q, r);
        }
    }
    r
}

verus! {

/// The parts of a connective within the same one.
proof fn lemma_spliced(all: bool, of: Seq<Node<'_>>, node: Node<'_>, inner: Seq<Node<'_>>)
    requires
        if all {
            node.is matches Is::All(all) && all@ == inner
        } else {
            node.is matches Is::Any(any) && any@ == inner
        },
    ensures
        forall|q: Asked|
            joined(all, #[trigger] saids(q, of + inner)) == with(
                all,
                joined(all, saids(q, of)),
                node_said(q, node),
            ),
{
    assert forall|q: Asked|
        joined(all, #[trigger] saids(q, of + inner)) == with(
            all,
            joined(all, saids(q, of)),
            node_said(q, node),
        ) by {
        assert(saids(q, of + inner) =~= saids(q, of) + saids(q, inner));
        lemma_runs(all, saids(q, of), saids(q, inner));
        lemma_node(q, node);
    }
}

} // verus!

/// Tells the session of every connective.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
    decreases *node,
)]
pub fn connectives(s: &mut Session<'_>, node: &Node<'_>) {
    let (what, of) = match &node.is {
        Is::All(of) => (Connective::All, of),
        Is::Any(of) => (Connective::Any, of),
        Is::Not(of) => {
            s.connective(node.at, Connective::Not, &[of.at]);
            connectives(s, of);
            return;
        }
        Is::Asks(..) | Is::Unstated(_) => return,
    };
    let mut places: Vec<ByteSpan> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec())]
    for part in of {
        places.push(part.at);
    }
    s.connective(node.at, what, &places);
    proof_decl! { let ghost named = s.named(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.named() == named,
            i <= of@.len(),
            node.is matches Is::All(all) ==> all == *of,
            node.is matches Is::Any(any) ==> any == *of,
            node.is is All || node.is is Any,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        connectives(s, &of[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;
    use opentide_lucene::Dialect;
    use opentide_lucene::reading::{Query, read as parse};

    use super::{Is, Node, across, read};

    /// The optional clauses of a list beside a `NOT` are a part of their own, which
    /// stands from the first of them to the last.
    #[test]
    fn some_parts_stand_from_the_first_to_the_last() {
        let text = "a:1 OR b:2 NOT c:3";
        let part = parse(text, Dialect::Elastic).unwrap().unwrap();
        let mut idle = Vec::new();
        let Is::All(parts) = read(&part, Dialect::Elastic, &mut idle).is else {
            panic!("{text}: not every one of its parts");
        };
        assert_eq!(parts[0].at, ByteSpan::new(0, 10), "{text}");
        let all = ByteSpan::new(0, parts[1].at.end);
        assert_eq!(across(&parts), all);
        assert_eq!(across(&parts[1..]), parts[1].at);
        assert_eq!(across(&[]), ByteSpan::new(0, 0));
    }

    /// What a list finds, from what each of its clauses does: `None` where none of
    /// them is kept. Lucene's `QueryParserBase.addClause`: `AND` requires the
    /// clause kept before it, unless that is prohibited, also where the one it
    /// introduces is not kept.
    fn lucene(of: &[(&str, &str)], found: &[Option<bool>]) -> Option<bool> {
        let mut kept: Vec<(char, bool)> = Vec::new();
        for (&(operator, sign), &found) in of.iter().zip(found) {
            if let Some(before) = kept.last_mut()
                && operator == " AND "
                && before.0 != '-'
            {
                before.0 = '+';
            }
            let Some(found) = found else { continue };
            let role = match sign {
                "NOT " => '-',
                "+" => '+',
                _ if operator == " AND " => '+',
                _ => ' ',
            };
            kept.push((role, found));
        }
        let of = |role: char| kept.iter().filter(move |c| c.0 == role).map(|c| c.1);
        (!kept.is_empty()).then(|| {
            of('+').all(|found| found)
                && !of('-').any(|found| found)
                && (of('+').next().is_some() || of(' ').next().is_none() || of(' ').any(|f| f))
        })
    }

    /// What the tree finds, where clause `i` asks `a<i>` or `g<i>`.
    fn finds(node: &Node<'_>, found: &[Option<bool>]) -> Option<bool> {
        match &node.is {
            Is::Asks(Some(name), Query::Text { .. }) => {
                let at = name.text.trim_start_matches(['a', 'g']);
                found[at.parse::<usize>().unwrap()]
            }
            Is::Not(of) => finds(of, found).map(|found| !found),
            Is::All(of) | Is::Any(of) => {
                let all = matches!(node.is, Is::All(_));
                let each: Vec<bool> = of.iter().filter_map(|n| finds(n, found)).collect();
                (!each.is_empty()).then(|| {
                    if all {
                        each.iter().all(|&f| f)
                    } else {
                        each.iter().any(|&f| f)
                    }
                })
            }
            Is::Asks(..) | Is::Unstated(_) => unreachable!("a list of fields, and read"),
        }
    }

    /// Every list of up to four clauses, each with a word or without: where the tree
    /// is not a box, it finds what Lucene's list does.
    #[test]
    fn a_list_that_is_read_is_lucenes() {
        let (mut stated, mut boxed) = (0, 0);
        for length in 1..=4_u32 {
            // Each clause has an operator, a sign, and a word or none.
            for shape in 0..18_usize.pow(length) {
                // The first clause has no operator: one shape of the three.
                if shape % 3 != 0 {
                    continue;
                }
                let mut digits = shape;
                let of: Vec<(&str, &str, bool)> = (0..length)
                    .map(|i| {
                        let digit = digits % 18;
                        digits /= 18;
                        let operator = match digit % 3 {
                            _ if i == 0 => "",
                            0 => " ",
                            1 => " AND ",
                            _ => " OR ",
                        };
                        (operator, ["", "NOT ", "+"][digit / 3 % 3], digit / 9 == 1)
                    })
                    .collect();
                let clauses: Vec<String> = (of.iter().enumerate())
                    .map(|(i, (operator, sign, gone))| {
                        let term = if *gone {
                            format!("g{i}:\"-\"")
                        } else {
                            format!("a{i}:1")
                        };
                        format!("{operator}{sign}{term}")
                    })
                    .collect();
                let query = clauses.concat();
                let part = parse(&query, Dialect::Elastic).unwrap().unwrap();
                let tree = read(&part, Dialect::Elastic, &mut Vec::new());
                if matches!(tree.is, Is::Unstated(_)) {
                    boxed += 1;
                    continue;
                }
                stated += 1;
                let clauses: Vec<(&str, &str)> = of.iter().map(|c| (c.0, c.1)).collect();
                for truth in 0..1_u32 << length {
                    let found: Vec<Option<bool>> = (of.iter().enumerate())
                        .map(|(i, c)| (!c.2).then_some(truth >> i & 1 == 1))
                        .collect();
                    assert_eq!(
                        finds(&tree, &found),
                        lucene(&clauses, &found),
                        "{query} {found:?}"
                    );
                }
            }
        }
        // How many are read and how many are boxes, so that no more become boxes.
        assert_eq!((stated, boxed), (28066, 8984));
    }
}
