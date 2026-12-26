//! A part of a condition as the query writes it, with each `not` before it and
//! the parentheses around it.
//!
//! What is proved: taking the `not`s off a part, and the parts out of a chain of
//! one connective, changes nothing of what a condition may come to
//! ([`meaning::may`](super::meaning)), and makes nothing deeper or larger than
//! [`limit`](super::limit) says of the tree. Where they are written is not proved.
use opentide_core::ByteSpan;
use opentide_falco::expr::Expr;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Definitions;
use super::Text;
#[cfg(verus_keep_ghost)]
use super::limit::{
    expansions, height, lemma_bare, lemma_child, lowerable, spread, tree_nots, writes_not_twice,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Page, Room, may};
use crate::seal::Connective;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text as Word;

/// A part of a condition as the query writes it. The tree has one `not` for an
/// odd number of them in a row and none for an even one, and the module keeps
/// each, so they are read from the text before the part.
#[verus_verify]
pub(super) struct Written<'e> {
    /// The place of each `not` with what it negates, the outermost first.
    pub nots: Vec<ByteSpan>,
    /// What they negate: no `not`.
    pub of: &'e Expr,
    pub at: ByteSpan,
}

verus! {

/// A part of the tree without the `not`s before it.
pub open(super) spec fn bare(e: Expr) -> Expr
    decreases e,
{
    match e {
        Expr::Not(of, _) => bare(*of),
        _ => e,
    }
}

/// Whether an odd number of them is before it.
pub open(super) spec fn is_turned(e: Expr) -> bool
    decreases e,
{
    match e {
        Expr::Not(of, _) => !is_turned(*of),
        _ => false,
    }
}

/// Whether that many `not`s turn what they are before.
pub open(super) spec fn turns(n: nat) -> bool {
    n % 2 == 1
}

impl Written<'_> {
    /// Whether it is that part of the tree.
    pub open(super) spec fn is(self, e: Expr) -> bool {
        &&& *self.of == bare(e)
        &&& turns(self.nots@.len()) == is_turned(e)
    }
}

/// What a part may come to, with its `not`s.
pub open(super) spec fn may_part(
    q: Asked,
    page: Page,
    part: Written<'_>,
    b: bool,
    within: Seq<Word>,
    room: Room,
) -> bool {
    may(q, page, *part.of, b != turns(part.nots@.len()), within, room)
}

/// What parts that are joined may come to: with `all`, each of them has to hold.
pub open(super) spec fn may_join(
    q: Asked,
    page: Page,
    parts: Seq<Written<'_>>,
    all: bool,
    b: bool,
    within: Seq<Word>,
    room: Room,
) -> bool {
    if b == all {
        forall|i: int|
            0 <= i < parts.len() ==> may_part(q, page, #[trigger] parts[i], b, within, room)
    } else {
        exists|i: int|
            0 <= i < parts.len() && may_part(q, page, #[trigger] parts[i], b, within, room)
    }
}

/// How many macros some parts expand.
pub(super) open spec fn total(d: Definitions, parts: Seq<Written<'_>>, within: Seq<Word>) -> nat
    decreases parts.len(),
{
    if parts.len() == 0 {
        0
    } else {
        total(d, parts.drop_last(), within) + expansions(d, *parts.last().of, within)
    }
}

/// Whether the parts of a chain are within what the chain is: they expand no
/// more macros, are lowerable where it is, and each, with its `not`s, is lower.
/// `twice` says that the text writes `not not`, so that no height is known.
pub(super) open spec fn measured(
    d: Definitions,
    within: Seq<Word>,
    of: Expr,
    parts: Seq<Written<'_>>,
    twice: bool,
) -> bool {
    &&& total(d, parts, within) <= expansions(d, of, within)
    &&& lowerable(d, of, within) ==> forall|i: int|
        0 <= i < parts.len() ==> lowerable(d, *(#[trigger] parts[i]).of, within)
    &&& !twice ==> forall|i: int|
        0 <= i < parts.len() ==> 2 * (#[trigger] parts[i]).nots@.len() + height(
            d,
            *parts[i].of,
            within,
        ) < height(d, of, within)
}

/// Some of the parts expand no more than all.
pub(super) proof fn lemma_some_total(
    d: Definitions,
    parts: Seq<Written<'_>>,
    n: int,
    within: Seq<Word>,
)
    requires
        0 <= n <= parts.len(),
    ensures
        total(d, parts.take(n), within) <= total(d, parts, within),
    decreases parts.len(),
{
    if n == parts.len() {
        assert(parts.take(n) =~= parts);
    } else {
        lemma_some_total(d, parts.drop_last(), n, within);
        assert(parts.drop_last().take(n) =~= parts.take(n));
    }
}

/// How many macros the parts that wait expand.
spec fn queued(d: Definitions, rest: Seq<(&Expr, usize)>, within: Seq<Word>) -> nat
    decreases rest.len(),
{
    if rest.len() == 0 {
        0
    } else {
        queued(d, rest.drop_last(), within) + expansions(d, *rest.last().0, within)
    }
}

/// What waits, with the parts of a chain that are still to wait.
spec fn queued_with(
    d: Definitions,
    within: Seq<Word>,
    rest: Seq<(&Expr, usize)>,
    of: Vec<Expr>,
    left: nat,
) -> nat {
    queued(d, rest, within) + spread(d, of, left, within)
}

/// The same of what is found and what waits: together they are within the chain.
spec fn measures(
    d: Definitions,
    within: Seq<Word>,
    of: Expr,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    twice: bool,
) -> bool {
    &&& total(d, parts, within) + queued(d, rest, within) == expansions(d, of, within)
    &&& lowerable(d, of, within) ==> {
        &&& forall|i: int| 0 <= i < parts.len() ==> lowerable(d, *(#[trigger] parts[i]).of, within)
        &&& forall|j: int| 0 <= j < rest.len() ==> lowerable(d, *(#[trigger] rest[j]).0, within)
    }
    &&& !twice ==> {
        &&& forall|i: int|
            0 <= i < parts.len() ==> 2 * (#[trigger] parts[i]).nots@.len() + height(
                d,
                *parts[i].of,
                within,
            ) < height(d, of, within)
        &&& forall|j: int|
            0 <= j < rest.len() ==> *(#[trigger] rest[j]).0 == of || height(d, *rest[j].0, within)
                < height(d, of, within)
    }
}

/// At the start the whole chain waits.
proof fn lemma_measures_first(of: &Expr, start: usize, twice: bool)
    ensures
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            measures(d, within, *of, Seq::empty(), seq![(of, start)], twice),
{
    let rest = seq![(of, start)];
    assert forall|d: Definitions, within: Seq<Word>| #[trigger]
        measures(d, within, *of, Seq::empty(), rest, twice) by {
        assert(rest.drop_last() =~= Seq::empty());
        assert(queued(d, rest.drop_last(), within) == 0);
    }
}

/// The last that waits is found to be a part.
proof fn lemma_measures_found(
    of: Expr,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    part: Written<'_>,
    twice: bool,
)
    requires
        rest.len() > 0,
        part.is(*rest.last().0),
        !twice ==> part.nots@.len() <= tree_nots(*rest.last().0) && *rest.last().0 != of,
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            measures(d, within, of, parts, rest, twice),
    ensures
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            measures(d, within, of, parts.push(part), rest.drop_last(), twice),
{
    let next = *rest.last().0;
    let (more, less) = (parts.push(part), rest.drop_last());
    assert(more.drop_last() =~= parts);
    assert forall|d: Definitions, within: Seq<Word>| #[trigger]
        measures(d, within, of, more, less, twice) by {
        assert(measures(d, within, of, parts, rest, twice));
        lemma_bare(d, next, within);
        assert(rest[rest.len() - 1].0 == rest.last().0);
        if lowerable(d, of, within) {
            assert forall|i: int| 0 <= i < more.len() implies lowerable(
                d,
                *(#[trigger] more[i]).of,
                within,
            ) by {
                if i < parts.len() {
                    assert(more[i] == parts[i]);
                }
            }
            assert forall|j: int| 0 <= j < less.len() implies lowerable(
                d,
                *(#[trigger] less[j]).0,
                within,
            ) by {
                assert(less[j] == rest[j]);
            }
        }
        if !twice {
            assert forall|i: int| 0 <= i < more.len() implies 2 * (#[trigger] more[i]).nots@.len()
                + height(d, *more[i].of, within) < height(d, of, within) by {
                if i < parts.len() {
                    assert(more[i] == parts[i]);
                }
            }
            assert forall|j: int| 0 <= j < less.len() implies *(#[trigger] less[j]).0 == of
                || height(d, *less[j].0, within) < height(d, of, within) by {
                assert(less[j] == rest[j]);
            }
        }
    }
}

/// The last that waits is a chain of the same connective, and its parts wait in
/// its place.
proof fn lemma_measures_opened(
    of: Expr,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    opened: Seq<(&Expr, usize)>,
    part: Written<'_>,
    children: Vec<Expr>,
    all: bool,
    twice: bool,
)
    requires
        rest.len() > 0,
        part.is(*rest.last().0),
        all ==> (*part.of matches Expr::And(c, _) && c == children),
        !all ==> (*part.of matches Expr::Or(c, _) && c == children),
        opened.len() == rest.len() - 1 + children@.len(),
        forall|j: int| 0 <= j < rest.len() - 1 ==> #[trigger] opened[j] == rest[j],
        forall|j: int|
            0 <= j < children@.len() ==> *(#[trigger] opened[rest.len() - 1 + j]).0
                == children@[children@.len() - 1 - j],
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            queued(d, opened, within) == queued_with(
                d,
                within,
                rest.drop_last(),
                children,
                children@.len(),
            ),
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            measures(d, within, of, parts, rest, twice),
    ensures
        forall|d: Definitions, within: Seq<Word>| #[trigger]
            measures(d, within, of, parts, opened, twice),
{
    let next = *rest.last().0;
    let n = rest.len() - 1;
    let m = children@.len() as int;
    assert forall|d: Definitions, within: Seq<Word>| #[trigger]
        measures(d, within, of, parts, opened, twice) by {
        assert(measures(d, within, of, parts, rest, twice));
        lemma_bare(d, next, within);
        assert(rest[n].0 == rest.last().0);
        assert(queued(d, opened, within) == queued_with(
            d,
            within,
            rest.drop_last(),
            children,
            children@.len(),
        ));
        assert forall|j: int| n <= j < opened.len() implies (lowerable(d, next, within)
            ==> lowerable(d, *(#[trigger] opened[j]).0, within)) && height(d, *opened[j].0, within)
            < height(d, next, within) by {
            let k = m - 1 - (j - n);
            assert(*opened[n + (j - n)].0 == children@[k]);
            lemma_child(d, children, children@.len(), k, within);
        }
        if lowerable(d, of, within) {
            assert forall|j: int| 0 <= j < opened.len() implies lowerable(
                d,
                *(#[trigger] opened[j]).0,
                within,
            ) by {
                if j < n {
                    assert(opened[j] == rest[j]);
                }
            }
        }
        if !twice {
            assert forall|j: int| 0 <= j < opened.len() implies *(#[trigger] opened[j]).0 == of
                || height(d, *opened[j].0, within) < height(d, of, within) by {
                if j < n {
                    assert(opened[j] == rest[j]);
                }
            }
        }
    }
}

/// A part of the tree may come to what the query writes of it may.
pub proof fn lemma_may_part(
    q: Asked,
    page: Page,
    part: Written<'_>,
    e: Expr,
    b: bool,
    within: Seq<Word>,
    room: Room,
)
    requires
        part.is(e),
    ensures
        may(q, page, e, b, within, room) == may_part(q, page, part, b, within, room),
{
    lemma_may_bare(q, page, e, b, within, room);
}

/// Each `not` before a part turns what it may come to.
proof fn lemma_may_bare(q: Asked, page: Page, e: Expr, b: bool, within: Seq<Word>, room: Room)
    ensures
        may(q, page, e, b, within, room) == may(q, page, bare(e), b != is_turned(e), within, room),
    decreases e,
{
    if let Expr::Not(of, _) = e {
        lemma_may_bare(q, page, *of, !b, within, room);
    }
}

/// How much there is of a part of the tree.
spec fn size(e: Expr) -> nat
    decreases e, 0nat,
{
    match e {
        Expr::And(of, _) => 1 + sizes(of, of@.len()),
        Expr::Or(of, _) => 1 + sizes(of, of@.len()),
        Expr::Not(of, _) => 1 + size(*of),
        _ => 1,
    }
}

/// The same of the first so many of some parts.
spec fn sizes(of: Vec<Expr>, n: nat) -> nat
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        0
    } else {
        sizes(of, (n - 1) as nat) + size(of@[n - 1])
    }
}

/// A part without its `not`s is no greater.
proof fn lemma_size_bare(e: Expr)
    ensures
        size(bare(e)) <= size(e),
    decreases e,
{
    if let Expr::Not(of, _) = e {
        lemma_size_bare(*of);
    }
}

/// How much there is of the parts that wait.
spec fn waiting(rest: Seq<(&Expr, usize)>) -> nat
    decreases rest.len(),
{
    if rest.len() == 0 {
        0
    } else {
        waiting(rest.drop_last()) + size(*rest.last().0)
    }
}

/// What the parts found and the parts that wait may come to, joined.
spec fn may_left(
    q: Asked,
    page: Page,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    all: bool,
    b: bool,
    within: Seq<Word>,
    room: Room,
) -> bool {
    if b == all {
        &&& may_join(q, page, parts, all, b, within, room)
        &&& forall|j: int|
            0 <= j < rest.len() ==> may(q, page, *(#[trigger] rest[j]).0, b, within, room)
    } else {
        ||| may_join(q, page, parts, all, b, within, room)
        ||| exists|j: int|
            0 <= j < rest.len() && may(q, page, *(#[trigger] rest[j]).0, b, within, room)
    }
}

/// Whether what is found and what waits, joined, may come to what a chain may.
#[verifier::opaque]
spec fn stands(of: Expr, parts: Seq<Written<'_>>, rest: Seq<(&Expr, usize)>, all: bool) -> bool {
    forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
        may(q, page, of, b, within, room) == #[trigger] may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        )
}

/// At the start the whole chain waits.
proof fn lemma_stands_first(of: &Expr, start: usize, all: bool)
    ensures
        stands(*of, Seq::empty(), seq![(of, start)], all),
{
    reveal(stands);
    let rest = seq![(of, start)];
    assert forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
        may(q, page, *of, b, within, room) == #[trigger] may_left(
            q,
            page,
            Seq::empty(),
            rest,
            all,
            b,
            within,
            room,
        ) by {
        assert(rest[0].0 == of);
    }
}

/// Once nothing waits, the parts found are all.
proof fn lemma_stands_last(of: Expr, parts: Seq<Written<'_>>, rest: Seq<(&Expr, usize)>, all: bool)
    requires
        stands(of, parts, rest, all),
        rest.len() == 0,
    ensures
        forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room| #[trigger]
            may(q, page, of, b, within, room) == may_join(q, page, parts, all, b, within, room),
{
    reveal(stands);
    assert forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room| #[trigger]
        may(q, page, of, b, within, room) == may_join(q, page, parts, all, b, within, room) by {
        assert(may(q, page, of, b, within, room) == may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        ));
    }
}

/// The last that waits is found to be a part.
proof fn lemma_stands_found(
    of: Expr,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    part: Written<'_>,
    all: bool,
)
    requires
        stands(of, parts, rest, all),
        rest.len() > 0,
        part.is(*rest.last().0),
    ensures
        stands(of, parts.push(part), rest.drop_last(), all),
{
    reveal(stands);
    assert forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
        may(q, page, of, b, within, room) == #[trigger] may_left(
            q,
            page,
            parts.push(part),
            rest.drop_last(),
            all,
            b,
            within,
            room,
        ) by {
        lemma_left_found(q, page, parts, rest, part, all, b, within, room);
        assert(may(q, page, of, b, within, room) == may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        ));
    }
}

/// The last that waits is a chain of the same connective, and its parts wait in
/// its place.
proof fn lemma_stands_opened(
    of: Expr,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    opened: Seq<(&Expr, usize)>,
    part: Written<'_>,
    children: Seq<Expr>,
    all: bool,
)
    requires
        stands(of, parts, rest, all),
        rest.len() > 0,
        part.is(*rest.last().0),
        part.nots@.len() == 0,
        all ==> (*part.of matches Expr::And(c, _) && c@ == children),
        !all ==> (*part.of matches Expr::Or(c, _) && c@ == children),
        opened.len() == rest.len() - 1 + children.len(),
        forall|j: int| 0 <= j < rest.len() - 1 ==> #[trigger] opened[j] == rest[j],
        forall|j: int|
            0 <= j < children.len() ==> *(#[trigger] opened[rest.len() - 1 + j]).0
                == children[children.len() - 1 - j],
    ensures
        stands(of, parts, opened, all),
{
    reveal(stands);
    assert forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
        may(q, page, of, b, within, room) == #[trigger] may_left(
            q,
            page,
            parts,
            opened,
            all,
            b,
            within,
            room,
        ) by {
        lemma_left_opened(q, page, parts, rest, opened, part, children, all, b, within, room);
        assert(may(q, page, of, b, within, room) == may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        ));
    }
}

/// The last that waits is one of the parts found.
proof fn lemma_left_found(
    q: Asked,
    page: Page,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    part: Written<'_>,
    all: bool,
    b: bool,
    within: Seq<Word>,
    room: Room,
)
    requires
        rest.len() > 0,
        part.is(*rest.last().0),
    ensures
        may_left(q, page, parts.push(part), rest.drop_last(), all, b, within, room) == may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        ),
{
    let next = *rest.last().0;
    let (more, less) = (parts.push(part), rest.drop_last());
    let n = rest.len() - 1;
    lemma_may_part(q, page, part, next, b, within, room);
    assert(more[parts.len() as int] == part);
    assert forall|i: int| 0 <= i < parts.len() implies #[trigger] more[i] == parts[i] by {}
    assert forall|j: int| 0 <= j < n implies #[trigger] less[j] == rest[j] by {}
    let before = may_left(q, page, parts, rest, all, b, within, room);
    let after = may_left(q, page, more, less, all, b, within, room);
    if b == all {
        if before {
            assert(may(q, page, *rest[n].0, b, within, room));
            assert forall|i: int| 0 <= i < more.len() implies may_part(
                q,
                page,
                #[trigger] more[i],
                b,
                within,
                room,
            ) by {
                if i < parts.len() {
                    assert(may_part(q, page, parts[i], b, within, room));
                }
            }
            assert forall|j: int| 0 <= j < less.len() implies may(
                q,
                page,
                *(#[trigger] less[j]).0,
                b,
                within,
                room,
            ) by {
                assert(may(q, page, *rest[j].0, b, within, room));
            }
        }
        if after {
            assert(may_part(q, page, more[parts.len() as int], b, within, room));
            assert forall|i: int| 0 <= i < parts.len() implies may_part(
                q,
                page,
                #[trigger] parts[i],
                b,
                within,
                room,
            ) by {
                assert(may_part(q, page, more[i], b, within, room));
            }
            assert forall|j: int| 0 <= j < rest.len() implies may(
                q,
                page,
                *(#[trigger] rest[j]).0,
                b,
                within,
                room,
            ) by {
                if j < n {
                    assert(may(q, page, *less[j].0, b, within, room));
                }
            }
        }
    } else {
        if before {
            if may_join(q, page, parts, all, b, within, room) {
                let i = choose|i: int|
                    0 <= i < parts.len() && may_part(q, page, #[trigger] parts[i], b, within, room);
                assert(may_part(q, page, more[i], b, within, room));
            } else {
                let j = choose|j: int|
                    0 <= j < rest.len() && may(q, page, *(#[trigger] rest[j]).0, b, within, room);
                if j < n {
                    assert(may(q, page, *less[j].0, b, within, room));
                } else {
                    assert(may_part(q, page, more[parts.len() as int], b, within, room));
                }
            }
        }
        if after {
            if may_join(q, page, more, all, b, within, room) {
                let i = choose|i: int|
                    0 <= i < more.len() && may_part(q, page, #[trigger] more[i], b, within, room);
                if i < parts.len() {
                    assert(may_part(q, page, parts[i], b, within, room));
                } else {
                    assert(may(q, page, *rest[n].0, b, within, room));
                }
            } else {
                let j = choose|j: int|
                    0 <= j < less.len() && may(q, page, *(#[trigger] less[j]).0, b, within, room);
                assert(may(q, page, *rest[j].0, b, within, room));
            }
        }
    }
}

/// The last that waits is a chain of the same connective, and its parts wait in
/// its place, the first of them last.
proof fn lemma_left_opened(
    q: Asked,
    page: Page,
    parts: Seq<Written<'_>>,
    rest: Seq<(&Expr, usize)>,
    opened: Seq<(&Expr, usize)>,
    part: Written<'_>,
    of: Seq<Expr>,
    all: bool,
    b: bool,
    within: Seq<Word>,
    room: Room,
)
    requires
        rest.len() > 0,
        part.is(*rest.last().0),
        part.nots@.len() == 0,
        all ==> (*part.of matches Expr::And(c, _) && c@ == of),
        !all ==> (*part.of matches Expr::Or(c, _) && c@ == of),
        opened.len() == rest.len() - 1 + of.len(),
        forall|j: int| 0 <= j < rest.len() - 1 ==> #[trigger] opened[j] == rest[j],
        forall|j: int|
            0 <= j < of.len() ==> *(#[trigger] opened[rest.len() - 1 + j]).0 == of[of.len() - 1
                - j],
    ensures
        may_left(q, page, parts, opened, all, b, within, room) == may_left(
            q,
            page,
            parts,
            rest,
            all,
            b,
            within,
            room,
        ),
{
    let next = *rest.last().0;
    let n = rest.len() - 1;
    let m = of.len() as int;
    lemma_may_part(q, page, part, next, b, within, room);
    assert(may(q, page, next, b, within, room) == may(q, page, *part.of, b, within, room));
    let before = may_left(q, page, parts, rest, all, b, within, room);
    let after = may_left(q, page, parts, opened, all, b, within, room);
    if b == all {
        assert(may(q, page, next, b, within, room) == forall|i: int|
            0 <= i < of.len() ==> may(q, page, #[trigger] of[i], b, within, room));
        if before {
            assert(may(q, page, *rest[n].0, b, within, room));
            assert forall|j: int| 0 <= j < opened.len() implies may(
                q,
                page,
                *(#[trigger] opened[j]).0,
                b,
                within,
                room,
            ) by {
                if j < n {
                    assert(may(q, page, *rest[j].0, b, within, room));
                } else {
                    assert(*opened[n + (j - n)].0 == of[m - 1 - (j - n)]);
                }
            }
        }
        if after {
            assert forall|i: int| 0 <= i < of.len() implies may(
                q,
                page,
                #[trigger] of[i],
                b,
                within,
                room,
            ) by {
                let j = m - 1 - i;
                assert(*opened[n + j].0 == of[m - 1 - j]);
                assert(may(q, page, *opened[n + j].0, b, within, room));
            }
            assert forall|j: int| 0 <= j < rest.len() implies may(
                q,
                page,
                *(#[trigger] rest[j]).0,
                b,
                within,
                room,
            ) by {
                if j < n {
                    assert(may(q, page, *opened[j].0, b, within, room));
                }
            }
        }
    } else {
        assert(may(q, page, next, b, within, room) == exists|i: int|
            0 <= i < of.len() && may(q, page, #[trigger] of[i], b, within, room));
        if before && !may_join(q, page, parts, all, b, within, room) {
            let j = choose|j: int|
                0 <= j < rest.len() && may(q, page, *(#[trigger] rest[j]).0, b, within, room);
            if j < n {
                assert(may(q, page, *opened[j].0, b, within, room));
            } else {
                let i = choose|i: int|
                    0 <= i < of.len() && may(q, page, #[trigger] of[i], b, within, room);
                let k = m - 1 - i;
                assert(*opened[n + k].0 == of[m - 1 - k]);
                assert(may(q, page, *opened[n + k].0, b, within, room));
            }
        }
        if after && !may_join(q, page, parts, all, b, within, room) {
            let j = choose|j: int|
                0 <= j < opened.len() && may(q, page, *(#[trigger] opened[j]).0, b, within, room);
            if j < n {
                assert(may(q, page, *rest[j].0, b, within, room));
            } else {
                assert(*opened[n + (j - n)].0 == of[m - 1 - (j - n)]);
                assert(may(q, page, of[m - 1 - (j - n)], b, within, room));
                assert(may(q, page, *rest[n].0, b, within, room));
            }
        }
    }
}

} // verus!

/// The place of a part of the tree in the text.
#[verus_verify(external_body)]
fn place(text: Text<'_>, of: &Expr) -> ByteSpan {
    text.span(of.span())
}

/// The place of each `not` written before the part at `at`, the outermost first,
/// as the text from `from` to it has them.
// unproved(no-promise): where each `not` is written; the tree decides how many count
#[verus_verify(external_body)]
fn nots_before(text: Text<'_>, from: usize, at: ByteSpan) -> Vec<ByteSpan> {
    let before = text.part(ByteSpan::new(from.min(at.start), at.start));
    let mut nots: Vec<ByteSpan> = Vec::new();
    // From the part outwards: how many parentheses open since, and the end
    // of what they hold.
    let mut end = at.end;
    let mut rest = before;
    while let Some(last) = rest.chars().next_back() {
        if last == '(' {
            let after = text.part(ByteSpan::new(end, text.text.len()));
            end += after.find(')').map_or(0, |close| close + 1);
        } else if last.is_ascii_alphabetic() {
            // libsinsp needs no blank between `and` and `not`.
            if rest.ends_with("not") {
                let start = from.min(at.start) + rest.len() - "not".len();
                nots.push(ByteSpan::new(start, end));
            }
            rest = rest.trim_end_matches(|c: char| c.is_ascii_alphabetic());
            continue;
        }
        rest = rest.get(..rest.len() - last.len_utf8()).unwrap_or_default();
    }
    nots.reverse();
    nots
}

#[verus_verify]
impl<'e> Written<'e> {
    /// A part before which nothing but connectives, blanks and parentheses
    /// stands since `from`.
    #[verus_spec(r =>
        ensures
            r.is(*of),
            !(*r.of is Not),
            !writes_not_twice(text.text@) ==> r.nots@.len() <= tree_nots(*of),
    )]
    pub(super) fn of(of: &'e Expr, text: Text<'_>, from: usize) -> Self {
        let mut said = Vec::new();
        let mut inner = of;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bare(*inner) == bare(*of),
                is_turned(*of) == (turns(said@.len()) != is_turned(*inner)),
                said@.len() + tree_nots(*inner) == tree_nots(*of),
            ensures
                !(*inner is Not),
            decreases *inner,
        ))]
        while let Expr::Not(part, _) = inner {
            said.push(place(text, inner));
            inner = part;
        }
        proof! {
            assert(bare(*inner) == *inner);
            assert(!is_turned(*inner));
        }
        let at = place(text, inner);
        let mut nots = nots_before(text, from, at);
        proof! { use_type_invariant(text); }
        // The tree decides what the condition means, and only `not not` writes
        // more of them than it has.
        if nots.len() % 2 != said.len() % 2 || !text.twice && nots.len() > said.len() {
            nots = said;
        }
        Self {
            nots,
            of: inner,
            at,
        }
    }
}

impl Written<'_> {
    /// The place of all of it.
    pub fn whole(&self) -> ByteSpan {
        self.nots.first().copied().unwrap_or(self.at)
    }
}

/// The parts of a chain of one connective, whatever its parentheses, in their
/// order.
#[verus_spec(r =>
    requires
        of is And || of is Or,
    ensures
        forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
            #[trigger] may(q, page, *of, b, within, room) == may_join(q, page, r@, of is And, b, within, room),
        forall|i: int| 0 <= i < r@.len() ==> !(*(#[trigger] r@[i]).of is Not),
        forall|d: Definitions, within: Seq<Word>| #[trigger] measured(d, within, *of, r@, writes_not_twice(text.text@)),
)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof of the loop")]
pub(super) fn chain<'e>(of: &'e Expr, text: Text<'_>) -> Vec<Written<'e>> {
    let all = matches!(of, Expr::And(..));
    let start = place(text, of).start;
    let mut parts = Vec::new();
    let mut rest = vec![(of, start)];
    proof! {
        lemma_stands_first(of, start, all);
        lemma_measures_first(of, start, writes_not_twice(text.text@));
        assert(parts@ =~= Seq::empty());
        assert(rest@ =~= seq![(of, start)]);
    }
    proof_decl! { let ghost mut waited = rest@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == (*of is And),
            rest@ == waited,
            stands(*of, parts@, rest@, all),
            of is And || of is Or,
            forall|i: int| 0 <= i < parts@.len() ==> !(*(#[trigger] parts@[i]).of is Not),
            forall|d: Definitions, within: Seq<Word>| #[trigger] measures(d, within, *of, parts@, rest@, writes_not_twice(text.text@)),
        ensures
            rest@.len() == 0,
        decreases waiting(rest@),
    ))]
    while let Some((next, from)) = rest.pop() {
        proof_decl! {
            let ghost had = waited;
            let ghost found = parts@;
        }
        let part = Written::of(next, text, from);
        proof! {
            assert(had.drop_last() =~= rest@);
            assert(had.last() == (next, from));
            lemma_size_bare(*next);
        }
        let same = match part.of {
            Expr::And(children, _) if all => Some(children),
            Expr::Or(children, _) if !all => Some(children),
            _ => None,
        };
        match same {
            Some(children) if part.nots.is_empty() => {
                proof_decl! { let ghost kept = rest@; }
                // The last of them first, so that the first is taken first.
                let mut left = children.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        left <= children@.len(),
                        rest@.len() == kept.len() + children@.len() - left,
                        forall|j: int| 0 <= j < kept.len() ==> #[trigger] rest@[j] == kept[j],
                        forall|j: int|
                            0 <= j < children@.len() - left ==> *(#[trigger] rest@[kept.len() + j]).0
                                == children@[children@.len() - 1 - j],
                        waiting(rest@) + sizes(*children, left as nat) == waiting(kept) + sizes(
                            *children,
                            children@.len(),
                        ),
                        forall|d: Definitions, within: Seq<Word>| #[trigger] queued_with(d, within, rest@, *children, left as nat)
                            == queued_with(d, within, kept, *children, children@.len()),
                    decreases left,
                ))]
                while left > 0 {
                    left -= 1;
                    let from = if left == 0 {
                        part.at.start
                    } else {
                        place(text, &children[left - 1]).end
                    };
                    proof_decl! { let ghost short = rest@; }
                    rest.push((&children[left], from));
                    proof! {
                        assert(rest@.drop_last() =~= short);
                        assert forall|d: Definitions, within: Seq<Word>| #[trigger] queued_with(d, within, rest@, *children, left as nat)
                            == queued_with(d, within, kept, *children, children@.len()) by {
                            assert(queued_with(d, within, short, *children, (left + 1) as nat) == queued_with(d, within, kept, *children, children@.len()));
                        }
                    }
                }
                proof! {
                    lemma_stands_opened(*of, parts@, had, rest@, part, children@, all);
                    assert forall|d: Definitions, within: Seq<Word>| #[trigger] queued(d, rest@, within)
                        == queued_with(d, within, had.drop_last(), *children, children@.len()) by {
                        assert(queued_with(d, within, rest@, *children, 0) == queued_with(d, within, kept, *children, children@.len()));
                    }
                    lemma_measures_opened(*of, parts@, had, rest@, part, *children, all, writes_not_twice(text.text@));
                }
            }
            _ => {
                parts.push(part);
                proof! {
                    lemma_stands_found(*of, found, had, part, all);
                    lemma_measures_found(*of, found, had, part, writes_not_twice(text.text@));
                }
            }
        }
        proof! { waited = rest@; }
    }
    proof! {
        lemma_stands_last(*of, parts@, rest@, all);
        assert forall|d: Definitions, within: Seq<Word>| #[trigger] measured(d, within, *of, parts@, writes_not_twice(text.text@)) by {
            assert(measures(d, within, *of, parts@, rest@, writes_not_twice(text.text@)));
        }
    }
    parts
}

/// Every connective of a part, with its place and those of what it joins.
// unproved(no-promise): where each is written
#[verus_verify(external_body)]
pub(super) fn shapes(
    part: &Written<'_>,
    text: Text<'_>,
) -> Vec<(ByteSpan, Connective, Vec<ByteSpan>)> {
    let mut all = Vec::new();
    outline(part, text, &mut all);
    all
}

/// The same, after others.
// unproved(no-promise): where each connective is written, for `seal` to look for
fn outline(
    part: &Written<'_>,
    text: Text<'_>,
    all: &mut Vec<(ByteSpan, Connective, Vec<ByteSpan>)>,
) {
    for (n, not) in part.nots.iter().enumerate() {
        let below = part.nots.get(n + 1).copied().unwrap_or(part.at);
        all.push((*not, Connective::Not, vec![below]));
    }
    let what = match part.of {
        Expr::And(..) => Connective::All,
        Expr::Or(..) => Connective::Any,
        _ => return,
    };
    let parts = chain(part.of, text);
    all.push((part.at, what, parts.iter().map(Written::whole).collect()));
    for part in &parts {
        outline(part, text, all);
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::{Written, nots_before, place, shapes};
    use crate::falco::Text;
    use crate::seal::Connective;

    fn span(start: usize, end: usize) -> ByteSpan {
        ByteSpan { start, end }
    }

    #[test]
    fn a_part_is_where_it_is_written_without_blanks() {
        let text = "  evt.type = open  ";
        let (tree, shift) = opentide_falco::condition(text).expect("a condition");
        assert_eq!(place(Text::new(text, shift), &tree), span(2, 17));
        let fragment = "and evt.type = open";
        let (tree, shift) = opentide_falco::condition(fragment).expect("a fragment");
        assert!(shift > 0);
        let at = place(Text::new(fragment, shift), &tree);
        assert_eq!(at.end, fragment.len());
    }

    #[test]
    fn each_written_not_has_its_place() {
        let text = "not (not evt.type = open)";
        let at = span(9, 24);
        assert_eq!(
            nots_before(Text::new(text, 0), 0, at),
            [span(0, 25), span(5, 24)]
        );
        // None before where it starts to look, and none needs a blank before it.
        assert_eq!(nots_before(Text::new(text, 0), 4, at), [span(5, 24)]);
        let glued = "a andnot b";
        assert_eq!(
            nots_before(Text::new(glued, 0), 1, span(9, 10)),
            [span(5, 10)]
        );
    }

    #[test]
    fn every_connective_is_in_the_outline() {
        let text = "a and not (b or c)";
        let (tree, shift) = opentide_falco::condition(text).expect("a condition");
        let of = Text::new(text, shift);
        let all: Vec<_> = shapes(&Written::of(&tree, of, 0), of)
            .into_iter()
            .map(|(at, what, parts)| {
                let what = match what {
                    Connective::All => "and",
                    Connective::Any => "or",
                    Connective::Not => "not",
                };
                (at, what, parts)
            })
            .collect();
        assert_eq!(
            all,
            [
                (span(0, 18), "and", vec![span(0, 1), span(6, 18)]),
                (span(6, 18), "not", vec![span(11, 17)]),
                (span(11, 17), "or", vec![span(11, 12), span(16, 17)]),
            ]
        );
    }
}
