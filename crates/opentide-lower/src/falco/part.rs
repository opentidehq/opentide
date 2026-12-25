//! A part of a condition as the query writes it, with each `not` before it and
//! the parentheses around it.
//!
//! What is proved: taking the `not`s off a part, and the parts out of a chain of
//! one connective, changes nothing of what a condition may come to
//! ([`meaning::may`](super::meaning)). Where they are written is not proved.
use opentide_core::ByteSpan;
use opentide_falco::expr::Expr;
use vstd::prelude::*;

use super::Text;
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
    )]
    pub fn of(of: &'e Expr, text: Text<'_>, from: usize) -> Self {
        let mut said = Vec::new();
        let mut inner = of;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bare(*inner) == bare(*of),
                is_turned(*of) == (turns(said@.len()) != is_turned(*inner)),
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
        // The tree decides what the condition means.
        if nots.len() % 2 != said.len() % 2 {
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
)]
pub(super) fn chain<'e>(of: &'e Expr, text: Text<'_>) -> Vec<Written<'e>> {
    let all = matches!(of, Expr::And(..));
    let start = place(text, of).start;
    let mut parts = Vec::new();
    let mut rest = vec![(of, start)];
    proof! {
        lemma_stands_first(of, start, all);
        assert(parts@ =~= Seq::empty());
        assert(rest@ =~= seq![(of, start)]);
    }
    proof_decl! { let ghost mut waited = rest@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == (*of is And),
            rest@ == waited,
            stands(*of, parts@, rest@, all),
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
                    proof! { assert(rest@.drop_last() =~= short); }
                }
                proof! {
                    lemma_stands_opened(*of, parts@, had, rest@, part, children@, all);
                }
            }
            _ => {
                parts.push(part);
                proof! { lemma_stands_found(*of, found, had, part, all); }
            }
        }
        proof! { waited = rest@; }
    }
    proof! { lemma_stands_last(*of, parts@, rest@, all); }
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
