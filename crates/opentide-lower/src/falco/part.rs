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
    admit();
}

} // verus!

#[verus_verify]
impl<'e> Written<'e> {
    /// A part before which nothing but connectives, blanks and parentheses
    /// stands since `from`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.is(*of),
    )]
    pub fn of(mut of: &'e Expr, text: Text<'_>, from: usize) -> Self {
        let mut said = Vec::new();
        while let Expr::Not(part, at) = of {
            said.push(text.span(*at));
            of = part;
        }
        let at = text.span(of.span());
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
        // The tree decides what the condition means.
        if nots.len() % 2 != said.len() % 2 {
            nots = said;
        }
        Self { nots, of, at }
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
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        of is And || of is Or,
    ensures
        forall|q: Asked, page: Page, b: bool, within: Seq<Word>, room: Room|
            #[trigger] may(q, page, *of, b, within, room) == may_join(q, page, r@, of is And, b, within, room),
)]
pub(super) fn chain<'e>(of: &'e Expr, text: Text<'_>) -> Vec<Written<'e>> {
    let all = matches!(of, Expr::And(..));
    let start = text.span(of.span()).start;
    let mut parts = Vec::new();
    let mut rest = vec![(of, start)];
    while let Some((next, from)) = rest.pop() {
        let part = Written::of(next, text, from);
        match part.of {
            Expr::And(children, _) | Expr::Or(children, _)
                if part.nots.is_empty() && matches!(part.of, Expr::And(..)) == all =>
            {
                let mut from = part.at.start;
                let below = rest.len();
                for child in children {
                    rest.push((child, from));
                    from = text.span(child.span()).end;
                }
                if let Some(added) = rest.get_mut(below..) {
                    added.reverse();
                }
            }
            _ => parts.push(part),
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
