//! What the parser is, and what a step of it does, in the words of the proof: the
//! specifications `cst.rs`'s contracts are written in. Read by a proof run alone.

use super::*;

verus! {

/// No token has the kind that stands for the end.
pub(super) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::Eof.code()
}

/// What the grammar reads.
pub(super) open spec fn text(p: P<'_>) -> g::Text {
    g::Text { t: p.tree@.toks, b: p.bytes@ }
}

/// Whether a limit cuts the parse short, the toolkit's or libsinsp's.
pub(super) open spec fn cut(p: P<'_>) -> bool {
    p.tree@.cut() || (p.refusal matches Some(r) && r.deep)
}

/// Whether an error or a refusal is recorded.
pub(super) open spec fn failed(p: P<'_>) -> bool {
    p.tree@.failed() || p.refusal is Some
}

/// Whether the verdict is settled: what follows does not change it.
pub(super) open spec fn lost(p: P<'_>) -> bool {
    cut(p) || failed(p)
}

/// What every function needs, and keeps.
pub(super) open spec fn held(p: P<'_>) -> bool {
    sound(p) && (p.refusal is None ==> p.depth < LIBSINSP_MAX_DEPTH)
}

/// [`held`], but for a frame too deep that is not refused yet.
pub(super) open spec fn sound(p: P<'_>) -> bool {
    &&& p.tree.wf()
    &&& p.tree@.eof.0 == K::Eof.code()
    &&& lexed(p.tree@.toks)
    &&& !p.stops ==> !g::stopped(p.bytes@, 0, p.bytes@.len() as int)
}

/// Whether libsinsp's cursor is past the last token, and past nothing it stops at.
pub(super) open spec fn settled(p: P<'_>) -> bool {
    let end = g::end(text(p), p.tree@.pos - 1);
    end <= p.end && !g::stopped(p.bytes@, end, p.end as int)
}

/// What every rule needs, and keeps.
pub(super) open spec fn ready(p: P<'_>) -> bool {
    held(p) && (lost(p) || settled(p))
}

/// Whether libsinsp's cursor gets to the current token over blanks.
pub(super) open spec fn reached(p: P<'_>) -> bool {
    !g::stopped(p.bytes@, p.end as int, g::start(text(p), p.tree@.pos))
}

/// The same parse as `old`, no earlier.
pub(super) open spec fn follows(new: P<'_>, old: P<'_>) -> bool {
    &&& new.tree@.follows(old.tree@)
    &&& new.bytes == old.bytes
    &&& new.stops == old.stops
    &&& old.refusal is Some ==> new.refusal == old.refusal
}

/// As deep as `old`: each level and frame entered is left.
pub(super) open spec fn level(new: P<'_>, old: P<'_>) -> bool {
    new.depth == old.depth && new.tree@.depth == old.tree@.depth
}

/// Nothing read, and no failure.
pub(super) open spec fn quiet(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& new.end == old.end
    &&& lost(old) || cut(new) || new.tree@.pos == old.tree@.pos && !failed(new) && level(new, old)
}

/// A failure recorded, or a limit hit.
pub(super) open spec fn fails(new: P<'_>, old: P<'_>) -> bool {
    follows(new, old) && lost(new)
}

/// A refusal recorded, and nothing read.
pub(super) open spec fn refused(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& new.tree == old.tree
    &&& new.end == old.end
    &&& new.depth == old.depth
    &&& new.refusal is Some
    &&& cut(new) == cut(old)
}

/// A refusal recorded if libsinsp's cursor stops before the current token.
pub(super) open spec fn gated(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& new.tree == old.tree
    &&& new.end == old.end
    &&& new.depth == old.depth
    &&& cut(new) == cut(old)
    &&& lost(old) || failed(new) == !reached(old)
}

/// One frame deeper, or at the limit.
pub(super) open spec fn entered(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& new.tree == old.tree
    &&& new.end == old.end
    &&& lost(old) || if cut(new) {
        old.leaked > 0 || old.depth + 1 >= LIBSINSP_MAX_DEPTH
    } else {
        !failed(new) && new.depth == old.depth + 1
    }
}

/// One frame up.
pub(super) open spec fn left(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& new.tree == old.tree
    &&& new.end == old.end
    &&& new.refusal == old.refusal
    &&& old.depth > 0 ==> new.depth == old.depth - 1
}

/// The current token read, if one was left.
pub(super) open spec fn stepped(new: P<'_>, old: P<'_>) -> bool {
    &&& follows(new, old)
    &&& old.tree@.live() ==> new.tree@.left() < old.tree@.left()
    &&& cut(new) || {
        &&& failed(new) == failed(old)
        &&& level(new, old)
        &&& old.tree@.live() ==> new.tree@.pos == old.tree@.pos + 1 && new.end == g::end(
            text(old),
            old.tree@.pos,
        )
    }
}

/// What the parser is after reading a rule from `old`: at the `end` the grammar
/// gives it, with no failure, or with one when the grammar has no reading. A
/// failure before, or a limit that cuts the parse short, leaves both open.
pub(super) open spec fn reads(new: P<'_>, old: P<'_>, end: Option<int>) -> bool {
    &&& follows(new, old)
    &&& lost(old) || cut(new) || match end {
        Some(e) => !failed(new) && level(new, old) && old.tree@.pos < e == new.tree@.pos,
        None => failed(new),
    }
}

/// In a loop that `begun` starts, one frame deeper: `whole`, where the loop
/// ends, is the `rest` from here.
pub(super) open spec fn so_far(
    new: P<'_>,
    begun: P<'_>,
    whole: Option<int>,
    rest: Option<int>,
) -> bool {
    &&& follows(new, begun)
    &&& lost(begun) || cut(new) || if failed(new) {
        whole is None
    } else {
        &&& whole == rest
        &&& begun.tree@.pos < new.tree@.pos
        &&& new.depth == begun.depth + 1
        &&& new.tree@.depth == begun.tree@.depth
    }
}

/// Before an item of the list that `begun` starts, which ends at `whole`.
pub(super) open spec fn items_so_far(
    new: P<'_>,
    begun: P<'_>,
    whole: Option<int>,
    rest: Option<int>,
) -> bool {
    &&& follows(new, begun)
    &&& lost(begun) || cut(new) || if failed(new) {
        whole is None
    } else {
        whole == rest && level(new, begun)
    }
}

/// Whether the keyword `lead` was just read, if there is one.
pub(super) open spec fn led(p: P<'_>, lead: Lead) -> bool {
    lead is None || lost(p) || p.tree@.pos > 0 && p.end == g::end(text(p), p.tree@.pos - 1)
}

/// [`g::and_expr`], or the rest of one after its `and`.
pub(super) open spec fn and_from(x: g::Text, i: int, lead: Lead) -> Option<int> {
    match if lead is And {
        g::and_tail(x, i - 1)
    } else {
        g::not_expr(x, i)
    } {
        Some(e) => if g::ahead(x, i, e) {
            g::ands(x, e)
        } else {
            None
        },
        None => None,
    }
}

/// [`g::or_expr`], or the rest of one after its `and` or its `or`.
pub(super) open spec fn or_from(x: g::Text, i: int, lead: Lead) -> Option<int> {
    match if lead is Or {
        g::or_tail(x, i - 1)
    } else {
        and_from(x, i, lead)
    } {
        Some(e) => if g::ahead(x, i, e) {
            g::ors(x, e)
        } else {
            None
        },
        None => None,
    }
}

/// From where a rule leaves it, libsinsp's cursor gets to the current token
/// exactly when it does from the last one.
pub(super) broadcast proof fn lemma_reached(p: P<'_>)
    requires
        settled(p),
    ensures
        #[trigger] reached(p) == g::clear(text(p), p.tree@.pos),
{
    reveal(g::stopped);
    let (from, to) = (g::end(text(p), p.tree@.pos - 1), g::start(text(p), p.tree@.pos));
    let b = p.bytes@;
    if g::stopped(b, from, to) {
        let k = choose|k: int| from <= k < to && 0 <= k < b.len() && g::stop(#[trigger] b[k]);
        assert(p.end <= k);
    }
}

/// Nothing stops libsinsp where there is nothing.
pub(super) broadcast proof fn lemma_nothing_stops(b: Seq<u8>, at: int)
    ensures
        !#[trigger] g::stopped(b, at, at),
{
    reveal(g::stopped);
}

/// How the calls of a rule add up.
pub(super) broadcast proof fn lemma_follows(new: P<'_>, mid: P<'_>, old: P<'_>)
    requires
        #[trigger] follows(new, mid),
        #[trigger] follows(mid, old),
    ensures
        follows(new, old),
{
    broadcast use group_follows;

}

} // verus!
