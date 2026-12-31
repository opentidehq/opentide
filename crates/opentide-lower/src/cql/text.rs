//! What the lowering makes of the texts of the plain tree: patterns and lengths
//! of time.
//!
//! What is proved: a pattern and a glob ask of a text what `meaning`'s `pieces` ask.

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, contains, ends, glob as matched, pieces, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;
pub(super) use opentide_cql::reading::is_number;

/// What a pattern of a filter asks: `*` is any run of characters and cannot be
/// escaped.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Pattern {
    /// Only that there is a value.
    Any,
    /// The whole text.
    Exact(String),
    /// The start.
    Prefix(String),
    /// The end.
    Suffix(String),
    /// A part.
    Contains(String),
    /// A glob in which `\` is written `\\`.
    Glob(String),
}

/// How a pattern is read.
#[verus_spec(r =>
    ensures
        r is Exact <==> (forall|i: int| 0 <= i < of@.len() ==> #[trigger] of@[i] != '*'),
        r matches Pattern::Exact(x) ==> x@ == of@,
        r is Any <==> of@.len() > 0 && meaning::all_stars(of@),
        forall|s: Text| #![trigger asks(r, s)] #![trigger matched(s, meaning::pieces(of@, Case::Exact))]
            matched(s, meaning::pieces(of@, Case::Exact)) == asks(r, s),
)]
pub(super) fn pattern(of: &str) -> Pattern {
    // The characters that are no star, and where the stars stand: before them
    // all, after the last, or between two.
    let mut core = String::new();
    let (mut some, mut open, mut closed, mut inner) = (false, false, false, false);
    proof_decl! {
        let ghost mut before: nat = 0;
        let ghost mut behind: nat = 0;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            forall|i: int| 0 <= i < core@.len() ==> #[trigger] core@[i] != '*',
            some == (core@.len() > 0),
            some ==> !meaning::all_stars(of@),
            (open || closed || inner) ==> exists|i: int| 0 <= i < of@.len() && #[trigger] of@[i] == '*',
            inner ==> some,
            !some ==> of@.take(iter.index() as int) =~= stars(iter.index() as nat)
                && open == (iter.index() > 0) && closed == (iter.index() > 0) && before == iter.index() && behind == 0,
            !inner ==> of@.take(iter.index() as int) =~= stars(before) + core@ + stars(behind)
                && open == (before > 0) && (some ==> closed == (behind > 0)),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost (was, at) = (core@, iter.index() as int); }
        proof! {
            assert(of@[at] == c);
            assert(of@.take(at + 1) =~= of@.take(at).push(c));
        }
        if c == '*' {
            closed = true;
            open = open || !some;
            proof! {
                if some {
                    behind = behind + 1;
                } else {
                    before = before + 1;
                }
                if !inner {
                    assert(of@.take(at + 1) =~= stars(before) + core@ + stars(behind));
                }
            }
        } else {
            inner = inner || (some && closed);
            closed = false;
            some = true;
            core.push(c);
            proof! {
                assert(!meaning::all_stars(of@));
                if !inner {
                    assert(behind == 0);
                    assert(of@.take(at + 1) =~= stars(before) + core@ + stars(0));
                    behind = 0;
                }
            }
        }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    if !open && !inner && !closed {
        proof! {
            assert(of@ =~= core@);
            lemma_asks_whole(of@);
        }
        Pattern::Exact(of.to_owned())
    } else if !some {
        proof! {
            assert(of@ =~= stars(of@.len()));
            lemma_asks_any(of@.len(), Case::Exact);
        }
        Pattern::Any
    } else if inner {
        Pattern::Glob(glob(of))
    } else if open && closed {
        proof! { lemma_asks_part(before, core@, behind); }
        Pattern::Contains(core)
    } else if open {
        proof! {
            assert(of@ =~= stars(before) + core@);
            lemma_asks_end(before, core@);
        }
        Pattern::Suffix(core)
    } else {
        proof! {
            assert(of@ =~= core@ + stars(behind));
            lemma_asks_start(core@, behind);
        }
        Pattern::Prefix(core)
    }
}

/// A pattern as a glob of the module, in which `\` escapes.
#[verus_spec(r =>
    ensures
        forall|case: Case| #[trigger] pieces(r@, Wildcards::Star, case) == meaning::pieces(of@, case),
)]
pub(super) fn glob(of: &str) -> String {
    let mut out = String::new();
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ + escaped(of@.skip(iter.index() as int)) =~= escaped(of@),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost (before, rest) = (out@, of@.skip(iter.index() as int)); }
        if c == '\\' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= of@.skip(iter.index() as int + 1));
            assert(out@ + escaped(rest.skip(1)) =~= before + escaped(rest));
        }
    }
    proof! {
        assert(out@ + escaped(of@.skip(of@.len() as int)) =~= out@);
        assert forall|case: Case| #[trigger] pieces(out@, Wildcards::Star, case) == meaning::pieces(of@, case) by {
            lemma_escaped(of@, case);
        }
    }
    out
}

verus! {

/// What the module's test of a pattern asks of a text, in the letter case that is
/// written.
pub(super) open spec fn asks(p: Pattern, s: Text) -> bool {
    match p {
        Pattern::Any => true,
        Pattern::Exact(x) => s == x@,
        Pattern::Prefix(x) => starts(s, x@),
        Pattern::Suffix(x) => ends(s, x@),
        Pattern::Contains(x) => contains(s, x@),
        Pattern::Glob(g) => matched(s, pieces(g@, Wildcards::Star, Case::Exact)),
    }
}

/// A text with a `\` before each `\`.
spec fn escaped(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' {
        seq!['\\', '\\'] + escaped(text.skip(1))
    } else {
        seq![text[0]] + escaped(text.skip(1))
    }
}

/// So many stars.
pub(super) open spec fn stars(n: nat) -> Text {
    Seq::new(n, |i: int| '*')
}

/// So many runs.
spec fn runs(n: nat) -> Seq<Piece> {
    Seq::new(n, |i: int| Piece::Run)
}

/// The definition reads the written glob as `meaning` reads the pattern.
proof fn lemma_escaped(text: Text, case: Case)
    ensures
        pieces(escaped(text), Wildcards::Star, case) == meaning::pieces(text, case),
    decreases text.len(),
{
    if text.len() == 0 {
        assert(meaning::pieces(text, case) =~= Seq::empty());
    } else {
        let all = escaped(text);
        let rest = escaped(text.skip(1));
        lemma_escaped(text.skip(1), case);
        if text[0] == '\\' {
            assert(all.skip(2) =~= rest);
            assert(all[0] == '\\' && all[1] == '\\');
        } else {
            assert(all.skip(1) =~= rest);
            assert(all[0] == text[0]);
        }
        assert(meaning::pieces(text, case) =~= seq![meaning::pieces(text, case)[0]]
            + meaning::pieces(text.skip(1), case));
    }
}

/// Stars are read as runs.
proof fn lemma_stars(n: nat, case: Case)
    ensures
        meaning::pieces(stars(n), case) == runs(n),
{
    assert(meaning::pieces(stars(n), case) =~= runs(n));
}

/// Stars around a text are runs around its characters.
proof fn lemma_shape(before: nat, core: Text, behind: nat, case: Case)
    ensures
        meaning::pieces(stars(before) + core + stars(behind), case) == runs(before)
            + meaning::pieces(core, case) + runs(behind),
{
    assert(meaning::pieces(stars(before) + core + stars(behind), case) =~= runs(before)
        + meaning::pieces(core, case) + runs(behind));
}

/// The characters of a text that has no star ask that a text starts with it.
proof fn lemma_letters(s: Text, x: Text, rest: Seq<Piece>)
    requires
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        matched(s, meaning::pieces(x, Case::Exact) + rest) <==> starts(s, x) && matched(
            s.skip(x.len() as int),
            rest,
        ),
    decreases x.len(),
{
    let all = meaning::pieces(x, Case::Exact) + rest;
    if x.len() == 0 {
        assert(all =~= rest);
        assert(s.skip(0) =~= s);
        assert(s.take(0) =~= x);
    } else {
        let tail = x.skip(1);
        assert(x[0] != '*');
        assert(all[0] == Piece::Is(seq![x[0]]));
        assert(all.skip(1) =~= meaning::pieces(tail, Case::Exact) + rest);
        assert forall|i: int| 0 <= i < tail.len() implies #[trigger] tail[i] != '*' by {
            assert(tail[i] == x[i + 1]);
        }
        if s.len() > 0 {
            lemma_letters(s.skip(1), tail, rest);
            assert(starts(s, seq![x[0]]) <==> s[0] == x[0]) by {
                assert(s.take(1) =~= seq![s[0]]);
                assert(seq![s[0]][0] == s[0]);
                assert(seq![x[0]][0] == x[0]);
            }
            if x.len() <= s.len() {
                assert(s.skip(1).skip(tail.len() as int) =~= s.skip(x.len() as int));
                assert(s.take(x.len() as int) =~= seq![s[0]] + s.skip(1).take(tail.len() as int));
                assert(x =~= seq![x[0]] + tail);
                if s.take(x.len() as int) == x {
                    assert(s.take(x.len() as int)[0] == s[0]);
                    assert(s.skip(1).take(tail.len() as int) =~= x.skip(1));
                }
            }
        }
    }
}

/// A pattern with no star asks for the whole text.
pub(super) proof fn lemma_asks_whole(x: Text)
    requires
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        forall|s: Text| #[trigger] matched(s, meaning::pieces(x, Case::Exact)) == (s == x),
{
    assert forall|s: Text| #[trigger] matched(s, meaning::pieces(x, Case::Exact)) == (s == x) by {
        lemma_letters(s, x, Seq::empty());
        assert(meaning::pieces(x, Case::Exact) + Seq::<Piece>::empty() =~= meaning::pieces(
            x,
            Case::Exact,
        ));
        if starts(s, x) && s.skip(x.len() as int).len() == 0 {
            assert(s =~= x);
        }
        if s == x {
            assert(s.take(x.len() as int) =~= x);
        }
    }
}

/// Stars alone ask nothing of a text.
pub(super) proof fn lemma_asks_any(n: nat, case: Case)
    requires
        n > 0,
    ensures
        forall|s: Text| #[trigger] matched(s, meaning::pieces(stars(n), case)),
{
    assert forall|s: Text| #[trigger] matched(s, meaning::pieces(stars(n), case)) by {
        lemma_stars(n, case);
        lemma_runs(s, n, Seq::empty());
        assert(runs(n) + Seq::<Piece>::empty() =~= runs(n));
        assert(s.skip(s.len() as int).len() == 0);
        assert(matched(s.skip(s.len() as int), Seq::empty()));
    }
}

/// Runs of stars in a row ask what one asks.
pub(super) proof fn lemma_runs_ask_one(before: nat, x: Text, behind: nat, case: Case)
    requires
        before > 0,
        behind > 0,
    ensures
        forall|s: Text| #[trigger]
            matched(s, meaning::pieces(stars(before) + x + stars(behind), case)) == matched(
                s,
                meaning::pieces(stars(1) + x + stars(1), case),
            ),
{
    let inside = meaning::pieces(x, case);
    lemma_shape(before, x, behind, case);
    lemma_shape(1, x, 1, case);
    let many = inside + runs(behind);
    let few = inside + runs(1);
    assert(meaning::pieces(stars(before) + x + stars(behind), case) =~= runs(before) + many);
    assert(meaning::pieces(stars(1) + x + stars(1), case) =~= runs(1) + few);
    assert forall|s: Text| #[trigger]
        matched(s, meaning::pieces(stars(before) + x + stars(behind), case)) == matched(
            s,
            meaning::pieces(stars(1) + x + stars(1), case),
        ) by {
        lemma_runs(s, before, many);
        lemma_runs(s, 1, few);
        assert forall|at: int| 0 <= at <= s.len() implies matched(#[trigger] s.skip(at), many)
            == matched(s.skip(at), few) by {
            lemma_last_run(s.skip(at), inside, behind);
        }
    }
}

/// The same of the runs at the end.
proof fn lemma_last_run(s: Text, p: Seq<Piece>, n: nat)
    requires
        n > 0,
    ensures
        matched(s, p + runs(n)) == matched(s, p + runs(1)),
    decreases p.len(), s.len(),
{
    if p.len() == 0 {
        assert(p + runs(n) =~= runs(n));
        assert(p + runs(1) =~= runs(1));
        lemma_runs(s, n, Seq::empty());
        lemma_runs(s, 1, Seq::empty());
        assert(runs(n) + Seq::<Piece>::empty() =~= runs(n));
        assert(runs(1) + Seq::<Piece>::empty() =~= runs(1));
        assert(s.skip(s.len() as int).len() == 0);
        assert(matched(s.skip(s.len() as int), Seq::empty()));
    } else {
        assert((p + runs(n)).skip(1) =~= p.skip(1) + runs(n));
        assert((p + runs(1)).skip(1) =~= p.skip(1) + runs(1));
        assert((p + runs(n))[0] == p[0]);
        assert((p + runs(1))[0] == p[0]);
        match p[0] {
            Piece::Run => {
                lemma_last_run(s, p.skip(1), n);
                if s.len() > 0 {
                    lemma_last_run(s.skip(1), p, n);
                }
            },
            Piece::One => {
                if s.len() > 0 {
                    lemma_last_run(s.skip(1), p.skip(1), n);
                }
            },
            Piece::Is(c) => {
                if starts(s, c) {
                    lemma_last_run(s.skip(c.len() as int), p.skip(1), n);
                }
            },
        }
    }
}

/// A text between stars asks for a part.
pub(super) proof fn lemma_asks_part(before: nat, x: Text, behind: nat)
    requires
        before > 0,
        behind > 0,
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        forall|s: Text| #[trigger]
            matched(s, meaning::pieces(stars(before) + x + stars(behind), Case::Exact)) == contains(
                s,
                x,
            ),
{
    let all = meaning::pieces(stars(before) + x + stars(behind), Case::Exact);
    let rest = meaning::pieces(x, Case::Exact) + runs(behind);
    lemma_shape(before, x, behind, Case::Exact);
    assert(all =~= runs(before) + rest);
    assert forall|s: Text| #[trigger] matched(s, all) == contains(s, x) by {
        lemma_runs(s, before, rest);
        assert forall|at: int| 0 <= at <= s.len() implies (#[trigger] matched(s.skip(at), rest)
            <==> starts(s.skip(at), x)) by {
            lemma_then_anything(s.skip(at), x, behind);
        }
        if contains(s, x) {
            let at = choose|at: int| 0 <= at <= s.len() && starts(#[trigger] s.skip(at), x);
            assert(matched(s.skip(at), rest));
        }
    }
}

/// A text behind stars asks for the end.
proof fn lemma_asks_end(before: nat, x: Text)
    requires
        before > 0,
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        forall|s: Text| #[trigger]
            matched(s, meaning::pieces(stars(before) + x, Case::Exact)) == ends(s, x),
{
    let all = meaning::pieces(stars(before) + x, Case::Exact);
    let rest = meaning::pieces(x, Case::Exact);
    lemma_shape(before, x, 0, Case::Exact);
    assert(stars(before) + x + stars(0) =~= stars(before) + x);
    assert(all =~= runs(before) + rest);
    lemma_asks_whole(x);
    assert forall|s: Text| #[trigger] matched(s, all) == ends(s, x) by {
        lemma_runs(s, before, rest);
        if ends(s, x) {
            assert(matched(s.skip(s.len() - x.len()), rest));
        }
    }
}

/// A text before stars asks for the start.
proof fn lemma_asks_start(x: Text, behind: nat)
    requires
        behind > 0,
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        forall|s: Text| #[trigger]
            matched(s, meaning::pieces(x + stars(behind), Case::Exact)) == starts(s, x),
{
    let all = meaning::pieces(x + stars(behind), Case::Exact);
    lemma_shape(0, x, behind, Case::Exact);
    assert(stars(0) + x + stars(behind) =~= x + stars(behind));
    assert(all =~= meaning::pieces(x, Case::Exact) + runs(behind));
    assert forall|s: Text| #[trigger] matched(s, all) == starts(s, x) by {
        lemma_then_anything(s, x, behind);
    }
}

/// A run, or several, asks that the rest matches what is left somewhere.
proof fn lemma_runs(s: Text, n: nat, rest: Seq<Piece>)
    requires
        n > 0,
    ensures
        matched(s, runs(n) + rest) <==> exists|at: int|
            0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest),
    decreases n, 1nat,
{
    let next = runs((n - 1) as nat) + rest;
    assert(runs(n) + rest =~= seq![Piece::Run] + next);
    lemma_run(s, next);
    if n == 1 {
        assert(next =~= rest);
    } else {
        if matched(s, runs(n) + rest) {
            let at = choose|at: int| 0 <= at <= s.len() && matched(#[trigger] s.skip(at), next);
            lemma_runs(s.skip(at), (n - 1) as nat, rest);
            let more = choose|more: int|
                0 <= more <= s.skip(at).len() && matched(#[trigger] s.skip(at).skip(more), rest);
            assert(s.skip(at).skip(more) =~= s.skip(at + more));
        }
        if exists|at: int| 0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest) {
            let at = choose|at: int| 0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest);
            lemma_runs(s.skip(at), (n - 1) as nat, rest);
            assert(s.skip(at).skip(0) =~= s.skip(at));
            assert(matched(s.skip(at), next));
        }
    }
}

/// The same of one run.
proof fn lemma_run(s: Text, rest: Seq<Piece>)
    ensures
        matched(s, seq![Piece::Run] + rest) <==> exists|at: int|
            0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest),
    decreases s.len(),
{
    let all = seq![Piece::Run] + rest;
    assert(all.skip(1) =~= rest);
    assert(s.skip(0) =~= s);
    if s.len() > 0 {
        let tail = s.skip(1);
        lemma_run(tail, rest);
        if matched(tail, all) {
            let at = choose|at: int|
                0 <= at <= tail.len() && matched(#[trigger] tail.skip(at), rest);
            assert(tail.skip(at) =~= s.skip(at + 1));
        }
        if exists|at: int| 0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest) {
            let at = choose|at: int| 0 <= at <= s.len() && matched(#[trigger] s.skip(at), rest);
            if at > 0 {
                assert(tail.skip(at - 1) =~= s.skip(at));
            }
        }
    }
}

/// A text with no star and then stars or none asks for the start, or for the whole.
proof fn lemma_then_anything(s: Text, x: Text, n: nat)
    requires
        n > 0,
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        matched(s, meaning::pieces(x, Case::Exact) + runs(n)) <==> starts(s, x),
{
    lemma_letters(s, x, runs(n));
    let left = s.skip(x.len() as int);
    lemma_runs(left, n, Seq::empty());
    assert(runs(n) + Seq::<Piece>::empty() =~= runs(n));
    assert(left.skip(left.len() as int).len() == 0);
    assert(matched(left.skip(left.len() as int), Seq::empty()));
}

} // verus!

/// A length of time as CQL writes one (`5m`, `1day`, `2 h`), in seconds.
// unproved(pending #5245): what a length of time is comes with the functions that take one.
pub(super) fn seconds(of: &str) -> Option<i64> {
    let of = of.trim();
    let digits = of.len() - of.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let count: i64 = of.get(..digits)?.parse().ok()?;
    let unit = of.get(digits..)?.trim().to_ascii_lowercase();
    let size = match unit.as_str() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        "w" | "week" | "weeks" => 604_800,
        _ => return None,
    };
    count.checked_mul(size).filter(|s| *s > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_star_is_the_only_wildcard() {
        assert_eq!(pattern("a?"), Pattern::Exact("a?".to_owned()));
        assert_eq!(pattern("**"), Pattern::Any);
        assert_eq!(pattern("a**"), Pattern::Prefix("a".to_owned()));
        assert_eq!(pattern("*a"), Pattern::Suffix("a".to_owned()));
        assert_eq!(pattern("*a*"), Pattern::Contains("a".to_owned()));
        assert_eq!(pattern(r"a*\b"), Pattern::Glob(r"a*\\b".to_owned()));
    }
}
