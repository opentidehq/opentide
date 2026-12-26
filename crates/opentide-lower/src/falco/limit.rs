//! The limits of this lowering: how deep a rule's condition is with its macros
//! expanded, how many macros it expands, and how deep the transformers of a side
//! nest. A rule within them ([`within_limits`]) is lowered whole, so what is
//! proved of its module holds with nothing left out. A text that
//! its lists make too long to read is no condition at all (`condition_in`).
//!
//! What is proved: a part is left out only for a rule that is past one.
//!
//! Only ghost code: a normal build has none of it.
use opentide_falco::expr::Expr;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::meaning::{Wrote, condition_in, exception_text, is_blank, macro_text, stays_whole};
use super::{Definitions, Exception, MAX_EXPANSIONS, MAX_NEST};

verus! {

/// Whether, from `i` on, a text writes `not`, blanks and `not` with a blank or
/// `(` after it, outside quoted texts. `quote` is the mark of the quoted text
/// that `i` is in, and `pending` says that `not` and a blank stand before `i`
/// with only blanks since.
pub(super) open spec fn twice_from(s: Text, i: int, quote: Option<char>, pending: bool) -> bool
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        false
    } else if quote is Some {
        // `lex_quoted_str`: the mark that no backslash comes before closes it.
        let closed = s[i] == quote->0 && s[i - 1] != '\\';
        twice_from(
            s,
            i + 1,
            if closed {
                None
            } else {
                quote
            },
            false,
        )
    } else if s[i] == '"' || s[i] == '\'' {
        twice_from(s, i + 1, Some(s[i]), false)
    } else if i + 3 < s.len() && s[i] == 'n' && s[i + 1] == 'o' && s[i + 2] == 't' && (is_blank(
        s[i + 3],
    ) || s[i + 3] == '(') {
        pending || twice_from(s, i + 3, None, is_blank(s[i + 3]))
    } else {
        twice_from(s, i + 1, None, pending && is_blank(s[i]))
    }
}

/// Whether a text writes `not not`: two `not`s with only blanks between.
/// libsinsp's tree keeps one `not` or none of those, and a module keeps each,
/// so how deep such a condition is, its tree does not say.
pub(super) open spec fn writes_not_twice(s: Text) -> bool {
    twice_from(s, 0, None, false)
}

/// The `not`s a part of the tree starts with.
pub(super) open spec fn tree_nots(e: Expr) -> nat
    decreases e,
{
    match e {
        Expr::Not(of, _) => 1 + tree_nots(*of),
        _ => 0,
    }
}

/// How many transformers and fields stand in one another in a side of a
/// comparison.
pub(super) open spec fn nesting(e: Expr) -> nat
    decreases e, 0nat,
{
    match e {
        Expr::Transformer { values, .. } => 1 + most_nested(values, values@.len()),
        // The list of `join` is no level of its own; an empty one is a side.
        Expr::TransformerList(items, _) => if most_nested(items, items@.len()) == 0 {
            1
        } else {
            most_nested(items, items@.len())
        },
        _ => 1,
    }
}

/// The deepest of the first `n` of some sides.
pub(super) open spec fn most_nested(of: Vec<Expr>, n: nat) -> nat
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        0
    } else {
        let before = most_nested(of, (n - 1) as nat);
        let last = nesting(of@[n - 1]);
        if before < last {
            last
        } else {
            before
        }
    }
}

/// How many more macros may stand in one another.
pub(super) open spec fn room_left(within: Seq<Text>) -> nat {
    if within.len() < MAX_NEST {
        (MAX_NEST - within.len()) as nat
    } else {
        0
    }
}

/// How many levels of predicates a condition needs below where it stands, with
/// its macros expanded. A `not` is two: it and its `settle`. `within` has the
/// macros it is in.
pub(super) open spec fn height(d: Definitions, e: Expr, within: Seq<Text>) -> nat
    decreases room_left(within), 1nat, e, 0nat,
{
    match e {
        Expr::And(of, _) => 1 + highest(d, of, of@.len(), within),
        Expr::Or(of, _) => 1 + highest(d, of, of@.len(), within),
        Expr::Not(of, _) => 2 + height(d, *of, within),
        Expr::Identifier(name, _) => name_height(d, name@, within),
        _ => 0,
    }
}

/// The highest of the first `n` of some parts.
pub(super) open spec fn highest(d: Definitions, of: Vec<Expr>, n: nat, within: Seq<Text>) -> nat
    decreases room_left(within), 1nat, of, n,
{
    if n == 0 || n > of@.len() {
        0
    } else {
        let before = highest(d, of, (n - 1) as nat, within);
        let last = height(d, of@[n - 1], within);
        if before < last {
            last
        } else {
            before
        }
    }
}

/// The same of the name of a macro. A name that is no macro, or one that is
/// already expanded, is a box and needs none.
pub(super) open spec fn name_height(d: Definitions, name: Text, within: Seq<Text>) -> nat
    decreases room_left(within), 0nat,
{
    match macro_text(d, name) {
        Some(text) => if within.contains(name) {
            0
        } else if within.len() >= MAX_NEST {
            MAX_NEST as nat
        } else {
            match condition_in(d, text) {
                Some((of, shift)) => if shift == 0 {
                    1 + height(d, of, within.push(name))
                } else {
                    0
                },
                None => 0,
            }
        },
        None => 0,
    }
}

/// How many macros a condition expands.
pub(super) open spec fn expansions(d: Definitions, e: Expr, within: Seq<Text>) -> nat
    decreases room_left(within), 1nat, e, 0nat,
{
    match e {
        Expr::And(of, _) => spread(d, of, of@.len(), within),
        Expr::Or(of, _) => spread(d, of, of@.len(), within),
        Expr::Not(of, _) => expansions(d, *of, within),
        Expr::Identifier(name, _) => name_expands(d, name@, within),
        _ => 0,
    }
}

/// How many the first `n` of some parts expand.
pub(super) open spec fn spread(d: Definitions, of: Vec<Expr>, n: nat, within: Seq<Text>) -> nat
    decreases room_left(within), 1nat, of, n,
{
    if n == 0 || n > of@.len() {
        0
    } else {
        spread(d, of, (n - 1) as nat, within) + expansions(d, of@[n - 1], within)
    }
}

/// How many the name of a macro expands, itself one of them.
pub(super) open spec fn name_expands(d: Definitions, name: Text, within: Seq<Text>) -> nat
    decreases room_left(within), 0nat,
{
    match macro_text(d, name) {
        Some(text) => if within.contains(name) {
            0
        } else if within.len() >= MAX_NEST {
            1
        } else {
            match condition_in(d, text) {
                Some((of, shift)) => if shift == 0 {
                    1 + expansions(d, of, within.push(name))
                } else {
                    1
                },
                None => 1,
            }
        },
        None => 0,
    }
}

/// Whether every part of a condition and of its macros is of a kind this
/// lowering takes: a condition, as every tree of libsinsp's parser is, with sides
/// that nest no deeper than the limit, and no macro that writes `not not`.
pub(super) open spec fn lowerable(d: Definitions, e: Expr, within: Seq<Text>) -> bool
    decreases room_left(within), 1nat, e, 0nat,
{
    match e {
        Expr::And(of, _) => all_lowerable(d, of, of@.len(), within),
        Expr::Or(of, _) => all_lowerable(d, of, of@.len(), within),
        Expr::Not(of, _) => lowerable(d, *of, within),
        Expr::Identifier(name, _) => name_lowerable(d, name@, within),
        Expr::Unary { left, .. } => nesting(*left) <= MAX_NEST,
        Expr::Binary { left, right, .. } => nesting(*left) <= MAX_NEST && nesting(*right)
            <= MAX_NEST,
        _ => false,
    }
}

/// The same of the first `n` of some parts.
pub(super) open spec fn all_lowerable(
    d: Definitions,
    of: Vec<Expr>,
    n: nat,
    within: Seq<Text>,
) -> bool
    decreases room_left(within), 1nat, of, n,
{
    if n == 0 || n > of@.len() {
        true
    } else {
        all_lowerable(d, of, (n - 1) as nat, within) && lowerable(d, of@[n - 1], within)
    }
}

/// The same of the name of a macro.
pub(super) open spec fn name_lowerable(d: Definitions, name: Text, within: Seq<Text>) -> bool
    decreases room_left(within), 0nat,
{
    match macro_text(d, name) {
        Some(text) => within.contains(name) || within.len() < MAX_NEST && match condition_in(
            d,
            text,
        ) {
            Some((of, shift)) => shift != 0 || !writes_not_twice(text) && lowerable(
                d,
                of,
                within.push(name),
            ),
            None => true,
        },
        None => true,
    }
}

/// Whether a tree of a text is past a limit, where it stands `depth` levels
/// deep, `before` macros have been expanded and it is in the macros `within`.
pub(super) open spec fn past(
    d: Definitions,
    text: Text,
    e: Expr,
    depth: nat,
    before: nat,
    within: Seq<Text>,
) -> bool {
    ||| depth + height(d, e, within) >= MAX_NEST
    ||| before + expansions(d, e, within) > MAX_EXPANSIONS
    ||| writes_not_twice(text)
    ||| !lowerable(d, e, within)
}

/// The tree a rule's condition is lowered from: none for a fragment whose
/// condition cannot be kept whole, which is a box.
pub(super) open spec fn condition_tree(d: Definitions, query: Text) -> Option<Expr> {
    match condition_in(d, query) {
        Some((of, shift)) => if shift > 0 && !stays_whole(d, query) {
            None
        } else {
            Some(of)
        },
        None => None,
    }
}

/// The text Falco writes for an exception, and its tree.
pub(super) open spec fn exception_tree(d: Definitions, of: Exception) -> Option<(Text, Expr)> {
    match exception_text(of) {
        Wrote::Text(text) => match condition_in(d, text) {
            Some((e, shift)) => if shift == 0 {
                Some((text, e))
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// Whether an exception is past a limit, after `before` expansions. In a
/// module, a filter, a `not` and its `settle` stand around it.
pub(super) open spec fn exception_past(d: Definitions, of: Exception, before: nat) -> bool {
    match exception_tree(d, of) {
        Some((text, e)) => past(d, text, e, 3, before, Seq::empty()),
        None => false,
    }
}

/// How many macros an exception expands.
pub(super) open spec fn exception_expands(d: Definitions, of: Exception) -> nat {
    match exception_tree(d, of) {
        Some((_, e)) => expansions(d, e, Seq::empty()),
        None => 0,
    }
}

/// How many macros some exceptions expand.
pub(super) open spec fn all_expand(d: Definitions, of: Seq<Exception>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        all_expand(d, of.drop_last()) + exception_expands(d, of.last())
    }
}

/// Whether none of some exceptions is past a limit of depth, and they expand
/// no more macros than are left after `before`.
pub(super) open spec fn exceptions_within(d: Definitions, of: Seq<Exception>, before: nat) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> !exception_past(d, #[trigger] of[i], 0)
    &&& before + all_expand(d, of) <= MAX_EXPANSIONS
}

/// How many macros a rule's condition expands.
pub(super) open spec fn condition_expands(d: Definitions, query: Text) -> nat {
    match condition_tree(d, query) {
        Some(of) => expansions(d, of, Seq::empty()),
        None => 0,
    }
}

/// Whether a rule is within every limit of this lowering: its condition and its
/// exceptions, with their macros expanded, are not too deep, have no part of a
/// kind that is not taken, and together expand no more macros than the limit.
pub(super) open spec fn within_limits(d: Definitions, query: Text) -> bool {
    &&& match condition_tree(d, query) {
        Some(of) => !past(d, query, of, 0, 0, Seq::empty()),
        None => true,
    }
    &&& exceptions_within(d, d.exceptions@, condition_expands(d, query))
}

/// The `not`s of a part count two levels each, and change nothing else.
pub(super) proof fn lemma_bare(d: Definitions, e: Expr, within: Seq<Text>)
    ensures
        height(d, e, within) == 2 * tree_nots(e) + height(d, super::part::bare(e), within),
        expansions(d, e, within) == expansions(d, super::part::bare(e), within),
        lowerable(d, e, within) == lowerable(d, super::part::bare(e), within),
    decreases e,
{
    if let Expr::Not(of, _) = e {
        lemma_bare(d, *of, within);
    }
}

/// Each of some parts is within what they are together.
pub(super) proof fn lemma_child(d: Definitions, of: Vec<Expr>, n: nat, i: int, within: Seq<Text>)
    requires
        0 <= i < n <= of@.len(),
    ensures
        height(d, of@[i], within) <= highest(d, of, n, within),
        all_lowerable(d, of, n, within) ==> lowerable(d, of@[i], within),
    decreases n,
{
    if i < n - 1 {
        lemma_child(d, of, (n - 1) as nat, i, within);
    }
}

/// Some of the exceptions expand no more than all.
pub(super) proof fn lemma_some_expand(d: Definitions, of: Seq<Exception>, n: int)
    requires
        0 <= n <= of.len(),
    ensures
        all_expand(d, of.take(n)) <= all_expand(d, of),
    decreases of.len(),
{
    if n == of.len() {
        assert(of.take(n) =~= of);
    } else {
        lemma_some_expand(d, of.drop_last(), n);
        assert(of.drop_last().take(n) =~= of.take(n));
    }
}

} // verus!
