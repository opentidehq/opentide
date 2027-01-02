//! `summarize` with expressions around its aggregates (#5243). What the proof is said of is in
//! `kql::around`: which are taken in `kql::around::taken`, what it gives in
//! `kql::around::rounds`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::asks::beside;
use super::asks::{Asks, Which, argument, asks_of, gives_type, percent, suits};
#[cfg(verus_keep_ghost)]
use super::grouped::are_walked;
use super::grouped::{aggregate_of, key_of, percent_title, title_of};
#[cfg(verus_keep_ghost)]
use super::less;
use crate::form::Term;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::around::given::exprs;
#[cfg(verus_keep_ghost)]
use crate::kql::around::percentiles::percentile_said;
#[cfg(verus_keep_ghost)]
use crate::kql::around::rounds::{
    hidden_names, is_grouped_row, is_rounded, round_name, shown, title_said,
};
#[cfg(verus_keep_ghost)]
use crate::kql::around::taken::*;
#[cfg(verus_keep_ghost)]
use crate::kql::around::walked::{lemma_cut_short, lemma_walks_around, types_made};
use crate::kql::convert::shown as shown_name;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::item_value;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Ask, Made, Tail, aggregate_name, all_differ, all_suit, asked_of, fits_type, key_name,
    made_type, makes_groups, result_type, said, suits_made, sum_names,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::own_function;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::grouped::{is_bare, percent_name};
use crate::kql::scalar::{Row, is_own};
#[cfg(verus_keep_ghost)]
use crate::kql::stands::stand_name;
use crate::kql::stands::{is_aggregating, stand_name_of};
use crate::kql::tree::{Argument, Call, Expr, Gives, Item, Of, Says, Stage, Stands};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// An expression around aggregates: its name, its value and the calls within it.
type Around<'a> = (&'a String, &'a Expr, Vec<(String, Asks<'a>)>);

verus! {

/// What is borrowed, as the proof has it.
pub(super) open spec fn lent(of: Seq<&Expr>) -> Seq<Expr> {
    of.map_values(|e: &Expr| *e)
}

/// Whether these ask that, each under its name.
pub(super) open spec fn are_asks(asks: Seq<(String, Asks<'_>)>, of: Seq<Ask>) -> bool {
    &&& asks.len() == of.len()
    &&& forall|i: int|
        0 <= i < asks.len() ==> (#[trigger] asks[i]).0@ == of[i].name && asks[i].1.said()
            == of[i].said
}

/// Whether these ask what the calls do, each written where its call is.
pub(super) open spec fn are_calls(asks: Seq<(String, Asks<'_>)>, of: Seq<Expr>) -> bool {
    &&& asks.len() == of.len()
    &&& forall|i: int|
        0 <= i < asks.len() ==> Some((#[trigger] asks[i]).1.said()) == said(of[i])
            && asks[i].1.call.at.start == start_of(of[i])
}

/// Whether these are the expressions, each under its name.
pub(super) open spec fn are_sets(sets: Seq<(String, &Expr)>, of: Seq<(Text, Expr)>) -> bool {
    &&& sets.len() == of.len()
    &&& forall|i: int|
        0 <= i < sets.len() ==> (#[trigger] sets[i]).0@ == of[i].0 && *sets[i].1 == of[i].1
}

/// What a place of the walk stands for: the number of an expression, or of what is asked.
pub(super) open spec fn code_of(at: (bool, usize)) -> int {
    if at.0 {
        -1 - at.1
    } else {
        at.1 as int
    }
}

pub(super) open spec fn are_codes(of: Seq<(bool, usize)>, codes: Seq<int>) -> bool {
    &&& of.len() == codes.len()
    &&& forall|i: int| 0 <= i < of.len() ==> code_of(#[trigger] of[i]) == codes[i]
}

} // verus!

/// A `summarize` that the walk takes: what it asks of the group under columns of the query,
/// its expressions, the calls in those, and of each column of the result which of them it is.
#[verus_verify]
pub(super) struct Taken<'a> {
    pub(super) asks: Vec<(String, Asks<'a>)>,
    pub(super) sets: Vec<(String, &'a Expr)>,
    pub(super) hidden: Vec<(String, Asks<'a>)>,
    pub(super) columns: Vec<(bool, usize)>,
}

verus! {

impl Taken<'_> {
    /// Whether it is of the first `n` of these items.
    pub(super) open spec fn is_of(self, aggs: Seq<Item>, n: nat) -> bool {
        &&& are_asks(self.asks@, asks_to(aggs, n))
        &&& are_sets(self.sets@, sets_to(aggs, n))
        &&& are_calls(self.hidden@, hidden_to(aggs, n))
        &&& are_codes(self.columns@, codes_to(aggs, n))
    }
}

} // verus!

/// Whether a name has a `:`, as those of hidden columns do.
#[verus_spec(r =>
    ensures
        r == !no_colon(name@),
)]
fn has_colon(name: &str) -> bool {
    proof_decl! { let ghost all = name@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == all,
            forall|i: int| 0 <= i < it.index@ ==> all[i] != ':',
    ))]
    for c in name.chars() {
        if c == ':' {
            proof! { assert(all[it.index@ as int] == ':'); }
            return true;
        }
    }
    false
}

/// The arguments of a call that has values alone.
#[verus_spec(r =>
    ensures
        r is Some == arguments_of(*call) is Some,
        r matches Some(each) ==> lent(each@) == arguments_of(*call)->0,
)]
fn arguments(call: &Call) -> Option<Vec<&Expr>> {
    let mut each: Vec<&Expr> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
            each@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] call.args@[j] == Argument::Of(*each@[j]),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        let Argument::Of(of) = &call.args[i] else {
            proof! { assert(!(call.args@[i as int] is Of)); }
            return None;
        };
        each.push(of);
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < call.args@.len() implies (#[trigger] call.args@[j]) is Of by {
            assert(call.args@[j] == Argument::Of(*each@[j]));
        }
        assert(lent(each@) =~= arguments_of(*call)->0);
    }
    Some(each)
}

/// Each of some expressions.
#[verus_spec(r =>
    ensures
        lent(r@) == of@,
)]
fn each_of(of: &[Expr]) -> Vec<&Expr> {
    let mut each: Vec<&Expr> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            each@.len() == i,
            forall|j: int| 0 <= j < i ==> *(#[trigger] each@[j]) == of@[j],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        each.push(&of[i]);
        i += 1;
    }
    proof! { assert(lent(each@) =~= of@); }
    each
}

/// What an expression is made of, where the walk looks into it.
#[verus_spec(r =>
    ensures
        r is Some == parts_of(*of) is Some,
        r matches Some(each) ==> lent(each@) == parts_of(*of)->0,
)]
fn parts(of: &Expr) -> Option<Vec<&Expr>> {
    let each = match &of.says {
        Says::All(each) | Says::Any(each) => each_of(each),
        Says::Not(call) => arguments(call)?,
        Says::Compare(_, a, b) => vec![&**a, &**b],
        Says::Between(_, a, b, c) => vec![&**a, &**b, &**c],
        Says::Chain(first, rest) => {
            let mut each: Vec<&Expr> = vec![&**first];
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= rest@.len(),
                    each@.len() == i + 1,
                    *each@[0] == **first,
                    forall|j: int| 0 <= j < i ==> *(#[trigger] each@[j + 1]) == rest@[j].1,
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                each.push(&rest[i].1);
                i += 1;
            }
            proof! {
                assert forall|j: int| 0 <= j < each@.len() implies *(#[trigger] each@[j]) == parts_of(*of)->0[j] by {
                    if j > 0 {
                        assert(*each@[(j - 1) + 1] == rest@[j - 1].1);
                    }
                }
            }
            each
        }
        Says::Minus(a) | Says::Plus(a) => vec![&**a],
        Says::Call(call) => {
            if is_own(call) {
                return None;
            }
            arguments(call)?
        }
        Says::Name(name) => match &name.stands {
            Stands::Let(one) => {
                if !matches!(one.of, Of::Value(_)) {
                    return None;
                }
                Vec::new()
            }
            _ => return None,
        },
        Says::Literal(_) | Says::Dynamic(_) | Says::Scalar(_) => Vec::new(),
        _ => return None,
    };
    proof! { assert(lent(each@) =~= parts_of(*of)->0); }
    Some(each)
}

/// Whether an expression is an aggregate's call.
#[verus_spec(r =>
    ensures
        r == is_bare(*of),
)]
fn is_aggregates(of: &Expr) -> bool {
    match &of.says {
        Says::Call(call) => !is_own(call) && is_aggregating(&call.name),
        _ => false,
    }
}

/// The aggregates' calls in an expression, after those found before it; whether the walk looks
/// into all of it.
#[verus_spec(r =>
    ensures
        r == calls_in(*of) is Some,
        r ==> lent(final(found)@) == lent(old(found)@) + calls_in(*of)->0,
    decreases *of,
)]
fn finds_calls<'a>(of: &'a Expr, found: &mut Vec<&'a Expr>) -> bool {
    if is_aggregates(of) {
        found.push(of);
        proof! { assert(lent(found@) =~= lent(old(found)@) + seq![*of]); }
        return true;
    }
    let Some(each) = parts(of) else {
        return false;
    };
    proof! { lemma_parts_below(*of); }
    let mut i = 0;
    proof! { assert(lent(found@) =~= lent(old(found)@) + calls_to(*of, 0)->0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= each@.len(),
            !is_bare(*of),
            parts_of(*of) == Some(lent(each@)),
            forall|j: int| 0 <= j < each@.len() ==> less::is_part(#[trigger] lent(each@)[j], *of),
            calls_to(*of, i as nat) is Some,
            lent(found@) == lent(old(found)@) + calls_to(*of, i as nat)->0,
        decreases each@.len() - i,
    ))]
    while i < each.len() {
        proof_decl! { let ghost had = lent(found@); }
        proof! {
            assert(lent(each@)[i as int] == *each@[i as int]);
            assert(less::is_part(*each@[i as int], *of));
        }
        if !finds_calls(each[i], found) {
            proof! {
                assert(calls_to(*of, (i + 1) as nat) is None);
                lemma_calls_stop(*of, (i + 1) as nat, each@.len());
            }
            return false;
        }
        proof! {
            assert(lent(found@) =~= lent(old(found)@) + calls_to(*of, (i + 1) as nat)->0);
        }
        i += 1;
    }
    true
}

/// What an unnamed `percentiles` asks, a column for each of its numbers.
#[verus_spec(r =>
    ensures
        r is Some == several_asks(*of) is Some,
        r matches Some(asks) ==> are_asks(asks@, several_asks(*of)->0),
)]
#[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
#[expect(
    clippy::question_mark,
    reason = "the proof says why there is none where it is left"
)]
fn percentiles_of(of: &Item) -> Option<Vec<(String, Asks<'_>)>> {
    let Gives::Unnamed(value) = &of.gives else {
        return None;
    };
    let Says::Call(call) = &value.says else {
        return None;
    };
    if let Stands::Let(one) = &call.stands {
        if let Of::Function(_) = &one.of {
            return None;
        }
    }
    if call.name.as_str() != "percentiles" || call.args.len() < 2 {
        return None;
    }
    let title = title_of(call)?;
    let named = shown_name(title);
    let Some(read) = argument(call, 0) else {
        proof! { assert(percentile_said(*call, 0) is None); }
        return None;
    };
    let mut asks: Vec<(String, Asks<'_>)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len() - 1,
            call.args@.len() >= 2,
            call.name@ == "percentiles"@,
            title_said(*call) == Some(title@),
            named@ == crate::kql::meaning::shown(title@),
            crate::kql::grouped::argument_at(*call, 0) == Some(*read),
            asks@.len() == i,
            forall|j: int| 0 <= j < i ==> percentile_said(*call, j) == Some((#[trigger] asks@[j]).1.said()),
            forall|j: int| 0 <= j < i ==> (#[trigger] asks@[j]).0@ == "percentile_"@ + crate::kql::meaning::shown(title@) + "_"@ + percent_name(*call, j + 1),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() - 1 {
        let at = i + 1;
        let (Some(number), Argument::Of(said)) = (percent(call, at), &call.args[at]) else {
            proof! { assert(percentile_said(*call, i as int) is None); }
            return None;
        };
        let mut name = String::new();
        name.push_str("percentile_");
        name.push_str(&named);
        name.push('_');
        name.push_str(&percent_title(said, at));
        proof! {
            reveal_strlit("percentile_");
            reveal_strlit("_");
            assert(name@ =~= "percentile_"@ + crate::kql::meaning::shown(title@) + "_"@ + percent_name(*call, at as int));
        }
        let one = Asks {
            which: Which::Percentile,
            call,
            value: Some(read),
            test: None,
            most: 0,
            stated: false,
            percent: Some(number),
        };
        asks.push((name, one));
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < call.args@.len() - 1 implies #[trigger] percentile_said(*call, j) is Some by {
            assert(percentile_said(*call, j) == Some(asks@[j].1.said()));
        }
    }
    Some(asks)
}

/// The expression around aggregates that an item is, under its name, with the calls in it.
#[verus_spec(r =>
    ensures
        r is Some == around_of(*of) is Some,
        r matches Some((name, value, calls)) ==> around_of(*of) == Some((name@, *value)) && are_calls(calls@, calls_in(*value)->0),
)]
#[expect(
    clippy::question_mark,
    reason = "the proof says why there is none where it is left"
)]
fn expression_of(of: &Item) -> Option<Around<'_>> {
    let Gives::Named(name, Some(value)) = &of.gives else {
        return None;
    };
    if is_aggregates(value) {
        return None;
    }
    let mut found: Vec<&Expr> = Vec::new();
    if !finds_calls(value, &mut found) {
        return None;
    }
    proof! {
        lemma_gives_one(*value);
        assert(lent(found@) =~= calls_in(*value)->0);
    }
    let mut calls: Vec<(String, Asks<'_>)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            calls@.len() == i,
            lent(found@) == calls_in(*value)->0,
            calls_in(*value) is Some,
            forall|j: int| 0 <= j < i ==> Some((#[trigger] calls@[j]).1.said()) == said(lent(found@)[j]) && calls@[j].1.call.at.start == start_of(lent(found@)[j]),
            forall|j: int| 0 <= j < i ==> hides(#[trigger] lent(found@)[j]),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof! { assert(lent(found@)[i as int] == *found@[i as int]); }
        let Some(one) = asks_of(found[i]) else {
            proof! { assert(!hides(lent(found@)[i as int])); }
            return None;
        };
        if matches!(one.which, Which::List | Which::Set) {
            proof! { assert(!hides(lent(found@)[i as int])); }
            return None;
        }
        calls.push((String::new(), one));
        i += 1;
    }
    Some((name, value, calls))
}

/// One list after another.
#[verus_spec(
    ensures
        final(to)@ == old(to)@ + more@,
)]
fn put_after<T>(to: &mut Vec<T>, more: Vec<T>) {
    let mut more = more;
    to.append(&mut more);
}

/// Whether no two of some names are one, and none has a `:`.
#[verus_spec(r =>
    ensures
        r == (all_differ(names@.map_values(|s: String| s@)) && forall|i: int| 0 <= i < names@.len() ==> no_colon((#[trigger] names@[i])@)),
)]
fn are_apart(names: &[String]) -> bool {
    proof_decl! { let ghost all = names@.map_values(|s: String| s@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == names@.map_values(|s: String| s@),
            forall|a: int| 0 <= a < i ==> no_colon((#[trigger] names@[a])@),
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] all[a] != #[trigger] all[b],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if has_colon(&names[i]) {
            proof! { assert(!no_colon(names@[i as int]@)); }
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < names@.len(),
                all == names@.map_values(|s: String| s@),
                forall|a: int| 0 <= a < j ==> #[trigger] all[a] != all[i as int],
            decreases i - j,
        ))]
        while j < i {
            if names[j].as_str() == names[i].as_str() {
                proof! { assert(all[j as int] == all[i as int]); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Whether no two of the calls are written at one byte.
#[verus_spec(r =>
    with Ghost(calls): Ghost<Seq<Expr>>
    requires
        are_calls(hidden@, calls),
    ensures
        r == forall|i: int, j: int| 0 <= i < j < calls.len() ==> start_of(#[trigger] calls[i]) != start_of(#[trigger] calls[j]),
)]
fn stand_apart(hidden: &[(String, Asks<'_>)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= hidden@.len(),
            are_calls(hidden@, calls),
            forall|a: int, b: int| 0 <= a < b < i ==> start_of(#[trigger] calls[a]) != start_of(#[trigger] calls[b]),
        decreases hidden@.len() - i,
    ))]
    while i < hidden.len() {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < hidden@.len(),
                are_calls(hidden@, calls),
                forall|a: int| 0 <= a < j ==> start_of(#[trigger] calls[a]) != start_of(calls[i as int]),
            decreases i - j,
        ))]
        while j < i {
            proof! {
                assert(hidden@[j as int].1.call.at.start == start_of(calls[j as int]));
                assert(hidden@[i as int].1.call.at.start == start_of(calls[i as int]));
            }
            if hidden[j].1.call.at.start == hidden[i].1.call.at.start {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// What the walk takes of a `summarize`, if it takes it: each item is an aggregate that is
/// covered, an unnamed `percentiles` or an expression around aggregates that has a name, one
/// of which is there; no two columns have one name, and none could be a hidden one's.
#[verus_spec(r =>
    ensures
        r is Some == takes_around(keys@, aggs@),
        r matches Some(taken) ==> taken.is_of(aggs@, aggs@.len()),
)]
#[expect(
    clippy::question_mark,
    clippy::too_many_lines,
    reason = "the proof blocks are most of it, and say why there is none where it is left"
)]
pub(super) fn taken<'a>(keys: &[Item], aggs: &'a [Item]) -> Option<Taken<'a>> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            names@.len() == i,
            forall|j: int| 0 <= j < i ==> Some((#[trigger] names@[j])@) == key_name(keys@[j]),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let Some((name, _)) = key_of(&keys[i]) else {
            proof! { assert(key_name(keys@[i as int]) is None); }
            return None;
        };
        names.push(name.clone());
        i += 1;
    }
    let mut taken = Taken {
        asks: Vec::new(),
        sets: Vec::new(),
        hidden: Vec::new(),
        columns: Vec::new(),
    };
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= aggs@.len(),
            taken.is_of(aggs@, n as nat),
            forall|j: int| 0 <= j < n ==> is_taken(#[trigger] aggs@[j]),
        decreases aggs@.len() - n,
    ))]
    while n < aggs.len() {
        let fits = {
            proof_with! { Ghost(aggs@), Ghost(n as nat) }
            one_more(&aggs[n], &mut taken)
        };
        if !fits {
            proof! { assert(!is_taken(aggs@[n as int])); }
            return None;
        }
        n += 1;
    }
    if taken.hidden.is_empty() {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= taken.asks@.len(),
            are_asks(taken.asks@, asks_to(aggs@, aggs@.len())),
            names@.len() == keys@.len() + i,
            forall|j: int| 0 <= j < keys@.len() ==> Some((#[trigger] names@[j])@) == key_name(keys@[j]),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[keys@.len() + j])@ == asks_to(aggs@, aggs@.len())[j].name,
        decreases taken.asks@.len() - i,
    ))]
    while i < taken.asks.len() {
        names.push(taken.asks[i].0.clone());
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= taken.sets@.len(),
            are_sets(taken.sets@, sets_to(aggs@, aggs@.len())),
            names@.len() == keys@.len() + asks_to(aggs@, aggs@.len()).len() + i,
            forall|j: int| 0 <= j < keys@.len() ==> Some((#[trigger] names@[j])@) == key_name(keys@[j]),
            forall|j: int| 0 <= j < asks_to(aggs@, aggs@.len()).len() ==> (#[trigger] names@[keys@.len() + j])@ == asks_to(aggs@, aggs@.len())[j].name,
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[keys@.len() + asks_to(aggs@, aggs@.len()).len() + j])@ == sets_to(aggs@, aggs@.len())[j].0,
        decreases taken.sets@.len() - i,
    ))]
    while i < taken.sets.len() {
        names.push(taken.sets[i].0.clone());
        i += 1;
    }
    proof! {
        let all = shown_names(keys@, aggs@);
        let said = names@.map_values(|s: String| s@);
        let asks = asks_to(aggs@, aggs@.len());
        assert(said.len() == all.len());
        assert forall|j: int| 0 <= j < all.len() implies said[j] == all[j] by {
            if j < keys@.len() {
                assert(Some(names@[j]@) == key_name(keys@[j]));
            } else if j < keys@.len() + asks.len() {
                assert(names@[keys@.len() + (j - keys@.len())]@ == asks[j - keys@.len()].name);
            } else {
                let k = j - keys@.len() - asks.len();
                assert(names@[keys@.len() + asks.len() + k]@ == sets_to(aggs@, aggs@.len())[k].0);
            }
        }
        assert(said =~= all);
        assert forall|j: int| 0 <= j < keys@.len() implies key_name(#[trigger] keys@[j]) is Some by {
            assert(Some(names@[j]@) == key_name(keys@[j]));
        }
    }
    let apart = are_apart(&names);
    proof! {
        let all = shown_names(keys@, aggs@);
        let said = names@.map_values(|s: String| s@);
        if apart {
            assert forall|j: int| 0 <= j < all.len() implies no_colon(#[trigger] all[j]) by {
                assert(said[j] == names@[j]@);
            }
        } else if forall|j: int| 0 <= j < all.len() ==> no_colon(#[trigger] all[j]) {
            assert forall|j: int| 0 <= j < names@.len() implies no_colon((#[trigger] names@[j])@) by {
                assert(said[j] == all[j]);
            }
        }
    }
    let hidden_apart = {
        proof_with! { Ghost(hidden_to(aggs@, aggs@.len())) }
        stand_apart(&taken.hidden)
    };
    if !apart || !hidden_apart {
        return None;
    }
    Some(taken)
}

/// What one more item has, after what those before it have; whether the walk takes it.
#[verus_spec(r =>
    with Ghost(aggs): Ghost<Seq<Item>>, Ghost(n): Ghost<nat>
    requires
        n < aggs.len(),
        *of == aggs[n as int],
        old(taken).is_of(aggs, n),
    ensures
        r == is_taken(*of),
        r ==> final(taken).is_of(aggs, (n + 1) as nat),
)]
fn one_more<'a>(of: &'a Item, taken: &mut Taken<'a>) -> bool {
    proof_decl! { let ghost (had, m) = (*taken, (n + 1) as nat); }
    if let Some(one) = aggregate_of(of) {
        taken.columns.push((false, taken.asks.len()));
        taken.asks.push(one);
        proof! {
            assert(item_asks(*of).len() == 1 && item_sets(*of).len() == 0);
            assert(hidden_to(aggs, m) =~= hidden_to(aggs, n));
            assert(sets_to(aggs, m) =~= sets_to(aggs, n));
            assert(codes(aggs, n) =~= seq![asks_to(aggs, n).len() as int]);
        }
        return true;
    }
    if let Some(asks) = percentiles_of(of) {
        proof_decl! { let ghost new = asks@; }
        let first = taken.asks.len();
        let count = asks.len();
        put_after(&mut taken.asks, asks);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= count,
                first + count == taken.asks@.len(),
                taken.asks@ == had.asks@ + new,
                taken.sets == had.sets,
                taken.hidden == had.hidden,
                taken.columns@.len() == had.columns@.len() + i,
                forall|j: int| 0 <= j < had.columns@.len() ==> #[trigger] taken.columns@[j] == had.columns@[j],
                forall|j: int| 0 <= j < i ==> #[trigger] taken.columns@[had.columns@.len() + j] == (false, (first + j) as usize),
            decreases count - i,
        ))]
        while i < count {
            taken.columns.push((false, first + i));
            i += 1;
        }
        proof! {
            assert(item_asks(*of).len() == new.len() && item_sets(*of).len() == 0);
            assert(hidden_to(aggs, m) =~= hidden_to(aggs, n));
            assert(sets_to(aggs, m) =~= sets_to(aggs, n));
            let (all, before) = (codes_to(aggs, m), codes_to(aggs, n));
            assert(all =~= before + codes(aggs, n));
            assert forall|j: int| 0 <= j < taken.columns@.len() implies code_of(#[trigger] taken.columns@[j]) == all[j] by {
                if j < before.len() {
                    assert(taken.columns@[j] == had.columns@[j]);
                } else {
                    assert(taken.columns@[had.columns@.len() + (j - before.len())] == (false, (first + (j - before.len())) as usize));
                }
            }
        }
        return true;
    }
    let Some((name, value, calls)) = expression_of(of) else {
        return false;
    };
    proof_decl! { let ghost new = calls@; }
    taken.columns.push((true, taken.sets.len()));
    taken.sets.push((name.clone(), value));
    put_after(&mut taken.hidden, calls);
    proof! {
        assert(item_asks(*of).len() == 0 && item_sets(*of).len() == 1);
        assert(asks_to(aggs, m) =~= asks_to(aggs, n));
        assert(item_calls(*of) == calls_in(*value)->0);
        assert(codes(aggs, n) =~= seq![-1 - sets_to(aggs, n).len()]);
        let all = hidden_to(aggs, m);
        assert forall|j: int| 0 <= j < taken.hidden@.len() implies Some((#[trigger] taken.hidden@[j]).1.said()) == said(all[j]) && taken.hidden@[j].1.call.at.start == start_of(all[j]) by {
            if j < had.hidden@.len() {
                assert(taken.hidden@[j] == had.hidden@[j]);
            } else {
                assert(taken.hidden@[j] == new[j - had.hidden@.len()]);
            }
        }
    }
    true
}

/// The type of the hidden column of a call, of a value of this type: what [`gives_type`] says,
/// of what the group reads where the value is of no known type.
#[verus_spec(r =>
    ensures
        fits_type(which, ty) ==> r == result_type(which, ty),
)]
fn hidden_type(which: Which, ty: Type) -> Type {
    if suits(which, ty) {
        return gives_type(which, ty);
    }
    match which {
        Which::Sum
        | Which::Avg
        | Which::Stdev
        | Which::StdevAll
        | Which::Variance
        | Which::VarianceAll
        | Which::Percentile => gives_type(which, if ty.is_loose() { Type::Real } else { ty }),
        Which::Min | Which::Max => {
            if matches!(ty, Type::Guid) {
                Type::Unknown
            } else {
                ty
            }
        }
        _ => ty,
    }
}

#[verus_verify]
impl Kql<'_> {
    /// Such a `summarize`: a group that is asked every aggregate there is, those within an
    /// expression under a hidden column, and a `map` of its rows that sets each expression and
    /// drops what is hidden.
    #[verus_spec(r =>
        requires
            s.is matches crate::kql::tree::Does::Summarize(some, by) && some@ == aggs@ && by@ == keys@,
            takes_around(keys@, aggs@),
            taken.is_of(aggs@, aggs@.len()),
        ensures
            crate::kql::staged::walks_stage(*old(self), table, *final(self), r, *s),
        decreases *s, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the stage")
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one group and one map, with their proof between"
    )]
    pub(super) fn around_rows(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        taken: Taken<'_>,
        s: &Stage,
    ) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost (gives, hides) = (asks_to(aggs@, aggs@.len()), hidden_to(aggs@, aggs@.len()));
        }
        let Taken {
            asks,
            sets,
            hidden,
            columns: places,
        } = taken;
        let marks = self.s.marks();
        let (first, count) = (asks.len(), hidden.len());
        let mut asks = asks;
        put_after(&mut asks, hidden);
        proof! {
            lemma_all_below(*s, aggs@, aggs@.len());
            assert forall|j: int| 0 <= j < asks@.len() implies less::asks_within((#[trigger] asks@[j]).1.said(), *s) by {
                if j < first {
                    assert(asks@[j].1.said() == gives[j].said);
                } else {
                    assert(Some(asks@[j].1.said()) == said(hides[j - first]));
                }
            }
        }
        let mut row = Row::of(&table);
        proof_decl! { let ghost row0 = row; }
        proof_decl! { let ghost made: Seq<(Term, Type)>; }
        proof_with! { Ghost(*s) => Ghost(made) }
        let (by, columns) = self.keys_walked(&mut row, keys);
        proof_decl! {
            let ghost row1 = row;
            let ghost half = *self;
        }
        // What an aggregate asks is walked apart from the keys.
        let mut row = Row::of(&table);
        proof_decl! { let ghost rowb = row; }
        proof_decl! { let ghost calls: Seq<Made>; }
        proof_with! { Ghost(*s) => Ghost(calls) }
        let walked = self.calls_walked(&mut row, &asks);
        proof_decl! {
            let ghost row2 = row;
            let ghost mid = *self;
            let ghost reads = asks@.map_values(|a: (String, Asks<'_>)| a.1.said());
        }
        if self.is_too_much() || self.s.marks() != marks {
            // Nothing of the module is kept.
            proof! {
                let types = Seq::new(hides.len(), |i: int| Type::Unknown);
                assert(reads =~= asked_of(rounding(keys@, aggs@, types).sums));
                lemma_cut_short(*old(self), was, row0, half, row1, rowb, mid, row2, made, calls, keys@, aggs@, types, *s);
            }
            return table;
        }
        // Each call stands as a column that is named after its place and its type.
        let mut named: Vec<(String, Asks<'_>)> = Vec::new();
        let mut list: Vec<(usize, Type)> = Vec::new();
        let mut gone: Vec<String> = Vec::new();
        proof_decl! {
            let ghost all = asks@;
            let ghost mut types: Seq<Type> = Seq::empty();
        }
        let total = asks.len();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= total,
                total == all.len(),
                total == walked@.len(),
                total == first + count,
                asks@ == all.skip(n as int),
                are_walked(walked@, calls),
                named@.len() == n,
                forall|j: int| 0 <= j < n ==> (#[trigger] named@[j]).1 == all[j].1,
                forall|j: int| 0 <= j < n && j < first ==> (#[trigger] named@[j]).0@ == all[j].0@,
                types.len() == (if n < first { 0 } else { n - first }),
                list@.len() == types.len(),
                gone@.len() == types.len(),
                forall|j: int| 0 <= j < types.len() ==> #[trigger] list@[j] == (all[first + j].1.call.at.start, types[j]),
                forall|j: int| 0 <= j < types.len() ==> (#[trigger] gone@[j])@ == stand_name(types[j], all[first + j].1.call.at.start as nat),
                forall|j: int| 0 <= j < types.len() ==> (#[trigger] named@[first + j]).0@ == stand_name(types[j], all[first + j].1.call.at.start as nat),
                forall|j: int| 0 <= j < types.len() && suits_made(#[trigger] calls[first + j], all[first + j].1.said()) ==> types[j] == made_type(calls[first + j], all[first + j].1.said()),
            decreases total - n,
        ))]
        while n < total {
            let (name, one) = asks.remove(0);
            proof! { assert(asks@ =~= all.skip(n + 1)); }
            if n < first {
                named.push((name, one));
            } else {
                let read = match &walked[n].1 {
                    Some((_, ty)) => *ty,
                    None => Type::Unknown,
                };
                let ty = hidden_type(one.which, read);
                let start = one.call.at.start;
                let name = stand_name_of(ty, start);
                proof! {
                    assert(calls[n as int] == (Made { meets: walked@[n as int].0, value: walked@[n as int].1 }));
                    assert(calls[first + (n - first)] == calls[n as int]);
                    types = types.push(ty);
                }
                list.push((start, ty));
                gone.push(name.clone());
                named.push((name, one));
            }
            n += 1;
        }
        proof_decl! { let ghost g = rounding(keys@, aggs@, types); }
        proof! {
            assert(reads =~= asked_of(g.sums));
            assert(types_made(types, calls, asked_of(g.sums)));
            lemma_is_rounding(keys@, aggs@, types);
            assert forall|j: int| 0 <= j < named@.len() implies (#[trigger] named@[j]).0@ == g.sums.asks[j].name && named@[j].1.said() == g.sums.asks[j].said by {
                assert(reads[j] == all[j].1.said());
                if j >= first {
                    assert(named@[first + (j - first)].0@ == stand_name(types[j - first], all[j].1.call.at.start as nat));
                }
            }
            assert(list@ =~= g.list) by {
                assert forall|j: int| 0 <= j < list@.len() implies #[trigger] list@[j] == g.list[j] by {
                    assert(all[first + j].1.call.at.start == start_of(hides[j]));
                }
            }
            assert(gone@.map_values(|x: String| x@) =~= hidden_names(g)) by {
                assert forall|j: int| 0 <= j < gone@.len() implies (#[trigger] gone@[j])@ == hidden_names(g)[j] by {
                    assert(all[first + j].1.call.at.start == start_of(hides[j]));
                }
            }
        }
        // The expressions, at a row of the group.
        let mut row = Row::of(&table);
        row.stands = Some(list.as_slice());
        proof_decl! {
            let ghost rowg = row;
            let ghost mut terms: Seq<(Term, Type)> = Seq::empty();
            let ghost of = exprs(g);
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut types_set: Vec<Type> = Vec::new();
        let mut i = 0;
        proof! { assert(walks_terms(*self, rowg, *self, row, of.take(0), terms)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                are_sets(sets@, g.sets),
                of == exprs(g),
                forall|j: int| 0 <= j < g.sets.len() ==> less::is_part((#[trigger] g.sets[j]).1, *s),
                set@.len() == i,
                types_set@.len() == i,
                terms.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] set@[j]).0@ == g.sets[j].0 && set@[j].1 == terms[j].0,
                forall|j: int| 0 <= j < i ==> #[trigger] types_set@[j] == terms[j].1,
                walks_terms(mid, rowg, *self, row, of.take(i as int), terms),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            proof_decl! { let ghost (k1, row1, sofar) = (*self, row, terms); }
            proof! {
                assert(*sets@[i as int].1 == g.sets[i as int].1);
                assert(less::is_part(g.sets[i as int].1, *s));
            }
            let (term, ty) = self.term(sets[i].1, &mut row);
            proof! {
                assert(of[i as int] == *sets@[i as int].1);
                lemma_one_more_term(mid, rowg, k1, row1, *self, row, of, i as int, sofar, (term, ty));
                terms = sofar.push((term, ty));
            }
            set.push((sets[i].0.clone(), term));
            types_set.push(ty);
            i += 1;
        }
        proof! { assert(of.take(i as int) =~= of); }
        proof_decl! {
            let ghost rowh = row;
            let ghost (given, put, dropped) = (by@, set@, gone@);
            let ghost node: (Seq<opentide_semantics::json::Json>, Tail);
        }
        proof_with! { Ghost(g.sums), Ghost(made), Ghost(calls) => Ghost(node) }
        let few = self.node_of(table, by, columns, &named, walked);
        proof_decl! { let ghost group = few; }
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                few.columns@.len() >= keys@.len(),
                columns@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] columns@[j]).0@ == few.columns@[j].0@ && columns@[j].1 == few.columns@[j].1,
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let (name, ty) = &few.columns[i];
            columns.push((name.clone(), *ty));
            i += 1;
        }
        let mut i = 0;
        proof_decl! { let ghost code = codes_to(aggs@, aggs@.len()); }
        proof! { lemma_codes(aggs@, aggs@.len()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= places@.len(),
                code == codes_to(aggs@, aggs@.len()),
                are_codes(places@, code),
                first == gives.len(),
                forall|j: int| 0 <= j < code.len() ==> -g.sets.len() <= #[trigger] code[j] < first,
                few.columns@.len() == keys@.len() + first + count,
                are_sets(sets@, g.sets),
                types_set@.len() == sets@.len(),
                columns@.len() == keys@.len() + i,
                forall|j: int| 0 <= j < keys@.len() ==> (#[trigger] columns@[j]).0@ == few.columns@[j].0@ && columns@[j].1 == few.columns@[j].1,
                forall|j: int| 0 <= j < i && code[j] >= 0 ==> (#[trigger] columns@[keys@.len() + j]).0@ == few.columns@[keys@.len() + code[j]].0@ && columns@[keys@.len() + j].1 == few.columns@[keys@.len() + code[j]].1,
                forall|j: int| 0 <= j < i && code[j] < 0 ==> (#[trigger] columns@[keys@.len() + j]).0@ == g.sets[-1 - code[j]].0 && columns@[keys@.len() + j].1 == types_set@[-1 - code[j]],
            decreases places@.len() - i,
        ))]
        while i < places.len() {
            let (is_set, at) = places[i];
            proof! { assert(code_of(places@[i as int]) == code[i as int]); }
            if is_set {
                columns.push((sets[at].0.clone(), types_set[at]));
            } else {
                let (name, ty) = &few.columns[keys.len() + at];
                columns.push((name.clone(), *ty));
            }
            i += 1;
        }
        let gets = few.copies.made(&set);
        let plan = few.plan.replace(set, gone);
        let mut r = Table::new(plan, columns, false);
        r.copies = few.copies;
        r.copies.all_stay(gets);
        proof! {
            if was.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) {
                assert(makes_groups(was, group, g.sums, given, made, calls, node.0, node.1));
                assert forall|i: int| 0 <= i < sum_names(g.sums).len() implies (#[trigger] group.columns@[i]).0@ == sum_names(g.sums)[i] by {
                    assert(known(group.columns@)[i].0 == sum_names(g.sums)[i]);
                }
                lemma_codes(aggs@, aggs@.len());
                assert(is_rounded(group, r, g, put, dropped, terms));
            }
            lemma_walks_around(*old(self), was, row0, half, row1, rowb, mid, row2, given, made, calls, node.0, node.1, group, rowg, *self, rowh, put, dropped, terms, r, keys@, aggs@, types, *s);
        }
        r
    }
}
