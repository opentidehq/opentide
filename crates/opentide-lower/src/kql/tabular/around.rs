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
use super::grouped::{Walk, aggregate_of, key_of, percent_title, title_of};
#[cfg(verus_keep_ghost)]
use super::less;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::around::given::exprs;
#[cfg(verus_keep_ghost)]
use crate::kql::around::percentiles::percentile_said;
#[cfg(verus_keep_ghost)]
use crate::kql::around::rounds::{
    Rounding, hidden_names, is_grouped_row, is_rounded, round_name, shown, title_said,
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
use crate::kql::grouped::is_whole;
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Ask, Made, Tail, aggregate_name, all_differ, all_suit, asked_of, columns_so, fits_type,
    key_name, keys_so, made_type, makes_groups, result_type, said, suits_made, sum_names,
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
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// An expression around aggregates: its name, its value and the calls within it.
type Around<'a> = (&'a String, &'a Expr, Vec<(String, Asks<'a>)>);

/// What the group is asked under each name, which of it an expression reads, with the types, and
/// the names that the last `map` drops.
type Apart<'a> = (Vec<(String, Asks<'a>)>, Vec<(usize, Type)>, Vec<String>);

/// The expressions around aggregates, where each item's column comes from, and how many calls
/// stand before those within an expression.
type Places<'a> = (Vec<(String, &'a Expr)>, Vec<(bool, usize)>, usize);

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
            several_asks(*of) is Some ==> forall|j: int| 0 <= j < call.args@.len() - 1 ==> #[trigger] percentile_said(*call, j) is Some,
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
            around_of(*of) is Some ==> all_hide(lent(found@)),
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
        proof! { assert(taken.asks.len() as int == taken.asks@.len()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= count,
                first + count == taken.asks@.len(),
                first + count <= usize::MAX,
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

verus! {

/// What an aggregate's walk says, as the proof has it.
pub(super) open spec fn made_by(walked: Walk) -> Made {
    Made { meets: walked.0, value: walked.1 }
}

/// Whether what is asked from the `first` on stands under a name of the lowering's own, after its
/// place and its type, and what is asked before under its own.
pub(super) open spec fn stand_so(
    asks: Seq<(String, Asks<'_>)>,
    walked: Seq<Walk>,
    first: int,
    named: Seq<(String, Asks<'_>)>,
    list: Seq<(usize, Type)>,
    gone: Seq<String>,
) -> bool {
    &&& named.len() == asks.len()
    &&& list.len() == asks.len() - first
    &&& gone.len() == list.len()
    &&& forall|j: int| 0 <= j < asks.len() ==> (#[trigger] named[j]).1 == asks[j].1
    &&& forall|j: int| 0 <= j < first ==> (#[trigger] named[j]).0@ == asks[j].0@
    &&& forall|j: int|
        0 <= j < list.len() ==> (#[trigger] list[j]).0 == asks[first + j].1.call.at.start
    &&& forall|j: int|
        0 <= j < list.len() ==> (#[trigger] gone[j])@ == stand_name(list[j].1, list[j].0 as nat)
    &&& forall|j: int|
        0 <= j < list.len() ==> (#[trigger] named[first + j]).0@ == stand_name(
            list[j].1,
            list[j].0 as nat,
        )
    &&& forall|j: int|
        0 <= j < list.len() && suits_made(
            made_by(#[trigger] walked[first + j]),
            asks[first + j].1.said(),
        ) ==> list[j].1 == made_type(made_by(walked[first + j]), asks[first + j].1.said())
}

/// Whether these are the columns of the result: the keys, and for each code an aggregate of the
/// group or an expression.
pub(super) open spec fn are_shown(
    made: Seq<(String, Type)>,
    few: Seq<(String, Type)>,
    keys: int,
    code: Seq<int>,
    sets: Seq<(String, &Expr)>,
    types: Seq<Type>,
) -> bool {
    &&& made.len() == keys + code.len()
    &&& forall|j: int|
        0 <= j < keys ==> (#[trigger] made[j]).0@ == few[j].0@ && made[j].1 == few[j].1
    &&& forall|j: int|
        0 <= j < code.len() ==> if code[j] >= 0 {
            (#[trigger] made[keys + j]).0@ == few[keys + code[j]].0@ && made[keys + j].1 == few[keys
                + code[j]].1
        } else {
            made[keys + j].0@ == sets[-1 - code[j]].0@ && made[keys + j].1 == types[-1 - code[j]]
        }
}

/// So they are those that the meaning has.
proof fn lemma_rounded_columns(
    few: Seq<(Text, Type)>,
    made: Seq<(String, Type)>,
    g: Rounding,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    terms: Seq<(Term, Type)>,
    set_types: Seq<Type>,
    code: Seq<int>,
    first: int,
)
    requires
        g == rounding(keys, aggs, types),
        code == codes_to(aggs, aggs.len()),
        first == asks_to(aggs, aggs.len()).len(),
        sum_names(g.sums).len() == keys.len() + first + g.list.len(),
        few.len() == sum_names(g.sums).len(),
        forall|i: int| 0 <= i < few.len() ==> (#[trigger] few[i]).0 == sum_names(g.sums)[i],
        terms.len() == g.sets.len() && set_types.len() == g.sets.len(),
        forall|j: int| 0 <= j < terms.len() ==> #[trigger] set_types[j] == terms[j].1,
        forall|j: int| 0 <= j < code.len() ==> -g.sets.len() <= #[trigger] code[j] < first,
        made.len() == keys.len() + code.len(),
        forall|j: int|
            0 <= j < keys.len() ==> (#[trigger] made[j]).0@ == few[j].0 && made[j].1 == few[j].1,
        forall|j: int|
            0 <= j < code.len() ==> if code[j] >= 0 {
                (#[trigger] made[keys.len() + j]).0@ == few[keys.len() + code[j]].0
                    && made[keys.len() + j].1 == few[keys.len() + code[j]].1
            } else {
                made[keys.len() + j].0@ == g.sets[-1 - code[j]].0 && made[keys.len() + j].1
                    == set_types[-1 - code[j]]
            },
    ensures
        made.len() == g.from.len(),
        forall|i: int|
            0 <= i < g.from.len() ==> (#[trigger] made[i]).0@ == round_name(g, g.from[i])
                && made[i].1 == if g.from[i] < shown(g) {
                few[g.from[i]].1
            } else {
                terms[g.from[i] - shown(g)].1
            },
{
    let keyed = keys.len() as int;
    assert(shown(g) == keyed + first);
    assert forall|i: int| 0 <= i < g.from.len() implies (#[trigger] made[i]).0@ == round_name(
        g,
        g.from[i],
    ) && made[i].1 == if g.from[i] < shown(g) {
        few[g.from[i]].1
    } else {
        terms[g.from[i] - shown(g)].1
    } by {
        if i < keyed {
            assert(g.from[i] == i);
        } else {
            let j = i - keyed;
            assert(made[keyed + j] == made[i]);
            assert(g.from[i] == place_of(keyed, first)(code[j]));
        }
    }
}

/// So named, they are what the meaning asks of the group.
proof fn lemma_named_so(
    all: Seq<(String, Asks<'_>)>,
    walked: Seq<Walk>,
    calls: Seq<Made>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    g: Rounding,
    named: Seq<(String, Asks<'_>)>,
    list: Seq<(usize, Type)>,
    gone: Seq<String>,
)
    requires
        g == rounding(keys, aggs, types),
        asks_to(aggs, aggs.len()).len() <= all.len(),
        are_asks(all.take(asks_to(aggs, aggs.len()).len() as int), asks_to(aggs, aggs.len())),
        are_calls(all.skip(asks_to(aggs, aggs.len()).len() as int), hidden_to(aggs, aggs.len())),
        are_walked(walked, calls),
        calls.len() == all.len(),
        stand_so(all, walked, asks_to(aggs, aggs.len()).len() as int, named, list, gone),
        types == Seq::new(list.len(), |j: int| list[j].1),
    ensures
        types_made(types, calls, asked_of(g.sums)),
        are_asks(named, g.sums.asks),
        list == g.list,
        gone.map_values(|x: String| x@) == hidden_names(g),
{
    let (gives, hides) = (asks_to(aggs, aggs.len()), hidden_to(aggs, aggs.len()));
    let first = gives.len() as int;
    let (one, two) = (all.take(first), all.skip(first));
    assert(g.sums.asks == gives + hidden_asks(hides, types));
    assert forall|j: int| 0 <= j < all.len() implies (#[trigger] named[j]).0@ == g.sums.asks[j].name
        && named[j].1.said() == g.sums.asks[j].said by {
        if j < first {
            assert(one[j] == all[j]);
        } else {
            let i = j - first;
            assert(two[i] == all[j]);
            assert(named[first + i].0@ == stand_name(list[i].1, list[i].0 as nat));
            assert(g.sums.asks[j] == hidden_asks(hides, types)[i]);
        }
    }
    assert forall|i: int|
        0 <= i < types.len() && suits_made(
            calls[first + i],
            asked_of(g.sums)[first + i],
        ) implies #[trigger] types[i] == made_type(
        calls[first + i],
        asked_of(g.sums)[first + i],
    ) by {
        assert(calls[first + i] == made_by(walked[first + i]));
        assert(named[first + i].1 == all[first + i].1);
    }
    assert forall|i: int| 0 <= i < list.len() implies #[trigger] list[i] == g.list[i] && gone[i]@
        == hidden_names(g)[i] by {
        assert(two[i] == all[first + i]);
    }
    assert(list =~= g.list);
    assert(gone.map_values(|x: String| x@) =~= hidden_names(g));
}

/// What the group and the `map` of its rows are made of.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Ending<'a> {
    pub(super) few: Table,
    pub(super) by: Seq<(String, Term)>,
    pub(super) nodes: Seq<opentide_semantics::json::Json>,
    pub(super) tail: Tail,
    pub(super) rowg: Row<'a>,
    pub(super) rowh: Row<'a>,
    pub(super) set: Seq<(String, Term)>,
    pub(super) gone: Seq<String>,
    pub(super) terms: Seq<(Term, Type)>,
}

/// What they are, where the walk of them began at `mid` and ended at `after`.
pub(super) open spec fn ends(
    mid: Kql,
    from: Table,
    after: Kql,
    to: Table,
    g: Rounding,
    keys: Seq<Item>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    end: Ending,
) -> bool {
    &&& keys_so(end.by, keys, made)
    &&& end.few.columns@.len() == sum_names(g.sums).len()
    &&& is_grouped_row(end.rowg, from, g)
    &&& walks_terms(mid, end.rowg, after, end.rowh, exprs(g), end.terms)
    &&& from.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> {
        &&& makes_groups(from, end.few, g.sums, end.by, made, calls, end.nodes, end.tail)
        &&& is_rounded(end.few, to, g, end.set, end.gone, end.terms)
    }
}

/// Each thing that is asked, also within an expression, is a part of the stage.
proof fn lemma_asks_below(s: Stage, asks: Seq<(String, Asks<'_>)>, aggs: Seq<Item>, first: int)
    requires
        s.is matches crate::kql::tree::Does::Summarize(of, _) && of@ == aggs,
        0 <= first <= asks.len(),
        forall|i: int| 0 <= i < aggs.len() ==> is_taken(#[trigger] aggs[i]),
        are_asks(asks.take(first), asks_to(aggs, aggs.len())),
        are_calls(asks.skip(first), hidden_to(aggs, aggs.len())),
    ensures
        forall|j: int| 0 <= j < asks.len() ==> less::asks_within((#[trigger] asks[j]).1.said(), s),
{
    lemma_all_below(s, aggs, aggs.len());
    let (shows, within) = (asks.take(first), asks.skip(first));
    assert forall|j: int| 0 <= j < asks.len() implies less::asks_within(
        (#[trigger] asks[j]).1.said(),
        s,
    ) by {
        if j < first {
            assert(shows[j] == asks[j]);
            assert(asks[j].1.said() == asks_to(aggs, aggs.len())[j].said);
        } else {
            assert(within[j - first] == asks[j]);
            assert(Some(asks[j].1.said()) == said(hidden_to(aggs, aggs.len())[j - first]));
        }
    }
}

/// So is each expression.
proof fn lemma_sets_below(
    s: Stage,
    sets: Seq<(String, &Expr)>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
)
    requires
        s.is matches crate::kql::tree::Does::Summarize(of, _) && of@ == aggs,
        forall|i: int| 0 <= i < aggs.len() ==> is_taken(#[trigger] aggs[i]),
        are_sets(sets, rounding(keys, aggs, types).sets),
    ensures
        forall|j: int| 0 <= j < sets.len() ==> less::is_part(*(#[trigger] sets[j]).1, s),
{
    lemma_all_below(s, aggs, aggs.len());
    let g = rounding(keys, aggs, types);
    assert forall|j: int| 0 <= j < sets.len() implies less::is_part(*(#[trigger] sets[j]).1, s) by {
        assert(less::is_part(g.sets[j].1, s));
    }
}

/// The `map` is the one that the meaning is shown of.
#[verifier::spinoff_prover]
proof fn lemma_is_rounded(
    was: Table,
    few: Table,
    to: Table,
    g: Rounding,
    by: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    nodes: Seq<opentide_semantics::json::Json>,
    tail: Tail,
    terms: Seq<(Term, Type)>,
    sets: Seq<(String, &Expr)>,
    set_types: Seq<Type>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    code: Seq<int>,
    first: int,
)
    requires
        was.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> makes_groups(
            was,
            few,
            g.sums,
            by,
            made,
            calls,
            nodes,
            tail,
        ),
        few.columns@.len() == sum_names(g.sums).len(),
        takes_around(keys, aggs),
        g == rounding(keys, aggs, types),
        code == codes_to(aggs, aggs.len()),
        first == asks_to(aggs, aggs.len()).len(),
        sum_names(g.sums).len() == keys.len() + first + g.list.len(),
        set.len() == g.sets.len() && terms.len() == g.sets.len() && set_types.len() == g.sets.len(),
        forall|j: int|
            0 <= j < set.len() ==> (#[trigger] set[j]).0@ == g.sets[j].0 && set[j].1 == terms[j].0,
        forall|j: int| 0 <= j < terms.len() ==> #[trigger] set_types[j] == terms[j].1,
        gone.map_values(|x: String| x@) == hidden_names(g),
        is_node(
            to.plan.formal(),
            "map"@,
            seq![("input"@, few.plan.formal()), ("set"@, each_pair(set)), ("drop"@, each(gone))],
        ),
        are_shown(to.columns@, few.columns@, keys.len() as int, code, sets, set_types),
        are_sets(sets, g.sets),
        !to.open,
        to.order@.len() == 0,
        to.split@.len() == 0,
        few.copies.keeps_none() ==> to.copies.keeps_none(),
    ensures
        was.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> is_rounded(
            few,
            to,
            g,
            set,
            gone,
            terms,
        ),
{
    if was.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) {
        lemma_codes(aggs, aggs.len());
        assert(makes_groups(was, few, g.sums, by, made, calls, nodes, tail));
        assert forall|i: int| 0 <= i < sum_names(g.sums).len() implies (#[trigger] known(
            few.columns@,
        )[i]).0 == sum_names(g.sums)[i] by {
            assert(columns_so(few.columns@, g.sums, made, calls));
        }
        lemma_rounded_columns(
            known(few.columns@),
            to.columns@,
            g,
            keys,
            aggs,
            types,
            terms,
            set_types,
            code,
            first,
        );
        assert(is_rounded(few, to, g, set, gone, terms));
    }
}

/// So the walk ends as [`ends`] says: the facts that the walk has, put together away from it.
#[verifier::spinoff_prover]
proof fn lemma_ends(
    mid: Kql,
    after: Kql,
    rowg: Row,
    rowh: Row,
    was: Table,
    few: Table,
    to: Table,
    g: Rounding,
    by: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    nodes: Seq<opentide_semantics::json::Json>,
    tail: Tail,
    terms: Seq<(Term, Type)>,
    sets: Seq<(String, &Expr)>,
    set_types: Seq<Type>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    code: Seq<int>,
    first: int,
)
    requires
        was.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> makes_groups(
            was,
            few,
            g.sums,
            by,
            made,
            calls,
            nodes,
            tail,
        ),
        few.columns@.len() == sum_names(g.sums).len(),
        takes_around(keys, aggs),
        g == rounding(keys, aggs, types),
        code == codes_to(aggs, aggs.len()),
        first == asks_to(aggs, aggs.len()).len(),
        sum_names(g.sums).len() == keys.len() + first + g.list.len(),
        set.len() == g.sets.len() && terms.len() == g.sets.len() && set_types.len() == g.sets.len(),
        forall|j: int|
            0 <= j < set.len() ==> (#[trigger] set[j]).0@ == g.sets[j].0 && set[j].1 == terms[j].0,
        forall|j: int| 0 <= j < terms.len() ==> #[trigger] set_types[j] == terms[j].1,
        gone.map_values(|x: String| x@) == hidden_names(g),
        is_node(
            to.plan.formal(),
            "map"@,
            seq![("input"@, few.plan.formal()), ("set"@, each_pair(set)), ("drop"@, each(gone))],
        ),
        are_shown(to.columns@, few.columns@, keys.len() as int, code, sets, set_types),
        are_sets(sets, g.sets),
        !to.open,
        to.order@.len() == 0,
        to.split@.len() == 0,
        few.copies.keeps_none() ==> to.copies.keeps_none(),
        keys_so(by, keys, made),
        is_grouped_row(rowg, was, g),
        walks_terms(mid, rowg, after, rowh, exprs(g), terms),
    ensures
        ends(
            mid,
            was,
            after,
            to,
            g,
            keys,
            made,
            calls,
            Ending { few, by, nodes, tail, rowg, rowh, set, gone, terms },
        ),
{
    hide(makes_groups);
    hide(is_rounded);
    hide(walks_terms);
    hide(keys_so);
    hide(are_shown);
    lemma_is_rounded(
        was,
        few,
        to,
        g,
        by,
        set,
        gone,
        made,
        calls,
        nodes,
        tail,
        terms,
        sets,
        set_types,
        keys,
        aggs,
        types,
        code,
        first,
    );
}

} // verus!

/// What is asked, each call within an expression as a column that is named after its place and
/// its type; those places and types; and those names.
#[verus_verify]
#[verus_spec(r =>
    requires
        first <= asks@.len(),
        asks@.len() == walked@.len(),
    ensures
        stand_so(asks@, walked@, first as int, r.0@, r.1@, r.2@),
)]
fn named_apart<'a>(asks: Vec<(String, Asks<'a>)>, walked: &[Walk], first: usize) -> Apart<'a> {
    let mut named: Vec<(String, Asks<'a>)> = Vec::new();
    let mut list: Vec<(usize, Type)> = Vec::new();
    let mut gone: Vec<String> = Vec::new();
    proof_decl! { let ghost all = asks@; }
    let mut asks = asks;
    let total = asks.len();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= total,
            first <= total,
            total == all.len(),
            total == walked@.len(),
            asks@ == all.skip(n as int),
            n <= first ==> stand_so(all.take(n as int), walked@, n as int, named@, list@, gone@),
            n >= first ==> stand_so(all.take(n as int), walked@, first as int, named@, list@, gone@),
        decreases total - n,
    ))]
    while n < total {
        let (name, one) = asks.remove(0);
        proof_decl! { let ghost (had, sofar) = (named@, all.take(n as int)); }
        proof! {
            assert(asks@ =~= all.skip(n + 1));
            assert(all.take(n + 1) =~= sofar.push(all[n as int]));
        }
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
            list.push((start, ty));
            gone.push(name.clone());
            named.push((name, one));
            proof! {
                let m = n - first;
                assert(walked@[first + m] == walked@[n as int]);
                assert(sofar.push(all[n as int])[first + m] == all[n as int]);
            }
        }
        proof! {
            assert forall|j: int| 0 <= j < n implies #[trigger] named@[j] == had[j] by {}
        }
        n += 1;
    }
    proof! { assert(all.take(total as int) =~= all); }
    (named, list, gone)
}

/// What is asked as [`named_apart`] names it, which is what the meaning asks of the group.
#[verus_verify]
#[verus_spec(r =>
    with
        Ghost(calls): Ghost<Seq<Made>>,
        Ghost(keys): Ghost<Seq<Item>>,
        Ghost(aggs): Ghost<Seq<Item>>,
            -> types: Ghost<Seq<Type>>
    requires
        first == asks_to(aggs, aggs.len()).len(),
        first <= asks@.len(),
        are_asks(asks@.take(first as int), asks_to(aggs, aggs.len())),
        are_calls(asks@.skip(first as int), hidden_to(aggs, aggs.len())),
        are_walked(walked@, calls),
        calls.len() == asks@.len(),
    ensures
        ({
            let g = rounding(keys, aggs, types@);
            &&& types@.len() == hidden_to(aggs, aggs.len()).len()
            &&& types_made(types@, calls, asked_of(g.sums))
            &&& are_asks(r.0@, g.sums.asks)
            &&& r.1@ == g.list
            &&& r.2@.map_values(|x: String| x@) == hidden_names(g)
            &&& asks@.map_values(|a: (String, Asks<'_>)| a.1.said()) == asked_of(g.sums)
        }),
)]
fn named_so<'a>(asks: Vec<(String, Asks<'a>)>, walked: &[Walk], first: usize) -> Apart<'a> {
    proof_decl! { let ghost all = asks@; }
    let (named, list, gone) = named_apart(asks, walked, first);
    proof_decl! {
        let ghost types = Seq::new(list@.len(), |j: int| list@[j].1);
        let ghost g = rounding(keys, aggs, types);
    }
    proof! {
        assert(all.skip(first as int).len() == hidden_to(aggs, aggs.len()).len());
        lemma_named_so(all, walked@, calls, keys, aggs, types, g, named@, list@, gone@);
        let reads = all.map_values(|a: (String, Asks<'_>)| a.1.said());
        assert(reads =~= asked_of(g.sums)) by {
            assert forall|j: int| 0 <= j < reads.len() implies #[trigger] reads[j] == asked_of(g.sums)[j] by {
                assert(named@[j].1 == all[j].1);
            }
        }
    }
    proof_with! { |= Ghost(types) }
    (named, list, gone)
}

/// The rows of the group with the expressions set, and without what is hidden.
#[verus_verify]
#[verus_spec(r =>
    ensures
        is_node(r.plan.formal(), "map"@, seq![("input"@, few.plan.formal()), ("set"@, each_pair(set@)), ("drop"@, each(gone@))]),
        r.columns@ == columns@,
        !r.open,
        r.order@.len() == 0,
        r.split@.len() == 0,
        few.copies.keeps_none() ==> r.copies.keeps_none(),
)]
fn rounded(few: Table, set: Vec<(String, Term)>, gone: Vec<String>, columns: Columns) -> Table {
    let gets = few.copies.made(&set);
    let plan = few.plan.replace(set, gone);
    let mut r = Table::new(plan, columns, false);
    r.copies = few.copies;
    r.copies.all_stay(gets);
    r
}

/// The columns of the result, by what each place of the walk stands for.
#[verus_verify]
#[verus_spec(r =>
    with
        Ghost(code): Ghost<Seq<int>>,
    requires
        are_codes(places@, code),
        keys + first <= few@.len(),
        sets@.len() == types@.len(),
        forall|j: int| 0 <= j < code.len() ==> -sets@.len() <= #[trigger] code[j] < first,
    ensures
        are_shown(r@, few@, keys as int, code, sets@, types@),
)]
fn columns_shown(
    few: &[(String, Type)],
    keys: usize,
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads it")
    )]
    first: usize,
    places: &[(bool, usize)],
    sets: &[(String, &Expr)],
    types: &[Type],
) -> Columns {
    let mut columns: Columns = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys <= few@.len(),
            columns@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] columns@[j]).0@ == few@[j].0@ && columns@[j].1 == few@[j].1,
        decreases keys - i,
    ))]
    while i < keys {
        let (name, ty) = &few[i];
        columns.push((name.clone(), *ty));
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= places@.len(),
            are_codes(places@, code),
            keys + first <= few@.len(),
            sets@.len() == types@.len(),
            forall|j: int| 0 <= j < code.len() ==> -sets@.len() <= #[trigger] code[j] < first,
            are_shown(columns@, few@, keys as int, code.take(i as int), sets@, types@),
        decreases places@.len() - i,
    ))]
    while i < places.len() {
        let (is_set, at) = places[i];
        proof_decl! { let ghost had = columns@; }
        proof! {
            assert(code_of(places@[i as int]) == code[i as int]);
            vstd::slice::axiom_spec_len(few);
            assert(few.len() as int == few@.len());
        }
        if is_set {
            columns.push((sets[at].0.clone(), types[at]));
        } else {
            let (name, ty) = &few[keys + at];
            columns.push((name.clone(), *ty));
        }
        proof! {
            let (less, more) = (code.take(i as int), code.take(i + 1));
            assert forall|j: int| 0 <= j < keys + i implies #[trigger] columns@[j] == had[j] by {}
            assert forall|j: int| 0 <= j < i implies #[trigger] more[j] == less[j] by {}
            assert(more[i as int] == code[i as int]);
        }
        i += 1;
    }
    proof! { assert(code.take(i as int) =~= code); }
    columns
}

#[verus_verify]
impl Kql<'_> {
    /// The expressions, each as a term under its name, and the types of them.
    #[verus_spec(r =>
        with Ghost(s): Ghost<Stage>, Ghost(of): Ghost<Seq<Expr>> -> terms: Ghost<Seq<(Term, Type)>>
        requires
            forall|j: int| 0 <= j < sets@.len() ==> less::is_part(*(#[trigger] sets@[j]).1, s),
            of.len() == sets@.len(),
            forall|j: int| 0 <= j < of.len() ==> #[trigger] of[j] == *sets@[j].1,
        ensures
            walks_terms(*old(self), *old(row), *final(self), *final(row), of, terms@),
            r.0@.len() == sets@.len() && r.1@.len() == sets@.len() && terms@.len() == sets@.len(),
            forall|j: int| 0 <= j < sets@.len() ==> (#[trigger] r.0@[j]).0@ == sets@[j].0@ && r.0@[j].1 == terms@[j].0,
            forall|j: int| 0 <= j < sets@.len() ==> #[trigger] r.1@[j] == terms@[j].1,
        decreases s, 4nat,
    )]
    pub(super) fn sets_walked(
        &mut self,
        row: &mut Row<'_>,
        sets: &[(String, &Expr)],
    ) -> (Vec<(String, Term)>, Vec<Type>) {
        proof_decl! {
            let ghost mut terms: Seq<(Term, Type)> = Seq::empty();
            let ghost (mid, rowg) = (*self, *row);
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut types: Vec<Type> = Vec::new();
        let mut i = 0;
        proof! { assert(walks_terms(mid, rowg, *self, *row, of.take(0), terms)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                of.len() == sets@.len(),
                forall|j: int| 0 <= j < of.len() ==> #[trigger] of[j] == *sets@[j].1,
                forall|j: int| 0 <= j < sets@.len() ==> less::is_part(*(#[trigger] sets@[j]).1, s),
                set@.len() == i,
                types@.len() == i,
                terms.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] set@[j]).0@ == sets@[j].0@ && set@[j].1 == terms[j].0,
                forall|j: int| 0 <= j < i ==> #[trigger] types@[j] == terms[j].1,
                walks_terms(mid, rowg, *self, *row, of.take(i as int), terms),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            proof_decl! { let ghost (k1, row1, sofar) = (*self, *row, terms); }
            let (term, ty) = self.term(sets[i].1, row);
            proof! {
                assert(of[i as int] == *sets@[i as int].1);
                lemma_one_more_term(mid, rowg, k1, row1, *self, *row, of, i as int, sofar, (term, ty));
                terms = sofar.push((term, ty));
            }
            set.push((sets[i].0.clone(), term));
            types.push(ty);
            i += 1;
        }
        proof! { assert(of.take(i as int) =~= of); }
        proof_with! { |= Ghost(terms) }
        (set, types)
    }

    /// The group, and the `map` of its rows that sets each expression and drops what is hidden.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<Stage>,
            Ghost(keys): Ghost<Seq<Item>>,
            Ghost(aggs): Ghost<Seq<Item>>,
            Ghost(types): Ghost<Seq<Type>>,
            Ghost(made): Ghost<Seq<(Term, Type)>>,
            Ghost(calls): Ghost<Seq<Made>>,
                -> end: Ghost<Ending<'_>>
        requires
            s.is matches crate::kql::tree::Does::Summarize(some, _) && some@ == aggs,
            takes_around(keys, aggs),
            types.len() == hidden_to(aggs, aggs.len()).len(),
            are_asks(asked.0@, rounding(keys, aggs, types).sums.asks),
            asked.1@ == rounding(keys, aggs, types).list,
            asked.2@.map_values(|x: String| x@) == hidden_names(rounding(keys, aggs, types)),
            are_sets(places.0@, sets_to(aggs, aggs.len())),
            are_codes(places.1@, codes_to(aggs, aggs.len())),
            places.2 == asks_to(aggs, aggs.len()).len(),
            by@.len() == keys.len() && columns@.len() == keys.len() && made.len() == keys.len(),
            forall|j: int| 0 <= j < keys.len() ==> Some((#[trigger] by@[j]).0@) == key_name(keys[j]) && by@[j].1 == made[j].0,
            forall|j: int| 0 <= j < keys.len() ==> Some((#[trigger] columns@[j]).0@) == key_name(keys[j]) && columns@[j].1 == made[j].1,
            are_walked(walked@, calls),
            calls.len() == asked.0@.len(),
            forall|j: int| 0 <= j < calls.len() ==> is_whole(#[trigger] calls[j], asked_of(rounding(keys, aggs, types).sums)[j]),
        ensures
            ends(*old(self), table, *final(self), r, rounding(keys, aggs, types), keys, made, calls, end@),
        decreases s, 4nat,
    )]
    fn rounds_made(
        &mut self,
        table: Table,
        by: Vec<(String, Term)>,
        columns: Columns,
        asked: Apart<'_>,
        walked: Vec<Walk>,
        places: Places<'_>,
    ) -> Table {
        let ((named, list, gone), (sets, places, first)) = (asked, places);
        let keyed = by.len();
        proof_decl! {
            let ghost was = table;
            let ghost g = rounding(keys, aggs, types);
        }
        proof_decl! { let ghost mid = *self; }
        proof! { lemma_is_rounding(keys, aggs, types); }
        // The expressions, at a row of the group.
        let mut row = Row::of(&table);
        row.stands = Some(list.as_slice());
        proof_decl! {
            let ghost rowg = row;
            let ghost of = exprs(g);
        }
        proof_decl! { let ghost terms: Seq<(Term, Type)>; }
        proof! {
            lemma_sets_below(s, sets@, keys, aggs, types);
        }
        proof_with! { Ghost(s), Ghost(of) => Ghost(terms) }
        let (set, types_set) = self.sets_walked(&mut row, &sets);
        proof_decl! {
            let ghost rowh = row;
            let ghost (given, put, dropped) = (by@, set@, gone@);
            let ghost node: (Seq<opentide_semantics::json::Json>, Tail);
        }
        proof_with! { Ghost(g.sums), Ghost(made), Ghost(calls) => Ghost(node) }
        let few = self.node_of(table, by, columns, &named, walked);
        proof_decl! { let ghost group = few; }
        proof_decl! { let ghost code = codes_to(aggs, aggs.len()); }
        proof! { lemma_codes(aggs, aggs.len()); }
        let columns = {
            proof_with! { Ghost(code) }
            columns_shown(&few.columns, keyed, first, &places, &sets, &types_set)
        };
        let r = rounded(few, set, gone, columns);
        proof! {
            lemma_ends(mid, *self, rowg, rowh, was, group, r, g, given, put, dropped, made, calls, node.0, node.1, terms, sets@, types_set@, keys, aggs, types, code, first as int);
            assert(rowg.stands matches Some(l) && l@ == g.list);
        }
        proof_decl! {
            let ghost end = Ending { few: group, by: given, nodes: node.0, tail: node.1, rowg, rowh, set: put, gone: dropped, terms };
        }
        proof_with! { |= Ghost(end) }
        r
    }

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
            let ghost (shows, within) = (taken.asks@, taken.hidden@);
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
            lemma_asks_below(*s, asks@, aggs@, first as int);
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
        proof! {
            assert(asks@.take(first as int) =~= shows);
            assert(asks@.skip(first as int) =~= within);
        }
        proof_decl! { let ghost types: Seq<Type>; }
        proof_with! { Ghost(calls), Ghost(keys@), Ghost(aggs@) => Ghost(types) }
        let (named, list, gone) = named_so(asks, &walked, first);
        proof_decl! { let ghost g = rounding(keys@, aggs@, types); }
        proof! { lemma_is_rounding(keys@, aggs@, types); }
        proof_decl! { let ghost end: Ending; }
        proof! { assert(reads =~= asked_of(g.sums)); }
        proof_with! { Ghost(*s), Ghost(keys@), Ghost(aggs@), Ghost(types), Ghost(made), Ghost(calls) => Ghost(end) }
        let r = self.rounds_made(
            table,
            by,
            columns,
            (named, list, gone),
            walked,
            (sets, places, first),
        );
        proof! {
            lemma_walks_around(*old(self), was, row0, half, row1, rowb, mid, row2, end.by, made, calls, end.nodes, end.tail, end.few, end.rowg, *self, end.rowh, end.set, end.gone, end.terms, r, keys@, aggs@, types, *s);
        }
        r
    }
}
