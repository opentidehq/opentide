//! Which `summarize` with expressions around its aggregates the lowering takes (#5243), and
//! how it puts one together: what the group is asked under a column of the query, the
//! expressions, and the calls within them, which stand as hidden columns.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::extended::item_value;
use super::super::grouped::{
    Ask, Summing, aggregate_name, all_differ, is_asked, key_name, lemma_said_asked, said, sum_names,
};
use super::super::meaning::tables::grouped::{gives_several, is_aggregate, is_bare, percent_name};
use super::super::meaning::tables::rows::number_text;
use super::super::meaning::{own_function, shown as titled};
use super::super::stands::{stand_name, type_number};
use super::super::tabular::asks::Which;
use super::super::tabular::less::{
    are_items_of, asks_within, is_part as is_below, lemma_argument_less, lemma_asks_less,
    lemma_item_less,
};
use super::super::tree::{Argument, Call, Expr, Gives, Item, Of, Says, Sign, Stage, Stands};
use super::super::types::Type;
use super::percentiles::percentile_said;
use super::rounds::*;

verus! {

// ------------------------------------------------------------------ the calls in an expression
/// The call that an expression is, if it is one.
pub(in crate::kql) open spec fn call_of(e: Expr) -> Option<Call> {
    match e.says {
        Says::Call(c) => Some(c),
        _ => None,
    }
}

/// The arguments of a call that has values alone.
pub(in crate::kql) open spec fn arguments_of(c: Call) -> Option<Seq<Expr>> {
    if forall|i: int| 0 <= i < c.args@.len() ==> (#[trigger] c.args@[i]) is Of {
        Some(
            c.args@.map_values(
                |a: Argument|
                    match a {
                        Argument::Of(x) => x,
                        _ => arbitrary(),
                    },
            ),
        )
    } else {
        None
    }
}

/// What an expression is made of, where the walk of such a `summarize` looks into it. A name
/// of a column is not: Kusto refuses it outside an aggregate.
pub(in crate::kql) open spec fn parts_of(e: Expr) -> Option<Seq<Expr>> {
    match e.says {
        Says::All(each) => Some(each@),
        Says::Any(each) => Some(each@),
        Says::Not(c) => arguments_of(c),
        Says::Compare(_, a, b) => Some(seq![*a, *b]),
        Says::Between(_, a, b, c) => Some(seq![*a, *b, *c]),
        Says::Chain(first, rest) => Some(
            seq![*first] + rest@.map_values(|one: (Sign, Expr)| one.1),
        ),
        Says::Minus(a) => Some(seq![*a]),
        Says::Plus(a) => Some(seq![*a]),
        Says::Call(c) => if own_function(c) is Some {
            None
        } else {
            arguments_of(c)
        },
        Says::Name(n) => match n.stands {
            Stands::Let(one) => if one.of is Value {
                Some(Seq::empty())
            } else {
                None
            },
            _ => None,
        },
        Says::Literal(_) => Some(Seq::empty()),
        Says::Dynamic(_) => Some(Seq::empty()),
        Says::Scalar(_) => Some(Seq::empty()),
        _ => None,
    }
}

/// One list after another, where there are both.
pub(in crate::kql) open spec fn both(a: Option<Seq<Expr>>, b: Option<Seq<Expr>>) -> Option<
    Seq<Expr>,
> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a + b),
        _ => None,
    }
}

/// The aggregates' calls in an expression, as they are written.
pub(in crate::kql) open spec fn calls_in(e: Expr) -> Option<Seq<Expr>>
    decreases e, 1nat, 0nat,
{
    if is_bare(e) {
        Some(seq![e])
    } else {
        match parts_of(e) {
            Some(parts) => calls_to(e, parts.len()),
            None => None,
        }
    }
}

/// Those in the first `n` of its parts.
pub(in crate::kql) open spec fn calls_to(e: Expr, n: nat) -> Option<Seq<Expr>>
    decreases e, 0nat, n,
{
    if n == 0 {
        Some(Seq::empty())
    } else {
        match parts_of(e) {
            Some(parts) => if n <= parts.len() && is_below(parts[n - 1], e) {
                both(calls_to(e, (n - 1) as nat), calls_in(parts[n - 1]))
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether a call stands as a hidden column: an aggregate that is covered and gives no list. A
/// list of one would be read as its element.
pub(in crate::kql) open spec fn hides(e: Expr) -> bool {
    said(e) matches Some(s) && !(s.which is List) && !(s.which is Set)
}

pub(in crate::kql) open spec fn all_hide(calls: Seq<Expr>) -> bool {
    forall|i: int| 0 <= i < calls.len() ==> hides(#[trigger] calls[i])
}

// ------------------------------------------------------------------ one item
/// The columns of an unnamed `percentiles`, each asked alone.
pub(in crate::kql) open spec fn several_asks(it: Item) -> Option<Seq<Ask>> {
    match it.gives {
        Gives::Unnamed(e) => match e.says {
            Says::Call(c) => if own_function(c) is None && c.name@ == "percentiles"@
                && c.args@.len() >= 2 && title_said(c) is Some && (forall|i: int|
                0 <= i < c.args@.len() - 1 ==> #[trigger] percentile_said(c, i) is Some) {
                Some(
                    Seq::new(
                        (c.args@.len() - 1) as nat,
                        |i: int|
                            Ask {
                                name: "percentile_"@ + titled(title_said(c)->0) + "_"@
                                    + percent_name(c, i + 1),
                                said: percentile_said(c, i)->0,
                            },
                    ),
                )
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// An expression around aggregates, under the name that the query gives it.
pub(in crate::kql) open spec fn around_of(it: Item) -> Option<(Text, Expr)> {
    match it.gives {
        Gives::Named(name, Some(e)) => if !is_bare(e) && !gives_several(e) && (calls_in(
            e,
        ) matches Some(calls) && all_hide(calls)) {
            Some((name@, e))
        } else {
            None
        },
        _ => None,
    }
}

/// What an item asks of the group under columns of the query.
pub(in crate::kql) open spec fn item_asks(it: Item) -> Seq<Ask> {
    if aggregate_name(it) is Some {
        seq![Ask { name: aggregate_name(it)->0, said: said(item_value(it))->0 }]
    } else if several_asks(it) is Some {
        several_asks(it)->0
    } else {
        Seq::empty()
    }
}

/// The expression that an item is, if it is one.
pub(in crate::kql) open spec fn item_sets(it: Item) -> Seq<(Text, Expr)> {
    if aggregate_name(it) is None && several_asks(it) is None && around_of(it) is Some {
        seq![around_of(it)->0]
    } else {
        Seq::empty()
    }
}

/// The calls in it.
pub(in crate::kql) open spec fn item_calls(it: Item) -> Seq<Expr> {
    if item_sets(it).len() > 0 {
        calls_in(item_value(it))->0
    } else {
        Seq::empty()
    }
}

/// Whether the walk takes an item.
pub(in crate::kql) open spec fn is_taken(it: Item) -> bool {
    aggregate_name(it) is Some || several_asks(it) is Some || around_of(it) is Some
}

// ------------------------------------------------------------------ all of them
pub(in crate::kql) open spec fn asks_to(aggs: Seq<Item>, n: nat) -> Seq<Ask>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        asks_to(aggs, (n - 1) as nat) + item_asks(aggs[n - 1])
    }
}

pub(in crate::kql) open spec fn sets_to(aggs: Seq<Item>, n: nat) -> Seq<(Text, Expr)>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        sets_to(aggs, (n - 1) as nat) + item_sets(aggs[n - 1])
    }
}

pub(in crate::kql) open spec fn hidden_to(aggs: Seq<Item>, n: nat) -> Seq<Expr>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        hidden_to(aggs, (n - 1) as nat) + item_calls(aggs[n - 1])
    }
}

/// Where the columns of an item are: the number among what is asked, or below 0 that among the
/// expressions, from -1 down.
pub(in crate::kql) open spec fn codes(aggs: Seq<Item>, n: nat) -> Seq<int> {
    let it = aggs[n as int];
    if item_sets(it).len() > 0 {
        seq![-1 - sets_to(aggs, n).len()]
    } else {
        Seq::new(item_asks(it).len(), |i: int| asks_to(aggs, n).len() + i)
    }
}

/// Those of the first `n` items.
pub(in crate::kql) open spec fn codes_to(aggs: Seq<Item>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        codes_to(aggs, (n - 1) as nat) + codes(aggs, (n - 1) as nat)
    }
}

/// Whether a name is one that the query may give a column beside hidden ones: those have a `:`.
pub(in crate::kql) open spec fn no_colon(name: Text) -> bool {
    !name.contains(':')
}

/// The names of the columns, those of the expressions last.
pub(in crate::kql) open spec fn shown_names(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Text> {
    keys.map_values(|it: Item| key_name(it)->0) + asks_to(aggs, aggs.len()).map_values(
        |a: Ask| a.name,
    ) + sets_to(aggs, aggs.len()).map_values(|s: (Text, Expr)| s.0)
}

/// Where the call of an aggregate is written.
pub(in crate::kql) open spec fn start_of(e: Expr) -> usize {
    match e.says {
        Says::Call(c) => c.at.start,
        _ => 0,
    }
}

/// Whether the lowering walks a `summarize` with these keys and items so.
pub(in crate::kql) open spec fn takes_around(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    let calls = hidden_to(aggs, aggs.len());
    &&& forall|i: int| 0 <= i < keys.len() ==> key_name(#[trigger] keys[i]) is Some
    &&& forall|i: int| 0 <= i < aggs.len() ==> is_taken(#[trigger] aggs[i])
    &&& calls.len() > 0
    &&& all_differ(shown_names(keys, aggs))
    &&& forall|i: int|
        0 <= i < shown_names(keys, aggs).len() ==> no_colon(#[trigger] shown_names(keys, aggs)[i])
    &&& forall|i: int, j: int|
        0 <= i < j < calls.len() ==> start_of(#[trigger] calls[i]) != start_of(#[trigger] calls[j])
}

// ------------------------------------------------------------------ put together
/// The hidden columns' names and what each asks, where the calls have these types.
pub(in crate::kql) open spec fn hidden_asks(calls: Seq<Expr>, types: Seq<Type>) -> Seq<Ask> {
    Seq::new(
        calls.len(),
        |i: int|
            Ask { name: stand_name(types[i], start_of(calls[i]) as nat), said: said(calls[i])->0 },
    )
}

/// What such a `summarize` is made of.
pub(in crate::kql) open spec fn rounding(
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
) -> Rounding {
    let asks = asks_to(aggs, aggs.len());
    let calls = hidden_to(aggs, aggs.len());
    Rounding {
        sums: Summing { keys, asks: asks + hidden_asks(calls, types) },
        list: Seq::new(calls.len(), |i: int| (start_of(calls[i]), types[i])),
        sets: sets_to(aggs, aggs.len()),
        from: Seq::new(keys.len(), |i: int| i) + codes_to(aggs, aggs.len()).map_values(
            place_of(keys.len() as int, asks.len() as int),
        ),
    }
}

/// The place of a column of the result by its code.
pub(in crate::kql) open spec fn place_of(keys: int, asks: int) -> spec_fn(int) -> int {
    |c: int|
        if c >= 0 {
            keys + c
        } else {
            keys + asks + (-1 - c)
        }
}

pub(in crate::kql) open spec fn rounding_parts(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Seq<int>> {
    Seq::new(
        aggs.len(),
        |k: int|
            codes(aggs, k as nat).map_values(
                place_of(keys.len() as int, asks_to(aggs, aggs.len()).len() as int),
            ),
    )
}

// ------------------------------------------------------------------ it is what the stage asks
/// The name of a hidden column has a `:`.
proof fn lemma_stand_has_colon(ty: Type, start: nat)
    ensures
        !no_colon(stand_name(ty, start)),
{
    reveal_strlit("agg");
    reveal_strlit("::");
    let name = stand_name(ty, start);
    assert(name[3] == ':');
}

/// The codes of the first items are each another, and of what those have.
pub(in crate::kql) proof fn lemma_codes(aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
        forall|i: int| 0 <= i < n ==> is_taken(#[trigger] aggs[i]),
    ensures
        codes_to(aggs, n).len() == asks_to(aggs, n).len() + sets_to(aggs, n).len(),
        forall|i: int|
            0 <= i < codes_to(aggs, n).len() ==> -sets_to(aggs, n).len() <= #[trigger] codes_to(
                aggs,
                n,
            )[i] < asks_to(aggs, n).len(),
        forall|i: int, j: int|
            0 <= i < j < codes_to(aggs, n).len() ==> #[trigger] codes_to(aggs, n)[i]
                != #[trigger] codes_to(aggs, n)[j],
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_codes(aggs, m);
        let (had, more) = (codes_to(aggs, m), codes(aggs, m));
        assert(is_taken(aggs[m as int]));
        assert(codes_to(aggs, n) == had + more);
        assert forall|i: int| 0 <= i < codes_to(aggs, n).len() implies -sets_to(aggs, n).len()
            <= #[trigger] codes_to(aggs, n)[i] < asks_to(aggs, n).len() by {
            if i < had.len() {
                assert(codes_to(aggs, n)[i] == had[i]);
            } else {
                assert(codes_to(aggs, n)[i] == more[i - had.len()]);
            }
        }
        assert forall|i: int, j: int|
            0 <= i < j < codes_to(aggs, n).len() implies #[trigger] codes_to(aggs, n)[i]
            != #[trigger] codes_to(aggs, n)[j] by {
            if j < had.len() {
                assert(had[i] != had[j]);
            } else if i < had.len() {
                assert(codes_to(aggs, n)[j] == more[j - had.len()]);
                assert(codes_to(aggs, n)[i] == had[i]);
            } else {
                assert(codes_to(aggs, n)[j] == more[j - had.len()]);
                assert(codes_to(aggs, n)[i] == more[i - had.len()]);
            }
        }
    }
}

/// What the first items have stays in its place with the later ones.
proof fn lemma_first(aggs: Seq<Item>, k: nat, n: nat)
    requires
        k <= n <= aggs.len(),
    ensures
        asks_to(aggs, k).is_prefix_of(asks_to(aggs, n)),
        sets_to(aggs, k).is_prefix_of(sets_to(aggs, n)),
    decreases n,
{
    if k < n {
        lemma_first(aggs, k, (n - 1) as nat);
        assert(asks_to(aggs, k) =~= asks_to(aggs, n).take(asks_to(aggs, k).len() as int));
        assert(sets_to(aggs, k) =~= sets_to(aggs, n).take(sets_to(aggs, k).len() as int));
    }
}

/// The codes of all are those of each, one after another.
proof fn lemma_codes_flat(aggs: Seq<Item>, f: spec_fn(int) -> int, n: nat)
    requires
        n <= aggs.len(),
    ensures
        Seq::new(n, |k: int| codes(aggs, k as nat).map_values(f)).flatten() == codes_to(
            aggs,
            n,
        ).map_values(f),
    decreases n,
{
    let all = Seq::new(n, |k: int| codes(aggs, k as nat).map_values(f));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_codes_flat(aggs, f, m);
        let had = Seq::new(m, |k: int| codes(aggs, k as nat).map_values(f));
        assert(all =~= had.push(codes(aggs, m).map_values(f)));
        had.lemma_flatten_push(codes(aggs, m).map_values(f));
        assert(codes_to(aggs, n).map_values(f) =~= codes_to(aggs, m).map_values(f) + codes(
            aggs,
            m,
        ).map_values(f));
    } else {
        assert(all =~= Seq::empty());
        assert(codes_to(aggs, n).map_values(f) =~= Seq::empty());
    }
}

/// What is asked is one of those that are covered.
proof fn lemma_all_asked(aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
    ensures
        forall|i: int|
            0 <= i < asks_to(aggs, n).len() ==> is_asked((#[trigger] asks_to(aggs, n)[i]).said),
        all_hide(hidden_to(aggs, n)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_all_asked(aggs, m);
        let it = aggs[m as int];
        let (had, more) = (asks_to(aggs, m), item_asks(it));
        assert forall|i: int| 0 <= i < asks_to(aggs, n).len() implies is_asked(
            (#[trigger] asks_to(aggs, n)[i]).said,
        ) by {
            if i < had.len() {
                assert(asks_to(aggs, n)[i] == had[i]);
            } else {
                assert(asks_to(aggs, n)[i] == more[i - had.len()]);
                if aggregate_name(it) is Some {
                    lemma_said_asked(item_value(it));
                }
            }
        }
        let (calls, own) = (hidden_to(aggs, m), item_calls(it));
        assert forall|i: int| 0 <= i < hidden_to(aggs, n).len() implies hides(
            #[trigger] hidden_to(aggs, n)[i],
        ) by {
            if i < calls.len() {
                assert(hidden_to(aggs, n)[i] == calls[i]);
            } else {
                assert(hidden_to(aggs, n)[i] == own[i - calls.len()]);
            }
        }
    }
}

/// The names of the group so made: those shown, then those of the hidden columns.
proof fn lemma_sum_names(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>)
    ensures
        ({
            let g = rounding(keys, aggs, types);
            let n = keys.len() + asks_to(aggs, aggs.len()).len();
            &&& shown(g) == n
            &&& sum_names(g.sums) == shown_names(keys, aggs).take(n as int) + hidden_names(g)
            &&& sum_names(g.sums).skip(n as int) == hidden_names(g)
            &&& forall|i: int|
                0 <= i < n + g.sets.len() ==> #[trigger] round_name(g, i) == shown_names(
                    keys,
                    aggs,
                )[i]
        }),
{
    let g = rounding(keys, aggs, types);
    let n = (keys.len() + asks_to(aggs, aggs.len()).len()) as int;
    assert(sum_names(g.sums) =~= shown_names(keys, aggs).take(n) + hidden_names(g));
    assert(sum_names(g.sums).skip(n) =~= hidden_names(g));
}

/// The parts of an expression are less than it.
pub(in crate::kql) proof fn lemma_parts_below(e: Expr)
    ensures
        parts_of(e) matches Some(parts) ==> forall|i: int|
            0 <= i < parts.len() ==> is_below(#[trigger] parts[i], e),
{
    if let Some(parts) = parts_of(e) {
        assert forall|i: int| 0 <= i < parts.len() implies is_below(#[trigger] parts[i], e) by {
            match e.says {
                Says::All(each) | Says::Any(each) => {
                    assert(is_below(each@, e));
                    assert(is_below(each@[i], each@));
                },
                Says::Not(c) | Says::Call(c) => {
                    assert(is_below(c.args@, e));
                    assert(is_below(c.args@[i], c.args@));
                },
                Says::Chain(first, rest) => {
                    assert(is_below(rest@, e));
                    if i > 0 {
                        assert(is_below(rest@[i - 1], rest@));
                        assert(parts[i] == rest@[i - 1].1);
                    }
                },
                _ => {},
            }
        }
    }
}

/// Where the walk stops at a part, it has not looked into all.
pub(in crate::kql) proof fn lemma_calls_stop(e: Expr, m: nat, n: nat)
    requires
        m <= n,
        calls_to(e, m) is None,
    ensures
        calls_to(e, n) is None,
    decreases n - m,
{
    if m < n {
        lemma_calls_stop(e, m, (n - 1) as nat);
    }
}

/// A call in an expression is that or less.
proof fn lemma_calls_below(e: Expr)
    ensures
        calls_in(e) matches Some(calls) ==> forall|i: int|
            0 <= i < calls.len() ==> (#[trigger] calls[i] == e || is_below(calls[i], e)),
    decreases e, 1nat, 0nat,
{
    if !is_bare(e) {
        if let Some(parts) = parts_of(e) {
            lemma_calls_to_below(e, parts.len());
        }
    }
}

proof fn lemma_calls_to_below(e: Expr, n: nat)
    ensures
        calls_to(e, n) matches Some(calls) ==> forall|i: int|
            0 <= i < calls.len() ==> is_below(#[trigger] calls[i], e),
    decreases e, 0nat, n,
{
    if n > 0 && calls_to(e, n) is Some {
        let parts = parts_of(e)->0;
        let part = parts[n - 1];
        lemma_calls_to_below(e, (n - 1) as nat);
        lemma_calls_below(part);
        let (had, more) = (calls_to(e, (n - 1) as nat)->0, calls_in(part)->0);
        let calls = calls_to(e, n)->0;
        assert forall|i: int| 0 <= i < calls.len() implies is_below(#[trigger] calls[i], e) by {
            if i < had.len() {
                assert(calls[i] == had[i]);
            } else {
                assert(calls[i] == more[i - had.len()]);
            }
        }
    }
}

/// All that the walk reads of the items is less than the stage.
pub(in crate::kql) proof fn lemma_all_below(s: Stage, aggs: Seq<Item>, n: nat)
    requires
        are_items_of(aggs, s),
        n <= aggs.len(),
        forall|i: int| 0 <= i < n ==> is_taken(#[trigger] aggs[i]),
    ensures
        forall|i: int|
            0 <= i < asks_to(aggs, n).len() ==> asks_within(
                (#[trigger] asks_to(aggs, n)[i]).said,
                s,
            ),
        forall|i: int|
            0 <= i < sets_to(aggs, n).len() ==> is_below((#[trigger] sets_to(aggs, n)[i]).1, s),
        forall|i: int|
            0 <= i < hidden_to(aggs, n).len() ==> asks_within(
                said(#[trigger] hidden_to(aggs, n)[i])->0,
                s,
            ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_all_below(s, aggs, m);
        lemma_item_below(s, aggs, m as int);
        let it = aggs[m as int];
        assert forall|i: int| 0 <= i < asks_to(aggs, n).len() implies asks_within(
            (#[trigger] asks_to(aggs, n)[i]).said,
            s,
        ) by {
            let had = asks_to(aggs, m);
            if i < had.len() {
                assert(asks_to(aggs, n)[i] == had[i]);
            } else {
                assert(asks_to(aggs, n)[i] == item_asks(it)[i - had.len()]);
            }
        }
        assert forall|i: int| 0 <= i < sets_to(aggs, n).len() implies is_below(
            (#[trigger] sets_to(aggs, n)[i]).1,
            s,
        ) by {
            let had = sets_to(aggs, m);
            if i < had.len() {
                assert(sets_to(aggs, n)[i] == had[i]);
            } else {
                assert(sets_to(aggs, n)[i] == item_sets(it)[i - had.len()]);
            }
        }
        assert forall|i: int| 0 <= i < hidden_to(aggs, n).len() implies asks_within(
            said(#[trigger] hidden_to(aggs, n)[i])->0,
            s,
        ) by {
            let had = hidden_to(aggs, m);
            if i < had.len() {
                assert(hidden_to(aggs, n)[i] == had[i]);
            } else {
                assert(hidden_to(aggs, n)[i] == item_calls(it)[i - had.len()]);
            }
        }
    }
}

/// The value of an item that the walk takes is less than the stage, and so is all it reads.
pub(in crate::kql) proof fn lemma_item_below(s: Stage, aggs: Seq<Item>, k: int)
    requires
        are_items_of(aggs, s),
        0 <= k < aggs.len(),
        is_taken(aggs[k]),
    ensures
        forall|i: int|
            0 <= i < item_asks(aggs[k]).len() ==> asks_within(
                (#[trigger] item_asks(aggs[k])[i]).said,
                s,
            ),
        forall|i: int|
            0 <= i < item_sets(aggs[k]).len() ==> is_below((#[trigger] item_sets(aggs[k])[i]).1, s),
        forall|i: int|
            0 <= i < item_calls(aggs[k]).len() ==> asks_within(
                said(#[trigger] item_calls(aggs[k])[i])->0,
                s,
            ),
{
    let it = aggs[k];
    let e = item_value(it);
    lemma_item_less(s, aggs, k);
    lemma_asks_less(e);
    if aggregate_name(it) is None && several_asks(it) is Some {
        lemma_argument_less(e, 0);
        assert forall|i: int| 0 <= i < item_asks(it).len() implies asks_within(
            (#[trigger] item_asks(it)[i]).said,
            s,
        ) by {
            assert(percentile_said(call_of(e)->0, i) is Some);
        }
    }
    if item_sets(it).len() > 0 {
        lemma_calls_below(e);
        let calls = item_calls(it);
        assert forall|i: int| 0 <= i < calls.len() implies asks_within(
            said(#[trigger] calls[i])->0,
            s,
        ) by {
            assert(hides(calls[i]));
            lemma_asks_less(calls[i]);
        }
    }
}

/// An expression around aggregates gives one column.
pub(in crate::kql) proof fn lemma_gives_one(e: Expr)
    requires
        !is_bare(e),
        calls_in(e) is Some,
    ensures
        !gives_several(e),
{
    reveal(is_aggregate);
}

/// It is put together as it has to be.
pub(in crate::kql) proof fn lemma_tells(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>)
    requires
        takes_around(keys, aggs),
    ensures
        tells_rounds(rounding(keys, aggs, types)),
{
    let g = rounding(keys, aggs, types);
    let calls = hidden_to(aggs, aggs.len());
    let asks = asks_to(aggs, aggs.len());
    let sets = sets_to(aggs, aggs.len());
    let names = shown_names(keys, aggs);
    let n = (keys.len() + asks.len()) as int;
    let all = sum_names(g.sums);
    lemma_sum_names(keys, aggs, types);
    lemma_all_asked(aggs, aggs.len());
    lemma_codes(aggs, aggs.len());
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        if j < n {
            assert(names[i] != names[j]);
        } else {
            let (ty, start) = (types[j - n], start_of(calls[j - n]) as nat);
            assert(all[j] == stand_name(ty, start));
            lemma_stand_has_colon(ty, start);
            if i < n {
                assert(no_colon(names[i]));
            } else {
                super::super::stands::lemma_stand_names_apart(
                    types[i - n],
                    start_of(calls[i - n]) as nat,
                    ty,
                    start,
                );
                assert(all[i] == stand_name(types[i - n], start_of(calls[i - n]) as nat));
            }
        }
    }
    assert forall|i: int| 0 <= i < g.sums.asks.len() implies is_asked(
        (#[trigger] g.sums.asks[i]).said,
    ) by {
        if i < asks.len() {
            assert(g.sums.asks[i] == asks[i]);
        } else {
            assert(hides(calls[i - asks.len()]));
            lemma_said_asked(calls[i - asks.len()]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < g.from.len() implies #[trigger] round_name(g, i)
        != #[trigger] round_name(g, j) by {
        assert(names[i] != names[j]);
    }
    assert forall|i: int, ty: Type, start: nat| 0 <= i < g.from.len() implies #[trigger] round_name(
        g,
        i,
    ) != #[trigger] stand_name(ty, start) by {
        assert(no_colon(names[i]));
        lemma_stand_has_colon(ty, start);
    }
    let f = place_of(keys.len() as int, asks.len() as int);
    let code = codes_to(aggs, aggs.len());
    assert forall|i: int| 0 <= i < g.from.len() implies 0 <= #[trigger] g.from[i]
        < g.from.len() by {
        if i >= keys.len() {
            assert(g.from[i] == f(code[i - keys.len()]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < g.from.len() implies #[trigger] g.from[i]
        != #[trigger] g.from[j] by {
        if j >= keys.len() {
            assert(g.from[j] == f(code[j - keys.len()]));
            if i >= keys.len() {
                assert(g.from[i] == f(code[i - keys.len()]));
                assert(code[i - keys.len()] != code[j - keys.len()]);
            }
        }
    }
}

/// What an item asks of the group, and the expression that it sets, are at their places.
proof fn lemma_at_place(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>, k: int)
    requires
        0 <= k < aggs.len(),
    ensures
        ({
            let g = rounding(keys, aggs, types);
            let it = aggs[k];
            let (a, b) = (asks_to(aggs, k as nat).len(), sets_to(aggs, k as nat).len());
            &&& shown(g) == keys.len() + asks_to(aggs, aggs.len()).len()
            &&& a + item_asks(it).len() <= asks_to(aggs, aggs.len()).len()
            &&& b + item_sets(it).len() <= g.sets.len()
            &&& forall|i: int|
                0 <= i < item_asks(it).len() ==> g.sums.asks[a + i] == #[trigger] item_asks(it)[i]
            &&& forall|i: int|
                0 <= i < item_sets(it).len() ==> g.sets[b + i] == #[trigger] item_sets(it)[i]
        }),
{
    let it = aggs[k];
    let n = (k + 1) as nat;
    let (asks, sets) = (asks_to(aggs, aggs.len()), sets_to(aggs, aggs.len()));
    let (a, b) = (asks_to(aggs, k as nat).len(), sets_to(aggs, k as nat).len());
    let g = rounding(keys, aggs, types);
    lemma_first(aggs, n, aggs.len());
    lemma_sum_names(keys, aggs, types);
    assert(asks_to(aggs, n) == asks_to(aggs, k as nat) + item_asks(it));
    assert(sets_to(aggs, n) == sets_to(aggs, k as nat) + item_sets(it));
    assert forall|i: int| 0 <= i < item_asks(it).len() implies g.sums.asks[a + i]
        == #[trigger] item_asks(it)[i] by {
        assert(asks_to(aggs, n)[a + i] == item_asks(it)[i]);
        assert(asks[a + i] == asks_to(aggs, n)[a + i]);
    }
    assert forall|i: int| 0 <= i < item_sets(it).len() implies g.sets[b + i]
        == #[trigger] item_sets(it)[i] by {
        assert(sets_to(aggs, n)[b + i] == item_sets(it)[i]);
        assert(sets[b + i] == sets_to(aggs, n)[b + i]);
    }
}

/// The part of an item is what the group and the expressions have for it.
proof fn lemma_part(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>, k: int)
    requires
        takes_around(keys, aggs),
        0 <= k < aggs.len(),
    ensures
        is_part(rounding(keys, aggs, types), aggs[k], rounding_parts(keys, aggs)[k]),
{
    let it = aggs[k];
    assert(is_taken(it));
    if aggregate_name(it) is Some {
        lemma_part_alone(keys, aggs, types, k);
    } else if several_asks(it) is Some {
        lemma_part_several(keys, aggs, types, k);
    } else {
        lemma_part_around(keys, aggs, types, k);
    }
}

proof fn lemma_part_alone(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>, k: int)
    requires
        0 <= k < aggs.len(),
        aggregate_name(aggs[k]) is Some,
    ensures
        is_part(rounding(keys, aggs, types), aggs[k], rounding_parts(keys, aggs)[k]),
{
    let part = rounding_parts(keys, aggs)[k];
    let a = asks_to(aggs, k as nat).len();
    lemma_at_place(keys, aggs, types, k);
    assert(item_sets(aggs[k]).len() == 0);
    assert(codes(aggs, k as nat) =~= seq![a as int]);
    assert(part.len() == 1 && part[0] == keys.len() + a);
    assert(rounding(keys, aggs, types).sums.asks[a + 0int] == item_asks(aggs[k])[0]);
}

proof fn lemma_part_several(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>, k: int)
    requires
        0 <= k < aggs.len(),
        aggregate_name(aggs[k]) is None,
        several_asks(aggs[k]) is Some,
    ensures
        is_part(rounding(keys, aggs, types), aggs[k], rounding_parts(keys, aggs)[k]),
{
    let g = rounding(keys, aggs, types);
    let it = aggs[k];
    let part = rounding_parts(keys, aggs)[k];
    let a = asks_to(aggs, k as nat).len();
    lemma_at_place(keys, aggs, types, k);
    assert(item_sets(it).len() == 0);
    assert(item_asks(it) == several_asks(it)->0);
    assert(gives_several(item_value(it)));
    let c = call_of(item_value(it))->0;
    assert(part.len() == c.args@.len() - 1);
    assert forall|i: int| 0 <= i < part.len() implies {
        &&& keys.len() <= #[trigger] part[i] < shown(g)
        &&& percentile_said(c, i) is Some
        &&& g.sums.asks[part[i] - keys.len()] == Ask {
            name: "percentile_"@ + titled(title_said(c)->0) + "_"@ + percent_name(c, i + 1),
            said: percentile_said(c, i)->0,
        }
    } by {
        assert(codes(aggs, k as nat)[i] == a + i);
        assert(part[i] == keys.len() + a + i);
        assert(g.sums.asks[a + i] == item_asks(it)[i]);
    }
}

proof fn lemma_part_around(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>, k: int)
    requires
        takes_around(keys, aggs),
        0 <= k < aggs.len(),
        aggregate_name(aggs[k]) is None,
        several_asks(aggs[k]) is None,
    ensures
        is_part(rounding(keys, aggs, types), aggs[k], rounding_parts(keys, aggs)[k]),
{
    let g = rounding(keys, aggs, types);
    let it = aggs[k];
    let part = rounding_parts(keys, aggs)[k];
    let b = sets_to(aggs, k as nat).len();
    lemma_at_place(keys, aggs, types, k);
    lemma_codes(aggs, aggs.len());
    assert(is_taken(it));
    assert(item_sets(it) == seq![around_of(it)->0]);
    assert(codes(aggs, k as nat) =~= seq![-1 - b]);
    assert(part.len() == 1 && part[0] == shown(g) + b);
    assert(g.sets[b + 0int] == item_sets(it)[0]);
    assert(g.from.len() == shown(g) + g.sets.len());
}

/// The hidden columns are the calls within the expressions.
proof fn lemma_hidden(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>)
    requires
        takes_around(keys, aggs),
    ensures
        asks_hidden(rounding(keys, aggs, types), hidden_to(aggs, aggs.len())),
{
    let g = rounding(keys, aggs, types);
    let calls = hidden_to(aggs, aggs.len());
    let asks = asks_to(aggs, aggs.len());
    lemma_sum_names(keys, aggs, types);
    lemma_all_asked(aggs, aggs.len());
    assert forall|i: int| 0 <= i < calls.len() implies (#[trigger] g.list[i]).0 == start_of(
        calls[i],
    ) && said(calls[i]) == Some(g.sums.asks[shown(g) - g.sums.keys.len() + i].said) by {
        assert(hides(calls[i]));
        assert(g.sums.asks[asks.len() + i] == hidden_asks(calls, types)[i]);
    }
}

/// So it is what the stage asks.
pub(in crate::kql) proof fn lemma_is_rounding(keys: Seq<Item>, aggs: Seq<Item>, types: Seq<Type>)
    requires
        takes_around(keys, aggs),
    ensures
        is_rounding(keys, aggs, rounding(keys, aggs, types), rounding_parts(keys, aggs)),
{
    hide(is_part);
    hide(tells_rounds);
    hide(asks_hidden);
    let g = rounding(keys, aggs, types);
    let parts = rounding_parts(keys, aggs);
    lemma_tells(keys, aggs, types);
    lemma_hidden(keys, aggs, types);
    assert forall|k: int| 0 <= k < aggs.len() implies is_part(g, #[trigger] aggs[k], parts[k]) by {
        lemma_part(keys, aggs, types, k);
    }
    let f = place_of(keys.len() as int, asks_to(aggs, aggs.len()).len() as int);
    lemma_codes_flat(aggs, f, aggs.len());
    assert(parts =~= Seq::new(aggs.len(), |k: int| codes(aggs, k as nat).map_values(f)));
    assert(g.from =~= Seq::new(keys.len(), |i: int| i) + parts.flatten());
}

} // verus!
