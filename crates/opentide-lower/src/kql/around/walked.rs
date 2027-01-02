//! The walk of a `summarize` with expressions around its aggregates (#5243): of what each part
//! of it promises, that the whole gives what the stage means. `tabular::around` walks it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::values_in;
use super::super::frame::{covered, goes_with, had_room, walks_terms};
use super::super::grouped::{
    Beside, Made, Said, Summing, Tail, aggregate_name, all_suit, ask_says, ask_type, asked_of,
    counts, covers_sums, covers_sums_row, key_name, keys_so, lemma_asked_gives, lemma_counts_is,
    lemma_counts_none, lemma_gives_wider, lemma_groups_go_on, lemma_sums, made_type, makes_groups,
    said, same_table, suits_made, sum_columns, sum_names, tells_groups, tells_sums, walks_calls,
};
use super::super::meaning::tables::grouped::{
    aggregate, aggregate_type, aggregates_of, boxed_aggregate, first_type, in_any_turn,
    is_aggregate, is_bare, keyed_plainly, keys_of, of_members,
};
use super::super::meaning::tables::rows::in_order_of;
use super::super::meaning::tables::shapes::shape_step;
use super::super::meaning::tables::{on_row, unbound};
use super::super::meaning::{
    Asked, Members, Tabled, call, call_type, constant, own_function, plain, type_of, value,
};
use super::super::picked::alone::picks_alone;
use super::super::picked::beside::picks_beside;
use super::super::picked::{pick_of, picks_rows};
use super::super::scalar::Row;
use super::super::sourced::lemma_at_hand;
use super::super::staged::{
    after_stage, at_work, carries, covers_stage, fits_row, may_name, reads_table, sees, stands,
    walks_stage,
};
use super::super::stands::stand_name;
use super::super::tabular::asks::Which;
use super::super::tree::{Does, Expr, Gives, Item, Says, Stage};
use super::super::types::{Table, Type};
use super::given::{exprs, lemma_rounds};
use super::lemma_bare_within;
use super::rounds::*;
use super::staged::lemma_rounds_of_stage;
use super::taken::*;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::told::applied::lemma_column_there;
use crate::told::outcomes::just;
use opentide_semantics::env::{Fate, Stop, as_map, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, column};

verus! {

// ------------------------------------------------------------------ no other walk takes it
/// Where a call is hidden, an item is an expression around it.
proof fn lemma_some_around(aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
        hidden_to(aggs, n).len() > 0,
    ensures
        exists|i: int| 0 <= i < n && item_sets(#[trigger] aggs[i]).len() > 0,
    decreases n,
{
    let m = (n - 1) as nat;
    if item_sets(aggs[m as int]).len() == 0 {
        assert(item_calls(aggs[m as int]).len() == 0);
        lemma_some_around(aggs, m);
    }
}

/// What this walk takes, none of the others takes.
pub(in crate::kql) proof fn lemma_around_alone(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        takes_around(keys, aggs),
    ensures
        !tells_groups(keys, aggs),
        !picks_rows(keys, aggs),
        !picks_alone(keys, aggs),
        !picks_beside(keys, aggs),
{
    lemma_some_around(aggs, aggs.len());
    let i = choose|i: int| 0 <= i < aggs.len() && item_sets(#[trigger] aggs[i]).len() > 0;
    assert(aggregate_name(aggs[i]) is None);
    assert(pick_of(aggs[i]) is None);
}

/// What it makes has the columns of its shape.
pub(in crate::kql) proof fn lemma_same_around(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        takes_around(keys_of(s), aggregates_of(s)),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, s), after_stage(q, before, s));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    hide(after_stage);
    hide(shape_step);
    let keys = keys_of(s);
    assert(keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys.len() implies !((
        #[trigger] keys[j]).gives is Several) by {
            assert(key_name(keys[j]) is Some);
        }
    }
    super::super::picked::beside::lemma_same_summary(q, was, before, s);
}

// ------------------------------------------------------------------ the walk
/// What the walk of the keys and of the calls is, of a table.
pub(in crate::kql) open spec fn is_walked(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
) -> bool {
    &&& walks_terms(k, row0, half, row1, values_in(sg.keys), made)
    &&& walks_calls(half, rowb, mid, row2, asked_of(sg), calls)
    &&& row0.columns@ == from.columns@
    &&& row0.open == from.open
    &&& row0.side is None
    &&& row0.search is None
    &&& row0.aggregates is None
    &&& row0.stands is None
    &&& same_table(row0, rowb)
}

/// The walk of the keys and of the calls goes on as each part of it does.
proof fn lemma_goes_with(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        is_walked(k, from, row0, half, row1, rowb, mid, row2, sg, made, calls),
        at_work(k, from, q, t),
        sees(q, w),
        covers_sums(q, t, sg),
    ensures
        goes_with(unbound(q), k, mid),
        had_room(k, mid) ==> all_suit(calls, asked_of(sg)),
        had_room(k, mid) ==> forall|n: int|
            0 <= n < sg.asks.len() ==> #[trigger] made_type(calls[n], asked_of(sg)[n]) == ask_type(
                on_row(q, t, Seq::empty()),
                asked_of(sg)[n],
            ),
{
    lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    lemma_groups_go_on(k, row0, half, row1, rowb, mid, row2, sg, made, calls, q, w, t);
}

/// Where a part was too large or too much was made, the table stays: nothing of the module is
/// kept.
pub(in crate::kql) proof fn lemma_cut_short(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    s: Stage,
)
    requires
        s.is matches Does::Summarize(of, by) && of@ == aggs && by@ == keys,
        takes_around(keys, aggs),
        is_walked(
            k,
            from,
            row0,
            half,
            row1,
            rowb,
            mid,
            row2,
            rounding(keys, aggs, types).sums,
            made,
            calls,
        ),
        mid.work >= crate::kql::MOST_WORK || mid.s.large().len() != k.s.large().len(),
    ensures
        walks_stage(k, from, mid, from, s),
{
    let g = rounding(keys, aggs, types);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        mid,
        from,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        lemma_around_alone(keys, aggs);
        lemma_is_rounding(keys, aggs, types);
        assert(covers_around(q, t, keys, aggs));
        assert(is_rounding(keys, aggs, g, rounding_parts(keys, aggs)));
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
    }
}

/// Of types that the walk of the calls made, each hidden column says the type of its call.
proof fn lemma_types_right(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    calls: Seq<Made>,
)
    requires
        ({
            let g = rounding(keys, aggs, types);
            &&& types_made(types, calls, asked_of(g.sums))
            &&& calls.len() == g.sums.asks.len()
            &&& types.len() == g.list.len()
            &&& all_suit(calls, asked_of(g.sums))
            &&& forall|n: int|
                0 <= n < g.sums.asks.len() ==> #[trigger] made_type(calls[n], asked_of(g.sums)[n])
                    == ask_type(on_row(q, t, Seq::empty()), asked_of(g.sums)[n])
        }),
    ensures
        types_right(q, t, rounding(keys, aggs, types)),
{
    let g = rounding(keys, aggs, types);
    let first = g.sums.asks.len() - types.len();
    assert forall|i: int| 0 <= i < g.list.len() implies (#[trigger] g.list[i]).1 == sum_columns(
        q,
        t,
        g.sums,
    )[shown(g) + i].1 by {
        let n = first + i;
        assert(suits_made(calls[n], asked_of(g.sums)[n]));
        assert(types[i] == made_type(calls[n], asked_of(g.sums)[n]));
        assert(shown(g) + i == keys.len() + n);
    }
}

/// Whether each hidden column, the last of what is asked, was given the type of its call.
pub(in crate::kql) open spec fn types_made(
    types: Seq<Type>,
    calls: Seq<Made>,
    of: Seq<Said>,
) -> bool {
    let first = calls.len() - types.len();
    forall|i: int|
        0 <= i < types.len() && suits_made(calls[first + i], of[first + i]) ==> #[trigger] types[i]
            == made_type(calls[first + i], of[first + i])
}

/// What the walk makes of a table is what the stage means.
pub(in crate::kql) proof fn lemma_walks_around(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    nodes: Seq<Json>,
    tail: Tail,
    few: Table,
    rowg: Row,
    after: Kql,
    rowh: Row,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    terms: Seq<(Term, Type)>,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    s: Stage,
)
    requires
        s.is matches Does::Summarize(of, keyed) && of@ == aggs && keyed@ == keys,
        takes_around(keys, aggs),
        had_room(k, mid),
        types.len() == hidden_to(aggs, aggs.len()).len(),
        ({
            let g = rounding(keys, aggs, types);
            &&& is_walked(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls)
            &&& keys_so(by, keys, made)
            &&& types_made(types, calls, asked_of(g.sums))
            &&& calls.len() == g.sums.asks.len()
            &&& few.columns@.len() == sum_names(g.sums).len()
            &&& is_grouped_row(rowg, from, g)
            &&& walks_terms(mid, rowg, after, rowh, exprs(g), terms)
            &&& from.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> {
                &&& makes_groups(from, few, g.sums, by, made, calls, nodes, tail)
                &&& is_rounded(few, to, g, set, gone, terms)
            }
        }),
    ensures
        walks_stage(k, from, after, to, s),
{
    let g = rounding(keys, aggs, types);
    let parts = rounding_parts(keys, aggs);
    lemma_is_rounding(keys, aggs, types);
    lemma_around_alone(keys, aggs);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_sums(q, t, g.sums) implies goes_with(
        unbound(q),
        k,
        mid,
    ) by {
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
    }
    lemma_sums(
        k,
        from,
        row0,
        half,
        row1,
        rowb,
        mid,
        row2,
        g.sums,
        by,
        made,
        calls,
        nodes,
        tail,
        few,
    );
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(covers_around(q, t, keys, aggs));
        assert(is_rounding(keys, aggs, g, parts));
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
        lemma_types_right(q, t, keys, aggs, types, calls);
        assert(covers_rounds(q, t, g));
        lemma_rounds(k, from, mid, few, rowg, after, rowh, g, set, gone, terms, to);
        assert(carries(k, from, after, to, q, t, after_rounds(q, t, g)));
        lemma_carries_around(k, from, after, to, q, t, s, g, parts);
    }
}

/// A walk to what these parts give is one to what the stage gives.
proof fn lemma_carries_around(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    s: Stage,
    g: Rounding,
    parts: Seq<Seq<int>>,
)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        covers_rounds(q, t, g),
        reads_one_way(q, t, aggregates_of(s)),
        carries(k, from, after, to, q, t, after_rounds(q, t, g)),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    hide(after_rounds);
    hide(covers_rounds);
    hide(is_rounding);
    let (u, v) = (after_rounds(q, t, g), after_stage(q, t, s));
    lemma_rounds_of_stage(q, t, s, g, parts);
    if after.s.large().len() == k.s.large().len() && had_room(k, after) && stands(k, from, q, t)
        && may_name(k, after, t) {
        lemma_gives_wider(to.plan.formal(), after.s.named(), q, u, v);
    }
}

// ------------------------------------------------------------------ that a plain one is covered
/// A `summarize x = e` with no key.
spec fn alone_as_x(s: Stage, e: Expr) -> bool {
    match s.is {
        Does::Summarize(aggs, keys) => {
            &&& keys@.len() == 0
            &&& aggs@.len() == 1
            &&& match aggs@[0].gives {
                Gives::Named(name, Some(x)) => name@ == "x"@ && x == e,
                _ => false,
            }
        },
        _ => false,
    }
}

/// `summarize x = -count()` is covered, over any table with a row.
proof fn check_minus_a_count_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    e: Expr,
    of: Expr,
    row: Record,
)
    requires
        alone_as_x(s, e),
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        fits_row(q, t, row),
    ensures
        covers_stage(q, t, s),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    reveal_strlit("x");
    lemma_counts_is(of);
    check_takes(s, e, of);
    assert forall|g: Rounding, parts: Seq<Seq<int>>| #[trigger]
        is_rounding(keys, aggs, g, parts) implies covers_sums(q, t, g.sums) by {
        check_sums(q, t, s, e, of, row, g, parts);
    }
    assert forall|g: Rounding, parts: Seq<Seq<int>>| #[trigger]
        is_rounding(keys, aggs, g, parts) && types_right(q, t, g) implies covers_rounds(
        q,
        t,
        g,
    ) by {
        check_sums(q, t, s, e, of, row, g, parts);
        check_rounds(q, t, s, e, of, g, parts);
    }
    assert(covers_around(q, t, keys, aggs));
}

proof fn check_takes(s: Stage, e: Expr, of: Expr)
    requires
        alone_as_x(s, e),
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
    ensures
        takes_around(keys_of(s), aggregates_of(s)),
        hidden_to(aggregates_of(s), 1) == seq![of],
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    reveal_strlit("x");
    lemma_counts_is(of);
    lemma_parts_below(e);
    reveal_with_fuel(calls_to, 2);
    reveal_with_fuel(hidden_to, 2);
    reveal_with_fuel(asks_to, 2);
    reveal_with_fuel(sets_to, 2);
    lemma_bare_count();
    assert(parts_of(e) == Some(seq![of]));
    assert(calls_in(of) == Some(seq![of]));
    assert(parts_of(e)->0[0] == of);
    assert(calls_to(e, 0) == Some(Seq::<Expr>::empty()));
    assert(calls_to(e, 1) == both(calls_to(e, 0), calls_in(of)));
    assert(Seq::<Expr>::empty() + seq![of] =~= seq![of]);
    assert(!is_bare(e));
    assert(calls_in(e) == calls_to(e, 1));
    assert(calls_in(e)->0 =~= seq![of]);
    assert(hides(of));
    assert(around_of(aggs[0]) == Some(("x"@, e)));
    assert(hidden_to(aggs, 1) =~= seq![of]);
    assert(shown_names(keys, aggs) =~= seq!["x"@]);
}

/// `count()` of a group is the number of its rows, whatever turn they come in.
proof fn lemma_count_of_group(q: Asked, e: Expr, n: nat)
    requires
        counts(e),
        q.group matches Some(m) && m.of.len() == n,
    ensures
        value(q, e) == just(Value::Int(n as int)),
        type_of(q, e) == Type::Long,
{
    lemma_bare_count();
    let m = q.group->0;
    let all = just(Value::Int(n as int));
    assert(value(q, e) == plain(q, e));
    assert(plain(q, e) == call(q, e));
    lemma_count_in_turn(q, e);
    if m.free {
        let same = Seq::new(n, |i: int| i);
        assert(is_order(same, n));
        let turned = |order: Seq<int>|
            Asked { group: Some(Members { of: in_order_of(m.of, order), free: false }), ..q };
        assert forall|order: Seq<int>| #[trigger] is_order(order, n) implies aggregate(
            turned(order),
            e,
        ) == all by {
            lemma_count_in_turn(turned(order), e);
        }
        assert forall|f: Fate<Value>| #[trigger] in_any_turn(q, e)(f) == all(f) by {
            if all(f) {
                assert(aggregate(turned(same), e)(f));
            }
        }
        assert(in_any_turn(q, e) =~= all);
    }
}

proof fn lemma_count_in_turn(q: Asked, e: Expr)
    requires
        counts(e),
        q.group is Some,
    ensures
        aggregate(q, e) == just(Value::Int(q.group->0.of.len() as int)),
        type_of(q, e) == Type::Long,
{
    lemma_bare_count();
    lemma_count_type(q, e);
    reveal(boxed_aggregate);
    letters!["count" "hll_merge" "binary_all_and" "binary_all_or" "binary_all_xor" "buildschema"
        "make_bag" "make_bag_if" "make_dictionary" "make_list_with_nulls" "hll" "hll_if"
        "percentilesw" "percentilesw_array" "tdigest" "tdigest_merge" "covariance" "covarianceif"
        "covariancep" "covariancepif" "percentilew" "percentiles_array"];
}

/// `count()` is a `long`.
proof fn lemma_count_type(q: Asked, e: Expr)
    requires
        counts(e),
        q.group is Some,
    ensures
        type_of(q, e) == Type::Long,
{
    lemma_counts_is(e);
    lemma_bare_count();
    reveal(aggregate_type);
    if let Says::Call(c) = e.says {
        assert(own_function(c) is None);
        assert(aggregate_type(c.name@, first_type(q, e)) == Type::Long);
        assert(call_type(q, e) == Type::Long);
    }
}

proof fn lemma_bare_count()
    ensures
        is_aggregate("count"@),
{
    reveal(is_aggregate);
}

/// The one hidden column and the one expression.
proof fn check_shape(s: Stage, e: Expr, of: Expr, g: Rounding, parts: Seq<Seq<int>>)
    requires
        alone_as_x(s, e),
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        hidden_to(aggregates_of(s), 1) == seq![of],
    ensures
        shown(g) == 0,
        g.sums.keys.len() == 0,
        g.sums.asks.len() == 1,
        g.list.len() == 1,
        g.sums.asks[0].said == said(of)->0,
        g.sets =~= seq![("x"@, e)],
{
    let it = aggregates_of(s)[0];
    assert(is_part(g, it, parts[0]));
    assert(parts =~= seq![parts[0]]);
    parts.lemma_flatten_one_element();
    assert(g.from.len() == 1);
    assert(shown(g) == 0);
    let calls = hidden_to(aggregates_of(s), 1);
    assert(asks_hidden(g, calls));
    assert(calls[0] == of);
    assert(g.list[0].0 == start_of(calls[0]));
}

proof fn check_sums(
    q: Asked,
    t: Tabled,
    s: Stage,
    e: Expr,
    of: Expr,
    row: Record,
    g: Rounding,
    parts: Seq<Seq<int>>,
)
    requires
        alone_as_x(s, e),
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        fits_row(q, t, row),
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        hidden_to(aggregates_of(s), 1) == seq![of],
    ensures
        covers_sums(q, t, g.sums),
        shown(g) == 0,
        g.sums.asks.len() == 1,
        g.sets =~= seq![("x"@, e)],
{
    lemma_counts_is(of);
    check_shape(s, e, of, g, parts);
    lemma_doubled_stand(g.list[0].1, g.list[0].0 as nat);
    assert(sum_names(g.sums) =~= hidden_names(g));
    check_one_count(q, t, row, g.sums);
}

/// One count of every row is covered, over any table.
#[verifier::spinoff_prover]
proof fn check_one_count(q: Asked, t: Tabled, row: Record, g: Summing)
    requires
        g.keys.len() == 0,
        tells_sums(g),
        g.asks.len() == 1,
        g.asks[0].said == (Said {
            which: Which::Rows,
            value: None,
            test: None,
            most: Beside::Nothing,
        }),
        sum_names(g).len() == 1,
        doubled(sum_names(g)[0]) == sum_names(g)[0],
        fits_row(q, t, row),
    ensures
        covers_sums(q, t, g),
{
    assert(covers_sums_row(on_row(q, t, row), on_row(q, t, Seq::empty()), g));
}

/// Nothing in the name of a hidden column is doubled.
proof fn lemma_doubled_stand(ty: Type, start: nat)
    ensures
        doubled(stand_name(ty, start)) == stand_name(ty, start),
{
    reveal_strlit("agg");
    assert(stand_name(ty, start)[0] == 'a');
}

/// The expression is covered at every row that holds the count.
proof fn check_set(
    q: Asked,
    t: Tabled,
    of: Expr,
    e: Expr,
    g: Rounding,
    members: Seq<Record>,
    row: Record,
)
    requires
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        g.sets =~= seq![("x"@, e)],
        g.sums.asks.len() == 1,
        g.sums.asks[0].said == said(of)->0,
        g.sums.asks[0].name == stand_name(Type::Long, start_of(of) as nat),
        holds_asks(q, t, g, members, row),
    ensures
        covers_sets(q, t, g, members, row),
{
    let here = of_members(q, t, members, row);
    let name = stand_name(Type::Long, start_of(of) as nat);
    let v = as_map(row)[name];
    lemma_counts_is(of);
    lemma_bare_count();
    lemma_count_of_group(here, of, members.len());
    assert(ask_says(q, t, members, g.sums.asks[0].said, v));
    lemma_asked_gives(q, t, of, members, v);
    lemma_bare_within(q, t, members, row, of, Ok(v));
    assert(v == Value::Int(members.len() as int));
    lemma_column_there(row, name);
    check_covered(here, of, e, v);
}

/// A count that its row holds as a column is covered, and so is the expression around it.
proof fn check_covered(here: Asked, of: Expr, e: Expr, v: Value)
    requires
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        here.group is Some,
        v is Int,
        value(here, of) == just(v),
        type_of(here, of) == Type::Long,
        as_map(here.row).contains_key(stand_name(Type::Long, start_of(of) as nat)),
        column(Value::Map(here.row), stand_name(Type::Long, start_of(of) as nat)) == v,
    ensures
        covered(here, e),
        forall|stop: Stop| !(#[trigger] value(here, e)(Err(stop))),
        type_of(here, e) == Type::Long,
{
    lemma_bare_count();
    assert(covered(here, of));
    assert(type_of(here, e) == Type::Long);
    assert(constant(here, of) is None);
}

proof fn check_rounds(
    q: Asked,
    t: Tabled,
    s: Stage,
    e: Expr,
    of: Expr,
    g: Rounding,
    parts: Seq<Seq<int>>,
)
    requires
        e.says matches Says::Minus(x) && *x == of,
        counts(of),
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        aggregates_of(s).len() == 1,
        hidden_to(aggregates_of(s), 1) == seq![of],
        covers_sums(q, t, g.sums),
        types_right(q, t, g),
        shown(g) == 0,
        g.sums.asks.len() == 1,
        g.sets =~= seq![("x"@, e)],
    ensures
        covers_rounds(q, t, g),
{
    let ask = g.sums.asks[0];
    lemma_counts_is(of);
    lemma_bare_count();
    let name = stand_name(g.list[0].1, g.list[0].0 as nat);
    assert(sum_names(g.sums)[0] == hidden_names(g)[0]);
    assert(ask.name == name);
    assert(g.list[0].1 == Type::Long);
    assert(doubled("x"@) == "x"@) by {
        reveal_strlit("x");
    }
    assert forall|members: Seq<Record>, row: Record| #[trigger]
        holds_asks(q, t, g, members, row) implies covers_sets(q, t, g, members, row) by {
        check_set(q, t, of, e, g, members, row);
    }
    let none = Seq::<Record>::empty();
    let one = seq![(name, Value::Int(0))];
    lemma_counts_none(q, t, ask.said);
    assert(one.drop_last() =~= Seq::empty());
    reveal_with_fuel(as_map, 2);
    assert(as_map(one) =~= Map::empty().insert(name, Value::Int(0)));
    assert(holds_asks(q, t, g, none, one));
}

} // verus!
