//! The columns of a picked row with other aggregates beside it, their names and types (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use crate::kql::grouped::saids_of;
use crate::kql::grouped::what_asks;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::super::Kql;
use super::super::super::extended::item_value;
use super::super::super::frame::{had_room, known, walks_terms};
use super::super::super::grouped::{
    aggregate_name, all_differ, all_suit, are_aggs, ends_so, has_a_value, item_type,
    lemma_after_is, lemma_named_alone, lemma_types_given, lemma_types_go_on, made_type,
    walks_calls,
};
use super::super::super::meaning::tables::grouped::{
    agg_names, aggregate_names, aggregate_types, aggregates_of, gives_several, key_types, keys_of,
    summary_columns, summary_names, types_given, with_types,
};
use super::super::super::meaning::tables::named::{apart, first_names};
use super::super::super::meaning::tables::on_row;
use super::super::super::meaning::tables::rows::names_of;
use super::super::super::meaning::{Asked, Tabled, found};
use super::super::super::projected::lemma_apart;
use super::super::super::staged::{after_stage, at_work};
use super::super::super::tabular::picked::{is_row_of, picked_values};
use super::super::super::tree::{Call, Gives, Item, Says, Stage};
use super::super::super::types::{Table, Type};
use super::super::columns::{
    call_of, lemma_key_said, lemma_key_types_said, lemma_names_differ, lemma_pick_said,
    lemma_pick_types, lemma_picked_named, names_for,
};
use super::super::{few_of, key_column, named_in, picked_by, picked_columns, picks_rows, shown_of};
use super::*;

verus! {

/// The call that an aggregate is.
spec fn called(it: Item) -> Call {
    match item_value(it).says {
        Says::Call(c) => c,
        _ => arbitrary(),
    }
}

/// The columns of the first `n` aggregates: `mine` are those of the one that picks, at `p`, and
/// `typed` those of the others.
spec fn upto(mine: Seq<(Text, Type)>, typed: Seq<(Text, Type)>, p: int, n: int) -> Seq<
    (Text, Type),
> {
    if n <= p {
        typed.take(n)
    } else {
        typed.take(p) + mine + typed.subrange(p, n - 1)
    }
}

/// The columns that the aggregate at `k` adds.
spec fn own(mine: Seq<(Text, Type)>, typed: Seq<(Text, Type)>, p: int, k: int) -> Seq<
    (Text, Type),
> {
    if k == p {
        mine
    } else if k < p {
        seq![typed[k]]
    } else {
        seq![typed[k - 1]]
    }
}

proof fn lemma_upto_step(mine: Seq<(Text, Type)>, typed: Seq<(Text, Type)>, p: int, n: int)
    requires
        0 <= p <= typed.len(),
        0 < n <= typed.len() + 1,
    ensures
        upto(mine, typed, p, n) == upto(mine, typed, p, n - 1) + own(mine, typed, p, n - 1),
{
    if n <= p {
        assert(typed.take(n) =~= typed.take(n - 1) + seq![typed[n - 1]]);
    } else if n == p + 1 {
        assert(typed.subrange(p, n - 1) =~= Seq::empty());
        assert(upto(mine, typed, p, n) =~= typed.take(p) + mine);
    } else {
        assert(typed.subrange(p, n - 1) =~= typed.subrange(p, n - 2) + seq![typed[n - 2]]);
        assert(upto(mine, typed, p, n) =~= upto(mine, typed, p, n - 1) + seq![typed[n - 2]]);
    }
}

/// What an aggregate that gives one column adds to the names and to the types.
#[verifier::spinoff_prover]
proof fn lemma_other_adds(q: Asked, t: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        0 < n <= aggregates_of(s).len(),
        aggregate_name(aggregates_of(s)[n - 1]) is Some,
    ensures
        aggregate_names(t, keys_of(s), aggregates_of(s), n) == aggregate_names(
            t,
            keys_of(s),
            aggregates_of(s),
            (n - 1) as nat,
        ).push(seq![aggregate_name(aggregates_of(s)[n - 1])->0]),
        aggregate_types(q, t, s, n) == aggregate_types(q, t, s, (n - 1) as nat) + seq![
            item_type(on_row(q, t, Seq::empty()), aggregates_of(s)[n - 1]),
        ],
{
    let it = aggregates_of(s)[n - 1];
    lemma_named_alone(t, it);
    lemma_types_given(q, t, keys_of(s), it);
    assert(has_a_value(it));
    lemma_types_go_on(q, t, s, n);
}

/// What the one that picks adds.
#[verifier::spinoff_prover]
proof fn lemma_picking_adds(q: Asked, t: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        0 < n <= aggregates_of(s).len(),
        ({
            let it = aggregates_of(s)[n - 1];
            &&& it.gives == Gives::Unnamed(item_value(it))
            &&& item_value(it).says is Call
            &&& gives_several(item_value(it))
        }),
    ensures
        aggregate_names(t, keys_of(s), aggregates_of(s), n) == aggregate_names(
            t,
            keys_of(s),
            aggregates_of(s),
            (n - 1) as nat,
        ).push(agg_names(t, keys_of(s), called(aggregates_of(s)[n - 1]))),
        aggregate_types(q, t, s, n) == aggregate_types(q, t, s, (n - 1) as nat) + types_given(
            q,
            t,
            keys_of(s),
            item_value(aggregates_of(s)[n - 1]),
        ),
{
    assert(has_a_value(aggregates_of(s)[n - 1]));
    lemma_types_go_on(q, t, s, n);
}

/// Names and types joined are those of the columns joined.
proof fn lemma_joined(
    done: Seq<Seq<Text>>,
    names: Seq<Text>,
    types: Seq<Type>,
    before: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    own_names: Seq<Text>,
    own_types: Seq<Type>,
)
    requires
        done.flatten() == before.map_values(|c: (Text, Type)| c.0),
        types == before.map_values(|c: (Text, Type)| c.1),
        own_names == more.map_values(|c: (Text, Type)| c.0),
        own_types == more.map_values(|c: (Text, Type)| c.1),
        names == own_names,
    ensures
        done.push(names).flatten() == (before + more).map_values(|c: (Text, Type)| c.0),
        types + own_types == (before + more).map_values(|c: (Text, Type)| c.1),
{
    assert(done.push(names) =~= done + seq![names]);
    vstd::seq_lib::lemma_flatten_concat(done, seq![names]);
    seq![names].lemma_flatten_one_element();
    assert(done.push(names).flatten() =~= (before + more).map_values(|c: (Text, Type)| c.0));
    assert(types + own_types =~= (before + more).map_values(|c: (Text, Type)| c.1));
}

/// The names and the types of the first `n` aggregates are those of their columns.
#[verifier::spinoff_prover]
proof fn lemma_aggregates_upto(
    q: Asked,
    t: Tabled,
    s: Stage,
    mine: Seq<(Text, Type)>,
    typed: Seq<(Text, Type)>,
    p: int,
    n: nat,
)
    requires
        s.is is Summarize,
        0 <= p < aggregates_of(s).len(),
        typed.len() + 1 == aggregates_of(s).len(),
        n <= aggregates_of(s).len(),
        ({
            let it = aggregates_of(s)[p];
            &&& it.gives == Gives::Unnamed(item_value(it))
            &&& item_value(it).says is Call
            &&& gives_several(item_value(it))
            &&& mine.map_values(|c: (Text, Type)| c.0) == agg_names(t, keys_of(s), called(it))
            &&& mine.map_values(|c: (Text, Type)| c.1) == types_given(
                q,
                t,
                keys_of(s),
                item_value(it),
            )
        }),
        forall|k: int|
            0 <= k < aggregates_of(s).len() && k != p ==> {
                let j = if k < p {
                    k
                } else {
                    k - 1
                };
                let it = #[trigger] aggregates_of(s)[k];
                &&& aggregate_name(it) is Some
                &&& typed[j] == (aggregate_name(it)->0, item_type(on_row(q, t, Seq::empty()), it))
            },
    ensures
        aggregate_names(t, keys_of(s), aggregates_of(s), n).flatten() == upto(
            mine,
            typed,
            p,
            n as int,
        ).map_values(|c: (Text, Type)| c.0),
        aggregate_types(q, t, s, n) == upto(mine, typed, p, n as int).map_values(
            |c: (Text, Type)| c.1,
        ),
    decreases n,
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    if n == 0 {
        reveal_with_fuel(aggregate_names, 2);
        assert(aggregate_types(q, t, s, 0) =~= Seq::empty()) by {
            reveal(aggregate_types);
        }
        assert(aggregate_names(t, keys, aggs, 0) =~= Seq::empty());
        assert(upto(mine, typed, p, 0) =~= Seq::empty());
        assert(aggregate_names(t, keys, aggs, 0).flatten() =~= Seq::empty());
        assert(upto(mine, typed, p, 0).map_values(|c: (Text, Type)| c.0) =~= Seq::empty());
        assert(upto(mine, typed, p, 0).map_values(|c: (Text, Type)| c.1) =~= Seq::empty());
    } else {
        let less = (n - 1) as nat;
        lemma_aggregates_upto(q, t, s, mine, typed, p, less);
        lemma_upto_step(mine, typed, p, n as int);
        let it = aggs[n - 1];
        let more = own(mine, typed, p, n - 1);
        let (names, types) = if n - 1 == p {
            lemma_picking_adds(q, t, s, n);
            (agg_names(t, keys, called(it)), types_given(q, t, keys, item_value(it)))
        } else {
            lemma_other_adds(q, t, s, n);
            let one = (
                seq![aggregate_name(it)->0],
                seq![item_type(on_row(q, t, Seq::empty()), it)],
            );
            assert(more.map_values(|c: (Text, Type)| c.0) =~= one.0);
            assert(more.map_values(|c: (Text, Type)| c.1) =~= one.1);
            one
        };
        lemma_joined(
            aggregate_names(t, keys, aggs, less),
            names,
            aggregate_types(q, t, s, less),
            upto(mine, typed, p, less as int),
            more,
            names,
            types,
        );
    }
}

/// Names that are all apart, with others that are all apart and none of them among the first,
/// stay so where the others are written into them.
pub(super) proof fn lemma_merged_apart(a: Seq<Text>, m: Seq<Text>, o: Seq<Text>, p: int)
    requires
        0 <= p <= o.len(),
        all_differ(a + m),
        all_differ(o),
        forall|i: int, j: int|
            0 <= i < (a + m).len() && 0 <= j < o.len() ==> #[trigger] (a + m)[i] != #[trigger] o[j],
    ensures
        all_differ(a + (o.take(p) + m + o.skip(p))),
{
    let all = a + (o.take(p) + m + o.skip(p));
    let (x, y) = (a.len() as int, m.len() as int);
    // Where each name is from: `a + m`, or the others.
    let ours = |i: int| i < x || x + p <= i < x + p + y;
    let at = |i: int|
        if i < x {
            i
        } else if i < x + p {
            i - x
        } else if i < x + p + y {
            i - p
        } else {
            i - x - y
        };
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == if ours(i) {
        (a + m)[at(i)]
    } else {
        o[at(i)]
    } by {}
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        let (u, v) = (at(i), at(j));
        if ours(i) && ours(j) {
            assert((a + m)[u] != (a + m)[v]);
        } else if ours(i) {
            assert((a + m)[u] != o[v]);
        } else if ours(j) {
            assert((a + m)[v] != o[u]);
        } else {
            assert(o[u] != o[v]);
        }
    }
}

/// Columns are the names with the types.
proof fn lemma_zipped(columns: Seq<(Text, Type)>, names: Seq<Text>, types: Seq<Type>)
    requires
        names == columns.map_values(|c: (Text, Type)| c.0),
        types == columns.map_values(|c: (Text, Type)| c.1),
    ensures
        with_types(names, types) == columns,
{
    assert(with_types(names, types) =~= columns);
}

/// The columns picked for the one aggregate: the keys, then what it adds, with the names and the
/// types that the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_picked_parts(q: Asked, t: Tabled, s: Stage, pick: Seq<Item>)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), pick),
        picks_from(t, picked_by(keys_of(s), pick), shown_of(pick)),
    ensures
        ({
            let keys = keys_of(s);
            let (by, shown) = (picked_by(keys, pick), shown_of(pick));
            let few = keys.map_values(|it: Item| key_column(it)->0);
            let picked = picked_columns(t.columns, by, shown);
            let (firsts, mine) = (picked.take(keys.len() as int), picked.skip(keys.len() as int));
            let said = agg_names(t, keys, called(pick[0]));
            &&& few_of(by, shown).len() == keys.len()
            &&& firsts.map_values(|c: (Text, Type)| c.0) == few
            &&& firsts.map_values(|c: (Text, Type)| c.1) == key_types(q, t, s, keys.len())
            &&& mine.map_values(|c: (Text, Type)| c.0) == said
            &&& mine.map_values(|c: (Text, Type)| c.1) == types_given(
                q,
                t,
                keys,
                item_value(pick[0]),
            )
            &&& all_differ(few + said)
            &&& forall|i: int|
                0 <= i < (few + said).len() ==> found(t.columns, #[trigger] (few + said)[i]) is Some
            &&& first_names(t.columns, t.columns, keys, keys.len()) == few
            &&& pick[0].gives == Gives::Unnamed(item_value(pick[0]))
            &&& item_value(pick[0]).says is Call
            &&& gives_several(item_value(pick[0]))
        }),
{
    let keys = keys_of(s);
    let (by, shown) = (picked_by(keys, pick), shown_of(pick));
    let few = keys.map_values(|it: Item| key_column(it)->0);
    let nk = keys.len() as int;
    let picked = picked_columns(t.columns, by, shown);
    let all = names_for(t, by, shown);
    assert(all_differ(by)) by {
        assert forall|i: int, j: int| 0 <= i < j < by.len() implies #[trigger] by[i]
            != #[trigger] by[j] by {
            assert((by + named_in(shown))[i] != (by + named_in(shown))[j]);
        }
    }
    lemma_picked_named(t, by, shown);
    lemma_names_differ(t, by, shown);
    lemma_pick_said(t, keys, pick);
    lemma_pick_types(q, t, keys, pick);
    lemma_key_types_said(q, t, s, pick, keys.len());
    lemma_key_said(t.columns, keys, keys.len());
    assert(few.take(nk) =~= few);
    assert(few_of(by, shown) =~= few);
    let said = agg_names(t, keys, called(pick[0]));
    let given = types_given(q, t, keys, item_value(pick[0]));
    assert(all =~= few + said);
    assert(names_of(picked).len() == picked.len());
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] picked[i]).0 == all[i] && Some(
        picked[i].1,
    ) == found(t.columns, all[i]) by {
        assert(names_of(picked)[i] == picked[i].0);
    }
    let mine = picked.skip(nk);
    let firsts = picked.take(nk);
    assert(mine.map_values(|c: (Text, Type)| c.0) =~= said) by {
        assert forall|i: int| 0 <= i < mine.len() implies (#[trigger] mine[i]).0 == said[i] by {
            assert(mine[i] == picked[i + nk]);
            assert(all[i + nk] == said[i]);
        }
    }
    assert(mine.map_values(|c: (Text, Type)| c.1) =~= given) by {
        assert forall|i: int| 0 <= i < mine.len() implies (#[trigger] mine[i]).1 == given[i] by {
            assert(mine[i] == picked[i + nk]);
            assert(all[i + nk] == said[i]);
            assert(Some(given[i]) == found(t.columns, said[i]));
        }
    }
    let keyed = key_types(q, t, s, keys.len());
    assert(firsts.map_values(|c: (Text, Type)| c.0) =~= few) by {
        assert forall|i: int| 0 <= i < nk implies (#[trigger] firsts[i]).0 == few[i] by {
            assert(firsts[i] == picked[i]);
            assert(all[i] == few[i]);
        }
    }
    assert(firsts.map_values(|c: (Text, Type)| c.1) =~= keyed) by {
        assert forall|i: int| 0 <= i < nk implies (#[trigger] firsts[i]).1 == keyed[i] by {
            assert(firsts[i] == picked[i]);
            assert(all[i] == by[i]);
            assert(Some(keyed[i]) == found(t.columns, by[i]));
        }
    }
    assert forall|i: int| 0 <= i < (few + said).len() implies found(
        t.columns,
        #[trigger] (few + said)[i],
    ) is Some by {
        assert((few + said)[i] == all[i]);
        assert(Some(picked[i].1) == found(t.columns, all[i]));
    }
}

/// The names of the stage, by its keys and the names of its aggregates where all are apart.
proof fn lemma_names_joined(t: Tabled, s: Stage, few: Seq<Text>, rest: Seq<Text>)
    requires
        first_names(t.columns, t.columns, keys_of(s), keys_of(s).len()) == few,
        aggregate_names(t, keys_of(s), aggregates_of(s), aggregates_of(s).len()).flatten() == rest,
        all_differ(few + rest),
    ensures
        summary_names(t, s) == few + rest,
{
    let names = few + rest;
    lemma_apart(names, names.len());
    assert(names.take(names.len() as int) =~= names);
}

/// The columns of a stage are its names with its types.
proof fn lemma_columns_joined(q: Asked, t: Tabled, s: Stage, columns: Seq<(Text, Type)>)
    requires
        summary_names(t, s) == columns.map_values(|c: (Text, Type)| c.0),
        key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len())
            == columns.map_values(|c: (Text, Type)| c.1),
    ensures
        summary_columns(q, t, s) == columns,
{
    lemma_zipped(
        columns,
        summary_names(t, s),
        key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len()),
    );
    assert(summary_columns(q, t, s) == columns) by {
        reveal(aggregate_types);
    }
}

/// Whether the columns of the stage are those of a `window` and a `keep`, where `typed` are the
/// columns of the others and `p` the place of what picks.
pub(super) open spec fn is_meant(
    q: Asked,
    t: Tabled,
    s: Stage,
    typed: Seq<(Text, Type)>,
    p: int,
) -> bool {
    let pick = the_pick(aggregates_of(s));
    summary_columns(q, t, s) == beside_columns(
        t.columns,
        picked_by(keys_of(s), pick),
        shown_of(pick),
        typed,
        p,
    )
}

/// What the columns of the stage are proved from: what picks is a picking alone, and `typed` are
/// the columns of the others, each named apart from the table's.
pub(super) open spec fn is_parted(
    q: Asked,
    t: Tabled,
    s: Stage,
    typed: Seq<(Text, Type)>,
    p: int,
) -> bool {
    &&& 0 <= p < aggregates_of(s).len()
    &&& p == picking_at(aggregates_of(s))
    &&& typed.len() + 1 == aggregates_of(s).len()
    &&& picks_rows(keys_of(s), the_pick(aggregates_of(s)))
    &&& super::super::picks_from(
        t,
        picked_by(keys_of(s), the_pick(aggregates_of(s))),
        shown_of(the_pick(aggregates_of(s))),
    )
    &&& forall|k: int|
        0 <= k < aggregates_of(s).len() && k != p ==> {
            let j = if k < p {
                k
            } else {
                k - 1
            };
            let it = #[trigger] aggregates_of(s)[k];
            &&& aggregate_name(it) is Some
            &&& typed[j] == (aggregate_name(it)->0, item_type(on_row(q, t, Seq::empty()), it))
        }
    &&& all_differ(typed.map_values(|c: (Text, Type)| c.0))
    &&& forall|j: int| 0 <= j < typed.len() ==> found(t.columns, (#[trigger] typed[j]).0) is None
}

/// The columns of the stage, by those of what picks and of the others.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_columns_beside(
    q: Asked,
    t: Tabled,
    s: Stage,
    typed: Seq<(Text, Type)>,
    p: int,
)
    requires
        s.is is Summarize,
        is_parted(q, t, s, typed, p),
    ensures
        is_meant(q, t, s, typed, p),
{
    hide(picks_rows);
    hide(picks_from);
    hide(picked_columns);
    hide(aggregate_name);
    hide(item_type);
    hide(on_row);
    hide(agg_names);
    hide(key_types);
    hide(aggregate_names);
    hide(picked_by);
    hide(shown_of);
    hide(summary_names);
    hide(summary_columns);
    hide(first_names);
    hide(found);
    hide(upto);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let (by, shown) = (picked_by(keys, pick), shown_of(pick));
    let few = keys.map_values(|it: Item| key_column(it)->0);
    let nk = keys.len() as int;
    let picked = picked_columns(t.columns, by, shown);
    lemma_picked_parts(q, t, s, pick);
    let said = agg_names(t, keys, called(aggs[p]));
    let mine = picked.skip(nk);
    let firsts = picked.take(nk);
    let n = aggs.len();
    lemma_aggregates_upto(q, t, s, mine, typed, p, n);
    let rest = upto(mine, typed, p, n as int);
    assert(typed.subrange(p, n - 1) =~= typed.skip(p));
    assert(rest == typed.take(p) + mine + typed.skip(p)) by {
        reveal(upto);
    }
    let o = typed.map_values(|c: (Text, Type)| c.0);
    let theirs = rest.map_values(|c: (Text, Type)| c.0);
    assert(theirs =~= o.take(p) + said + o.skip(p));
    assert forall|i: int, j: int|
        0 <= i < (few + said).len() && 0 <= j < o.len() implies #[trigger] (few + said)[i]
        != #[trigger] o[j] by {
        assert(found(t.columns, (few + said)[i]) is Some);
        assert(o[j] == typed[j].0);
    }
    lemma_merged_apart(few, said, o, p);
    lemma_names_joined(t, s, few, theirs);
    let columns = firsts + rest;
    assert(few + theirs =~= columns.map_values(|c: (Text, Type)| c.0));
    assert(key_types(q, t, s, keys.len()) + aggregate_types(q, t, s, n) =~= columns.map_values(
        |c: (Text, Type)| c.1,
    ));
    lemma_columns_joined(q, t, s, columns);
    assert(columns =~= beside_columns(t.columns, by, shown, typed, p));
}

/// What a covered stage says of what picks and of the others' columns.
#[verifier::spinoff_prover]
proof fn lemma_covered_parts(q: Asked, t: Tabled, s: Stage, calls: Seq<Made>)
    requires
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        forall|n: int|
            0 <= n < others_of(aggregates_of(s)).len() ==> #[trigger] made_type(
                calls[n],
                what_asks(item_value(others_of(aggregates_of(s))[n])),
            ) == item_type(on_row(q, t, Seq::empty()), others_of(aggregates_of(s))[n]),
    ensures
        is_parted(q, t, s, typed_of(aggregates_of(s), calls), picking_at(aggregates_of(s))),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let p = picking_at(aggs);
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    let typed = typed_of(aggs, calls);
    assert(picks_beside(keys, aggs));
    assert(picks_rows(keys, pick)) by {
        let first = picked_by(keys, pick) + named_in(shown_of(pick));
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
            != #[trigger] first[j] by {
            assert(names_beside(keys, aggs)[i] == first[i]);
            assert(names_beside(keys, aggs)[j] == first[j]);
        }
    }
    let o = other_names(aggs);
    assert(typed.map_values(|c: (Text, Type)| c.0) =~= o);
    assert(all_differ(o)) by {
        let first = picked_by(keys, pick) + named_in(shown_of(pick));
        assert forall|i: int, j: int| 0 <= i < j < o.len() implies #[trigger] o[i]
            != #[trigger] o[j] by {
            assert(names_beside(keys, aggs)[first.len() + i] == o[i]);
            assert(names_beside(keys, aggs)[first.len() + j] == o[j]);
        }
    }
    assert forall|j: int| 0 <= j < typed.len() implies found(
        t.columns,
        (#[trigger] typed[j]).0,
    ) is None by {
        assert(typed[j].0 == o[j]);
    }
    assert forall|i: int| 0 <= i < aggs.len() && i != p implies {
        let j = if i < p {
            i
        } else {
            i - 1
        };
        let it = #[trigger] aggs[i];
        &&& aggregate_name(it) is Some
        &&& typed[j] == (aggregate_name(it)->0, item_type(on_row(q, t, Seq::empty()), it))
    } by {
        let j = if i < p {
            i
        } else {
            i - 1
        };
        assert(others[j] == aggs[i]);
        assert(made_type(calls[j], what_asks(item_value(others[j]))) == item_type(
            on_row(q, t, Seq::empty()),
            others[j],
        ));
    }
}

/// The table before has the columns of the meaning, none under another name or order.
pub(super) proof fn lemma_before(k: Kql, from: Table, q: Asked, t: Tabled)
    requires
        at_work(k, from, q, t),
    ensures
        known(from.columns@) == t.columns,
        from.copies.keeps_none(),
        from.order@.len() == 0,
{
}

/// The walk made the `window`, the `keep` and the columns in their order.
pub(super) proof fn lemma_walk_made(
    k: Kql,
    from: Table,
    after: Kql,
    walked: Walked,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
)
    requires
        is_walked_beside(k, from, after, to, keys, aggs, walked),
        from.copies.keeps_none(),
        from.order@.len() == 0,
        all_suit(walked.calls, saids_of(values_in(others_of(aggs)))),
    ensures
        walk_makes(from, to, keys, aggs, walked),
{
    hide(walk_makes);
}

/// What is made so has the columns of the meaning of a `window` and a `keep`.
proof fn lemma_made_columns(
    from: Table,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    walked: Walked,
)
    requires
        walk_makes(from, to, keys, aggs, walked),
    ensures
        known(to.columns@) == beside_columns(
            known(from.columns@),
            picked_by(keys, the_pick(aggs)),
            shown_of(the_pick(aggs)),
            typed_of(aggs, walked.calls),
            picking_at(aggs),
        ),
        !to.open,
{
}

/// The columns of the stage of a covered table, by what the walk made of the others' values.
proof fn lemma_meant_columns(q: Asked, t: Tabled, s: Stage, calls: Seq<Made>)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        forall|n: int|
            0 <= n < others_of(aggregates_of(s)).len() ==> #[trigger] made_type(
                calls[n],
                what_asks(item_value(others_of(aggregates_of(s))[n])),
            ) == item_type(on_row(q, t, Seq::empty()), others_of(aggregates_of(s))[n]),
    ensures
        is_meant(q, t, s, typed_of(aggregates_of(s), calls), picking_at(aggregates_of(s))),
{
    hide(covers_beside);
    hide(is_parted);
    hide(made_type);
    hide(item_type);
    hide(picks_rows);
    hide(picks_from);
    hide(aggregate_name);
    hide(found);
    hide(beside_columns);
    hide(summary_columns);
    hide(picked_by);
    hide(shown_of);
    hide(typed_of);
    hide(picking_at);
    hide(on_row);
    let aggs = aggregates_of(s);
    lemma_covered_parts(q, t, s, calls);
    lemma_columns_beside(q, t, s, typed_of(aggs, calls), picking_at(aggs));
}

/// A covered stage has its keys written plainly.
proof fn lemma_keyed(q: Asked, t: Tabled, s: Stage)
    requires
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
    ensures
        keyed_plainly(s),
{
    assert forall|j: int| 0 <= j < keys_of(s).len() implies !((#[trigger] keys_of(
        s,
    )[j]).gives is Several) by {
        assert(key_column(keys_of(s)[j]) is Some);
    }
}

/// The columns made are those of the meaning.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_beside_columns(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        forall|n: int|
            0 <= n < others_of(aggregates_of(s)).len() ==> #[trigger] made_type(
                walked.calls[n],
                what_asks(item_value(others_of(aggregates_of(s))[n])),
            ) == item_type(on_row(q, t, Seq::empty()), others_of(aggregates_of(s))[n]),
    ensures
        known(to.columns@) == after_stage(q, t, s).columns,
        to.open == after_stage(q, t, s).open,
        !after_stage(q, t, s).open,
        after_stage(q, t, s).stored == Map::<Text, Text>::empty(),
{
    hide(covers_beside);
    hide(is_walked_beside);
    hide(at_work);
    hide(all_suit);
    hide(after_stage);
    hide(summary_columns);
    hide(made_type);
    hide(item_type);
    hide(beside_columns);
    hide(had_room);
    hide(walk_makes);
    hide(picks_beside);
    hide(is_meant);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_meant_columns(q, t, s, walked.calls);
    assert(summary_columns(q, t, s) == beside_columns(
        t.columns,
        picked_by(keys, the_pick(aggs)),
        shown_of(the_pick(aggs)),
        typed_of(aggs, walked.calls),
        picking_at(aggs),
    )) by {
        reveal(is_meant);
    }
    lemma_keyed(q, t, s);
    lemma_after_is(q, t, s);
    lemma_before(k, from, q, t);
    lemma_walk_made(k, from, after, walked, to, keys, aggs);
    lemma_made_columns(from, to, keys, aggs, walked);
}

} // verus!
