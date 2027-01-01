//! `top()` over plain sequences: the groups that the nodes keep by their exact counts, with
//! the numbers that they show, are rows of `top()`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, keys, two_to};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cql::stages::aggregates::{
    all_of_kinds, by_fields, combined, complete, fits, grouping, in_a_group, key_row, more,
    nothing, of_a_kind, ranked, same_keys, top_exact, top_rows, weigh_count, weight_of,
};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::{Event, Events, set};

verus! {

/// The groups that `keep` gives by their exact weights: as many as the limit, where there
/// are so many, and no group left out weighs more than one of them.
pub open spec fn greatest(
    present: Events,
    groups: Seq<Seq<int>>,
    weigh: spec_fn(Events) -> Value,
    limit: nat,
    kept: Seq<int>,
) -> bool {
    &&& kept.no_duplicates()
    &&& forall|i: int| 0 <= i < kept.len() ==> 0 <= #[trigger] kept[i] < groups.len()
    &&& kept.len() == if groups.len() < limit {
        groups.len()
    } else {
        limit
    }
    &&& forall|g: int, i: int|
        0 <= g < groups.len() && !kept.contains(g) && 0 <= i < kept.len() ==> !more(
            #[trigger] weight_of(present, groups, weigh, g),
            weight_of(present, groups, weigh, #[trigger] kept[i]),
        )
}

/// The groups shown: some of those kept, the greatest number first. Where `exact`, every
/// one of them, each with its weight.
pub open spec fn shown_of(
    present: Events,
    groups: Seq<Seq<int>>,
    weigh: spec_fn(Events) -> Value,
    kept: Seq<int>,
    shown: Seq<int>,
    said: Seq<Value>,
    exact: bool,
) -> bool {
    &&& shown.no_duplicates()
    &&& forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i])
    &&& said.len() == shown.len()
    &&& forall|i: int, j: int|
        0 <= i < j < shown.len() ==> !more(#[trigger] said[j], #[trigger] said[i])
    &&& exact ==> shown.len() == kept.len() && forall|i: int|
        0 <= i < shown.len() ==> #[trigger] said[i] == weight_of(present, groups, weigh, shown[i])
}

/// A filter of places that are all different holds no place twice.
proof fn lemma_filter_once(s: Seq<int>, p: spec_fn(int) -> bool)
    requires
        s.no_duplicates(),
    ensures
        s.filter(p).no_duplicates(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert(rest.no_duplicates());
        lemma_filter_once(rest, p);
        if p(s.last()) {
            assert(!rest.filter(p).contains(s.last())) by {
                if rest.filter(p).contains(s.last()) {
                    rest.lemma_filter_contains_rev(p, s.last());
                    let i = choose|i: int| 0 <= i < rest.len() && rest[i] == s.last();
                    assert(s[i] == s[s.len() - 1]);
                }
            }
        }
    }
}

/// What the nodes keep and show is a ranking of `top()`.
pub proof fn lemma_top_ranked(
    present: Events,
    groups: Seq<Seq<int>>,
    weigh: spec_fn(Events) -> Value,
    limit: nat,
    kept: Seq<int>,
    shown: Seq<int>,
    said: Seq<Value>,
    exact: bool,
)
    requires
        greatest(present, groups, weigh, limit, kept),
        shown_of(present, groups, weigh, kept, shown, said, exact),
    ensures
        ranked(present, groups, weigh, limit, shown, said, exact),
{
    kept.unique_seq_to_set();
    shown.unique_seq_to_set();
    assert(shown.to_set().subset_of(kept.to_set())) by {
        assert forall|g: int| shown.to_set().contains(g) implies kept.to_set().contains(g) by {
            let i = choose|i: int| 0 <= i < shown.len() && shown[i] == g;
            assert(kept.contains(shown[i]));
        }
    }
    vstd::set_lib::lemma_len_subset(shown.to_set(), kept.to_set());
    assert forall|i: int| 0 <= i < shown.len() implies 0 <= #[trigger] shown[i] < groups.len() by {
        assert(kept.contains(shown[i]));
    }
    if exact {
        vstd::set_lib::lemma_subset_equality(shown.to_set(), kept.to_set());
        assert forall|g: int, i: int|
            0 <= g < groups.len() && !shown.contains(g) && 0 <= i < shown.len() implies !more(
            #[trigger] weight_of(present, groups, weigh, g),
            #[trigger] said[i],
        ) by {
            assert(!shown.to_set().contains(g));
            assert(!kept.contains(g));
            assert(kept.contains(shown[i]));
            let j = choose|j: int| 0 <= j < kept.len() && kept[j] == shown[i];
            assert(!more(
                weight_of(present, groups, weigh, g),
                weight_of(present, groups, weigh, kept[j]),
            ));
        }
    } else {
        assert forall|i: int| 0 <= i < shown.len() implies Seq::new(
            groups.len(),
            |g: int| g,
        ).filter(
            |g: int|
                more(
                    weight_of(present, groups, weigh, g),
                    weight_of(present, groups, weigh, #[trigger] shown[i]),
                ),
        ).len() < limit by {
            let top = weight_of(present, groups, weigh, shown[i]);
            let all = Seq::new(groups.len(), |g: int| g);
            let over = |g: int| more(weight_of(present, groups, weigh, g), top);
            let above = all.filter(over);
            assert(all.no_duplicates());
            lemma_filter_once(all, over);
            above.unique_seq_to_set();
            lemma_keys(key(top), key(top));
            assert(kept.contains(shown[i]));
            let j = choose|j: int| 0 <= j < kept.len() && kept[j] == shown[i];
            assert(above.to_set().subset_of(kept.to_set().remove(shown[i]))) by {
                assert forall|g: int| #[trigger]
                    above.to_set().contains(g) implies kept.to_set().remove(shown[i]).contains(
                    g,
                ) by {
                    let n = choose|n: int| 0 <= n < above.len() && above[n] == g;
                    all.lemma_filter_pred(over, n);
                    all.lemma_filter_contains_rev(over, g);
                    let m = choose|m: int| 0 <= m < all.len() && all[m] == g;
                    assert(over(g));
                    if !kept.contains(g) {
                        assert(!more(
                            weight_of(present, groups, weigh, g),
                            weight_of(present, groups, weigh, kept[j]),
                        ));
                    }
                }
            }
            vstd::set_lib::lemma_len_subset(above.to_set(), kept.to_set().remove(shown[i]));
            assert(kept.to_set().contains(shown[i]));
        }
    }
}

/// A grouping of all the events by their keys has as many groups as there are kinds of key.
pub proof fn lemma_fits_groups(present: Events, fields: Seq<Text>, groups: Seq<Seq<int>>, most: nat)
    requires
        grouping(present, by_fields(fields), groups),
        complete(present, groups),
    ensures
        fits(present, fields, most) <==> groups.len() <= most,
{
    if groups.len() <= most {
        let kinds = Seq::new(groups.len(), |g: int| present[groups[g][0]]);
        assert forall|k: int| 0 <= k < present.len() implies of_a_kind(
            #[trigger] present[k],
            fields,
            kinds,
        ) by {
            assert(in_a_group(groups, k));
            let g = choose|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).contains(k);
            let i = choose|i: int| 0 <= i < groups[g].len() && groups[g][i] == k;
            assert(by_fields(fields)(present[groups[g][i]], present[groups[g][0]]));
            assert(same_keys(present[k], kinds[g], fields));
        }
        assert(all_of_kinds(present, fields, kinds));
    }
    if fits(present, fields, most) {
        let kinds = choose|kinds: Seq<Event>|
            kinds.len() <= most && #[trigger] all_of_kinds(present, fields, kinds);
        let kind = Seq::new(
            groups.len(),
            |g: int|
                choose|r: int|
                    0 <= r < kinds.len() && same_keys(
                        present[groups[g][0]],
                        #[trigger] kinds[r],
                        fields,
                    ),
        );
        assert forall|g: int| 0 <= g < groups.len() implies 0 <= #[trigger] kind[g] < kinds.len()
            && same_keys(present[groups[g][0]], kinds[kind[g]], fields) by {
            assert(groups[g].len() > 0);
            assert(0 <= groups[g][0] < present.len());
            assert(of_a_kind(present[groups[g][0]], fields, kinds));
        }
        assert forall|g: int, h: int| 0 <= g < h < kind.len() implies kind[g] != kind[h] by {
            if kind[g] == kind[h] {
                let a = present[groups[g][0]];
                let b = present[groups[h][0]];
                assert(same_keys(a, b, fields)) by {
                    assert forall|i: int| 0 <= i < fields.len() implies crate::cql::stages::same(
                        a(#[trigger] fields[i]),
                        b(fields[i]),
                    ) by {
                        let c = kinds[kind[g]];
                        assert(crate::cql::stages::same(a(fields[i]), c(fields[i])));
                        assert(crate::cql::stages::same(b(fields[i]), c(fields[i])));
                    }
                }
                assert(by_fields(fields)(a, b));
            }
        }
        assert(kind.no_duplicates());
        kind.unique_seq_to_set();
        vstd::set_lib::lemma_int_range(0, kinds.len() as int);
        assert(kind.to_set().subset_of(vstd::set_lib::set_int_range(0, kinds.len() as int)));
        vstd::set_lib::lemma_len_subset(
            kind.to_set(),
            vstd::set_lib::set_int_range(0, kinds.len() as int),
        );
    }
}

/// The rows made from what is kept and shown are the rows of `top()` without `rest`.
pub proof fn lemma_top_rows(
    present: Events,
    fields: Seq<Text>,
    limit: nat,
    weigh: spec_fn(Events) -> Value,
    name: Text,
    groups: Seq<Seq<int>>,
    kept: Seq<int>,
    shown: Seq<int>,
    said: Seq<Value>,
    labels: Seq<Event>,
    after: Events,
)
    requires
        grouping(present, by_fields(fields), groups),
        complete(present, groups),
        greatest(present, groups, weigh, limit, kept),
        shown_of(present, groups, weigh, kept, shown, said, groups.len() <= top_exact()),
        labels.len() == shown.len(),
        forall|i: int|
            0 <= i < shown.len() ==> key_row(
                #[trigger] labels[i],
                present[groups[shown[i]][0]],
                fields,
            ),
        after.len() == shown.len(),
        forall|i: int|
            0 <= i < shown.len() ==> combined(
                seq![labels[i], set(nothing(), name, said[i])],
                #[trigger] after[i],
            ),
    ensures
        top_rows(present, fields, limit, weigh, name, None, groups, shown, said, labels, after),
{
    lemma_fits_groups(present, fields, groups, top_exact());
    lemma_top_ranked(present, groups, weigh, limit, kept, shown, said, groups.len() <= top_exact());
}

/// A power of two is not nought.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// The first groups of an order that goes by their counts, the greatest first, are the
/// greatest by what `top()` weighs a group by without `sum` and `max`.
pub proof fn lemma_top_greatest(
    present: Events,
    groups: Seq<Seq<int>>,
    limit: nat,
    counts: Seq<int>,
    turn: Seq<int>,
)
    requires
        counts.len() == groups.len(),
        forall|g: int| 0 <= g < groups.len() ==> #[trigger] counts[g] == groups[g].len(),
        is_order(turn, groups.len()),
        forall|i: int, j: int|
            0 <= i < j < groups.len() ==> counts[#[trigger] turn[i]] >= counts[#[trigger] turn[j]],
    ensures
        greatest(
            present,
            groups,
            weigh_count(),
            limit,
            turn.take(
                if groups.len() < limit {
                    groups.len() as int
                } else {
                    limit as int
                },
            ),
        ),
{
    let n = if groups.len() < limit {
        groups.len() as int
    } else {
        limit as int
    };
    let kept = turn.take(n);
    assert(turn.no_duplicates());
    assert(kept.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < kept.len() && 0 <= j < kept.len() && i != j implies kept[i] != kept[j] by {
            assert(kept[i] == turn[i] && kept[j] == turn[j]);
        }
    }
    // An order of the groups has every one of them.
    turn.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, groups.len() as int);
    assert(turn.to_set().subset_of(vstd::set_lib::set_int_range(0, groups.len() as int))) by {
        assert forall|g: int| turn.to_set().contains(g) implies 0 <= g < groups.len() by {
            let i = choose|i: int| 0 <= i < turn.len() && turn[i] == g;
            assert(0 <= turn[i] < groups.len());
        }
    }
    vstd::set_lib::lemma_subset_equality(
        turn.to_set(),
        vstd::set_lib::set_int_range(0, groups.len() as int),
    );
    lemma_two_to(1074);
    let weigh = weigh_count();
    assert forall|g: int, i: int|
        0 <= g < groups.len() && !kept.contains(g) && 0 <= i < kept.len() implies !more(
        #[trigger] weight_of(present, groups, weigh, g),
        weight_of(present, groups, weigh, #[trigger] kept[i]),
    ) by {
        assert(vstd::set_lib::set_int_range(0, groups.len() as int).contains(g));
        assert(turn.to_set().contains(g));
        let p = choose|p: int| 0 <= p < turn.len() && turn[p] == g;
        if p < n {
            assert(kept[p] == g);
        }
        assert(kept[i] == turn[i]);
        let k = turn[i];
        assert(0 <= turn[i] < groups.len());
        assert(counts[turn[i]] >= counts[turn[p]]);
        let (a, b, t) = (counts[g], counts[k], two_to(1074) as int);
        assert(weight_of(present, groups, weigh, g) == Value::Int(a));
        assert(weight_of(present, groups, weigh, k) == Value::Int(b));
        assert(a * t <= b * t) by (nonlinear_arith)
            requires
                a <= b,
                t > 0,
        ;
        assert(key(Value::Int(a)) == Key::Number(a * t));
        assert(key(Value::Int(b)) == Key::Number(b * t));
        reveal_with_fuel(keys, 2);
    }
}

} // verus!
