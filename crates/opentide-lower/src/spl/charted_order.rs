//! An order that [`chart_order`] allows: whatever keys there are, they can be put so that none
//! is after a later one. Only ghost code: a normal build has none of it.
use opentide_semantics::env::is_order;
use opentide_semantics::value::{Order, Text, Value, key, keys, texts};
use vstd::prelude::*;

use super::meaning::stages::statistics::{amount, chart_order, groups_order, number_order};
use crate::told::rows::{lemma_key_chain, lemma_key_turn};

verus! {

/// Which part a key is in: the empty text, the numbers, the texts that do not begin past `9`, and
/// the others.
spec fn part(a: Text) -> int {
    if a.len() == 0 {
        0
    } else if amount(Value::Str(a)) is Some {
        1
    } else if a[0] <= '9' {
        2
    } else {
        3
    }
}

/// Whether a key may come before another, or is it.
spec fn leq(a: Text, b: Text) -> bool {
    part(a) < part(b) || part(a) == part(b) && if part(a) == 1 {
        !(number_order(amount(Value::Str(a))->0, amount(Value::Str(b))->0) is After)
    } else {
        !(texts(a, b) is After)
    }
}

proof fn lemma_text_keys(a: Text, b: Text, c: Text)
    ensures
        texts(a, b) is After ==> !(texts(b, a) is After),
        !(texts(a, b) is After) && !(texts(b, c) is After) ==> !(texts(a, c) is After),
{
    lemma_key_turn(opentide_semantics::value::Key::Str(a), opentide_semantics::value::Key::Str(b));
    lemma_key_chain(
        opentide_semantics::value::Key::Str(a),
        opentide_semantics::value::Key::Str(b),
        opentide_semantics::value::Key::Str(c),
    );
    reveal_with_fuel(keys, 2);
}

proof fn lemma_leq(a: Text, b: Text, c: Text)
    ensures
        leq(a, b) || leq(b, a),
        leq(a, b) && leq(b, c) ==> leq(a, c),
{
    lemma_text_keys(a, b, c);
    lemma_text_keys(b, a, c);
    if part(a) == 1 && part(b) == 1 {
        let (x, y) = (amount(Value::Str(a))->0, amount(Value::Str(b))->0);
        lemma_key_turn(key(x), key(y));
        if part(c) == 1 {
            lemma_key_chain(key(x), key(y), key(amount(Value::Str(c))->0));
        }
    }
}

/// What `chart` puts after is not allowed before.
proof fn lemma_allowed(a: Text, b: Text)
    requires
        leq(a, b),
    ensures
        !(chart_order(a, b) is After),
{
    reveal_with_fuel(texts, 2);
}

/// Whether one place may come before another: by its key, and of keys that stand equal by its
/// number.
spec fn placed(k: spec_fn(int) -> Text) -> spec_fn(int, int) -> bool {
    |i: int, j: int| leq(k(i), k(j)) && (leq(k(j), k(i)) ==> i <= j)
}

proof fn lemma_total(k: spec_fn(int) -> Text)
    ensures
        vstd::relations::total_ordering(placed(k)),
{
    let r = placed(k);
    assert forall|i: int| #[trigger] r(i, i) by {
        lemma_leq(k(i), k(i), k(i));
    }
    assert forall|i: int, j: int| #[trigger] r(i, j) && #[trigger] r(j, i) implies i == j by {}
    assert forall|i: int, j: int, l: int| #[trigger] r(i, j) && #[trigger] r(j, l) implies r(
        i,
        l,
    ) by {
        lemma_leq(k(i), k(j), k(l));
        lemma_leq(k(j), k(l), k(i));
        lemma_leq(k(l), k(i), k(j));
    }
    assert forall|i: int, j: int| #[trigger] r(i, j) || #[trigger] r(j, i) by {
        lemma_leq(k(i), k(j), k(i));
    }
}

/// Two keys in that order are two groups that `chart` may have so.
proof fn lemma_pair(a: Seq<Text>, b: Seq<Text>)
    requires
        a.len() == 1,
        b.len() == 1,
        leq(a[0], b[0]),
    ensures
        !(groups_order(a, b, true) is After),
{
    hide(leq);
    hide(chart_order);
    lemma_allowed(a[0], b[0]);
    reveal_with_fuel(groups_order, 2);
    assert(a.drop_last().len() == 0);
}

/// The places of some groups by one key in an order that `chart` allows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_chart_places(ks: Seq<Seq<Text>>) -> (p: Seq<int>)
    requires
        forall|i: int| 0 <= i < ks.len() ==> (#[trigger] ks[i]).len() == 1,
    ensures
        is_order(p, ks.len()),
        forall|i: int| 0 <= i < ks.len() ==> #[trigger] p.contains(i),
        forall|i: int, j: int|
            0 <= i < j < ks.len() ==> !(groups_order(
                ks[#[trigger] p[i]],
                ks[#[trigger] p[j]],
                true,
            ) is After),
{
    hide(leq);
    hide(groups_order);
    let n = ks.len();
    let k = |i: int| ks[i][0];
    let all = Seq::new(n, |i: int| i);
    let r = placed(k);
    lemma_total(k);
    all.lemma_sort_by_ensures(r);
    let p = all.sort_by(r);
    p.to_multiset_ensures();
    all.to_multiset_ensures();
    assert(all.no_duplicates());
    all.lemma_multiset_has_no_duplicates();
    assert forall|x: int| p.to_multiset().contains(x) implies p.to_multiset().count(x) == 1 by {}
    p.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] p[i] < n by {
        assert(p.contains(p[i]));
        assert(all.contains(p[i]));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] p.contains(i) by {
        assert(all[i] == i);
        assert(all.contains(i));
        assert(all.to_multiset().count(i) > 0);
        assert(p.to_multiset().count(i) > 0);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies !(groups_order(
        ks[#[trigger] p[i]],
        ks[#[trigger] p[j]],
        true,
    ) is After) by {
        assert(r(p[i], p[j]));
        let (a, b) = (ks[p[i]], ks[p[j]]);
        assert(a.len() == 1 && b.len() == 1);
        lemma_pair(a, b);
    }
    p
}

} // verus!
