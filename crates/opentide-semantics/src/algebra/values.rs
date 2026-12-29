//! What `one`, `listed`, `key` and `two_to` (`crate::value`) give: a list of
//! one value is that value, a value that is no list is one element, keys of a
//! list as a part more, and the powers of two.
//!
//! Every language's proof states these about its own values; a proof cites
//! them here by path (`values::lemma_two_to(..)`), never by glob import.
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | a list of one is settled, and the same key as its value | `lemma_one_is_settled`, `lemma_one_is_the_same_key` (from `crate::value`) |
//! | a power of two is at least 1, grows, and adds up | `lemma_two_to` |
//! | the keys of a part more, of one value | `lemma_as_keys` |
//! | the elements of a value, and `one` of `missing` | `lemma_listed` |
//! | `as_text` of a list of one is that of its value | `lemma_as_text_one` |

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub use crate::value::{lemma_one_is_settled, lemma_one_is_the_same_key};

#[cfg(verus_keep_ghost)]
use crate::json::as_text;
#[cfg(verus_keep_ghost)]
use crate::keys::as_keys;
#[cfg(verus_keep_ghost)]
use crate::value::{Value, key, listed, one, two_to};

verus! {

/// A power of two is not nothing.
proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// Powers of two add up as their exponents do.
proof fn lemma_two_to_sum(n: nat, m: nat)
    ensures
        two_to(n + m) == two_to(n) * two_to(m),
    decreases m,
{
    if m > 0 {
        let k = (m - 1) as nat;
        lemma_two_to_sum(n, k);
        assert(n + k == (n + m - 1) as nat);
        let (a, b) = (two_to(n), two_to(k));
        assert(two_to(n + m) == 2 * (a * b));
        assert(two_to(m) == 2 * b);
        assert(2 * (a * b) == a * (2 * b)) by (nonlinear_arith);
    } else {
        assert(two_to(0) == 1);
        assert(two_to(n) * 1 == two_to(n));
    }
}

/// A power of two is at least 1, grows with its exponent, and the power of a
/// sum is the product.
pub proof fn lemma_two_to(n: nat, m: nat)
    ensures
        two_to(n) >= 1,
        n <= m ==> two_to(n) <= two_to(m),
        two_to(n + m) == two_to(n) * two_to(m),
{
    lemma_two_to_positive(n);
    lemma_two_to_sum(n, m);
    if n <= m {
        let d = (m - n) as nat;
        lemma_two_to_sum(n, d);
        lemma_two_to_positive(d);
        assert(two_to(n) <= two_to(n) * two_to(d)) by (nonlinear_arith)
            requires
                two_to(d) >= 1,
                two_to(n) >= 1,
        ;
    }
}

/// The keys of a part more are those of the rest and its key, and those of one
/// value are its key.
pub proof fn lemma_as_keys(a: Seq<Value>, x: Value, b: Seq<Value>, y: Value)
    ensures
        as_keys(a.push(x)) == as_keys(b.push(y)) <==> as_keys(a) == as_keys(b) && key(x) == key(y),
        as_keys(seq![x]) == as_keys(seq![y]) <==> key(x) == key(y),
{
    assert(as_keys(a.push(x)) =~= as_keys(a).push(key(x)));
    assert(as_keys(b.push(y)) =~= as_keys(b).push(key(y)));
    assert(as_keys(seq![x]) =~= seq![key(x)]);
    assert(as_keys(seq![y]) =~= seq![key(y)]);
    if as_keys(a.push(x)) == as_keys(b.push(y)) {
        let (p, q) = (as_keys(a).push(key(x)), as_keys(b).push(key(y)));
        assert(p.drop_last() =~= as_keys(a));
        assert(q.drop_last() =~= as_keys(b));
        assert(p.last() == key(x) && q.last() == key(y));
    }
    if as_keys(seq![x]) == as_keys(seq![y]) {
        assert(seq![key(x)][0] == seq![key(y)][0]);
    }
}

/// A value that is no list is one element, and `missing` is `missing` as a list of one.
pub proof fn lemma_listed(v: Value)
    ensures
        listed(Value::Missing) == seq![Value::Missing],
        !(v is List) ==> listed(v) == seq![v],
        one(Value::Missing) == Value::Missing,
{
}

/// A list of one has the text of its value.
pub proof fn lemma_as_text_one(v: Value)
    ensures
        as_text(one(v)) == as_text(v),
{
    lemma_one_is_settled(v);
}

} // verus!
