//! The names of the columns that keys are kept in.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::stages::digits;
#[cfg(verus_keep_ghost)]
use super::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::ways::*;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, own};
use vstd::prelude::*;

verus! {

// ---- The names of the columns
/// The column of the module's own that the key with this number keeps.
pub(in crate::cql) open spec fn order_name(n: nat) -> Text {
    "$order"@ + digits(n)
}

/// Digits of a number: the last one and those before.
proof fn lemma_digits(n: nat)
    ensures
        digits(n).len() >= 1,
        n >= 10 <==> digits(n).len() >= 2,
        forall|i: int| 0 <= i < digits(n).len() ==> '0' <= #[trigger] digits(n)[i] <= '9',
        digits(n).last() as u32 == '0' as u32 + n % 10,
        n >= 10 ==> digits(n).drop_last() == digits(n / 10),
    decreases n,
{
    if n >= 10 {
        lemma_digits(n / 10);
        assert(digits(n).drop_last() =~= digits(n / 10));
    }
}

/// Two numbers have two texts.
pub proof fn lemma_digits_apart(a: nat, b: nat)
    requires
        digits(a) == digits(b),
    ensures
        a == b,
    decreases a,
{
    lemma_digits(a);
    lemma_digits(b);
    assert(a % 10 == b % 10);
    if a >= 10 {
        assert(b >= 10);
        lemma_digits_apart(a / 10, b / 10);
    } else {
        assert(b < 10);
    }
}

/// Two numbers make two names.
pub(in crate::cql) proof fn lemma_order_names_apart(a: nat, b: nat)
    requires
        a != b,
    ensures
        order_name(a) != order_name(b),
{
    if order_name(a) == order_name(b) {
        let n = "$order"@.len() as int;
        assert(order_name(a).skip(n) =~= digits(a));
        assert(order_name(b).skip(n) =~= digits(b));
        lemma_digits_apart(a, b);
    }
}

/// The column of a key is one of the module's own that reads what stands in it, and
/// is none of the event's.
pub(in crate::cql) proof fn lemma_order_name(n: nat)
    ensures
        plain_column(order_name(n)),
        !of_the_event(order_name(n)),
        order_name(n) != "$time"@,
{
    reveal_strlit("$order");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    lemma_digits(n);
    let c = order_name(n);
    assert(c[0] == '$' && c[1] == 'o');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i');
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] != '.' by {
        if i >= 6 {
            assert(c[i] == digits(n)[i - 6]);
        }
    }
}

} // verus!
