//! The aggregate of `list`: the first 100 values of a field in the order of the table.
//!
//! What is proved: it is one of which
//! [`lemma_list_told`](super::counted_lists::lemma_list_told) says what it gives.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::counted::{field_members, lemma_field_members};
#[cfg(verus_keep_ghost)]
use super::counted_lists::as_listing;
#[cfg(verus_keep_ghost)]
use super::counted_turns::runs_so;
#[cfg(verus_keep_ghost)]
use super::firsts::counts;
use super::headed::limited;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::table::{Running, runs_by};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_agg_plain, lemma_aggregate_says, says_aggregate, says_order};
#[cfg(verus_keep_ghost)]
use crate::made::{put_in, says_term};
use crate::profile::Profile;

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The most values that a list has (`limits.conf`, `list_maxsize`).
#[verus_verify]
const MOST: u32 = 100;

verus! {

/// It is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_list_read(
    name: Text,
    t: Term,
    most: formal::Json,
    order: formal::Json,
    one: formal::Json,
    two: formal::Json,
    three: formal::Json,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        one is Object,
        field_members(one, name, "list"@, t),
        has_key(one, "elements"@),
        counts(most, 100),
        put_in(one, "max"@, most, two),
        put_in(two, "order"@, order, three),
        put_in(three, "empty"@, formal::Json::Str("missing"@), j),
        says_aggregate(j, a),
    ensures
        a.name == name,
        a.of matches Some(x) && says_term(t.formal(), x),
        as_listing(a),
        a.order matches Some(o) && says_order(order, o),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "empty"];
    assert("where"@.len() == 5 && "order"@.len() == 5 && "empty"@.len() == 5);
    assert("where"@[0] != "order"@[0] && "where"@[0] != "empty"@[0]);
    assert("order"@[0] != "empty"@[0]);
    assert("max"@ != "order"@ && "max"@ != "empty"@ && "max"@.len() == 3);
    assert("agg"@.len() == 3 && "agg"@[0] != "max"@[0]);
    assert("elements"@.len() == 8 && "estimate"@.len() == 8);
    assert("name"@.len() == 4 && "of"@.len() == 2);
    lemma_aggregate_says(j, a);
    assert(get(j, "agg"@) == get(three, "agg"@) && get(two, "agg"@) == get(one, "agg"@));
    assert(get(three, "agg"@) == get(two, "agg"@));
    lemma_agg_plain(j, a.agg, "list"@);
    assert(get(j, "name"@) == get(three, "name"@) && get(two, "name"@) == get(one, "name"@));
    assert(get(three, "name"@) == get(two, "name"@));
    assert(get(j, "of"@) == get(three, "of"@) && get(two, "of"@) == get(one, "of"@));
    assert(get(three, "of"@) == get(two, "of"@));
    assert(get(j, "where"@) == get(three, "where"@) && get(two, "where"@) == get(one, "where"@));
    assert(get(three, "where"@) == get(two, "where"@));
    assert(get(j, "elements"@) == get(three, "elements"@));
    assert(get(three, "elements"@) == get(two, "elements"@));
    assert(get(two, "elements"@) == get(one, "elements"@));
    assert(get(j, "estimate"@) == get(three, "estimate"@));
    assert(get(three, "estimate"@) == get(two, "estimate"@));
    assert(get(two, "estimate"@) == get(one, "estimate"@));
    assert(get(j, "max"@) == get(three, "max"@) && get(three, "max"@) == get(two, "max"@));
    assert(get(j, "order"@) == get(three, "order"@));
}

} // verus!

/// The aggregate, in the order of the table.
#[verus_spec(r =>
    ensures
        forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) ==> {
            &&& a.name == name@
            &&& a.of matches Some(x) && says_term(of.formal(), x)
            &&& as_listing(a)
            &&& runs_so(table.order, a)
        },
)]
pub(super) fn listing(profile: &Profile, name: &str, of: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = of; let ghost agg = Agg::List(of); }
    let one = Aggregate::new(name, Agg::List(of)).with("elements", "each");
    let most = limited(MOST, false);
    let order = table.running(profile);
    proof_decl! { let ghost (first, n, by) = (one.formal(), most.formal(), order.formal()); }
    let two = one.with("max", most);
    proof_decl! { let ghost second = two.formal(); }
    let three = two.with("order", order);
    proof_decl! { let ghost third = three.formal(); }
    let r = three.with("empty", "missing");
    proof! {
        lemma_field_members(name@, "list"@, agg, t, first);
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies {
            &&& a.name == name@
            &&& a.of matches Some(x) && says_term(t.formal(), x)
            &&& as_listing(a)
            &&& runs_so(table.order, a)
        } by {
            lemma_list_read(name@, t, n, by, first, second, third, r.formal(), a);
        }
    }
    r
}
