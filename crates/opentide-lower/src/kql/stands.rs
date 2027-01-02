//! The hidden columns of a grouped row that aggregate calls stand as (#5243): their names,
//! which calls an expression reads so, and what a row holds of them.
//!
//! Verus: pending #5243
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{decimal_text, lemma_decimal_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::convert::joined_name;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::grouped::{boxed_aggregate, is_aggregate};
#[cfg(verus_keep_ghost)]
use super::meaning::tables::rows::number_text;
use super::types::Type;

verus! {

/// The number that stands for a type in such a name.
pub(in crate::kql) open spec fn type_number(ty: Type) -> nat {
    match ty {
        Type::Str => 0,
        Type::Int => 1,
        Type::Long => 2,
        Type::Real => 3,
        Type::Bool => 4,
        Type::Time => 5,
        Type::Span => 6,
        Type::Guid => 7,
        Type::Dyn => 8,
        Type::Unknown => 9,
    }
}

/// The column that an aggregate call of a type, written at a byte, stands as.
pub(in crate::kql) open spec fn stand_name(ty: Type, start: nat) -> Text {
    "agg"@ + "::"@ + number_text(type_number(ty)) + "::"@ + number_text(start)
}

/// What a row holds of the calls that stand as columns: with none listed the row is of no
/// group; with a list, it is of a group and holds just the columns of the calls listed, each
/// written at a byte of its own.
pub(in crate::kql) open spec fn stands_so(stands: Option<Seq<(usize, Type)>>, q: Asked) -> bool {
    match stands {
        None => q.group is None,
        Some(list) => {
            &&& q.group is Some
            &&& forall|ty: Type, start: nat|
                #![trigger stand_name(ty, start)]
                as_map(q.row).dom().contains(stand_name(ty, start)) <==> exists|i: int|
                    0 <= i < list.len() && (#[trigger] list[i]).0 as nat == start && list[i].1 == ty
            &&& forall|i: int, j: int|
                0 <= i < j < list.len() ==> (#[trigger] list[i]).0 != (#[trigger] list[j]).0
        },
    }
}

/// Two calls of another type or at another byte stand as two columns.
pub(in crate::kql) proof fn lemma_stand_names_apart(a: Type, m: nat, b: Type, n: nat)
    ensures
        stand_name(a, m) == stand_name(b, n) ==> a == b && m == n,
{
    if stand_name(a, m) == stand_name(b, n) {
        reveal_strlit("agg");
        reveal_strlit("::");
        let (s, t) = (stand_name(a, m), stand_name(b, n));
        let (x, y) = (type_number(a), type_number(b));
        assert(number_text(x).len() == 1 && number_text(x)[0] == (48 + x) as char);
        assert(number_text(y).len() == 1 && number_text(y)[0] == (48 + y) as char);
        assert(s[5] == number_text(x)[0]);
        assert(t[5] == number_text(y)[0]);
        assert(x == y);
        assert(number_text(m) =~= s.subrange(8, s.len() as int));
        assert(number_text(n) =~= t.subrange(8, t.len() as int));
        lemma_decimal_text(m);
        lemma_decimal_text(n);
    }
}

/// `tostring` and `extract` are no aggregates.
pub(in crate::kql) proof fn lemma_are_of_a_row()
    ensures
        !is_aggregate("tostring"@),
        !is_aggregate("extract"@),
{
    reveal(is_aggregate);
    reveal(boxed_aggregate);
    reveal_strlit("count");
    reveal_strlit("countif");
    reveal_strlit("sum");
    reveal_strlit("sumif");
    reveal_strlit("avg");
    reveal_strlit("avgif");
    reveal_strlit("min");
    reveal_strlit("minif");
    reveal_strlit("max");
    reveal_strlit("maxif");
    reveal_strlit("dcount");
    reveal_strlit("dcountif");
    reveal_strlit("count_distinct");
    reveal_strlit("count_distinctif");
    reveal_strlit("make_list");
    reveal_strlit("makelist");
    reveal_strlit("make_list_if");
    reveal_strlit("make_set");
    reveal_strlit("makeset");
    reveal_strlit("make_set_if");
    reveal_strlit("stdev");
    reveal_strlit("stdevif");
    reveal_strlit("stdevp");
    reveal_strlit("variance");
    reveal_strlit("varianceif");
    reveal_strlit("variancep");
    reveal_strlit("variancepif");
    reveal_strlit("percentile");
    reveal_strlit("anyif");
    reveal_strlit("take_anyif");
    reveal_strlit("arg_max");
    reveal_strlit("arg_min");
    reveal_strlit("argmax");
    reveal_strlit("argmin");
    reveal_strlit("take_any");
    reveal_strlit("any");
    reveal_strlit("percentiles");
    reveal_strlit("hll_merge");
    reveal_strlit("binary_all_and");
    reveal_strlit("binary_all_or");
    reveal_strlit("binary_all_xor");
    reveal_strlit("buildschema");
    reveal_strlit("make_bag");
    reveal_strlit("make_bag_if");
    reveal_strlit("make_dictionary");
    reveal_strlit("make_list_with_nulls");
    reveal_strlit("hll");
    reveal_strlit("hll_if");
    reveal_strlit("percentilesw");
    reveal_strlit("percentilesw_array");
    reveal_strlit("tdigest");
    reveal_strlit("tdigest_merge");
    reveal_strlit("covariance");
    reveal_strlit("covarianceif");
    reveal_strlit("covariancep");
    reveal_strlit("covariancepif");
    reveal_strlit("percentilew");
    reveal_strlit("percentiles_array");
    reveal_strlit("tostring");
    reveal_strlit("extract");
}

} // verus!

/// The number that stands for a type.
#[verus_spec(r =>
    ensures
        r as nat == type_number(ty),
)]
fn number_of(ty: Type) -> u64 {
    match ty {
        Type::Str => 0,
        Type::Int => 1,
        Type::Long => 2,
        Type::Real => 3,
        Type::Bool => 4,
        Type::Time => 5,
        Type::Span => 6,
        Type::Guid => 7,
        Type::Dyn => 8,
        Type::Unknown => 9,
    }
}

/// [`stand_name`], as the walk writes it.
#[verus_spec(r =>
    ensures
        r@ == stand_name(ty, start as nat),
)]
pub(super) fn stand_name_of(ty: Type, start: usize) -> String {
    joined_name(
        &joined_name("agg", &decimal_of(number_of(ty))),
        &decimal_of(start as u64),
    )
}

/// Whether a function of KQL is an aggregate of its group.
#[verus_spec(r =>
    ensures
        r == is_aggregate(name@),
)]
pub(super) fn is_aggregating(name: &str) -> bool {
    proof! {
        reveal(is_aggregate);
        reveal(boxed_aggregate);
    }
    name == "count"
        || name == "countif"
        || name == "sum"
        || name == "sumif"
        || name == "avg"
        || name == "avgif"
        || name == "min"
        || name == "minif"
        || name == "max"
        || name == "maxif"
        || name == "dcount"
        || name == "dcountif"
        || name == "count_distinct"
        || name == "count_distinctif"
        || name == "make_list"
        || name == "makelist"
        || name == "make_list_if"
        || name == "make_set"
        || name == "makeset"
        || name == "make_set_if"
        || name == "stdev"
        || name == "stdevif"
        || name == "stdevp"
        || name == "variance"
        || name == "varianceif"
        || name == "variancep"
        || name == "variancepif"
        || name == "percentile"
        || name == "anyif"
        || name == "take_anyif"
        || name == "arg_max"
        || name == "arg_min"
        || name == "argmax"
        || name == "argmin"
        || name == "take_any"
        || name == "any"
        || name == "percentiles"
        || name == "hll_merge"
        || name == "binary_all_and"
        || name == "binary_all_or"
        || name == "binary_all_xor"
        || name == "buildschema"
        || name == "make_bag"
        || name == "make_bag_if"
        || name == "make_dictionary"
        || name == "make_list_with_nulls"
        || name == "hll"
        || name == "hll_if"
        || name == "percentilesw"
        || name == "percentilesw_array"
        || name == "tdigest"
        || name == "tdigest_merge"
        || name == "covariance"
        || name == "covarianceif"
        || name == "covariancep"
        || name == "covariancepif"
        || name == "percentilew"
        || name == "percentiles_array"
}

/// The type of the call listed at a byte.
#[verus_spec(r =>
    ensures
        match r {
            Some(ty) => list@.contains((start, ty)),
            None => forall|i: int| 0 <= i < list@.len() ==> (#[trigger] list@[i]).0 != start,
        },
)]
pub(super) fn standing(list: &[(usize, Type)], start: usize) -> Option<Type> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= list@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j]).0 != start,
        decreases list@.len() - i,
    ))]
    while i < list.len() {
        if list[i].0 == start {
            proof! { assert(list@[i as int] == (start, list@[i as int].1)); }
            return Some(list[i].1);
        }
        i += 1;
    }
    None
}
