//! Whether a module's JSON says why each open value and each bound is there,
//! as `opentide_semantics::explained` has it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, holds_a_constant, holds_names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::explained::{
    self as formal_rule, bounds_explained, gives_a_reason, opens_explained, values_explained,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

use crate::canonical::{has, is_constant};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, members};
use crate::shape::{Problem, find, lacks, name};
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, sound};

/// Whether an object has a reason.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> gives_a_reason(json(*j)),
)]
fn reason(j: &Json) -> Result<(), Problem> {
    let Some(why) = find(j, "reason") else {
        return Err(lacks(j, "reason"));
    };
    name(why)?;
    Ok(())
}

/// Whether every open value in a part of a module has one.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> opens_explained(json(*j)),
    decreases *j, 1nat,
)]
fn opens(j: &Json) -> Result<(), Problem> {
    proof! {
        lemma_inside(*j);
        lemma_leaf(json(*j));
    }
    match &j.kind {
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    json(*j) == formal::Json::List(jsons(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound(#[trigger] of@[k]),
                    forall|k: int| 0 <= k < i ==> opens_explained(#[trigger] jsons(of@)[k]),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    lemma_not_all(json(*j), jsons(of@), i as int);
                    assert(jsons(of@)[i as int] == json(of@[i as int]));
                }
                opens(&of[i])?;
                i += 1;
            }
        }
        Kind::Object(of) => {
            if has(j, "open") {
                reason(j)?;
            }
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    sound(*j),
                    j.kind == Kind::Object(*of),
                    json(*j) == formal::Json::Object(members(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound((#[trigger] of@[k]).1),
                    forall|k: int| 0 <= k < i ==> member_explained(json(*j), #[trigger] members(of@)[k]),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let key = of[i].0.as_str();
                proof! {
                    lemma_object(json(*j));
                    assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
                }
                if !is_constant(j, key) {
                    if key == "plans" || key == "tokenizers" || key == "names" {
                        values(&of[i].1)?;
                    } else {
                        opens(&of[i].1)?;
                    }
                }
                i += 1;
            }
        }
        _ => {}
    }
    Ok(())
}

verus! {

/// A list is explained when each of its values is.
proof fn lemma_list(j: formal::Json)
    requires
        j is List,
    ensures
        opens_explained(j) <==> forall|i: int|
            0 <= i < (j->List_0).len() ==> opens_explained(#[trigger] (j->List_0)[i]),
        values_explained(j) <==> forall|i: int|
            0 <= i < (j->List_0).len() ==> opens_explained(#[trigger] (j->List_0)[i]),
{
    reveal(opens_explained);
    reveal(values_explained);
}

/// An object is when it has a reason where it is an open value, and each of its
/// members is explained.
proof fn lemma_object(j: formal::Json)
    requires
        j is Object,
    ensures
        opens_explained(j) <==> (has_key(j, "open"@) ==> gives_a_reason(j)) && forall|i: int|
            0 <= i < (j->Object_0).len() ==> member_explained(j, #[trigger] (j->Object_0)[i]),
        values_explained(j) <==> forall|i: int|
            0 <= i < (j->Object_0).len() ==> opens_explained((#[trigger] (j->Object_0)[i]).1),
{
    reveal(opens_explained);
    reveal(values_explained);
    let of = j->Object_0;
    if opens_explained(j) {
        assert forall|i: int| 0 <= i < of.len() implies member_explained(j, #[trigger] of[i]) by {}
    }
}

/// What holds nothing is explained; what does, as its values say.
proof fn lemma_leaf(j: formal::Json)
    ensures
        !(j is List) && !(j is Object) ==> opens_explained(j) && values_explained(j),
        j is List ==> (opens_explained(j) <==> forall|i: int|
            0 <= i < (j->List_0).len() ==> opens_explained(#[trigger] (j->List_0)[i])),
        j is List ==> (values_explained(j) <==> opens_explained(j)),
        j is Object ==> (opens_explained(j) <==> (has_key(j, "open"@) ==> gives_a_reason(j))
            && forall|i: int|
            0 <= i < (j->Object_0).len() ==> member_explained(j, #[trigger] (j->Object_0)[i])),
        j is Object ==> (values_explained(j) <==> forall|i: int|
            0 <= i < (j->Object_0).len() ==> opens_explained((#[trigger] (j->Object_0)[i]).1)),
{
    reveal(opens_explained);
    reveal(values_explained);
    if j is List {
        lemma_list(j);
    }
    if j is Object {
        lemma_object(j);
    }
}

/// Whether the bounds are explained, by those there are.
proof fn lemma_bounds(j: formal::Json, of: Seq<formal::Json>)
    requires
        get(j, "bounds"@) == Some(formal::Json::List(of)),
    ensures
        bounds_explained(j) <==> forall|i: int|
            0 <= i < of.len() ==> gives_a_reason(#[trigger] of[i]),
{
    reveal(bounds_explained);
    let j_of = get(j, "bounds"@)->0;
    assert(j_of->List_0 == of);
    if bounds_explained(j) {
        assert forall|i: int| 0 <= i < of.len() implies gives_a_reason(#[trigger] of[i]) by {}
    }
    if forall|i: int| 0 <= i < of.len() ==> gives_a_reason(#[trigger] of[i]) {
        assert(bounds_explained(j));
    }
}

/// Whether a member of an object is explained.
spec fn member_explained(j: formal::Json, one: (Seq<char>, formal::Json)) -> bool {
    ||| holds_a_constant(j, one.0)
    ||| if holds_names(one.0) {
        values_explained(one.1)
    } else {
        opens_explained(one.1)
    }
}

} // verus!

verus! {

/// A list is not explained when one of its values is not.
proof fn lemma_not_all(j: formal::Json, of: Seq<formal::Json>, i: int)
    requires
        j == formal::Json::List(of),
        0 <= i < of.len(),
    ensures
        !opens_explained(of[i]) ==> !opens_explained(j) && !values_explained(j),
{
    lemma_list(j);
    assert((j->List_0)[i] == of[i]);
}

} // verus!

/// The same of an object whose keys are names.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> values_explained(json(*j)),
    decreases *j, 0nat,
)]
fn values(j: &Json) -> Result<(), Problem> {
    proof! {
        lemma_inside(*j);
        lemma_leaf(json(*j));
    }
    match &j.kind {
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    json(*j) == formal::Json::List(jsons(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound(#[trigger] of@[k]),
                    forall|k: int| 0 <= k < i ==> opens_explained(#[trigger] jsons(of@)[k]),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    lemma_not_all(json(*j), jsons(of@), i as int);
                    assert(jsons(of@)[i as int] == json(of@[i as int]));
                }
                opens(&of[i])?;
                i += 1;
            }
        }
        Kind::Object(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::Object(*of),
                    json(*j) == formal::Json::Object(members(of@)),
                    forall|k: int| 0 <= k < of@.len() ==> sound((#[trigger] of@[k]).1),
                    forall|k: int| 0 <= k < i ==> opens_explained((#[trigger] members(of@)[k]).1),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    lemma_object(json(*j));
                    assert(members(of@)[i as int] == (of@[i as int].0@, json(of@[i as int].1)));
                }
                opens(&of[i].1)?;
                i += 1;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Whether every bound of a module has a reason.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> bounds_explained(json(*j)),
)]
fn bounds(j: &Json) -> Result<(), Problem> {
    proof! { reveal(bounds_explained); }
    let Some(all) = find(j, "bounds") else {
        return Ok(());
    };
    proof! { lemma_inside(*all); }
    if let Kind::List(of) = &all.kind {
        proof! { lemma_bounds(json(*j), jsons(of@)); }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                get(json(*j), "bounds"@) == Some(formal::Json::List(jsons(of@))),
                forall|k: int| 0 <= k < of@.len() ==> sound(#[trigger] of@[k]),
                forall|k: int| 0 <= k < i ==> gives_a_reason(#[trigger] jsons(of@)[k]),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof! {
                lemma_bounds(json(*j), jsons(of@));
                assert(jsons(of@)[i as int] == json(of@[i as int]));
            }
            reason(&of[i])?;
            i += 1;
        }
    }
    Ok(())
}

/// Whether every open value and every bound of a module says why it is there.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> formal_rule::explained(json(*j)),
)]
pub(crate) fn explained(j: &Json) -> Result<(), Problem> {
    opens(j)?;
    bounds(j)
}
