//! Whether a module says why: "Every open value and every bound MUST say why
//! it is there, in `reason`, wherever a module is written down" (specs/mir.md,
//! "JSON form"). It has no meaning, so `module_of` does not ask for it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::{get, has_key, holds_a_constant, holds_names};
#[cfg(verus_keep_ghost)]
use crate::form::a_name;
use crate::json::Json;

verus! {

/// Whether an object has a reason: a text that is not empty.
pub open spec fn gives_a_reason(j: Json) -> bool {
    get(j, "reason"@) matches Some(why) && a_name(why) is Some
}

/// Whether every open value in a part of a module does; what a constant holds
/// is none, whatever its keys are.
#[verifier::opaque]
pub open spec fn opens_explained(j: Json) -> bool
    decreases j, 1nat,
{
    match j {
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> opens_explained(#[trigger] of[i]),
        Json::Object(of) => {
            &&& has_key(j, "open"@) ==> gives_a_reason(j)
            &&& forall|i: int|
                #![trigger of[i]]
                0 <= i < of.len() ==> {
                    ||| holds_a_constant(j, of[i].0)
                    ||| if holds_names(of[i].0) {
                        values_explained(of[i].1)
                    } else {
                        opens_explained(of[i].1)
                    }
                }
        },
        _ => true,
    }
}

/// The same of an object whose keys are names: its values alone are parts.
#[verifier::opaque]
pub open spec fn values_explained(j: Json) -> bool
    decreases j, 0nat,
{
    match j {
        Json::Object(of) => forall|i: int|
            0 <= i < of.len() ==> opens_explained((#[trigger] of[i]).1),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> opens_explained(#[trigger] of[i]),
        _ => true,
    }
}

/// Whether every bound of a module has a reason.
#[verifier::opaque]
pub open spec fn bounds_explained(j: Json) -> bool {
    get(j, "bounds"@) matches Some(Json::List(of)) ==> forall|i: int|
        0 <= i < of.len() ==> gives_a_reason(#[trigger] of[i])
}

/// "Every open value and every bound" of a module.
pub open spec fn explained(j: Json) -> bool {
    opens_explained(j) && bounds_explained(j)
}

} // verus!
