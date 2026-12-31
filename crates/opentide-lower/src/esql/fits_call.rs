//! What the proof of a call takes of the profile's rows, and where a call is
//! left out of the theorem.
//!
//! A call is lowered by what its row says: a term or a test (`filled`), code
//! (`coded`), or a box. What is proved is the call of a function whose row is a
//! box ([`call_pending`] is every other).
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::call_proof::{gives_maybe_list, read_ty, word_of};
use super::meaning::{self, has_row};
use crate::fill::hole_of;
use crate::profile::{EntrySays, LowersSays, ProfileSays, SignatureSays};
use crate::told::filled::tidy;

verus! {

/// What the profile that the lowering reads says: ES|QL's own. `rows` is the one
/// function that reads it.
pub uninterp spec fn esql_says() -> ProfileSays;

/// The row of a function.
pub open spec fn row_for(name: Text) -> Option<EntrySays> {
    if esql_says().rows.contains_key(("function"@, name)) {
        Some(esql_says().rows[("function"@, name)])
    } else {
        None
    }
}

/// The row of an operator.
pub open spec fn row_of_operator(name: Text) -> Option<EntrySays> {
    if esql_says().rows.contains_key(("operator"@, name)) {
        Some(esql_says().rows[("operator"@, name)])
    } else {
        None
    }
}

/// Whether an operator's row is what the meaning reads as its row (`meaning::row_of`): a
/// tidy call, which says nothing of an argument that is absent.
pub open spec fn plain_operator(name: Text) -> bool {
    row_of_operator(name) matches Some(e) && {
        let t = meaning::row_of("operator"@, name);
        &&& e.lowers == LowersSays::Term(t)
        &&& !meaning::row_is_test("operator"@, name)
        &&& e.absent is None
        &&& tidy(t)
        &&& t is Object
        &&& hole_of(t) is None
        &&& get(t, "row"@) is None
        &&& get(t, "const"@) is None
        &&& get(t, "field"@) is None
        &&& get(t, "bool"@) is None
    }
}

/// The functions whose row is code, with the aggregates. `Lower::coded` lowers
/// them, or nobody does.
pub open spec fn coded_name(name: Text) -> bool {
    name == "log"@ || name == "round"@ || name == "greatest"@ || name == "least"@ || name == "case"@
        || name == "substring"@ || name == "locate"@ || name == "replace"@ || name == "hash"@
        || name == "field_extract"@ || name == "date_diff"@ || name == "date_extract"@ || name
        == "date_format"@ || name == "date_parse"@ || name == "date_trunc"@ || name == "bucket"@
        || name == "tbucket"@ || name == "day_name"@ || name == "month_name"@ || name == "mv_union"@
        || name == "mv_sort"@ || name == "mv_slice"@ || name == "to_dateperiod"@ || name
        == "to_timeduration"@ || name == "match"@ || name == "match_phrase"@ || name == "kql"@
        || name == "qstr"@ || name == "count"@ || name == "count_distinct"@ || name == "sum"@
        || name == "avg"@ || name == "min"@ || name == "max"@ || name == "values"@ || name == "top"@
        || name == "median"@ || name == "percentile"@ || name == "std_dev"@ || name == "variance"@
        || name == "present"@ || name == "absent"@ || name == "first"@ || name == "last"@ || name
        == "earliest"@ || name == "latest"@ || name == "weighted_avg"@
}

/// The functions of a box whose type is the one of their first argument that has
/// a type, which the row's `gives` cannot say.
pub open spec fn typed_by_arguments(name: Text) -> bool {
    name == "to_counter"@ || name == "to_gauge"@
}

/// The functions whose lowering is not proved: a term, a test, or code, and those
/// that are typed by their arguments.
pub open spec fn pending_name(name: Text) -> bool {
    has_row(name) || coded_name(name) || typed_by_arguments(name)
}

/// What a row says it gives, or nothing.
pub open spec fn boxed_gives(e: EntrySays) -> Text {
    match e.gives {
        Some(g) => g,
        None => Seq::empty(),
    }
}

/// A box of a row that reads its arguments alone and answers alike for the same
/// ones, whose failure is `missing`: what `meaning` takes a call of an unknown
/// function to be.
pub open spec fn plain_signature(s: SignatureSays) -> bool {
    &&& s.reads == Some("args"@)
    &&& s.same_answer == Some("always"@)
    &&& s.on_failure == Some("missing"@)
}

/// Whether the row of a function is a box of that kind.
pub open spec fn plain_box_row(name: Text) -> bool {
    row_for(name) matches Some(e) && e.lowers matches LowersSays::Box(s) && plain_signature(s)
}

/// Whether the row of a function is a box.
pub open spec fn box_row(name: Text) -> bool {
    row_for(name) matches Some(e) && e.lowers is Box
}

/// Whether a call is left out of the theorem: it is not of the catalogue's scalar
/// functions, or its row is not a box (a term, a test, code, or none).
pub open spec fn call_pending(c: Call) -> bool {
    !(c.kind is Scalar) || pending_name(c.name@) || !box_row(c.name@)
}

/// A call of a function whose row is a box (and is no [`pending_name`]) is of one
/// that reads its arguments alone and answers alike for the same ones, which is
/// what the meaning takes every call to be that is no function of its own; and
/// its name is no parameter's. Not every row is such a box: the calls of those that are
/// not are left out, and a test names each of them
/// (`the_calls_of_boxes_that_the_proof_leaves_out_are_these` in `call.rs`).
#[verifier::opaque]
pub(super) open spec fn agrees_calls(of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (!pending_name(c.name@) && box_row(c.name@) ==> {
        &&& plain_box_row(c.name@)
        &&& c.name@.len() > 0 && c.name@[0] != '?'
    })
}

/// The type a call has is the one its row gives it, and the row says it gives
/// one value only where the meaning does, never for a function of no code: the
/// lowering types a box by what its row says it gives, and `meaning` by the
/// function.
#[verifier::opaque]
pub(super) open spec fn agrees_call_types(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (!pending_name(c.name@) && box_row(c.name@) ==> {
        let e = row_for(c.name@)->0;
        &&& read_ty(word_of(boxed_gives(e))) == meaning::type_of(cols, of)
        &&& !(boxed_gives(e).len() > 0 && !gives_maybe_list(boxed_gives(e)))
    })
}

} // verus!
