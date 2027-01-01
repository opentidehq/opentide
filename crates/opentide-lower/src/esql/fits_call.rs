//! What the proof of a call takes of the profile's rows, and where a call is
//! left out of the theorem.
//!
//! A call is lowered by what its row says: a term or a test (`filled`), code
//! (`coded`), or a box. What is proved is the call of a function whose row is a
//! box, of those whose row is a term or a test that [`row_called`] names (`COALESCE` among
//! them, and the conversions, also as casts), of `CEIL`, `FLOOR` and `ROUND` ([`rounding_proved`]), and of the functions of
//! code that [`coded_called`] names, where the engine that is asked for one answers what
//! the meaning says ([`agrees_coded`]). [`call_pending`] is every other.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::call_proof::{given_type, gives_maybe_list, read_ty, word_of};
use super::meaning::{self, Asked, has_row};
use super::value::Ty;
use super::widened::scalar_number;
use crate::fill::hole_of;
use crate::profile::{EntrySays, LowersSays, ProfileSays, SignatureSays};
use crate::told::answer;
use crate::told::filled::{tidy, tidy_test};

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

/// The calls that are proved of a function whose row is a term or a test: it gives the type its
/// row says, and one value, but for those of [`takes_lists`], which give one where no
/// argument is a list.
pub open spec fn row_called(name: Text, args: nat) -> bool {
    ||| args == 1 && converts(name)
    ||| args == 1 && (name == "acos"@ || name == "asin"@ || name == "atan"@ || name == "cos"@
        || name == "sin"@ || name == "tan"@ || name == "sqrt"@ || name == "exp"@ || name == "log10"@
        || name == "length"@ || name == "byte_length"@ || name == "bit_length"@ || name == "trim"@
        || name == "ltrim"@ || name == "rtrim"@ || name == "md5"@ || name == "sha1"@ || name
        == "sha256"@ || name == "mv_count"@ || name == "signum"@ || name == "mv_avg"@ || name
        == "to_lower"@ || name == "to_upper"@ || name == "mv_dedupe"@ || gives_end(name) || narrows(
        name,
    ))
    ||| args == 2 && (name == "atan2"@ || name == "pow"@ || name == "left"@ || name == "mv_concat"@
        || name == "right"@ || name == "clamp_max"@ || name == "clamp_min"@ || name == "mv_append"@
        || name == "split"@ || name == "mv_intersection"@ || name == "mv_difference"@
        || test_called(name))
    ||| args == 3 && name == "clamp"@
    ||| args >= 1 && (name == "concat"@ || name == "coalesce"@)
}

/// The functions that give an end of a list as the column has it. Elasticsearch keeps the
/// lists of a column sorted, and an event has them as its source wrote them, so what the
/// engine answers is what the call gives where the list came sorted (the head of `meaning`).
pub open spec fn gives_end(name: Text) -> bool {
    name == "mv_first"@ || name == "mv_last"@
}

/// The conversions whose row maps each value of a list: `TO_INTEGER(x)`, `x::integer`.
pub open spec fn converts(name: Text) -> bool {
    name == "to_string"@ || name == "to_text"@ || name == "to_version"@ || name == "to_long"@
        || name == "to_integer"@ || name == "to_unsigned_long"@ || name == "to_double"@ || name
        == "to_boolean"@ || name == "to_ip"@ || name == "to_datetime"@
}

/// Whether the rows that [`meaning::row_with`] names for a column of dates are plain.
pub open spec fn dated_rows() -> bool {
    plain_row("operator"@, "to_long_date"@) && plain_row("operator"@, "to_double_date"@)
}

/// The functions of [`row_called`] whose row gives a list for one value too, or for none:
/// a column holds the value or null ([`super::settled::settled`]).
pub open spec fn makes_lists(name: Text) -> bool {
    converts(name) || lists_some(name)
}

/// The functions of [`row_called`] that give some values of a list, or the pieces of a text.
pub open spec fn lists_some(name: Text) -> bool {
    name == "split"@ || name == "mv_dedupe"@ || name == "mv_intersection"@ || name
        == "mv_difference"@
}

/// The functions of [`row_called`] that may give a list of no list.
pub open spec fn never_one(name: Text) -> bool {
    name == "mv_append"@ || lists_some(name)
}

/// The functions of [`row_called`] whose row is a test, each of two arguments.
pub open spec fn test_called(name: Text) -> bool {
    name == "contains"@ || name == "starts_with"@ || name == "ends_with"@ || name == "mv_contains"@
        || name == "mv_intersects"@
}

/// The functions of [`row_called`] that give a list of a list: `COALESCE` whole, and the
/// casings and the conversions each of it.
pub open spec fn takes_lists(name: Text) -> bool {
    name == "coalesce"@ || name == "to_lower"@ || name == "to_upper"@ || converts(name)
}

/// The functions of [`row_called`] whose value is of the type of the call: numbers of a
/// `double` are doubles.
pub open spec fn cast_whole(name: Text) -> bool {
    name == "coalesce"@ || meaning::clamps(name)
}

/// The functions of [`row_called`] that are null past 32 bits where the call is an
/// `integer`.
pub open spec fn narrows(name: Text) -> bool {
    name == "abs"@ || name == "mv_sum"@
}

/// The functions of [`row_called`] whose type is their arguments', `null` where each is.
#[verifier::opaque]
pub open spec fn typed_as_given(name: Text) -> bool {
    cast_whole(name) || narrows(name) || gives_end(name) || (never_one(name) && name != "split"@)
}

/// The type of a call of [`row_called`] whose row says it gives this, of arguments of these
/// types.
pub(super) open spec fn row_type(name: Text, gives: Text, types: Seq<Ty>) -> Ty {
    if meaning::clamps(name) {
        meaning::clamped_type(types, given_type(gives, types))
    } else {
        given_type(gives, types)
    }
}

/// Whether the row of such a function is what the meaning reads as its row, as
/// [`plain_operator`] says of an operator, and says of its type what the meaning does.
pub(super) open spec fn plain_function(name: Text) -> bool {
    row_for(name) matches Some(e) && {
        let t = meaning::row_of("function"@, name);
        &&& if test_called(name) || name == "cidr_match"@ {
            &&& e.lowers == LowersSays::Test(t)
            &&& meaning::row_is_test("function"@, name)
            &&& tidy_test(t)
        } else {
            &&& e.lowers == LowersSays::Term(t)
            &&& !meaning::row_is_test("function"@, name)
            &&& e.absent is None
            &&& tidy(t)
            &&& t is Object
            &&& hole_of(t) is None
            &&& get(t, "row"@) is None
            &&& get(t, "const"@) is None
            &&& get(t, "field"@) is None
            &&& get(t, "bool"@) is None
        }
        &&& forall|types: Seq<Ty>| #[trigger]
            meaning::call_of(name, types) == row_type(name, boxed_gives(e), types)
    }
}

/// What the meaning makes of what the row of such a function gives, where the call is of
/// this type: a value of [`cast_whole`] is in that type, and one of [`narrows`] fits it.
pub open spec fn after_row(name: Text, ty: Ty, v: Value) -> Value {
    if cast_whole(name) {
        meaning::case_value(ty, v)
    } else if narrows(name) {
        meaning::narrow(ty, v)
    } else {
        v
    }
}

/// Whether `x::type` is one of [`converts`]. (`TO_TEXT` has no such type.)
pub open spec fn cast_converts(to: Text) -> bool {
    converts(meaning::cast_function(to)) && to != "text"@
}

/// What the proof of a call or a cast takes of the values it is asked for, `ty` its type and
/// `first` its first argument's: the row gives no
/// list of values that are none, or no list at all but for [`takes_lists`], nor a list of
/// one or of none, which a column would hold as that value or as null; one of [`cast_whole`] of
/// a `double` gives a number or none, and no list, which the lowering reads too (`widened`)
/// and the proof does not; one of [`narrows`] of an `integer` gives a whole number or none;
/// and the engine asked for the function itself, where the row's
/// expression is too large to be written, answers what the call gives. One of
/// [`makes_lists`] gives a list of values that are there and no lists, or nothing, which it
/// does of nothing, and what a column holds of it is what is said above.
pub(super) open spec fn row_agrees(
    q: Asked,
    name: Text,
    ty: Ty,
    first: Ty,
    values: Seq<Value>,
) -> bool {
    let given = meaning::by_row_with(q.env, q.own, q.now, name, first, values);
    let held = meaning::held(given);
    &&& never_one(name) || (takes_lists(name) && exists|i: int|
        0 <= i < values.len() && (#[trigger] values[i] is List)) || !(held is List)
    &&& if makes_lists(name) {
        super::settled::plain_items(given) && (values[0] is Missing ==> given is Missing)
    } else {
        held == given
    }
    &&& narrows(name) && ty is Int ==> given is Int || given is Missing
    &&& cast_whole(name) && ty is Double ==> scalar_number(given)
    &&& answer(q.env, meaning::upper(name), values) == after_row(name, ty, held)
}

/// [`row_agrees`] of an expression that is such a call or cast.
#[verifier::opaque]
pub(super) open spec fn agrees_rows(q: Asked, of: Expr) -> bool {
    match of.says {
        Says::Call(c) => row_called(c.name@, c.args@.len()) ==> row_agrees(
            q,
            c.name@,
            meaning::type_of(q.cols, of),
            meaning::type_of(q.cols, c.args@[0]),
            meaning::values_to(q, of, c.args@.len()),
        ),
        Says::Cast(x, to) => cast_converts(to@) ==> row_agrees(
            q,
            meaning::cast_function(to@),
            meaning::type_of(q.cols, of),
            meaning::type_of(q.cols, *x),
            seq![meaning::value(q, *x)],
        ),
        _ => true,
    }
}

/// Whether a call takes no argument and gives one value for the whole query: `NOW()`, `E()`,
/// `PI()` and `TAU()`.
pub open spec fn nothing_called(name: Text, args: nat) -> bool {
    args == 0 && (name == "now"@ || constant_called(name))
}

/// The functions of no argument whose row is a constant.
pub open spec fn constant_called(name: Text) -> bool {
    name == "e"@ || name == "pi"@ || name == "tau"@
}

/// Whether the row of such a function is what the meaning reads as its row, which gives a
/// `double`.
pub(super) open spec fn constant_row(name: Text) -> bool {
    row_for(name) matches Some(e) && {
        let t = meaning::row_of("function"@, name);
        &&& e.lowers == LowersSays::Term(t)
        &&& !meaning::row_is_test("function"@, name)
        &&& e.absent is None
        &&& tidy(t)
        &&& t is Object
        &&& hole_of(t) is None
        &&& get(t, "row"@) is None
        &&& get(t, "field"@) is None
        &&& get(t, "bool"@) is None
    }
}

/// What the proof of such a call takes of the engine: one value, a number where the row is a
/// constant, and the same where it is asked for the function itself.
#[verifier::opaque]
pub(super) open spec fn agrees_nothing(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (nothing_called(c.name@, c.args@.len()) ==> {
        let given = meaning::by_row(q.env, q.own, q.now, "function"@, c.name@, Seq::empty());
        &&& !(given is List)
        &&& constant_called(c.name@) ==> given is Real
        &&& answer(q.env, meaning::upper(c.name@), Seq::empty()) == given
    })
}

/// Whether a call is of the least or the greatest value of a list: `MV_MIN(x)`, `MV_MAX(x)`.
pub open spec fn furthest_called(name: Text, args: nat) -> bool {
    (name == "mv_min"@ || name == "mv_max"@) && args == 1
}

/// Whether a call by this name with so many arguments is a rounding: `CEIL(x)`,
/// `FLOOR(x)`, `ROUND(x)` or `ROUND(x, n)`.
pub open spec fn rounding_called(name: Text, args: nat) -> bool {
    meaning::rounds(name) && (args == 1 || (args == 2 && name == "round"@))
}

/// Whether such a call is proved: not of a constant, which Elasticsearch works out before
/// it reads a row, nor of a condition, which it refuses.
pub(super) open spec fn rounding_proved(name: Text, args: Seq<Expr>) -> bool {
    &&& rounding_called(name, args.len())
    &&& !meaning::row_free(args[0])
    &&& !super::expr_proof::is_condition(args[0])
    &&& forall|i: int| 0 <= i < args.len() ==> !super::fits::written_only(#[trigger] args[i])
}

/// The row by which a function is lowered whose first argument has this type.
pub open spec fn row_typed(name: Text, first: Ty) -> Option<EntrySays> {
    let (of, row) = meaning::row_with(name, first);
    row_by(of, row)
}

/// The row by this name.
pub open spec fn row_by(of: Text, name: Text) -> Option<EntrySays> {
    if esql_says().rows.contains_key((of, name)) {
        Some(esql_says().rows[(of, name)])
    } else {
        None
    }
}

/// Whether a row is what the meaning reads as that row, as [`plain_operator`] says.
pub open spec fn plain_row(of: Text, name: Text) -> bool {
    row_by(of, name) matches Some(e) && {
        let t = meaning::row_of(of, name);
        &&& e.lowers == LowersSays::Term(t)
        &&& !meaning::row_is_test(of, name)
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

/// The rows that [`meaning::rounding_row`] names.
pub open spec fn rounding_rows() -> bool {
    forall|name: Text, t: Ty, several: bool, digits: Option<int>|
        (#[trigger] meaning::rounding_row(name, t, several, digits)) matches Some((of, row))
            ==> plain_row(of, row)
}

/// What the proof of a rounding takes of the values it is asked for, as [`agrees_rows`]
/// does: only without decimals, and of a list, is it a list, and the engine asked for the
/// function itself, where the row's expression is too large to be written, answers what
/// the row gives. An answer is one for the same values whatever their type is: two roundings
/// of one query, of a known `double` and of a column of another type, that read the same
/// whole number of an event are 5.0 and 5, and such an event is left out.
#[verifier::opaque]
pub(super) open spec fn agrees_rounding(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (rounding_proved(c.name@, c.args@) ==> {
        let given = meaning::value(q, of);
        &&& given is List ==> c.args@.len() == 1 && meaning::value(q, c.args@[0]) is List && !(
        meaning::type_of(q.cols, c.args@[0]) is Double)
        &&& answer(q.env, meaning::upper(c.name@), meaning::values_to(q, of, c.args@.len()))
            == given
    })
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

/// The functions of code whose type is one, whatever they are given.
pub open spec fn code_type(name: Text) -> Option<Ty> {
    if name == "substring"@ || name == "replace"@ || name == "hash"@ || name == "date_format"@
        || name == "day_name"@ || name == "month_name"@ {
        Some(Ty::Text)
    } else if name == "locate"@ || name == "date_diff"@ {
        Some(Ty::Int)
    } else if name == "date_extract"@ {
        Some(Ty::Long)
    } else if name == "date_parse"@ {
        Some(Ty::Time)
    } else if name == "log"@ {
        Some(Ty::Double)
    } else {
        None
    }
}

/// The functions of code that never ask the engine of a call that has an argument.
pub open spec fn always_coded(name: Text) -> bool {
    name == "case"@ || name == "greatest"@ || name == "least"@ || name == "mv_union"@
}

/// The functions of code whose type is that of an argument.
pub open spec fn typed_by_one(name: Text, args: nat) -> bool {
    ||| always_coded(name)
    ||| args <= 2 && name == "mv_sort"@
    ||| args == 3 && name == "mv_slice"@
    ||| args == 2 && name == "date_trunc"@
    ||| 2 <= args <= 4 && name == "bucket"@
}

/// The calls of a function of code that are proved ([`super::expr::Lower::coded`]).
pub open spec fn coded_called(name: Text, args: nat) -> bool {
    args > 0 && (code_type(name) is Some || typed_by_one(name, args))
}

/// What the proof of such a call takes of the engine: asked for the function itself, where
/// the query does not write what the code needs (`SUBSTRING(s, n)`), it answers what the
/// call gives. As for a rounding ([`agrees_rounding`]), an answer goes by the values and
/// not by their types.
#[verifier::opaque]
pub(super) open spec fn agrees_coded(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (coded_called(c.name@, c.args@.len()) && c.name@ != "case"@
        ==> answer(q.env, meaning::upper(c.name@), meaning::values_to(q, of, c.args@.len()))
        == meaning::value(q, of))
}

/// The functions of a box whose type is the one of their first argument that has
/// a type, which the row's `gives` cannot say.
pub open spec fn typed_by_arguments(name: Text) -> bool {
    name == "to_counter"@ || name == "to_gauge"@
}

/// The functions that are no box: a term, a test, or code, and those that are typed by
/// their arguments. Of these only the calls of [`row_called`] are proved.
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
/// functions, or its row is neither a box nor one of the terms of [`row_called`].
pub(super) open spec fn call_pending(c: Call) -> bool {
    !(c.kind is Scalar) || !(proved_name(c.name@, c.args@))
}

/// Whether the call of a function by this name with these arguments is proved.
pub(super) open spec fn proved_name(name: Text, args: Seq<Expr>) -> bool {
    ||| !pending_name(name) && box_row(name)
    ||| {
        &&& row_called(name, args.len())
        &&& forall|i: int|
            0 <= i < args.len() ==> !super::fits::written_only(
                #[trigger] args[i],
            )
            // Elasticsearch works out a constant before it reads a row.
        &&& typed_as_given(name) ==> exists|i: int|
            0 <= i < args.len() && !meaning::row_free(#[trigger] args[i])
    }
    ||| rounding_proved(name, args)
    ||| {
        &&& super::networks::asks_networks(name, args.len())
        &&& forall|i: int| 0 <= i < args.len() ==> !super::fits::written_only(#[trigger] args[i])
    }
    ||| super::coded::asks_text(name, args)
    ||| nothing_called(name, args.len())
    ||| {
        &&& furthest_called(name, args.len())
        &&& !super::fits::written_only(
            args[0],
        )
        // Elasticsearch works out a constant before it reads a row.
        &&& !meaning::row_free(args[0])
    }
    ||| {
        &&& coded_called(name, args.len())
        &&& forall|i: int|
            0 <= i < args.len() ==> !((
            #[trigger] args[i]).says is Options)
            // The type of a call of constants may be `null`.
        &&& code_type(name) is None ==> exists|i: int|
            0 <= i < args.len() && !meaning::row_free(#[trigger] args[i])
    }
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
