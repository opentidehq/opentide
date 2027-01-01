//! The functions that compute one value of each row.
//!
//! `None` from any of these is a call this crate does not lower as written: the
//! caller makes its box. A function is lowered only where the core expression
//! gives the vendor's answer for every input the documentation speaks of.
//!
//! What is proved: `if`, `coalesce`, `concat`, `getField`, `lower`, `upper` and the
//! `crypto:` digests, and the functions of `leaves`, are worth what `meaning` says of them,
//! wherever the row is seen, and are the vendor's where it says nothing. The other
//! functions are stated under `pending_holds` and not proved yet.

use opentide_cql::reading::{Arg, Call, Given};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{each_once, misfits};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
use crate::form::{Predicate, Term, Why};
use crate::placed;
use crate::profile::Lowers;
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};

#[cfg(verus_keep_ghost)]
use super::DEPTH;
use super::call::names_in_backticks;
use super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::expr::{has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::given::lemma_items;
use super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{hash_given, lower_given};
#[cfg(verus_keep_ghost)]
use super::meaning::times::time_part_of;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    all_items, ascii_punctuation, call_value, coalesce_given, concat_given, each_value, first_of,
    get_field_given, given as said_of, has_parameter, if_given, named_as, plain_from, plain_text,
    regex_meta, takes, truth_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, arg_truth, args_of, argument, expr_arg, room};
#[cfg(verus_keep_ghost)]
use super::passing::flag_unsaid;
use super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::seen::{Place, one_string};
use super::steps::given;
#[cfg(verus_keep_ghost)]
use super::texts::strings;
use super::texts::{chosen_if, coalesced};
use super::{Columns, Lowerer};

/// Whether a parameter is given twice. No page lets one repeat, so
/// `crypto:md5(field=a, field=b)` is the vendor's, and a list is written
/// `field=[a, b]` (review (a) of #5727, R5).
#[verus_verify(external_body)]
fn gives_a_parameter_twice(call: &Call) -> bool {
    call.args
        .iter()
        .enumerate()
        .any(|(i, (name, _))| call.args.iter().skip(i + 1).any(|(other, _)| other == name))
}

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

pub(super) mod leaves;
mod param;

/// What is known of a call's value before there is a row: a number where the function's
/// name says so, else nothing (`call_kind` of the meaning). A call that is the vendor's is
/// of that type too.
pub(super) fn kind_of(name: &str) -> Ty {
    let number = (name.len() > 5 && name.starts_with("math:"))
        || matches!(
            name,
            "time:year"
                | "time:month"
                | "time:dayOfMonth"
                | "time:hour"
                | "time:minute"
                | "time:second"
                | "time:millisecond"
                | "time:dayOfWeek"
                | "time:dayOfYear"
                | "time:weekOfYear"
                | "length"
                | "text:length"
                | "text:positionOf"
                | "text:editDistance"
                | "hash"
                | "parseInt"
                | "round"
                | "parseTimestamp"
                | "duration"
                | "array:length"
                | "shannonEntropy"
                | "geography:distance"
                | "now"
                | "start"
                | "end"
        );
    if number { Ty::Num } else { Ty::Any }
}

/// What a part of the functions says of a call.
pub(super) enum Claim {
    /// The call is not of a function of the part.
    Other,
    /// It is, and the value it gives, or `None` for a call that is not lowered as written.
    Mine(Option<(Term, Ty)>),
}

verus! {

/// The functions whose value is proved here.
spec fn is_own(name: Text) -> bool {
    name == "if"@ || name == "coalesce"@ || is_of_fields(name)
}

/// Those of them that take only fields and texts, no expression.
spec fn is_of_fields(name: Text) -> bool {
    name == "concat"@ || name == "getField"@ || name == "lower"@ || name == "upper"@ || is_digest(
        name,
    )
}

/// The digests.
spec fn is_digest(name: Text) -> bool {
    name == "crypto:md5"@ || name == "crypto:sha1"@ || name == "crypto:sha256"@
}

/// What the meaning says of one that takes only fields and texts.
spec fn field_given(q: Asked, name: Text, args: Seq<(Text, Arg)>) -> Option<Value> {
    if name == "concat"@ {
        concat_given(q, args)
    } else if name == "getField"@ {
        get_field_given(q, args)
    } else if name == "lower"@ || name == "upper"@ {
        lower_given(q, name == "upper"@, args)
    } else {
        hash_given(q, name, args)
    }
}

/// What the meaning says of a function proved here.
spec fn own_given(q: Asked, name: Text, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value> {
    if name == "if"@ {
        if_given(q, args, depth)
    } else if name == "coalesce"@ {
        coalesce_given(q, args, depth)
    } else {
        field_given(q, name, args)
    }
}

/// The parameters of a function proved here, with `as`.
spec fn own_parameter(name: Text, of: Text) -> bool {
    ||| of == "as"@
    ||| name == "if"@ && (of == "condition"@ || of == "then"@ || of == "else"@)
    ||| name == "coalesce"@ && (of == "expressions"@ || of == "ignoreEmpty"@)
    ||| name == "getField"@ && of == "source"@
    ||| (name == "concat"@ || name == "lower"@ || name == "upper"@ || is_digest(name)) && of
        == "field"@
    ||| (name == "lower"@ || name == "upper"@) && of == "locale"@
    ||| name == "lower"@ && of == "type"@
}

/// The names of the functions proved here are none of the others.
proof fn lemma_own_names(name: Text)
    requires
        is_own(name),
    ensures
        name != "concatArray"@,
        name != "beta:param"@,
        name != "now"@,
        name != "start"@,
        name != "end"@,
        name != "array:length"@,
        name != "splitString"@,
        name != "format"@,
        name != "formatTime"@,
        name != "parseTimestamp"@,
        name != "length"@,
        name != "text:length"@,
        name != "replace"@,
        name != "urlDecode"@,
        time_part_of(name) is None,
{
    letters!["if" "coalesce" "concat" "getField" "lower" "upper" "crypto:md5" "crypto:sha1"
        "crypto:sha256" "concatArray" "beta:param" "now" "start" "end" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "length" "text:length" "replace"
        "urlDecode" "time:year" "time:month" "time:dayOfMonth" "time:hour" "time:minute"
        "time:second" "time:millisecond" "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear"
        "time:dayOfWeekName" "time:monthName"];
    assert(name.len() >= 2 && (name.len() == 2 || name[2] != 'm' || name[0] != 't'));
    assert(name[0] == 'i' || name[0] == 'c' || name[0] == 'g' || name[0] == 'l' || name[0] == 'u');
    assert(name[0] == 'u' ==> name[1] == 'p');
    assert(name.len() == 11 ==> name[1] == 'r');
}

/// The same of the names behind those in the list of parameters.
proof fn lemma_own_names_too(name: Text)
    requires
        is_own(name),
    ensures
        name != "base64Decode"@,
        name != "parseHexString"@,
        name != "text:substring"@,
        name != "text:trim"@,
        name != "round"@,
        name != "parseInt"@,
        name != "duration"@,
        name != "subnet"@,
        name != "geohash"@,
        name != "geography:distance"@,
        name != "bitfield:extractFlagsAsString"@,
        name != "bitfield:extractFlagsAsArray"@,
        name != "math:mod"@,
        name != "math:pow"@,
        name != "math:arctan2"@,
{
    letters!["if" "coalesce" "concat" "getField" "lower" "upper" "crypto:md5" "crypto:sha1"
        "crypto:sha256" "base64Decode" "parseHexString" "text:substring" "text:trim" "round"
        "parseInt" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "math:mod" "math:pow"
        "math:arctan2"];
    assert(name[0] == 'i' || name[0] == 'c' || name[0] == 'g' || name[0] == 'l' || name[0] == 'u');
    assert(name[0] == 'g' ==> name[2] == 't');
}

/// They differ from one another.
proof fn lemma_own_apart()
    ensures
        "if"@ != "coalesce"@,
        !is_of_fields("if"@),
        !is_of_fields("coalesce"@),
        "getField"@ != "concat"@,
        "lower"@ != "concat"@,
        "upper"@ != "concat"@,
        "lower"@ != "getField"@,
        "upper"@ != "getField"@,
        "lower"@ != "upper"@,
        forall|name: Text| #[trigger]
            is_digest(name) ==> name != "concat"@ && name != "getField"@ && name != "lower"@ && name
                != "upper"@,
{
    letters!["if" "coalesce" "concat" "getField" "lower" "upper" "crypto:md5" "crypto:sha1"
        "crypto:sha256"];
    assert("lower"@[0] == 'l' && "upper"@[0] == 'u');
    assert("coalesce"@[0] == 'c' && "getField"@[0] == 'g');
}

/// Their parameters are those of the catalogue, and what is said of them is said here.
proof fn lemma_own(name: Text)
    requires
        is_own(name),
    ensures
        forall|of: Text| #[trigger]
            own_parameter(name, of) == (of == "as"@ || has_parameter(name, of)),
        forall|q: Asked, args: Seq<(Text, Arg)>, depth: nat| #[trigger]
            said_of(q, name, args, depth) == own_given(q, name, args, depth),
{
    lemma_own_names(name);
    lemma_own_names_too(name);
    lemma_own_apart();
}

/// A call of parameters that the function has, each once, is one the meaning speaks of, and
/// a call of any other is not.
proof fn lemma_takes(call: Call, names: Seq<&str>)
    requires
        is_own(call.name@),
        forall|of: Text| #[trigger]
            own_parameter(call.name@, of) <==> exists|k: int|
                0 <= k < names.len() && (#[trigger] names[k])@ == of,
    ensures
        each_once(call.args@, names) ==> takes(call.name@, args_of(call)),
        (exists|i: int| #[trigger] misfits(call.args@, names, i)) ==> !takes(
            call.name@,
            args_of(call),
        ),
{
    let name = call.name@;
    lemma_own(name);
    assert forall|of: Text| #[trigger]
        leaves::has(name, of) <==> exists|k: int|
            0 <= k < names.len() && (#[trigger] names[k])@ == of by {
        reveal(leaves::has);
        assert(own_parameter(name, of) == (of == "as"@ || has_parameter(name, of)));
    }
    leaves::lemma_only(call, names);
}

/// Whether a call is the vendor's whatever the row is.
pub(super) open spec fn is_the_vendors(of: Place, call: Call, depth: nat) -> bool {
    forall|q: Asked|
        q.cols == of.cols ==> #[trigger] call_value(q, call, depth) == vendors_worth(call, depth)(q)
}

/// What is said of a call, or else the vendor's answer.
spec fn or_vendors(call: Call, depth: nat) -> OfRow {
    |q: Asked|
        match field_given(q, call.name@, args_of(call)) {
            Some(v) => v,
            None => vendors_worth(call, depth)(q),
        }
}

/// A value of each row.
#[cfg(verus_keep_ghost)]
type OfRow = spec_fn(Asked) -> Value;

} // verus!

/// Whether a function's value is proved here.
#[verus_spec(r => ensures r == is_own(name@))]
fn own(name: &str) -> bool {
    name == "if"
        || name == "coalesce"
        || name == "concat"
        || name == "getField"
        || name == "lower"
        || name == "upper"
        || name == "crypto:md5"
        || name == "crypto:sha1"
        || name == "crypto:sha256"
}

/// Whether a call of a function proved here gives only parameters it has, each once.
#[verus_spec(r =>
    requires
        is_own(call.name@),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits(call: &Call) -> bool {
    proof! { lemma_own_apart(); }
    let name = call.name.as_str();
    if name == "if" {
        let of = ["condition", "then", "else", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "condition"@ && n[1]@ == "then"@ && n[2]@ == "else"@ && n[3]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    } else if name == "coalesce" {
        let of = ["expressions", "ignoreEmpty", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "expressions"@ && n[1]@ == "ignoreEmpty"@ && n[2]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    } else if name == "getField" {
        let of = ["source", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "source"@ && n[1]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    } else if name == "lower" {
        let of = ["field", "locale", "type", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "field"@ && n[1]@ == "locale"@ && n[2]@ == "type"@ && n[3]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    } else if name == "upper" {
        let of = ["field", "locale", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "field"@ && n[1]@ == "locale"@ && n[2]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    } else {
        let of = ["field", "as"];
        proof! {
            let n = of@;
            assert(n[0]@ == "field"@ && n[1]@ == "as"@);
            lemma_takes(*call, n);
        }
        call.only(&of)
    }
}

/// Whether `as` is left out or is a name.
#[verus_spec(r => ensures forall|q: Asked| r == #[trigger] named_as(q, args_of(*call)))]
fn as_is_a_name(call: &Call) -> bool {
    if given(call, "as").is_none() {
        return true;
    }
    let of = named(call, "as");
    proof! {
        assert forall|q: Asked| (of is Field) == #[trigger] named_as(q, args_of(*call)) by {
            assert(super::meaning::field_of(q, args_of(*call), "as"@) == super::given::as_field(q, of));
        }
    }
    matches!(of, Named::Field(_))
}

verus! {

/// Whether a term is worth what an argument is, one deeper, wherever the row is seen.
#[verifier::opaque]
spec fn worth_arg(of: Place, term: Term, arg: Arg, depth: nat) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> worth(w, term, s, expr_arg(q, arg, depth + 1)) && one_string(
            expr_arg(q, arg, depth + 1),
        )
}

/// The same of each of some terms, in the order of the arguments.
#[verifier::opaque]
spec fn worth_args(of: Place, terms: Seq<Term>, args: Seq<Arg>, depth: nat) -> bool {
    &&& terms.len() <= args.len()
    &&& forall|j: int| 0 <= j < terms.len() ==> worth_arg(of, #[trigger] terms[j], args[j], depth)
}

/// The arguments that some references are to.
spec fn args_in(parts: Seq<&Arg>) -> Seq<Arg> {
    Seq::new(parts.len(), |j: int| *parts[j])
}

proof fn lemma_same_args(parts: Seq<&Arg>, of: Seq<Arg>)
    requires
        parts.map_values(|a: &Arg| *a) == of,
    ensures
        args_in(parts) == of,
{
    assert(args_in(parts) =~= of);
}

proof fn lemma_one_arg_more(of: Place, terms: Seq<Term>, args: Seq<Arg>, depth: nat, one: Term)
    requires
        worth_args(of, terms, args, depth),
        terms.len() < args.len(),
        worth_arg(of, one, args[terms.len() as int], depth),
    ensures
        worth_args(of, terms.push(one), args, depth),
{
    reveal(worth_args);
}

proof fn lemma_worth_arg(of: Place, term: Term, arg: Arg, depth: nat, q: Asked, w: World, s: Scope)
    requires
        worth_arg(of, term, arg, depth),
        of.sees(q, w, s),
    ensures
        worth(w, term, s, expr_arg(q, arg, depth + 1)),
        one_string(expr_arg(q, arg, depth + 1)),
{
    reveal(worth_arg);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// What a function gives, where that is said here; where it is not, the call is the
    /// vendor's. The arguments stand one deeper than the call.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
            r is None ==> is_the_vendors(old(self).place(*cols), *call, old(self).depth as nat),
        decreases room(old(self).depth as nat), 6nat,
    )]
    pub(super) fn function_worth(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        let name = call.name.as_str();
        if !own(name) {
            return match leaves::leaf(name) {
                Some(leaf) => self.leaf_worth(leaf, call, cols),
                None => {
                    let proved = if !call.stray && !call.negated && as_is_a_name(call) {
                        match self.epoch_stamp(call, cols) {
                            Some(made) => Some(made),
                            None => match self.date_stamp(call, cols) {
                                Some(made) => Some(made),
                                None => match self.zoned_stamp(call, cols) {
                                    Some(made) => Some(made),
                                    None => match self.zoneless_stamp(call, cols) {
                                        Some(made) => Some(made),
                                        None => self.flag_text(call, cols),
                                    },
                                },
                            },
                        }
                    } else {
                        None
                    };
                    match proved {
                        Some(made) => Some(made),
                        None => self.other_worth(call, cols),
                    }
                }
            };
        }
        // No filter's `!` and no argument that fits no parameter has a meaning here.
        if call.stray || call.negated || !as_is_a_name(call) {
            return None;
        }
        // No page has a parameter that is given twice: the value is the vendor's.
        if !fits(call) {
            return if gives_a_parameter_twice(call) {
                Some((self.boxed_worth(call, cols), Ty::Any))
            } else {
                None
            };
        }
        proof! {
            lemma_own(call.name@);
            lemma_own_apart();
            assert forall|q: Asked| q.cols == place.cols implies #[trigger] call_value(q, *call, depth) == (match own_given(q, call.name@, args_of(*call), depth) {
                Some(v) => v,
                None => vendors_worth(*call, depth)(q),
            }) by {
                assert(said_of(q, call.name@, args_of(*call), depth) == own_given(q, call.name@, args_of(*call), depth));
                assert(named_as(q, args_of(*call)));
            }
        }
        let made = if name == "if" {
            self.if_value(call, cols)?
        } else if name == "coalesce" {
            self.coalesce(call, cols)?
        } else {
            self.of_fields(call, cols)
        };
        proof_decl! { let ghost first = made; }
        let r = placed::term(&self.s, made, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, call_value(q, *call, depth)) && one_string(call_value(q, *call, depth)) by {
                assert(worth(w, first, s, call_value(q, *call, depth)));
            }
        }
        Some((r, Ty::Any))
    }

    /// The same of the functions that are not proved yet.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            !is_own(call.name@),
            leaves::leaf_of(call.name@) is None,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
            r is None ==> is_the_vendors(old(self).place(*cols), *call, old(self).depth as nat),
    )]
    fn other_worth(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        self.depth += 1;
        let r = self.function_value(call, cols);
        self.depth -= 1;
        r
    }

    /// The value of an argument that is an expression, which stands one deeper.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Any, |q: Asked| expr_arg(q, *arg, old(self).depth as nat + 1)),
        decreases room(old(self).depth as nat), 0nat,
    )]
    fn part(&mut self, arg: &Arg, cols: &Columns) -> Term {
        self.depth += 1;
        let r = self.arg_value(arg, cols).0;
        self.depth -= 1;
        r
    }

    /// Whether an argument that is an expression holds as a condition.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, arg_truth(q, *arg, old(self).depth as nat + 1)),
        decreases room(old(self).depth as nat), 0nat,
    )]
    fn part_holds(&mut self, arg: &Arg, cols: &Columns) -> Predicate {
        self.depth += 1;
        let r = match &arg.is {
            Given::Expr(expr) => self.predicate(expr, cols),
            _ => self.word_holds(arg, cols),
        };
        self.depth -= 1;
        r
    }

    /// `if()`: "condition", "then" and "else", each needed.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(t) ==> forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                (if_given(q, args_of(*call), old(self).depth as nat) matches Some(v) && worth(w, t, s, v) && one_string(v)),
            r is None ==> forall|q: Asked| #[trigger] if_given(q, args_of(*call), old(self).depth as nat) is None,
        decreases room(old(self).depth as nat), 5nat,
    )]
    fn if_value(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        let condition = given(call, "condition")?;
        let then = given(call, "then")?;
        let otherwise = given(call, "else")?;
        let test = self.part_holds(condition, cols);
        let so = self.part(then, cols);
        let not = self.part(otherwise, cols);
        proof_decl! { let ghost (when, yes, no) = (test, so, not); }
        let r = chosen_if(test, so, not);
        proof! {
            let depth = old(self).depth as nat;
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies
                (if_given(q, args_of(*call), depth) matches Some(v) && worth(w, r, s, v) && one_string(v)) by {
                let (b, x, y) = (arg_truth(q, *condition, depth + 1), expr_arg(q, *then, depth + 1), expr_arg(q, *otherwise, depth + 1));
                assert(true_when(w, when, s, b) && worth(w, yes, s, x) && worth(w, no, s, y));
                assert(truth_of(q, args_of(*call), "condition"@, depth) == b);
            }
        }
        Some(r)
    }

    /// What an argument is worth, one deeper.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            worth_arg(old(self).place(*cols), r, *arg, old(self).depth as nat),
        decreases room(old(self).depth as nat), 3nat,
    )]
    fn one_arg(&mut self, arg: &Arg, cols: &Columns) -> Term {
        let r = self.part(arg, cols);
        proof! { reveal(worth_arg); }
        r
    }

    /// What each argument is worth, in their order.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r@.len() == parts@.len(),
            worth_args(old(self).place(*cols), r@, args_in(parts@), old(self).depth as nat),
        decreases room(old(self).depth as nat), 4nat,
    )]
    fn each_arg(&mut self, parts: &[&Arg], cols: &Columns) -> Vec<Term> {
        let mut terms = Vec::new();
        let mut i = 0;
        proof! { reveal(worth_args); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= parts@.len(),
                terms@.len() == i,
                self.as_before(*old(self)),
                old(self).depth < DEPTH,
                worth_args(old(self).place(*cols), terms@, args_in(parts@), old(self).depth as nat),
            decreases parts@.len() - i
        ))]
        while i < parts.len() {
            let one = self.one_arg(parts[i], cols);
            proof! { lemma_one_arg_more(old(self).place(*cols), terms@, args_in(parts@), old(self).depth as nat, one); }
            terms.push(one);
            i += 1;
        }
        terms
    }

    /// `coalesce()`: the first of the values that is there and, unless told otherwise, is
    /// not empty.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(t) ==> forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                (coalesce_given(q, args_of(*call), old(self).depth as nat) matches Some(v) && worth(w, t, s, v) && one_string(v)),
            r is None ==> forall|q: Asked| #[trigger] coalesce_given(q, args_of(*call), old(self).depth as nat) is None,
        decreases room(old(self).depth as nat), 5nat,
    )]
    fn coalesce(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        proof_decl! {
            let ghost was = *self;
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost args = args_of(*call);
            let ghost of = all_items(args, "expressions"@);
        }
        let skip = turned_on(call, "ignoreEmpty", true);
        proof! {
            if skip is None {
                reveal(flag_unsaid);
            }
        }
        let skip = skip?;
        let parts = call.every("expressions");
        proof! {
            lemma_items(call.args@, "expressions"@);
            assert(parts@.map_values(|a: &Arg| *a) == of);
            assert(parts@.len() == of.len());
        }
        if parts.is_empty() {
            return None;
        }
        proof! { lemma_same_args(parts@, of); }
        let terms = self.each_arg(parts.as_slice(), cols);
        proof! { reveal(worth_args); }
        proof_decl! { let ghost each = terms@; }
        let r = coalesced(terms, skip);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                (coalesce_given(q, args, depth) matches Some(v) && worth(w, r, s, v) && one_string(v)) by {
                let values = each_value(q, of, depth);
                assert forall|j: int| 0 <= j < each.len() implies worth(w, #[trigger] each[j], s, values[j]) by {
                    lemma_worth_arg(place, each[j], of[j], depth, q, w, s);
                }
                assert forall|j: int| 0 <= j < values.len() implies one_string(#[trigger] values[j]) by {
                    lemma_worth_arg(place, each[j], of[j], depth, q, w, s);
                }
                assert(all_worth(w, each, s, values) && strings(values));
                assert(coalesce_given(q, args, depth) == Some(first_of(values, skip)));
            }
        }
        Some(r)
    }

    /// The functions that take only fields and texts.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            is_of_fields(call.name@),
        ensures
            final(self).as_before(*old(self)),
            has_value(old(self).place(*cols), r, Ty::Any, or_vendors(*call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 5nat,
    )]
    fn of_fields(&mut self, call: &Call, cols: &Columns) -> Term {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
        }
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost asked = boxed; }
        proof! { lemma_own_apart(); }
        let name = call.name.as_str();
        let r = if name == "concat" {
            self.concatenated(call, cols, boxed)
        } else if name == "getField" {
            self.get_field(call, cols, boxed)
        } else if name == "lower" || name == "upper" {
            self.lower(call, name == "upper", cols, boxed)
        } else {
            self.digest(call, cols, boxed)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, or_vendors(*call, depth)(q)) && one_string(or_vendors(*call, depth)(q)) by {
                let v0 = vendors_worth(*call, depth)(q);
                assert(worth(w, asked, s, v0) && one_string(v0));
                let said = field_given(q, call.name@, args_of(*call));
                assert(said matches Some(v) ==> one_string(v));
            }
        }
        r
    }
}

impl Lowerer<'_> {
    /// The value a call gives. The functions of the parts have a method each:
    /// [`Self::edited`] (texts cut, decoded and replaced), [`Self::numbered`] (numbers and
    /// formats) and [`Self::timed`] (times).
    pub(super) fn function_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // `as` names the column. What is no name may be a query of its own, and
        // a value would leave it out.
        if call.stray
            || call
                .get("as")
                .is_some_and(|name| name.literal().is_none_or(|n| n.is_empty()))
        {
            return None;
        }
        self.profile.row("function", &call.name)?;
        // The pages have no function that takes a parameter twice or a field in backticks:
        // the call is the vendor's (review (a) of #5727, R5 and R6).
        // A filter gives no value: its box keeps rows and writes no column.
        if names_in_backticks(call) || gives_a_parameter_twice(call) {
            if call
                .function()
                .is_some_and(|f| f.kind.iter().any(|kind| kind == "filter"))
            {
                return None;
            }
            return Some((self.boxed_value(call, cols), kind_of(&call.name)));
        }
        if let Claim::Mine(made) = self.numbered(call, cols) {
            return made;
        }
        if let Claim::Mine(made) = self.timed(call, cols) {
            return made;
        }
        if self.by_row(call) {
            return self.row_value(call, cols);
        }
        None
    }

    /// Whether the profile writes the function as one expression.
    pub(super) fn by_row(&self, call: &Call) -> bool {
        self.profile
            .row("function", &call.name)
            .is_some_and(|row| matches!(row.lowers, Lowers::Term(_)))
    }

    /// A value made of a call, at the call's place.
    pub(super) fn placed(&self, made: Option<(Term, Ty)>, call: &Call) -> Option<(Term, Ty)> {
        made.map(|(term, ty)| (self.at(term, call.at), ty))
    }

    /// An argument that names a field, or is an expression.
    pub(super) fn field_or_value(&mut self, value: &Arg, cols: &Columns, parameter: &str) -> Term {
        let named = matches!(parameter, "field" | "string");
        match (named, value.literal()) {
            (true, Some(name)) => self.read(&name, cols, value.at).0,
            _ => self.arg_value(value, cols).0,
        }
    }

    /// The value of a parameter that names a field, or is an expression.
    pub(super) fn input(&mut self, call: &Call, cols: &Columns, parameter: &str) -> Option<Term> {
        let value = call.get(parameter)?.clone();
        Some(self.field_or_value(&value, cols, parameter))
    }

    /// The box of a call, for where its value is not said.
    fn boxed_value(&mut self, call: &Call, cols: &Columns) -> Term {
        let of = self.signature_box(call, Why::Unsupported, cols);
        self.at(Term::boxed(of), call.at)
    }
}

/// Whether a character is one that a `\` makes itself.
#[expect(clippy::manual_range_contains, reason = "Verus reads the comparisons")]
#[verus_spec(r => ensures r == ascii_punctuation(c))]
fn is_punctuation(c: char) -> bool {
    ('!' <= c && c <= '/')
        || (':' <= c && c <= '@')
        || ('[' <= c && c <= '`')
        || ('{' <= c && c <= '~')
}

/// Whether a character is one that a regular expression reads as more than itself.
#[verus_spec(r => ensures r == regex_meta(c))]
fn is_meta(c: char) -> bool {
    c == '.'
        || c == '*'
        || c == '+'
        || c == '?'
        || c == '('
        || c == ')'
        || c == '['
        || c == ']'
        || c == '{'
        || c == '}'
        || c == '|'
        || c == '^'
        || c == '$'
}

/// The text a regular expression matches, where it matches only one.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> plain_text(of@) == Some(t@),
        r is None ==> plain_text(of@) is None,
)]
pub(super) fn plain_pattern(of: &str) -> Option<String> {
    let all = characters(of);
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            plain_from(of@, 0) == (match plain_from(of@, i as nat) {
                Some(rest) => Some(out@ + rest),
                None => None,
            }),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        proof_decl! { let ghost before = out@; }
        if c == '\\' {
            if i + 1 >= all.len() {
                return None;
            }
            let d = all[i + 1];
            let c = if d == 't' {
                '\t'
            } else if d == 'n' {
                '\n'
            } else if is_punctuation(d) {
                d
            } else {
                return None;
            };
            out.push(c);
            proof! {
                if let Some(rest) = plain_from(of@, (i + 2) as nat) {
                    assert(before + (seq![c] + rest) =~= before.push(c) + rest);
                }
            }
            i += 2;
        } else if is_meta(c) {
            return None;
        } else {
            out.push(c);
            proof! {
                if let Some(rest) = plain_from(of@, (i + 1) as nat) {
                    assert(before + (seq![c] + rest) =~= before.push(c) + rest);
                }
            }
            i += 1;
        }
    }
    proof! { assert(out@ + Seq::<char>::empty() =~= out@); }
    if out.is_empty() { None } else { Some(out) }
}
