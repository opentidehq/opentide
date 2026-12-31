//! The functions of a call that take only fields and written texts and give one value by one
//! expression: `length()`, `urlDecode()`, `base64Decode()`, `parseHexString()`, `now()`,
//! `start()`, `end()`, the parts of a time, `round()` and the `math:` functions of one number.
//!
//! What each gives is proved where it is made (`edits`, `times`, `numbers`). Here a call is
//! told apart by its name, its arguments are asked for, and it is the vendor's where the
//! meaning says nothing.
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, each_once, misfits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::date_part;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::civil;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use crate::form::Term;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::DatePart;

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{is_math, math_given, math_of, round_given, round_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{base64_given, hex_given, length_given, url_given};
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{TimePart, part_of, time_given, time_part_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    call_value, given as said_of, has_parameter, named_as, named_value, takes, window_value,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, millis, room};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::times::time_part;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::is_the_vendors;
use super::{as_is_a_name, gives_a_parameter_twice};

verus! {

/// A function of this module.
#[derive(Clone, Copy)]
pub(super) enum Leaf {
    /// `length()`.
    Length,
    /// `urlDecode()`.
    Url,
    /// `base64Decode()`.
    Base64,
    /// `parseHexString()`.
    Hex,
    /// `now()`.
    Now,
    /// `start()`.
    Start,
    /// `end()`.
    End,
    /// `time:year()` and the functions like it.
    Time(DatePart),
    /// `round()`.
    Round,
    /// A `math:` function of one number.
    Math,
}

/// The `math:` functions of one number.
spec fn is_math_of_one(name: Text) -> bool {
    is_math(name) && name != "math:mod"@ && name != "math:pow"@ && name != "math:arctan2"@
}

/// Which part of a time a function gives, of those that are a part of a date.
spec fn date_part_of(name: Text) -> Option<DatePart> {
    if name == "time:year"@ {
        Some(DatePart::Year)
    } else if name == "time:month"@ {
        Some(DatePart::Month)
    } else if name == "time:dayOfMonth"@ {
        Some(DatePart::Day)
    } else if name == "time:hour"@ {
        Some(DatePart::Hour)
    } else if name == "time:minute"@ {
        Some(DatePart::Minute)
    } else if name == "time:second"@ {
        Some(DatePart::Second)
    } else if name == "time:dayOfWeek"@ {
        Some(DatePart::Weekday)
    } else if name == "time:dayOfYear"@ {
        Some(DatePart::Yearday)
    } else {
        None
    }
}

/// The function of this module that a name is.
pub(super) closed spec fn leaf_of(name: Text) -> Option<Leaf> {
    if name == "length"@ {
        Some(Leaf::Length)
    } else if name == "urlDecode"@ {
        Some(Leaf::Url)
    } else if name == "base64Decode"@ {
        Some(Leaf::Base64)
    } else if name == "parseHexString"@ {
        Some(Leaf::Hex)
    } else if name == "now"@ {
        Some(Leaf::Now)
    } else if name == "start"@ {
        Some(Leaf::Start)
    } else if name == "end"@ {
        Some(Leaf::End)
    } else if name == "round"@ {
        Some(Leaf::Round)
    } else if date_part_of(name) is Some {
        Some(Leaf::Time(date_part_of(name)->0))
    } else if is_math_of_one(name) {
        Some(Leaf::Math)
    } else {
        None
    }
}

/// What the meaning says of a function of this module.
spec fn leaf_given(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>) -> Option<Value> {
    match leaf {
        Leaf::Length => length_given(q, args),
        Leaf::Url => url_given(q, args),
        Leaf::Base64 => base64_given(q, args),
        Leaf::Hex => hex_given(q, args),
        Leaf::Now => Some(millis(Value::Time(q.now))),
        Leaf::Start => Some(window_value(q.start)),
        Leaf::End => Some(window_value(q.end)),
        Leaf::Time(part) => time_given(q, time_part(part), args),
        Leaf::Round => round_given(q, args),
        Leaf::Math => math_given(q, name, args),
    }
}

/// The parameters of a function of this module, without `as`.
spec fn leaf_parameter(leaf: Leaf, of: Text) -> bool {
    match leaf {
        Leaf::Length | Leaf::Url | Leaf::Math => of == "field"@,
        Leaf::Base64 | Leaf::Hex => of == "field"@ || of == "charset"@,
        Leaf::Now | Leaf::Start | Leaf::End => false,
        Leaf::Time(_) => of == "field"@ || of == "timezone"@ || of == "timezoneField"@,
        Leaf::Round => of == "field"@ || of == "how"@,
    }
}

/// Whether a function has a parameter, `as` among them.
#[verifier::opaque]
pub(super) open spec fn has(name: Text, of: Text) -> bool {
    of == "as"@ || has_parameter(name, of)
}

/// Whether the meaning says of a function what is said here.
spec fn is_said(name: Text) -> bool {
    &&& forall|of: Text| #[trigger]
        has(name, of) == (of == "as"@ || leaf_parameter(leaf_of(name)->0, of))
    &&& forall|q: Asked, args: Seq<(Text, Arg)>, depth: nat| #[trigger]
        said_of(q, name, args, depth) == leaf_given(q, leaf_of(name)->0, name, args)
}

/// The functions with a name of their own.
proof fn lemma_plain(name: Text)
    requires
        leaf_of(name) is Some,
        !(leaf_of(name)->0 is Time),
        !(leaf_of(name)->0 is Math),
    ensures
        is_said(name),
{
    reveal(has);
    letters!["length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper" "text:length"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256" "text:substring" "text:trim"
        "parseInt" "shannonEntropy" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "math:mod" "math:pow"
        "math:arctan2" "time:year" "time:month" "time:dayOfMonth" "time:hour" "time:minute"
        "time:second" "time:millisecond" "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear"
        "time:dayOfWeekName" "time:monthName"];
    assert(time_part_of(name) is None) by {
        assert(name.len() < 5 || name[4] != ':');
    }
}

/// The parts of a time.
proof fn lemma_part(name: Text)
    requires
        date_part_of(name) is Some,
    ensures
        leaf_of(name) == Some(Leaf::Time(date_part_of(name)->0)),
        is_said(name),
{
    reveal(has);
    letters!["length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "time:year" "time:month"
        "time:dayOfMonth" "time:hour" "time:minute" "time:second" "time:millisecond"
        "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear" "time:dayOfWeekName"
        "time:monthName"];
    assert(name.len() >= 9 && name[4] == ':');
    assert(time_part_of(name) == Some(time_part(date_part_of(name)->0)));
}

/// The `math:` functions of one number.
proof fn lemma_math(name: Text)
    requires
        is_math_of_one(name),
    ensures
        leaf_of(name) == Some(Leaf::Math),
        is_said(name),
{
    reveal(has);
    letters!["length" "urlDecode" "base64Decode" "parseHexString" "now" "start" "end" "round"
        "if" "coalesce" "concat" "concatArray" "getField" "beta:param" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "lower" "upper" "text:length"
        "replace" "crypto:md5" "crypto:sha1" "crypto:sha256" "text:substring" "text:trim"
        "parseInt" "shannonEntropy" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString" "bitfield:extractFlagsAsArray" "time:year" "time:month"
        "time:dayOfMonth" "time:hour" "time:minute" "time:second" "time:millisecond"
        "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear" "time:dayOfWeekName"
        "time:monthName" "math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil"
        "math:cos" "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin"
        "math:sqrt" "math:tan"];
    assert(name.len() >= 8 && name[0] == 'm' && name[4] == ':');
}

/// What is said here is what the meaning says.
proof fn lemma_leaf(name: Text)
    requires
        leaf_of(name) is Some,
    ensures
        is_said(name),
{
    match leaf_of(name)->0 {
        Leaf::Time(_) => lemma_part(name),
        Leaf::Math => lemma_math(name),
        _ => lemma_plain(name),
    }
}

/// The parameters of a function of this module.
proof fn lemma_parameters(name: Text)
    requires
        leaf_of(name) is Some,
    ensures
        forall|of: Text| #[trigger]
            has(name, of) == (of == "as"@ || leaf_parameter(leaf_of(name)->0, of)),
{
    lemma_leaf(name);
}

/// A call of parameters that the function has, each once, is one the meaning speaks of, and
/// a call of any other is not.
pub(super) proof fn lemma_only(call: Call, names: Seq<&str>)
    requires
        forall|of: Text| #[trigger]
            has(call.name@, of) <==> exists|k: int|
                0 <= k < names.len() && (#[trigger] names[k])@ == of,
    ensures
        each_once(call.args@, names) ==> takes(call.name@, args_of(call)),
        (exists|i: int| #[trigger] misfits(call.args@, names, i)) ==> !takes(
            call.name@,
            args_of(call),
        ),
{
    let args = args_of(call);
    let name = call.name@;
    if each_once(call.args@, names) {
        assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 == "as"@
            || has_parameter(name, args[i].0) by {
            assert(args[i].0 == call.args@[i].0@);
            assert(has(name, args[i].0));
            reveal(has);
        }
        assert forall|i: int, j: int| 0 <= i < j < args.len() implies (#[trigger] args[i]).0 != (
        #[trigger] args[j]).0 by {
            assert(args[i].0 == call.args@[i].0@ && args[j].0 == call.args@[j].0@);
        }
    }
    if exists|i: int| #[trigger] misfits(call.args@, names, i) {
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        assert(args[i].0 == call.args@[i].0@);
        if takes(name, args) {
            reveal(has);
            assert(has(name, args[i].0));
            let j = choose|j: int| 0 <= j < i && (#[trigger] call.args@[j]).0@ == call.args@[i].0@;
            assert(args[j].0 == call.args@[j].0@);
        }
    }
}

/// What is said of a call of a function of this module, or else the vendor's answer.
spec fn leaf_or_vendors(leaf: Leaf, call: Call, depth: nat) -> super::OfRow {
    |q: Asked|
        match leaf_given(q, leaf, call.name@, args_of(call)) {
            Some(v) => v,
            None => vendors_worth(call, depth)(q),
        }
}

/// A number that a `math:` function gives is one value.
proof fn lemma_one_of_math(name: Text, v: Value)
    ensures
        one_string(math_of(name, v)),
{
    hide(cast);
}

/// So is a rounded one.
proof fn lemma_one_of_round(q: Asked, how: Text, v: Value)
    ensures
        round_of(q, how, v) matches Some(r) ==> one_string(r),
{
    hide(cast);
}

/// So is a part of a time.
proof fn lemma_one_of_part(part: TimePart, millis: int, zone: Text)
    ensures
        one_string(part_of(part, millis, zone)),
{
    hide(civil);
    hide(date_part);
}

/// What is said of a call is no list and no map.
proof fn lemma_one_string_given(q: Asked, leaf: Leaf, name: Text, args: Seq<(Text, Arg)>)
    ensures
        leaf_given(q, leaf, name, args) matches Some(v) ==> one_string(v),
{
    hide(cast);
    hide(math_of);
    hide(round_of);
    hide(part_of);
    hide(named_value);
    assert forall|v: Value| one_string(#[trigger] math_of(name, v)) by {
        lemma_one_of_math(name, v);
    }
    assert forall|how: Text, v: Value|
        (#[trigger] round_of(q, how, v)) matches Some(r) ==> one_string(r) by {
        lemma_one_of_round(q, how, v);
    }
    assert forall|part: TimePart, millis: int, zone: Text|
        one_string(#[trigger] part_of(part, millis, zone)) by {
        lemma_one_of_part(part, millis, zone);
    }
    if leaf is Now || leaf is Start || leaf is End {
        assert forall|t: int| one_string(#[trigger] millis(Value::Time(t))) by {
            reveal(cast);
        }
    }
}

} // verus!

/// The function of this module that a name is.
#[verus_spec(r => ensures r == leaf_of(name@))]
pub(super) fn leaf(name: &str) -> Option<Leaf> {
    if name == "length" {
        Some(Leaf::Length)
    } else if name == "urlDecode" {
        Some(Leaf::Url)
    } else if name == "base64Decode" {
        Some(Leaf::Base64)
    } else if name == "parseHexString" {
        Some(Leaf::Hex)
    } else if name == "now" {
        Some(Leaf::Now)
    } else if name == "start" {
        Some(Leaf::Start)
    } else if name == "end" {
        Some(Leaf::End)
    } else if name == "round" {
        Some(Leaf::Round)
    } else if name == "time:year" {
        Some(Leaf::Time(DatePart::Year))
    } else if name == "time:month" {
        Some(Leaf::Time(DatePart::Month))
    } else if name == "time:dayOfMonth" {
        Some(Leaf::Time(DatePart::Day))
    } else if name == "time:hour" {
        Some(Leaf::Time(DatePart::Hour))
    } else if name == "time:minute" {
        Some(Leaf::Time(DatePart::Minute))
    } else if name == "time:second" {
        Some(Leaf::Time(DatePart::Second))
    } else if name == "time:dayOfWeek" {
        Some(Leaf::Time(DatePart::Weekday))
    } else if name == "time:dayOfYear" {
        Some(Leaf::Time(DatePart::Yearday))
    } else if math_of_one(name) {
        Some(Leaf::Math)
    } else {
        None
    }
}

/// Whether a name is that of a `math:` function of one number.
#[verus_spec(r => ensures r == is_math_of_one(name@))]
fn math_of_one(name: &str) -> bool {
    proof! {
        letters!["math:abs" "math:arccos" "math:arcsin" "math:arctan" "math:ceil" "math:cos"
            "math:exp" "math:floor" "math:log" "math:log10" "math:log2" "math:sin" "math:sqrt"
            "math:tan" "math:mod" "math:pow" "math:arctan2"];
    }
    name == "math:abs"
        || name == "math:arccos"
        || name == "math:arcsin"
        || name == "math:arctan"
        || name == "math:ceil"
        || name == "math:cos"
        || name == "math:exp"
        || name == "math:floor"
        || name == "math:log"
        || name == "math:log10"
        || name == "math:log2"
        || name == "math:sin"
        || name == "math:sqrt"
        || name == "math:tan"
}

/// Whether a call of a function without parameters gives none.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Now || leaf is Start || leaf is End),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_none(call: &Call) -> bool {
    let of = ["as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// Whether a call of a function of a field gives only that, once.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Length || leaf is Url || leaf is Math),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_field(call: &Call) -> bool {
    let of = ["field", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of a function that decodes.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Base64 || leaf is Hex),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_charset(call: &Call) -> bool {
    let of = ["field", "charset", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "charset"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of a part of a time.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Time),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_time(call: &Call) -> bool {
    let of = ["field", "timezone", "timezoneField", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "timezone"@ && n[2]@ == "timezoneField"@ && n[3]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// The same of `round()`.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) matches Some(leaf) && (leaf is Round),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits_round(call: &Call) -> bool {
    let of = ["field", "how", "as"];
    proof! {
        lemma_parameters(call.name@);
        let n = of@;
        assert(n[0]@ == "field"@ && n[1]@ == "how"@ && n[2]@ == "as"@);
        lemma_only(*call, n);
    }
    call.only(&of)
}

/// Whether a call gives only parameters that its function has, each once.
#[verus_spec(r =>
    requires
        leaf_of(call.name@) == Some(leaf),
        !call.stray,
    ensures
        r == takes(call.name@, args_of(*call)),
)]
fn fits(call: &Call, leaf: Leaf) -> bool {
    match leaf {
        Leaf::Now | Leaf::Start | Leaf::End => fits_none(call),
        Leaf::Length | Leaf::Url | Leaf::Math => fits_field(call),
        Leaf::Base64 | Leaf::Hex => fits_charset(call),
        Leaf::Time(_) => fits_time(call),
        Leaf::Round => fits_round(call),
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// What a function of this module gives, where that is said; where it is not, the call is
    /// the vendor's. A number is known only where the vendor is never asked: no page says
    /// what else it may answer.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            leaf_of(call.name@) == Some(leaf),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
            r is None ==> is_the_vendors(old(self).place(*cols), *call, old(self).depth as nat),
        decreases room(old(self).depth as nat), 5nat,
    )]
    pub(super) fn leaf_worth(
        &mut self,
        leaf: Leaf,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, Ty)> {
        proof_decl! {
            let ghost place = old(self).place(*cols);
            let ghost depth = old(self).depth as nat;
            let ghost args = args_of(*call);
        }
        // No filter's `!` and no argument that fits no parameter has a meaning here.
        if call.stray || call.negated || !as_is_a_name(call) {
            return None;
        }
        // No page has a parameter that is given twice: the value is the vendor's.
        if !fits(call, leaf) {
            return if gives_a_parameter_twice(call) {
                Some((self.boxed_worth(call, cols), Ty::Any))
            } else {
                None
            };
        }
        proof! {
            lemma_leaf(call.name@);
            assert forall|q: Asked| q.cols == place.cols implies #[trigger] call_value(q, *call, depth) == (match leaf_given(q, leaf, call.name@, args) {
                Some(v) => v,
                None => vendors_worth(*call, depth)(q),
            }) by {
                assert(said_of(q, call.name@, args, depth) == leaf_given(q, leaf, call.name@, args));
                assert(named_as(q, args));
            }
        }
        let (made, ty) = match leaf {
            Leaf::Now => (self.now_value(cols, call.at), Ty::Num),
            Leaf::Start => (self.edge_value(true, cols, call.at), Ty::Num),
            Leaf::End => (self.edge_value(false, cols, call.at), Ty::Num),
            _ => {
                let boxed = self.boxed_worth(call, cols);
                self.leaf_or_box(leaf, call, cols, boxed)
            }
        };
        proof_decl! { let ghost first = made; }
        let r = placed::term(&self.s, made, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                worth(w, r, s, call_value(q, *call, depth)) && one_string(call_value(q, *call, depth))
                    && (ty is Num ==> super::super::expr::counting(call_value(q, *call, depth))) by {
                assert(worth(w, first, s, call_value(q, *call, depth)));
            }
        }
        Some((r, ty))
    }

    /// The same of those that are the vendor's for some values of a field.
    #[verus_spec(r =>
        requires
            leaf_of(call.name@) == Some(leaf),
            !(leaf is Now || leaf is Start || leaf is End),
            has_value(self.place(*cols), boxed, Ty::Any, vendors_worth(*call, self.depth as nat)),
        ensures
            has_value(self.place(*cols), r.0, r.1, leaf_or_vendors(leaf, *call, self.depth as nat)),
    )]
    fn leaf_or_box(&self, leaf: Leaf, call: &Call, cols: &Columns, boxed: Term) -> (Term, Ty) {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost depth = self.depth as nat;
        }
        proof_decl! { let ghost asked = boxed; }
        let mut ty = Ty::Any;
        let r = match leaf {
            Leaf::Length => {
                // Its box is asked only for a parameter that has a default.
                if let Named::Field(_) = named(call, "field") {
                    ty = Ty::Num;
                }
                self.length(call, cols, boxed)
            }
            Leaf::Url => self.url_decode(call, cols, boxed),
            Leaf::Base64 => self.coded(call, cols, boxed, false),
            Leaf::Hex => self.coded(call, cols, boxed, true),
            Leaf::Time(part) => self.dated(call, cols, boxed, part),
            Leaf::Round => self.round(call, cols, boxed),
            Leaf::Math => self.math_one(call, cols, boxed),
            Leaf::Now | Leaf::Start | Leaf::End => boxed,
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies {
                let v = leaf_or_vendors(leaf, *call, depth)(q);
                worth(w, r, s, v) && one_string(v) && (ty is Num ==> super::super::expr::counting(v))
            } by {
                let v0 = vendors_worth(*call, depth)(q);
                assert(worth(w, asked, s, v0) && one_string(v0));
                lemma_one_string_given(q, leaf, call.name@, args_of(*call));
            }
        }
        (r, ty)
    }
}
