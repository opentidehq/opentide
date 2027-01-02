//! The functions of times whose lowering reads what they are given (#5243): `now()`, `now(d)`,
//! `ago(d)`, `bin(x, w)`, `datetime_diff("day", a, b)` and `datetime_part("hour", t)`. Those
//! that a row of the profile says, as `startofday(t)` and `hourofday(t)`, are in
//! [`told_calls`](super::told_calls).
//!
//! What is said of a time that it reads was asked of Kusto on 2026-12-31.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic::{all_worth, types_in};
use super::calls::{
    binned, date_difference, date_part, has_part, is_counted_in, length_of, not_lowered,
};
#[cfg(verus_keep_ghost)]
use super::calls::{bins_of, has_bins, lemma_lowered, part_word, times_fit};
#[cfg(verus_keep_ghost)]
use super::calls::{counted_in, lowered};
#[cfg(verus_keep_ghost)]
use super::compared::lemma_const_str;
use super::convert::{converted, lowercased};
#[cfg(verus_keep_ghost)]
use super::frame::{covered, lemma_timed_means};
#[cfg(verus_keep_ghost)]
use super::looked_up::is_if_exists;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    binned_type, builtin, builtin_type, conversion_target, is_parse_json, is_window,
};
#[cfg(verus_keep_ghost)]
use super::meaning::times::{difference, part, run_moved};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{asks as asked_in, row_for};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, constant, own_function, type_of};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
#[cfg(verus_keep_ghost)]
use super::texts::reads::{
    lemma_comes_through, lemma_made_add, lemma_made_subtract, lemma_of_nothing, lemma_of_values,
    lemma_two,
};
#[cfg(verus_keep_ghost)]
use super::told_calls::{all_settled, computes, consts_in, goes_as, is_a_row, is_told, is_told_so};
use super::tree::{Argument, Says};
#[cfg(verus_keep_ghost)]
use super::tree::{Call, Expr};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_written, plainly};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::called as calls_module;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_plain_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, drawn, in_order, just, nothing_own, of_each, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;

/// Shows what some names are, letter by letter.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! names {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// Which of these functions a call is of.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum Timed {
    /// `now()` and `now(d)`.
    Now,
    /// `ago(d)`.
    Ago,
    /// `bin(x, w)` and `floor(x, w)`.
    Bin,
    /// `datetime_diff("day", a, b)`.
    Diff,
    /// `datetime_part("hour", t)`.
    Part,
}

verus! {

/// The literal text that an argument is.
pub(in crate::kql) open spec fn text_given(of: Argument) -> Option<Text> {
    match of {
        Argument::Of(e) => match e.says {
            Says::Literal(literal) => match literal.value {
                Some((Constant::Text(s), Type::Str)) => Some(s@),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Which of these functions a call of a name with these arguments is of. A unit or a part has
/// to be a literal that a module has.
pub(in crate::kql) open spec fn timed_by(name: Text, args: Seq<Argument>) -> Option<Timed> {
    if name == "now"@ && args.len() <= 1 {
        Some(Timed::Now)
    } else if name == "ago"@ && args.len() == 1 {
        Some(Timed::Ago)
    } else if (name == "bin"@ || name == "floor"@) && args.len() == 2 {
        Some(Timed::Bin)
    } else if name == "datetime_diff"@ && args.len() == 3 {
        match text_given(args[0]) {
            Some(p) if counted_in(lowered(p)) && lowered(p) != "week"@ => Some(Timed::Diff),
            _ => None,
        }
    } else if (name == "datetime_part"@ || name == "datepart"@) && args.len() == 2 {
        match text_given(args[0]) {
            Some(p) if part_word(lowered(p)) is Some => Some(Timed::Part),
            _ => None,
        }
    } else {
        None
    }
}

/// A function of times is none that makes texts or reads JSON.
pub(in crate::kql) proof fn lemma_timed_apart(name: Text, args: Seq<Argument>)
    ensures
        timed_by(name, args) is Some ==> super::worded::word_named(name, args.len()) is None
            && !super::meaning::calls::is_parse_json(name),
{
    names!["now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart" "strcat"
        "strcat_delim" "split" "substring" "replace_string" "replace_regex" "replace" "trim"
        "trim_start" "trim_end" "extract" "parse_json" "parsejson" "todynamic"];
}

/// Whether a function takes so many arguments.
pub(in crate::kql) open spec fn takes(timed: Timed, n: nat) -> bool {
    match timed {
        Timed::Now => n <= 1,
        Timed::Ago => n == 1,
        Timed::Bin | Timed::Part => n == 2,
        Timed::Diff => n == 3,
    }
}

/// Whether what the query writes, if anything, is a length of time or its null.
pub(in crate::kql) open spec fn is_a_length(c: Option<Value>) -> bool {
    match c {
        Some(Value::Duration(_)) | Some(Value::Missing) | None => true,
        _ => false,
    }
}

/// Whether the proof covers a function of values of these types, of which the query writes
/// these: a length of time for `now` and `ago`, what [`has_bins`] for `bin`, and times of which
/// the unit or the part is one that a module has.
pub(in crate::kql) open spec fn times_told(
    timed: Timed,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> bool {
    &&& takes(timed, types.len())
    &&& consts.len() == types.len()
    &&& match timed {
        Timed::Now => types.len() == 0 || types[0] == Type::Span && is_a_length(consts[0]),
        Timed::Ago => types[0] == Type::Span && is_a_length(consts[0]),
        Timed::Bin => has_bins(types[0], types[1], consts[1]),
        Timed::Diff => {
            &&& types[0] == Type::Str && types[1] == Type::Time && types[2] == Type::Time
            &&& consts[0] matches Some(Value::Str(p)) && counted_in(lowered(p)) && lowered(p)
                != "week"@
        },
        Timed::Part => {
            &&& types[0] == Type::Str && types[1] == Type::Time
            &&& consts[0] matches Some(Value::Str(p)) && part_word(lowered(p)) is Some
        },
    }
}

/// Whether the times that a calendar reads are ones that a module holds: those from 1677 to
/// 2262. Of any other a module has no year.
pub(in crate::kql) open spec fn times_held(timed: Timed, args: Seq<Comes>) -> bool {
    match timed {
        Timed::Diff => times_fit(args[1]) && times_fit(args[2]),
        Timed::Part => times_fit(args[1]),
        _ => true,
    }
}

/// The text of a constant that is one.
pub(in crate::kql) open spec fn text_in(c: Option<Value>) -> Text {
    match c {
        Some(Value::Str(p)) => p,
        _ => Seq::empty(),
    }
}

/// What such a call comes to.
pub(in crate::kql) open spec fn times_say(
    q: Asked,
    timed: Timed,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Comes {
    match timed {
        Timed::Now => if args.len() == 0 {
            just(Value::Time(q.now))
        } else {
            run_moved(q.now, Operation::Add, args[0], consts[0])
        },
        Timed::Ago => run_moved(q.now, Operation::Subtract, args[0], consts[0]),
        Timed::Bin => bins_of(q, types[0], args[0], args[1], consts[1]->0),
        Timed::Diff => difference(args[1], args[2], text_in(consts[0])),
        Timed::Part => part(args[1], lowered(text_in(consts[0]))),
    }
}

/// The type of it.
pub(in crate::kql) open spec fn times_type(timed: Timed, types: Seq<Type>) -> Type {
    match timed {
        Timed::Now | Timed::Ago => Type::Time,
        Timed::Bin => binned_type(types),
        Timed::Diff | Timed::Part => Type::Long,
    }
}

/// Whether the proof covers a call of a function that the query does not write, by a row
/// ([`is_told_so`]) or of times.
pub(in crate::kql) open spec fn is_known(
    rows: RowsSay,
    name: Text,
    given: Seq<Argument>,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> bool {
    match timed_by(name, given) {
        Some(timed) => times_told(timed, types, consts) && times_held(timed, args),
        None => is_told_so(rows, name, types, consts),
    }
}

/// Whether what is made of some values is the call with them.
pub(in crate::kql) open spec fn is_the_time(
    rows: RowsSay,
    timed: Timed,
    all: Seq<(Term, Type)>,
    r: (Term, Type),
) -> bool {
    times_told(timed, types_in(all), consts_in(all)) && all_settled(all) ==> {
        &&& r.1 == times_type(timed, types_in(all))
        &&& no_constant(r.0.formal())
        &&& forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asked_in(q, w, at), all_worth(w, at, all, vs)]
            q.rows == rows && asked_in(q, w, at) && all_worth(w, at, all, vs) && times_held(
                timed,
                vs,
            ) ==> worth_any(w, r.0, at, times_say(q, timed, vs, types_in(all), consts_in(all)))
    }
}

/// What KQL means by such a call, and its type.
pub(in crate::kql) proof fn lemma_times(
    q: Asked,
    name: Text,
    given: Seq<Argument>,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        timed_by(name, given) is Some,
        times_told(timed_by(name, given)->0, types, consts),
        args.len() == types.len() == given.len(),
    ensures
        !is_parse_json(name),
        !is_window(name),
        builtin(q, name, args, types, consts, written, typed) == times_say(
            q,
            timed_by(name, given)->0,
            args,
            types,
            consts,
        ),
        builtin_type(
            q.rows,
            name,
            types,
            if types.len() > 0 {
                consts[0]
            } else {
                None
            },
            typed,
            q.columns,
        ) == times_type(timed_by(name, given)->0, types),
{
    lemma_a_name_of_times(name);
}

/// The names of these functions are those of no other.
proof fn lemma_a_name_of_times(name: Text)
    requires
        name == "now"@ || name == "ago"@ || name == "bin"@ || name == "floor"@ || name
            == "datetime_diff"@ || name == "datetime_part"@ || name == "datepart"@,
    ensures
        conversion_target(name) is None,
        !is_parse_json(name),
        !is_window(name),
        name != "abs"@ && name != "round"@ && name != "split"@ && name != "extract_all"@,
        name != "extractall"@ && name != "bag_pack"@ && name != "pack"@,
        name != "pack_dictionary"@ && name != "pack_array"@ && name != "range"@,
        name != "array_slice"@ && name != "iff"@ && name != "iif"@ && name != "case"@,
        name != "coalesce"@ && name != "strcat"@ && name != "strcat_delim"@,
        name != "substring"@ && name != "replace_string"@ && name != "replace"@,
        name != "replace_regex"@ && name != "trim"@ && name != "trim_start"@,
        name != "trim_end"@ && name != "format_datetime"@ && name != "extract"@,
        name != "extract_json"@ && name != "extractjson"@ && name != "isnull"@,
        name != "isnotnull"@ && name != "notnull"@ && name != "isempty"@,
        name != "isnotempty"@ && name != "notempty"@ && name != "not"@,
        name != "datetime_add"@ && name != "ingestion_time"@ && name != "toscalar"@,
        name != "materialize"@ && name != "column_ifexists"@ && name != "columnifexists"@,
        name == "now"@ ==> name != "ago"@ && name != "bin"@ && name != "floor"@,
        name == "ago"@ ==> name != "bin"@ && name != "floor"@,
        name == "datetime_diff"@ ==> name != "now"@ && name != "ago"@ && name != "bin"@ && name
            != "floor"@ && name != "datetime_part"@ && name != "datepart"@,
        name == "datetime_part"@ || name == "datepart"@ ==> name != "now"@ && name != "ago"@ && name
            != "bin"@ && name != "floor"@,
{
    names!["now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart"];
    names!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"];
    names!["todatetime" "totime" "totimespan" "toguid" "parse_json" "todynamic" "parsejson"];
    names!["prev" "next" "row_number" "row_cumsum" "abs" "round" "split" "extract_all"];
    names!["extractall" "bag_pack" "pack" "pack_dictionary" "pack_array" "range" "array_slice"];
    names!["iff" "iif" "case" "coalesce" "strcat" "strcat_delim" "substring" "replace_string"];
    names!["replace" "replace_regex" "trim" "trim_start" "trim_end" "format_datetime" "extract"];
    names!["extract_json" "extractjson" "isnull" "isnotnull" "notnull" "isempty" "isnotempty"];
    names!["notempty" "not" "datetime_add" "ingestion_time" "toscalar" "materialize"];
    names!["column_ifexists" "columnifexists"];
    // Of one length: `ago`, `bin`, `now` and `not`, `abs`, `iff`, `iif`; `floor` and `round`,
    // `split`, `range`; `datepart` and others of eight; `datetime_diff` and others of thirteen.
    assert(name[0] == 'n' || name[0] == 'a' || name[0] == 'b' || name[0] == 'f' || name[0] == 'd');
    assert(name[1] == 'o' || name[1] == 'g' || name[1] == 'i' || name[1] == 'l' || name[1] == 'a');
}

// ------------------------------------------------------------------ the run's time, moved
/// The function of a module that moves a time.
spec fn mover(back: bool) -> means::Function {
    if back {
        means::Function::Subtract
    } else {
        means::Function::Add
    }
}

/// What it does.
spec fn moving(back: bool) -> Operation {
    if back {
        Operation::Subtract
    } else {
        Operation::Add
    }
}

/// What a module makes of a time and a value: their sum or their difference.
proof fn lemma_moved_time(e: Env, back: bool, now: int, d: Value)
    ensures
        calls_module(e, mover(back), false)(seq![Value::Time(now), d]) == Ok::<Value, Stop>(
            arithmetic(moving(back), Value::Time(now), d),
        ),
{
    let f = mover(back);
    let values = seq![Value::Time(now), d];
    let ones = values.map_values(|v: Value| one(v));
    assert(ones[0] == Value::Time(now) && ones[1] == one(d));
    if one(d) is Missing {
        lemma_of_nothing(e, f, values, nothing_own(), 1);
    } else if one(d) is List {
        reveal(call);
        assert(ones[1] is List);
        assert(opentide_semantics::function::some_list(ones, 0));
        assert(!opentide_semantics::function::some_missing(ones));
    } else {
        lemma_of_values(e, f, values, nothing_own());
        reveal(function);
        assert(one(one(d)) == one(d));
    }
}

/// `ago(d)` is the run's time less `d`, and `now(d)` with it.
proof fn lemma_run_moved(w: World, r: Term, now: Term, by: Term, at: Scope, back: bool, d: Comes)
    requires
        crate::called::made_call(r, mover(back), seq![now, by]),
        worth_any(w, now, at, just(Value::Time(w.run.now))),
        worth_any(w, by, at, d),
        constant_in(by) != Some(Value::Missing),
    ensures
        worth_any(w, r, at, run_moved(w.run.now, moving(back), d, constant_in(by))),
{
    let f = mover(back);
    let start = Value::Time(w.run.now);
    let parts = seq![just(start), d];
    let module = calls_module(w.env, f, false);
    let more = run_moved(w.run.now, moving(back), d, constant_in(by));
    assert forall|out: Fate<Value>| #[trigger] of_each(parts, module)(out) implies more(out) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(d(fates[1]));
        if let Ok(v) = fates[1] {
            lemma_moved_time(w.env, back, w.run.now, v);
        }
    }
    let args = seq![now, by];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, r, f, args, at, parts, more);
}

} // verus!

/// The literal text that an argument is.
#[verus_spec(r =>
    ensures
        match r {
            Some(s) => text_given(*of) == Some(s@),
            None => text_given(*of) is None,
        },
)]
fn text_of_argument(of: &Argument) -> Option<&str> {
    match of {
        Argument::Of(e) => match &e.says {
            Says::Literal(literal) => match &literal.value {
                Some((Constant::Text(s), Type::Str)) => Some(s.as_str()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Which of these functions a call is of; `None` for a call of any other, and for one of a
/// unit or a part that no module has or that is no literal.
#[verus_spec(r =>
    ensures
        r == timed_by(name@, args@),
)]
pub(super) fn timed_of(name: &str, args: &[Argument]) -> Option<Timed> {
    proof! {
        if timed_by(name@, args@) is Some {
            lemma_a_name_of_times(name@);
        }
    }
    if name == "now" && args.len() <= 1 {
        Some(Timed::Now)
    } else if name == "ago" && args.len() == 1 {
        Some(Timed::Ago)
    } else if (name == "bin" || name == "floor") && args.len() == 2 {
        Some(Timed::Bin)
    } else if name == "datetime_diff" && args.len() == 3 {
        let unit = lowercased(text_of_argument(&args[0])?);
        if is_counted_in(&unit) && unit.as_str() != "week" {
            Some(Timed::Diff)
        } else {
            None
        }
    } else if (name == "datetime_part" || name == "datepart") && args.len() == 2 {
        let part = lowercased(text_of_argument(&args[0])?);
        if has_part(&part) {
            Some(Timed::Part)
        } else {
            None
        }
    } else {
        None
    }
}

/// The run's time with a length put to it, or taken `back` from it.
#[verus_spec(r =>
    requires
        plainly(by.formal()),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        ty == Type::Span && is_a_length(constant_in(by)) && (constant_in(by) is Some || no_constant(by.formal())) ==> forall|w: World, at: Scope, d: Comes|
            #[trigger] worth_any(w, by, at, d) ==> worth_any(w, r, at, run_moved(w.run.now, moving(back), d, constant_in(by))),
)]
fn moved_run(profile: &Profile, back: bool, by: Term, ty: Type) -> Term {
    let now = Term::now();
    proof_decl! { let ghost (d, start) = (by, now); }
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth_any(w, start, at, just(Value::Time(w.run.now))) by {
            lemma_plain_worth_any(w, start, means::Term::Now, at);
        }
    }
    let by = if matches!(ty, Type::Span) {
        // As measured, a null that the query writes moves nothing. One that a row has is null.
        if by.as_constant().is_some() && length_of(&by).is_none() {
            return now;
        }
        by
    } else {
        converted(profile, by, ty, Type::Span)
    };
    let args = vec![now, by];
    proof_decl! { let ghost whole = args@; }
    let r = if back {
        Term::call("subtract", args)
    } else {
        Term::call("add", args)
    };
    proof! {
        if back {
            lemma_call_is_no_constant(r, "subtract"@, each_written(whole));
            lemma_made_subtract(r, whole);
        } else {
            lemma_call_is_no_constant(r, "add"@, each_written(whole));
            lemma_made_add(r, whole);
        }
        if ty == Type::Span && is_a_length(constant_in(d)) && (constant_in(d) is Some || no_constant(d.formal())) {
            assert(whole =~= seq![start, d]);
            assert forall|w: World, at: Scope, v: Comes| #[trigger] worth_any(w, d, at, v)
                implies worth_any(w, r, at, run_moved(w.run.now, moving(back), v, constant_in(d))) by {
                lemma_run_moved(w, r, start, d, at, back, v);
            }
        }
    }
    r
}

/// What a call makes of its values.
#[verus_spec(r =>
    requires
        takes(timed, all@.len()),
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        plainly(r.0.formal()),
        is_the_time(profile.says().rows, timed, all@, r),
)]
#[expect(clippy::too_many_lines, reason = "the proof stands beside each return")]
pub(super) fn called(
    profile: &Profile,
    timed: Timed,
    name: &str,
    mut all: Vec<(Term, Type)>,
) -> (Term, Type) {
    proof_decl! {
        let ghost whole = all@;
        let ghost rows = profile.says().rows;
        let ghost (ts, cs) = (types_in(whole), consts_in(whole));
    }
    let Some(last) = all.pop() else {
        let r = Term::now();
        proof! {
            assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                asked_in(q, w, at) && all_worth(w, at, whole, vs)
                    implies worth_any(w, r, at, times_say(q, timed, vs, ts, cs)) by {
                lemma_plain_worth_any(w, r, means::Term::Now, at);
            }
        }
        return (r, Type::Time);
    };
    proof_decl! { let ghost given = last; }
    proof! {
        assert(given == whole[whole.len() - 1]);
        assert forall|i: int| 0 <= i < whole.len() implies ts[i] == (#[trigger] whole[i]).1 && cs[i] == constant_in(whole[i].0) by {}
    }
    match timed {
        Timed::Now | Timed::Ago => {
            let back = matches!(timed, Timed::Ago);
            let r = moved_run(profile, back, last.0, last.1);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                    #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                    asked_in(q, w, at) && all_worth(w, at, whole, vs) && times_told(timed, ts, cs) && all_settled(whole)
                        implies worth_any(w, r, at, times_say(q, timed, vs, ts, cs)) by {
                    assert(worth_any(w, whole[0].0, at, vs[0]));
                }
            }
            (r, Type::Time)
        }
        Timed::Bin => {
            let Some(value) = all.pop() else {
                return (not_lowered(name, vec![last.0]), Type::Unknown);
            };
            proof! { assert(value == whole[0]); }
            let r = binned(profile, name, value, last);
            proof! {
                if times_told(timed, ts, cs) {
                    assert(ts =~= seq![whole[0].1, whole[1].1]);
                    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                        #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                        q.rows == rows && asked_in(q, w, at) && all_worth(w, at, whole, vs)
                            implies worth_any(w, r.0, at, times_say(q, timed, vs, ts, cs)) by {
                        assert(worth_any(w, whole[0].0, at, vs[0]));
                        assert(worth_any(w, whole[1].0, at, vs[1]));
                    }
                }
            }
            r
        }
        Timed::Diff => {
            let from = as_a_time(profile, last);
            let (Some(to), Some(unit)) = (all.pop(), all.pop()) else {
                return (not_lowered(name, vec![from]), Type::Long);
            };
            proof! { assert(to == whole[1] && unit == whole[0]); }
            let to = as_a_time(profile, to);
            let Some(r) = date_difference(&unit.0, to, from) else {
                proof! {
                    if times_told(timed, ts, cs) {
                        lemma_const_str(whole[0].0, text_in(cs[0]));
                    }
                }
                // No unit that `timed_of` takes comes here.
                return (not_lowered(name, vec![unit.0]), Type::Long);
            };
            proof! {
                if times_told(timed, ts, cs) {
                    lemma_const_str(whole[0].0, text_in(cs[0]));
                    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                        #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                        asked_in(q, w, at) && all_worth(w, at, whole, vs) && times_held(timed, vs)
                            implies worth_any(w, r, at, times_say(q, timed, vs, ts, cs)) by {
                        assert(worth_any(w, whole[1].0, at, vs[1]));
                        assert(worth_any(w, whole[2].0, at, vs[2]));
                    }
                }
            }
            (r, Type::Long)
        }
        Timed::Part => {
            let time = as_a_time(profile, last);
            let Some(part) = all.pop() else {
                return (not_lowered(name, vec![time]), Type::Long);
            };
            proof! { assert(part == whole[0]); }
            let Some(r) = date_part(&part.0, time) else {
                proof! {
                    if times_told(timed, ts, cs) {
                        lemma_const_str(whole[0].0, text_in(cs[0]));
                    }
                }
                // No part that `timed_of` takes comes here.
                return (not_lowered(name, vec![part.0]), Type::Long);
            };
            proof! {
                if times_told(timed, ts, cs) {
                    lemma_const_str(whole[0].0, text_in(cs[0]));
                    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                        #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                        asked_in(q, w, at) && all_worth(w, at, whole, vs) && times_held(timed, vs)
                            implies worth_any(w, r, at, times_say(q, timed, vs, ts, cs)) by {
                        assert(worth_any(w, whole[1].0, at, vs[1]));
                    }
                }
            }
            (r, Type::Long)
        }
    }
}

/// A value as a time.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
    ensures
        plainly(r.formal()),
        of.1 == Type::Time ==> r == of.0,
)]
fn as_a_time(profile: &Profile, of: (Term, Type)) -> Term {
    let (term, ty) = of;
    if matches!(ty, Type::Time) {
        term
    } else {
        converted(profile, term, ty, Type::Time)
    }
}

verus! {

/// A call of one value whose name nothing else stands for.
spec fn is_call(e: Expr, name: Text, args: Seq<Expr>) -> bool {
    e.says matches Says::Call(c) && c.name@ == name && own_function(c) is None && c.args@.len()
        == args.len() && forall|i: int|
        0 <= i < args.len() ==> #[trigger] c.args@[i] == Argument::Of(args[i])
}

/// Whether an expression is a length of time that the query writes, above 0.
spec fn is_length(e: Expr) -> bool {
    e.says matches Says::Literal(of) && of.value matches Some((Constant::Duration(d), Type::Span))
        && value_in(Constant::Duration(d)) matches Some(Value::Duration(k)) && k > 0
}

/// A call of a function of times is covered where its arguments and what they are are.
proof fn lemma_covers(q: Asked, e: Expr, name: Text, args: Seq<Expr>, timed: Timed)
    requires
        q.group is None,
        is_call(e, name, args),
        forall|i: int| 0 <= i < args.len() ==> covered(q, #[trigger] args[i]),
        timed_by(name, args.map_values(|a: Expr| Argument::Of(a))) == Some(timed),
        times_told(
            timed,
            args.map_values(|a: Expr| type_of(q, a)),
            args.map_values(|a: Expr| constant(q, a)),
        ),
        times_held(timed, args.map_values(|a: Expr| meaning::value(q, a))),
    ensures
        covered(q, e),
        type_of(q, e) == times_type(timed, args.map_values(|a: Expr| type_of(q, a))),
        constant(q, e) is None,
{
    if let Says::Call(c) = e.says {
        assert(c.args@ =~= args.map_values(|a: Expr| Argument::Of(a)));
        assert(meaning::arguments(q, e) =~= args.map_values(|a: Expr| meaning::value(q, a)));
        assert(meaning::argument_types(q, e) =~= args.map_values(|a: Expr| type_of(q, a)));
        assert(meaning::constants(q, c) =~= args.map_values(|a: Expr| constant(q, a)));
        assert forall|i: int| 0 <= i < c.args@.len() implies (
        #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)) by {
            assert(covered(q, args[i]));
        }
        lemma_timed_means(q, e, c, timed);
    }
}

/// `now()` is covered.
proof fn lemma_now_covers(q: Asked, now: Expr)
    requires
        q.group is None,
        is_call(now, "now"@, seq![]),
    ensures
        covered(q, now) && type_of(q, now) == Type::Time && constant(q, now) is None,
{
    names!["now" "ago" "bin"];
    lemma_covers(q, now, "now"@, seq![], Timed::Now);
}

/// `ago(1h)` is covered.
proof fn lemma_ago_covers(q: Asked, hour: Expr, ago: Expr)
    requires
        q.group is None,
        is_length(hour),
        is_call(ago, "ago"@, seq![hour]),
    ensures
        covered(q, ago) && type_of(q, ago) == Type::Time && constant(q, ago) is None,
{
    names!["now" "ago" "bin"];
    lemma_covers(q, ago, "ago"@, seq![hour], Timed::Ago);
}

/// `bin(TimeGenerated, 1h)` is covered.
proof fn lemma_bin_covers(q: Asked, t: Expr, hour: Expr, bin: Expr)
    requires
        q.group is None,
        covered(q, t),
        type_of(q, t) == Type::Time,
        is_length(hour),
        is_call(bin, "bin"@, seq![t, hour]),
    ensures
        covered(q, bin) && type_of(q, bin) == Type::Time && constant(q, bin) is None,
{
    names!["now" "ago" "bin"];
    lemma_covers(q, bin, "bin"@, seq![t, hour], Timed::Bin);
}

/// `now()`, `ago(1h)` and `bin(TimeGenerated, 1h)` are covered, and so are comparisons with
/// them, as of any two times.
proof fn check_times_are_covered(q: Asked, t: Expr, hour: Expr, now: Expr, ago: Expr, bin: Expr)
    requires
        q.group is None,
        covered(q, t),
        type_of(q, t) == Type::Time,
        is_length(hour),
        is_call(now, "now"@, seq![]),
        is_call(ago, "ago"@, seq![hour]),
        is_call(bin, "bin"@, seq![t, hour]),
    ensures
        covered(q, now) && type_of(q, now) == Type::Time && constant(q, now) is None,
        covered(q, ago) && type_of(q, ago) == Type::Time && constant(q, ago) is None,
        covered(q, bin) && type_of(q, bin) == Type::Time && constant(q, bin) is None,
{
    lemma_now_covers(q, now);
    lemma_ago_covers(q, hour, ago);
    lemma_bin_covers(q, t, hour, bin);
}

/// `startofday` is none of the functions here, and its row takes a time and a number as they
/// stand.
proof fn lemma_startofday(args: Seq<Argument>, c: Option<Value>)
    ensures
        timed_by("startofday"@, args) is None,
        goes_as(seq!["datetime"@, "long"@], 0, Type::Time, None),
        goes_as(seq!["datetime"@, "long"@], 1, Type::Long, c),
{
    names!["startofday" "now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart"];
    names!["long" "int" "string" "int32" "any"];
}

/// A function of a row is covered of one of them: `startofday(ago(1d))`.
proof fn check_a_row_of_a_time_is_covered(q: Asked, ago: Expr, start: Expr)
    requires
        q.group is None,
        covered(q, ago),
        type_of(q, ago) == Type::Time,
        constant(q, ago) is None,
        is_call(start, "startofday"@, seq![ago]),
        is_told(q.rows, "startofday"@, seq![Type::Time]),
    ensures
        covered(q, start),
{
    if let Says::Call(c) = start.says {
        lemma_startofday(c.args@, None);
        assert(c.args@[0] == Argument::Of(ago));
        assert(meaning::argument_types(q, start) =~= seq![Type::Time]);
        assert(meaning::constants(q, c) =~= seq![None::<Value>]);
    }
}

/// Such a row of a time and a number that the query writes, where it computes.
proof fn lemma_told_with(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    c: Option<Value>,
)
    requires
        types == seq![Type::Time, Type::Long] && consts == seq![None, c],
        is_told(rows, name, types) && is_a_row(name) && computes(rows, name, 2),
        row_for(rows, "function"@, name, 2)->0.takes == seq!["datetime"@, "long"@],
    ensures
        is_told_so(rows, name, types, consts),
{
    lemma_startofday(Seq::empty(), c);
    let takes = row_for(rows, "function"@, name, 2)->0.takes;
    assert forall|i: int| 0 <= i < consts.len() implies goes_as(
        takes,
        i,
        types[i],
        #[trigger] consts[i],
    ) by {
        assert(i == 0 || i == 1);
    }
}

/// A call that a row says is covered where its arguments are.
proof fn lemma_row_covers(q: Asked, e: Expr, name: Text, args: Seq<Expr>)
    requires
        q.group is None,
        is_call(e, name, args),
        name != "ingestion_time"@ && !is_if_exists(name),
        forall|i: int| 0 <= i < args.len() ==> covered(q, #[trigger] args[i]),
        timed_by(name, args.map_values(|a: Expr| Argument::Of(a))) is None,
        is_told_so(
            q.rows,
            name,
            args.map_values(|a: Expr| type_of(q, a)),
            args.map_values(|a: Expr| constant(q, a)),
        ),
    ensures
        covered(q, e),
{
    if let Says::Call(c) = e.says {
        assert(c.args@ =~= args.map_values(|a: Expr| Argument::Of(a)));
        assert(meaning::argument_types(q, e) =~= args.map_values(|a: Expr| type_of(q, a)));
        assert(meaning::constants(q, c) =~= args.map_values(|a: Expr| constant(q, a)));
        assert forall|i: int| 0 <= i < c.args@.len() implies (
        #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)) by {
            assert(covered(q, args[i]));
        }
    }
}

/// What two arguments are.
proof fn lemma_what_two_are(q: Asked, a: Expr, b: Expr)
    ensures
        seq![a, b].map_values(|a: Expr| type_of(q, a)) == seq![type_of(q, a), type_of(q, b)],
        seq![a, b].map_values(|a: Expr| constant(q, a)) == seq![constant(q, a), constant(q, b)],
{
    assert(seq![a, b].map_values(|a: Expr| type_of(q, a)) =~= seq![type_of(q, a), type_of(q, b)]);
    assert(seq![a, b].map_values(|a: Expr| constant(q, a)) =~= seq![
        constant(q, a),
        constant(q, b),
    ]);
}

/// Whether the row of `startofday` computes, of a time and a number.
#[verifier::opaque]
spec fn starts_days(rows: RowsSay) -> bool {
    &&& is_told(rows, "startofday"@, seq![Type::Time, Type::Long])
    &&& is_a_row("startofday"@) && computes(rows, "startofday"@, 2)
    &&& row_for(rows, "function"@, "startofday"@, 2)->0.takes == seq!["datetime"@, "long"@]
}

/// Such a row says what `startofday` of a time and a number is.
proof fn lemma_starts_days(q: Asked, ago: Expr, n: Expr)
    requires
        starts_days(q.rows),
        type_of(q, ago) == Type::Time && type_of(q, n) == Type::Long,
        constant(q, ago) is None,
    ensures
        timed_by("startofday"@, seq![ago, n].map_values(|a: Expr| Argument::Of(a))) is None,
        is_told_so(
            q.rows,
            "startofday"@,
            seq![ago, n].map_values(|a: Expr| type_of(q, a)),
            seq![ago, n].map_values(|a: Expr| constant(q, a)),
        ),
{
    reveal(starts_days);
    let c = constant(q, n);
    lemma_what_two_are(q, ago, n);
    lemma_startofday(seq![ago, n].map_values(|a: Expr| Argument::Of(a)), c);
    lemma_told_with(q.rows, "startofday"@, seq![Type::Time, Type::Long], seq![None, c], c);
}

/// And with a number that the query writes, where its row computes: `startofday(ago(1d), 1)`.
proof fn check_a_row_of_a_constant_is_covered(q: Asked, ago: Expr, n: Expr, start: Expr)
    requires
        q.group is None && starts_days(q.rows),
        covered(q, ago) && covered(q, n),
        type_of(q, ago) == Type::Time && type_of(q, n) == Type::Long,
        constant(q, ago) is None,
        is_call(start, "startofday"@, seq![ago, n]),
    ensures
        covered(q, start),
{
    reveal_strlit("startofday");
    reveal_strlit("ingestion_time");
    reveal_strlit("column_ifexists");
    reveal_strlit("columnifexists");
    lemma_starts_days(q, ago, n);
    lemma_row_covers(q, start, "startofday"@, seq![ago, n]);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Timed, called, timed_of};
    use crate::form::{Constant, Duration, Term};
    use crate::kql::profile;
    use crate::kql::types::Type;

    /// What a call of some values is, and its type.
    fn made(timed: Timed, name: &str, all: Vec<(Term, Type)>) -> (String, Type) {
        let (term, ty) = called(profile().unwrap(), timed, name, all);
        (format!("{:?}", term.draft()), ty)
    }

    fn time(name: &str) -> (Term, Type) {
        (Term::field(name, None), Type::Time)
    }

    fn length(seconds: i64) -> (Term, Type) {
        let of = Constant::Duration(Duration::seconds(seconds));
        (Term::constant(of), Type::Span)
    }

    #[test]
    fn a_null_that_the_query_writes_moves_nothing() {
        let null = || (Term::constant(Constant::Missing), Type::Span);
        let now = made(Timed::Now, "now", Vec::new()).0;
        assert_eq!(made(Timed::Ago, "ago", vec![null()]).0, now);
        assert_eq!(made(Timed::Now, "now", vec![null()]).0, now);
        // One of a column does.
        let column = vec![(Term::field("d", None), Type::Span)];
        assert!(made(Timed::Ago, "ago", column).0.contains("subtract"));
    }

    #[test]
    fn a_width_of_minutes_has_a_first_bin() {
        let (term, ty) = made(Timed::Bin, "bin", vec![time("t"), length(5_400)]);
        assert!(!term.contains("box"), "{term}");
        assert!(matches!(ty, Type::Time));
    }

    #[test]
    fn a_span_by_a_width_below_zero_is_a_box() {
        // Kusto rounds it up, where a module gives null.
        let span = || (Term::field("d", None), Type::Span);
        let of = |width| made(Timed::Bin, "bin", vec![span(), length(width)]).0;
        assert!(of(-3_600).contains("box"));
        assert!(!of(3_600).contains("box"));
    }

    #[test]
    fn a_whole_number_by_a_whole_number_is_a_long() {
        let int = |term| (term, Type::Int);
        let all = vec![
            int(Term::field("i", None)),
            int(Term::constant(Constant::Int(5))),
        ];
        assert!(matches!(made(Timed::Bin, "bin", all).1, Type::Long));
    }

    #[test]
    fn a_unit_that_no_module_has_leaves_a_box() {
        let unit = |of| (Term::text(of), Type::Str);
        let of = |p| made(Timed::Part, "datetime_part", vec![unit(p), time("t")]).0;
        assert!(of("Hour").contains("date_part"));
        assert!(of("week_of_year").contains("box"));
        let of = |p| {
            made(
                Timed::Diff,
                "datetime_diff",
                vec![unit(p), time("a"), time("b")],
            )
            .0
        };
        assert!(of("DAY").contains("date_diff"));
        assert!(of("eon").contains("box"));
        assert!(timed_of("datetime_diff", &[]).is_none());
        assert!(timed_of("startofday", &[]).is_none());
        assert!(timed_of("now", &[]).is_some());
    }
}
