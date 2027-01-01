//! The functions of texts and JSON whose lowering depends on the constants they
//! are called with: patterns, formats and the parts of a list or a bag. Each is
//! given its arguments as terms already made.
//!
//! Every rule here was asked of Kusto on 2026-12-24
//! (`tests/cases/kql.json`). Where an argument that shapes the answer is no
//! constant, or has a form nobody asked about, the call is a box.
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
pub(super) mod dates;
#[cfg(verus_keep_ghost)]
pub(super) mod reads;
#[cfg(verus_keep_ghost)]
pub(super) mod regexes;

use opentide_core::ByteSpan;
use opentide_mir::{Kind as Is, pattern_groups};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::filled;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, captured as captured_of, function, group_text, numbered_group, swapped,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_case::lemma_regex_flag_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text as means_text;
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    digits_value, find, leading, read_pattern, regex_matches, second, split as split_at_each,
    starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{NoMatch, TextUnit};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::convert::exact;
use super::convert::{converted, is_exact, member, text_of, whole_of, without_flag};
#[cfg(verus_keep_ghost)]
use super::element::lemma_number_worth;
#[cfg(verus_keep_ghost)]
use super::element::lemma_read_as_constant;
use super::element::nth;
#[cfg(verus_keep_ghost)]
use super::element::{is_element, lemma_picked_means, picked};
#[cfg(verus_keep_ghost)]
use super::json_path::{held_in, parsed_alike};
#[cfg(verus_keep_ghost)]
use super::json_path::{is_a_step, is_at_path, reads_path};
#[cfg(verus_keep_ghost)]
use super::list_slice::{
    count_of, counted, drawn_of, is_a_slice, lemma_asked_and_sliced, lemma_constant_is_no_call,
    lemma_count, lemma_drawn_of, lemma_made_size, lemma_sliced_itself, lemma_tells_none, list_cut,
    one_list, told_apart,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    cut_text, dollars, extracted, extracted_all, grouped, next_step, odd_rewrite, path_steps,
    replaced_pattern, split_text, steps_of, swapped_all, swapping, trimmed,
};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{json_held, walked};
#[cfg(verus_keep_ghost)]
use super::meaning::loose;
#[cfg(verus_keep_ghost)]
use super::meaning::texts::text_of as meant;
#[cfg(verus_keep_ghost)]
use super::meaning::times::{delimiter, stamp};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{anything, bind, mapped};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{as_written, asks, converted as value_converted, indexed};
#[cfg(verus_keep_ghost)]
use super::member::{is_member, lemma_named_means, looked};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
use super::rows::{given, made};
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
use super::tree::{Argument, Expr, Says};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term, int, list, under};
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, each as each_written_out, lemma_read_term, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::session::is_among;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_call_worth_any, lemma_plain_worth_any, lemma_wider_worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, called, comes, drawn, in_order, just, nothing_own, of_each, worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_each, worth};
use crate::words::{Case, Dialect, Truth};
#[cfg(verus_keep_ghost)]
use dates::{lemma_run_is, lemma_stamped, letters_of, strf};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::anchors::has_quote_escape;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::constant as formal_constant;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{Readers, function_form, only, readers, term_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call as semantics_call, function as semantics_function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{failed, origin_given, reads_lists, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept::lemma_lacks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFail;
#[cfg(verus_keep_ghost)]
use reads::{
    constant_int, constant_text, lemma_between, lemma_comes_all, lemma_comes_through,
    lemma_int_worth, lemma_made_add, lemma_made_capture, lemma_made_capture_all,
    lemma_made_coalesce, lemma_made_format_time, lemma_made_greatest, lemma_made_least,
    lemma_made_parse_json, lemma_made_replace_first, lemma_made_replace_regex,
    lemma_made_replace_text, lemma_made_slice, lemma_made_split, lemma_made_substring,
    lemma_made_to_json, lemma_of_nothing, lemma_of_values, lemma_single, lemma_text_worth,
    lemma_three, lemma_two, texts,
};
#[cfg(verus_keep_ghost)]
use regexes::{
    at_end, at_start, composed, lemma_flag_alike, lemma_regex_step, lemma_replace_comes,
    lemma_replaced_strs, lemma_trim_comes, plain_pattern, replaced_by, stage_end, stage_start,
    strs, trim_name,
};

/// The most points of a `range` that are written out.
#[verus_verify]
const MOST_POINTS: i64 = 10_000;

/// A text that is `""` where it has none.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|w: World, at: Scope, may: Comes| #[trigger] worth_any(w, of, at, may)
            ==> worth_any(w, r, at, mapped_text(may)),
)]
pub(super) fn or_empty(of: Term) -> Term {
    let empty = Term::text("");
    proof_decl! { let ghost none = empty; }
    let given = vec![of, empty];
    proof_decl! { let ghost args = given@; }
    let r = Term::call("coalesce", given);
    proof! {
        assert(args =~= seq![of, none]);
        lemma_made_coalesce(r, args);
        lemma_call_is_no_constant(r, "coalesce"@, each_written_out(args));
        assert forall|w: World, at: Scope, may: Comes| #[trigger] worth_any(w, of, at, may)
            implies worth_any(w, r, at, mapped_text(may)) by {
            lemma_or_empty(w, r, of, none, at, may);
        }
    }
    r
}

/// `substring(of, start, count)`; `None` for a start below 0.
// For a start that is no constant (below), `unproved(pending #5243)`: the guard
// `start >= 0` and the cut both read `start`, and `worth_any` draws each reading
// of a term apart, so a start that may have several values gives a cut for one
// and a guard for another. The contract below holds of a start that is one value;
// the walk's proof (K7) brings a term's one value to it.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        plainly(start.formal()),
        count matches Some(c) ==> plainly(c.formal()),
    ensures
        constant_int(start) matches Some(n) ==> n < 0 || r is Some,
        r matches Some(x) ==> is_the_cut(x, of, start, count),
)]
pub(super) fn substring(
    profile: &Profile,
    name: &str,
    of: Term,
    start: Term,
    count: Option<Term>,
) -> Option<Term> {
    proof_decl! {
        let ghost (of_was, start_was, count_was) = (of, start, count);
        let ghost places = constant_int(start_was) is Some;
    }
    let count = match count {
        Some(count) => not_below_0(count),
        None => Term::constant(Constant::Int(i64::from(i32::MAX))),
    };
    proof_decl! { let ghost cut_to = count; }
    match whole_of(&start) {
        Some(n) if n >= 0 => {
            let x = characters_of(of, start, count);
            proof! {
                assert forall|w: World, at: Scope, s: Comes|
                    #![trigger worth_any(w, of_was, at, s)]
                    short(s) && worth_any(w, of_was, at, s) && worth_any(
                        w,
                        start_was,
                        at,
                        just(Value::Int(n as int)),
                    ) implies match count_was {
                        None => worth_any(w, x, at, cut(s, n as int, None)),
                        Some(c) => constant_int(c) is Some ==> worth_any(
                            w,
                            x,
                            at,
                            cut(s, n as int, constant_int(c)),
                        ),
                    } by {
                    match count_was {
                        None => {
                            lemma_int_worth(w, cut_to, at, i32::MAX as i64);
                            lemma_cut(w, x, of_was, start_was, cut_to, at, s, n as int, i32::MAX as int, None);
                        },
                        Some(c) => if constant_int(c) is Some {
                            let m = constant_int(c)->0;
                            let held = if m > 0 { m } else { 0 };
                            lemma_int_worth(w, cut_to, at, held as i64);
                            lemma_cut(w, x, of_was, start_was, cut_to, at, s, n as int, held, Some(m));
                        },
                    }
                }
            }
            Some(x)
        }
        Some(_) => None,
        // From the end when the start is below 0.
        None => {
            let args = vec![
                given(of.again()),
                given(start.again()),
                given(count.again()),
            ];
            let boxed = made(profile, "function", name, args);
            let cut = characters_of(of, start.again(), count);
            let zero = vec![Term::constant(Constant::Int(0))];
            let from_start = Predicate::test(start, Op::Ge, zero, Truth::False);
            Some(Term::choose(vec![(from_start, cut)], Some(boxed)))
        }
    }
}

/// So many characters from a place.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        made_call(
            r,
            means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) },
            seq![of, start, count],
        ),
)]
fn characters_of(of: Term, start: Term, count: Term) -> Term {
    let given = vec![of, start, count];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("substring", given);
    proof_decl! { let ghost called_as = first; }
    let r = first.with("unit", "char");
    proof! {
        reveal_strlit("unit");
        reveal_strlit("row");
        assert(args =~= seq![of, start, count]);
        lemma_made_substring(called_as, r, args);
    }
    r
}

/// No text is as long as less than nothing.
#[verus_spec(r =>
    requires
        plainly(count.formal()),
    ensures
        plainly(r.formal()),
        constant_int(count) matches Some(n) ==> i64::MIN <= n <= i64::MAX && forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(if n > 0 { n as i64 } else { 0 }).says(),
                v,
            )),
)]
fn not_below_0(count: Term) -> Term {
    match whole_of(&count) {
        Some(n) => Term::constant(Constant::Int(if n > 0 { n } else { 0 })),
        None => Term::call("greatest", vec![count, Term::constant(Constant::Int(0))]),
    }
}

verus! {

/// What `array_slice` gives of a list, as the query writes it or an event has it.
pub(in crate::kql) open spec fn cuts(of: Term, r: Term, a: int, b: int) -> bool {
    forall|w: World, at: Scope, v: Comes, ty: Type, wr: bool|
        loose(ty) && one_list(v) && (wr ==> told_apart(constant_in(of))) && #[trigger] worth_any(
            w,
            of,
            at,
            v,
        ) ==> worth_any(w, r, at, #[trigger] list_cut(v, ty, wr, a, b))
}

/// Of a value that is there and is no list, there is nothing. A `real` is left out: the text
/// of one that is no number is not said.
pub(in crate::kql) open spec fn silent_on_no_list(of: Term, r: Term) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) && !(v is List) && !(v is Missing) && !(v is Real) ==> worth(
            w,
            r,
            at,
            Value::Missing,
        )
}

/// The same of an operand that is exact and that [`surely_list`] does not call a list.
pub(in crate::kql) open spec fn tells_no_list(of: Term, r: Term) -> bool {
    exact(of.formal()) && !says_list(of.formal()) ==> silent_on_no_list(of, r)
}

/// A draft that is a list whatever the data: a constant one, or a call of `split`.
pub(in crate::kql) open spec fn says_list(of: formal::Json) -> bool {
    if get(of, "const"@) is Some && !(get(of, "type"@) matches Some(formal::Json::Str(_))) {
        get(of, "const"@)->0 is List
    } else {
        get(of, "call"@) matches Some(formal::Json::Str(name)) && name == "split"@
    }
}

/// A list, or nothing, or a stop.
pub(in crate::kql) open spec fn list_or_none() -> Comes {
    |f: Fate<Value>| f matches Ok(u) ==> u is List || u is Missing
}

/// Each value of what [`says_list`] holds of is a list or nothing.
proof fn lemma_says_list(w: World, of: Term, at: Scope)
    requires
        says_list(of.formal()),
    ensures
        worth_any(w, of, at, list_or_none()),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies comes(
        w,
        x,
        at,
        list_or_none(),
    ) by {
        reveal(comes);
        assert forall|here: Scope| #[trigger] alike(here, at) implies list_or_none()(
            term(w, x, here),
        ) by {
            lemma_list_term(w, of.formal(), x, here);
        }
    }
}

proof fn lemma_list_term(w: World, j: formal::Json, x: means::Term, here: Scope)
    requires
        says_list(j),
        says_term(j, x),
    ensures
        list_or_none()(term(w, x, here)),
{
    let deep = lemma_read_term(j, x);
    reveal(term_form);
    reveal_strlit("field");
    reveal_strlit("of");
    reveal_strlit("const");
    reveal_strlit("type");
    reveal_strlit("from");
    reveal_strlit("call");
    // Each kind of term that is read before a call takes none of a call's or a constant's keys.
    if get(j, "field"@) is Some {
        let keys = seq!["field"@, "of"@];
        assert("const"@ != "field"@ && "call"@ != "field"@) by {
            assert("const"@[0] != "field"@[0] && "call"@[0] != "field"@[0]);
        }
        assert("const"@ != "of"@ && "call"@ != "of"@) by {
            assert("const"@[0] != "of"@[0] && "call"@[0] != "of"@[0]);
        }
        assert(only(j, keys));
        lemma_lacks(j, keys, "const"@);
        lemma_lacks(j, keys, "call"@);
    } else if get(j, "const"@) is Some {
        let keys = seq!["const"@, "type"@, "from"@];
        assert("call"@ != "const"@ && "call"@ != "type"@ && "call"@ != "from"@) by {
            assert("call"@[2] != "const"@[2]);
            assert("call"@[0] != "type"@[0] && "call"@[0] != "from"@[0]);
        }
        assert(only(j, keys));
        lemma_lacks(j, keys, "call"@);
        reveal(formal_constant);
        reveal_with_fuel(formal::value_of, 1);
        reveal(term);
    } else {
        lemma_split_form(readers(deep), j);
        lemma_split_term(w, x->Call_1, x->Call_2, here);
    }
}

/// A call of the name `split` is read as `split`.
#[verifier::spinoff_prover]
proof fn lemma_split_form(r: Readers, j: formal::Json)
    requires
        get(j, "call"@) == Some(formal::Json::Str("split"@)),
    ensures
        function_form(r, j) matches Some(f) ==> f == means::Function::Split,
{
    reveal(function_form);
    reveal_strlit("split");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    assert("split"@ != "lower"@ && "split"@ != "upper"@) by {
        assert("split"@[0] != "lower"@[0] && "split"@[0] != "upper"@[0]);
    }
}

/// `split` of any values is a list or nothing.
#[verifier::spinoff_prover]
proof fn lemma_split_term(w: World, args: Seq<means::Term>, each_element: bool, here: Scope)
    ensures
        list_or_none()(
            term(w, means::Term::Call(means::Function::Split, args, each_element), here),
        ),
{
    assert forall|values: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        list_or_none()(
            #[trigger] semantics_call(w.env, means::Function::Split, values, each_element, inner),
        ) by {
        lemma_split_gives(w.env, values, each_element, inner);
    }
    reveal(term);
}

proof fn lemma_split_gives(
    e: Env,
    values: Seq<Value>,
    each_element: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        list_or_none()(semantics_call(e, means::Function::Split, values, each_element, inner)),
{
    reveal(semantics_call);
    reveal(semantics_function);
}

} // verus!
/// The count of elements that the `slice` of a list is given.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        plainly(from.formal()),
        constant_int(*from) == Some(first as int),
        count > 0,
        last == -1 ==> count == i32::MAX,
        (last == -1 && count == i32::MAX) || (last != -1 && (first < 0) == (last < 0)
            && count == last - first + 1),
    ensures
        plainly(r.formal()),
        is_a_slice(first as int, last as int) ==> counts(*of, r, first as int, last as int),
)]
fn slice_count(of: &Term, from: &Term, first: i64, last: i64, count: i64) -> Term {
    proof_decl! {
        let ghost (a, b) = (first as int, last as int);
        let ghost (of0, from0) = (*of, *from);
    }
    proof! {
        assert forall|w: World, at: Scope|
            #[trigger] worth_any(w, from0, at, just(Value::Int(a))) by {
            lemma_number_worth(w, from0, at, a);
        }
    }
    let mut count = Term::constant(Constant::Int(count));
    proof! {
        if is_a_slice(a, b) && !(a < 0 && b < -1) {
            assert forall|w: World, at: Scope, seen: Comes|
                #[trigger] worth_any(w, of0, at, seen) && one_list(seen)
                    implies worth_any(w, count, at, counted(seen, a, b)) by {
                let k = count_of(0, a, b);
                lemma_int_worth(w, count, at, k as i64);
                lemma_wider_worth_any(w, count, at, just(Value::Int(k)), counted(seen, a, b));
            }
        }
    }
    if first < 0 && last < -1 {
        // A start before the list's takes so many the fewer, down to none.
        proof_decl! { let ghost taken = count; }
        let args = vec![of.again()];
        proof_decl! { let ghost given_size = args@; }
        let size = Term::call("size", args);
        let args = vec![size, from.again()];
        proof_decl! { let ghost given_past = args@; }
        let past = Term::call("add", args);
        let zero = Term::constant(Constant::Int(0));
        proof_decl! { let ghost low = zero; }
        let args = vec![past, zero];
        proof_decl! { let ghost given_short = args@; }
        let short = Term::call("least", args);
        let args = vec![short, count];
        proof_decl! { let ghost given_left = args@; }
        let left = Term::call("add", args);
        let zero = Term::constant(Constant::Int(0));
        proof_decl! { let ghost none = zero; }
        let args = vec![left, zero];
        proof_decl! { let ghost given_count = args@; }
        count = Term::call("greatest", args);
        proof! {
            let (looked, size, again) = (given_size[0], given_past[0], given_past[1]);
            let (past, short, left) = (given_short[0], given_left[0], given_count[0]);
            assert(given_size =~= seq![looked]);
            assert(given_past =~= seq![size, again]);
            assert(given_short =~= seq![past, low]);
            assert(given_left =~= seq![short, taken]);
            assert(given_count =~= seq![left, none]);
            lemma_made_size(size, given_size);
            lemma_made_add(past, given_past);
            lemma_made_least(short, given_short);
            lemma_made_add(left, given_left);
            lemma_made_greatest(count, given_count);
            if is_a_slice(a, b) {
                assert forall|w: World, at: Scope, seen: Comes|
                    #[trigger] worth_any(w, of0, at, seen) && one_list(seen)
                        implies worth_any(w, count, at, counted(seen, a, b)) by {
                    lemma_number_worth(w, from0, at, a);
                    lemma_int_worth(w, low, at, 0);
                    lemma_int_worth(w, taken, at, (b - a + 1) as i64);
                    lemma_int_worth(w, none, at, 0);
                    lemma_count(w, looked, again, size, past, low, short, taken, left, none, count, at, seen, a, b);
                }
            }
        }
    }
    count
}

verus! {

/// A term that comes to the count of the slice, of each list that `of` may be.
pub(in crate::kql) open spec fn counts(of: Term, count: Term, a: int, b: int) -> bool {
    forall|w: World, at: Scope, seen: Comes| #[trigger]
        worth_any(w, of, at, seen) && one_list(seen) ==> worth_any(
            w,
            count,
            at,
            counted(seen, a, b),
        )
}

} // verus!
/// The `slice` of what a test finds to be a list, and nothing of anything else.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        plainly(from.formal()),
        plainly(count.formal()),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        silent_on_no_list(of, r),
        forall|a: int, b: int|
            #![trigger counts(of, count, a, b)]
            fits(a) && is_a_slice(a, b) && counts(of, count, a, b) && (forall|w: World, at: Scope|
                #[trigger] worth_any(w, from, at, just(Value::Int(a)))) ==> cuts(of, r, a, b),
)]
fn tested_slice(of: Term, from: Term, count: Term) -> Term {
    proof_decl! { let ghost (of0, from0) = (of, from); }
    // A list's text begins with a bracket, and a text's with a quote.
    let args = vec![of.again()];
    proof_decl! { let ghost given_shown = args@; }
    let shown_as = Term::call("to_json", args);
    let bracket = vec![Term::text("[")];
    proof_decl! { let ghost given_bracket = bracket@; }
    let begins = Op::Prefix(Choice::of(Case::Exact));
    proof_decl! { let ghost (op, looked_at) = (begins, shown_as); }
    let is_list = Predicate::test(shown_as, begins, bracket, Truth::False);
    let args = vec![of, from, count];
    proof_decl! { let ghost given = args@; }
    let sliced = Term::call("slice", args);
    let cases = vec![(is_list, sliced)];
    proof_decl! { let ghost given_cases = cases@; }
    let r = Term::choose(cases, None);
    proof! {
        let count = given[2];
        let (looked, mark) = (given_shown[0], given_bracket[0]);
        let (is_list, sliced) = given_cases[0];
        assert(given_shown =~= seq![looked]);
        assert(given_bracket =~= seq![mark]);
        assert(given =~= seq![of0, from0, count]);
        assert(given_cases =~= seq![(is_list, sliced)]);
        assert(each_written_out(given_shown)->List_0 =~= each_written_out(seq![of0])->List_0);
        lemma_made_to_json(looked_at, seq![of0]);
        lemma_made_slice(sliced, given);
        assert forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of0, at, v) && !(v is List) && !(v is Missing) && !(v is Real)
                implies worth(w, r, at, Value::Missing) by {
            lemma_tells_none(w, r, of0, from0, count, looked_at, mark, op, is_list, sliced, at, v);
        }
        assert forall|a: int, b: int|
            #![trigger counts(of0, count, a, b)]
            fits(a) && is_a_slice(a, b) && counts(of0, count, a, b) && (forall|w: World, at: Scope|
                #[trigger] worth_any(w, from0, at, just(Value::Int(a)))) implies cuts(of0, r, a, b) by {
            assert forall|w: World, at: Scope, v: Comes, ty: Type, wr: bool|
                loose(ty) && one_list(v) && (wr ==> told_apart(constant_in(of0))) && #[trigger] worth_any(w, of0, at, v)
                    implies worth_any(w, r, at, #[trigger] list_cut(v, ty, wr, a, b)) by {
                let seen = drawn_of(of0, v);
                lemma_drawn_of(w, of0, at, v);
                assert forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u)) && wr
                    implies !(u is Real) by {
                    assert(told_apart(constant_in(of0)));
                }
                assert forall|u: Value, x: Value| wr && #[trigger] seen(Ok::<Value, Stop>(u))
                    && #[trigger] seen(Ok::<Value, Stop>(x)) implies u == x by {
                    assert(told_apart(constant_in(of0)));
                }
                assert(worth_any(w, from0, at, just(Value::Int(a))));
                lemma_asked_and_sliced(w, r, of0, from0, count, looked_at, mark, op, is_list, sliced, at, seen, v, ty, wr, a, b);
            }
        }
    }
    r
}

/// `array_slice(of, from, to)`: the end is in the slice, -1 is the last, and of
/// a value that is no list there is none, where that can be told.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        plainly(from.formal()),
    ensures
        r is None ==> !(constant_int(from) matches Some(a) && (constant_int(*to) matches Some(b)
            && is_a_slice(a, b))),
        r matches Some(x) ==> plainly(x.formal()) && no_constant(x.formal()) && tells_no_list(of, x)
            && (constant_int(from) matches Some(a)
            && (constant_int(*to) matches Some(b) ==> is_a_slice(a, b) ==> cuts(of, x, a, b))),
)]
pub(super) fn array_slice(of: Term, from: Term, to: &Term) -> Option<Term> {
    let (first, last) = (whole_of(&from)?, whole_of(to)?);
    let count = slice_length(first, last)?;
    if count <= 0 {
        return None;
    }
    proof_decl! {
        let ghost (a, b) = (first as int, last as int);
        let ghost (of0, from0) = (of, from);
    }
    proof! {
        assert forall|w: World, at: Scope|
            #[trigger] worth_any(w, from0, at, just(Value::Int(a))) by {
            lemma_number_worth(w, from0, at, a);
        }
    }
    let count = slice_count(&of, &from, first, last, count);
    // A column that has a list of one reads as its element, so of a column
    // nothing tells that it is no list.
    // A constant is exact: it is a list, or what the test below says is none.
    let sure = surely_list(&of);
    if sure || (of.as_constant().is_none() && !is_exact(of.draft())) {
        let args = vec![of, from, count];
        proof_decl! { let ghost given = args@; }
        let r = Term::call("slice", args);
        proof! {
            let count = given[2];
            assert(given =~= seq![of0, from0, count]);
            lemma_made_slice(r, given);
            lemma_call_is_no_constant(r, "slice"@, each_written_out(given));
            if is_a_slice(a, b) {
                assert forall|w: World, at: Scope, v: Comes, ty: Type, wr: bool|
                    loose(ty) && one_list(v) && (wr ==> told_apart(constant_in(of0))) && #[trigger] worth_any(w, of0, at, v)
                        implies worth_any(w, r, at, #[trigger] list_cut(v, ty, wr, a, b)) by {
                    let seen = drawn_of(of0, v);
                    lemma_drawn_of(w, of0, at, v);
                    assert forall|u: Value| #[trigger] seen(Ok::<Value, Stop>(u))
                        implies u is List || u is Missing || !wr by {
                        if wr {
                            lemma_written_is_list(w, of0, at, v, u);
                        }
                    }
                    lemma_sliced_itself(w, r, of0, from0, count, at, seen, v, ty, wr, a, b);
                }
            }
        }
        return Some(r);
    }
    Some(tested_slice(of, from, count))
}

verus! {

/// A constant that [`says_list`] holds of is drawn as a list.
proof fn lemma_written_is_list(w: World, of: Term, at: Scope, may: Comes, u: Value)
    requires
        says_list(of.formal()),
        constant_in(of) is Some,
        drawn_of(of, may)(Ok::<Value, Stop>(u)),
    ensures
        u is List || u is Missing,
{
    let c = constant_in(of)->0;
    assert(u == c);
    let y = choose|y: means::Term| #[trigger] says_term(of.formal(), y);
    lemma_read_as_constant(of.formal(), y);
    lemma_list_term(w, of.formal(), y, at);
    reveal(term);
}

} // verus!
/// Whether a term is a list whatever the data: a constant one, or what `split`
/// gives.
#[verus_spec(r =>
    ensures
        r == says_list(of.formal()),
        r ==> forall|w: World, at: Scope| #[trigger] worth_any(w, *of, at, list_or_none()),
)]
fn surely_list(of: &Term) -> bool {
    if let Some((value, None)) = of.as_constant() {
        proof! {
            reveal_with_fuel(json, 1);
            if says_list(of.formal()) {
                assert forall|w: World, at: Scope| #[trigger]
                    worth_any(w, *of, at, list_or_none()) by {
                    lemma_says_list(w, *of, at);
                }
            }
        }
        return matches!(value.kind, Is::List(_));
    }
    let r = match under(of.draft(), "call") {
        Some(called) => matches!(&called.kind, Is::Str(name) if name.as_str() == "split"),
        None => false,
    };
    proof! {
        if says_list(of.formal()) {
            assert forall|w: World, at: Scope| #[trigger] worth_any(w, *of, at, list_or_none()) by {
                lemma_says_list(w, *of, at);
            }
        }
    }
    r
}

/// How many elements a slice has, where both its ends count from one side.
#[verus_spec(r =>
    ensures
        to == -1 ==> r == Some(i32::MAX as i64),
        r matches Some(n) ==> (to == -1 && n == i32::MAX) || (to != -1 && (from < 0) == (to < 0)
            && n == to - from + 1),
        to != -1 && (from < 0) == (to < 0) && i64::MIN <= to - from <= i64::MAX
            && i64::MIN <= to - from + 1 <= i64::MAX ==> r == Some((to - from + 1) as i64),
)]
fn slice_length(from: i64, to: i64) -> Option<i64> {
    if to == -1 {
        Some(i64::from(i32::MAX))
    } else if (from < 0) == (to < 0) {
        to.checked_sub(from)?.checked_add(1)
    } else {
        None
    }
}

/// `split(of, by)`, by a text that the query writes and that is not empty.
#[verus_spec(r =>
    ensures
        r is None ==> !(constant_text(by) matches Some(sep) && sep.len() > 0),
        r matches Some(x) ==> plainly(x.formal()) && no_constant(x.formal()) && (constant_text(by) matches Some(sep)
            && forall|w: World, at: Scope, s: Comes, args: Seq<Comes>|
                args.len() == 2 && texts(s) && #[trigger] worth_any(w, of, at, s)
                    && worth_any(w, by, at, just(Value::Str(sep)))
                    ==> #[trigger] worth_any(w, x, at, split_text(s, just(Value::Str(sep)), args))),
)]
pub(super) fn split(of: Term, by: Term) -> Option<Term> {
    if text_of(&by)?.is_empty() {
        return None;
    }
    proof_decl! { let ghost (a, b) = (of, by); }
    let given = vec![of, by];
    proof_decl! { let ghost given_as = given@; }
    let x = Term::call("split", given);
    proof! {
        let sep = constant_text(b)->0;
        assert(given_as =~= seq![a, b]);
        lemma_made_split(x, given_as);
        lemma_call_is_no_constant(x, "split"@, each_written_out(given_as));
        assert forall|w: World, at: Scope, s: Comes, args: Seq<Comes>|
            args.len() == 2 && texts(s) && #[trigger] worth_any(w, a, at, s)
                && worth_any(w, b, at, just(Value::Str(sep)))
                implies #[trigger] worth_any(w, x, at, split_text(s, just(Value::Str(sep)), args)) by {
            lemma_split(w, x, a, b, at, s, sep, args);
        }
    }
    Some(x)
}

/// Whether what `replace_string` replaces is an empty text, which is in none.
#[verus_spec(r =>
    ensures
        r is None ==> constant_text(*what) is None,
        r matches Some(none) ==> (constant_text(*what) matches Some(text) && none == (text.len()
            == 0)),
)]
pub(super) fn replaces_nothing(what: &Term) -> Option<bool> {
    Some(text_of(what)?.is_empty())
}

/// `replace_string(of, what, by)`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, s: Comes, x: Comes, n: Comes|
            #![trigger worth_any(w, of, at, s), worth_any(w, what, at, x), worth_any(w, by, at, n)]
            texts(s) && texts(x) && texts(n) && worth_any(w, of, at, s) && worth_any(w, what, at, x)
                && worth_any(w, by, at, n)
                ==> worth_any(w, r, at, swapped_all(seq![s, x, n])),
)]
pub(super) fn replace_string(of: Term, what: Term, by: Term) -> Term {
    proof_decl! { let ghost (a, b, c) = (of, what, by); }
    let given = vec![of, what, by];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("replace", given);
    proof_decl! { let ghost called_as = first; }
    let r = first.with("case", Case::Exact);
    proof! {
        reveal_strlit("case");
        reveal_strlit("row");
        assert(args =~= seq![a, b, c]);
        lemma_made_replace_text(called_as, r, args);
        assert forall|w: World, at: Scope, s: Comes, x: Comes, n: Comes|
            #![trigger worth_any(w, a, at, s), worth_any(w, b, at, x), worth_any(w, c, at, n)]
            texts(s) && texts(x) && texts(n) && worth_any(w, a, at, s) && worth_any(w, b, at, x)
                && worth_any(w, c, at, n)
                implies worth_any(w, r, at, swapped_all(seq![s, x, n])) by {
            lemma_replace_text(w, r, args, at, seq![s, x, n]);
        }
    }
    r
}

/// `replace_regex(of, what, new)` and `replace(what, new, of)`.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r is None ==> !(constant_text(*what) is Some && (constant_text(*new) matches Some(n)
            && !odd_rewrite(n))),
        r matches Some(x) ==> plainly(x.formal()) && (constant_text(*what) matches Some(p)
            && constant_text(*new) matches Some(n) && forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, of, at, s) ==> worth_any(
                w,
                x,
                at,
                replaced_pattern(s, p, n),
            )),
)]
pub(super) fn replace_regex(of: Term, what: &Term, new: &Term) -> Option<Term> {
    let written = text_of(what)?;
    let rewrite = text_of(new)?;
    let braced_as = rewritten(rewrite)?;
    let r = replaced(of, written, &braced_as);
    proof! {
        assert forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, of, at, s)
                implies worth_any(w, r, at, replaced_pattern(s, written@, rewrite@)) by {
            assert forall|out: Fate<Value>|
                #[trigger] replaced_by(s, Case::Exact, false, written@, braced_as@)(out)
                    implies replaced_pattern(s, written@, rewrite@)(out) by {
                lemma_replace_comes(
                    s,
                    Case::Exact,
                    written@,
                    written@,
                    rewrite@,
                    braced_as@,
                    out,
                );
            }
            lemma_wider_worth_any(
                w,
                r,
                at,
                replaced_by(s, Case::Exact, false, written@, braced_as@),
                replaced_pattern(s, written@, rewrite@),
            );
        }
    }
    Some(r)
}

/// `trim`, `trim_start` and `trim_end`: one match at each end, not as many as
/// there are, of a pattern that has no `)`.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        start || end,
    ensures
        r is None ==> !(constant_text(*what) matches Some(p) && plain_pattern(p)),
        r matches Some(x) ==> plainly(x.formal()) && (constant_text(*what) matches Some(p)
            && forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, of, at, s) ==> worth_any(
                w,
                x,
                at,
                trimmed(trim_name(start, end), p, s),
            )),
)]
pub(super) fn trim(what: &Term, of: Term, start: bool, end: bool) -> Option<Term> {
    let what = text_of(what)?;
    if !is_plain_pattern(what) {
        return None;
    }
    proof_decl! { let ghost first_of = of; }
    let x1 = if start {
        replaced_first(of, at_the_start(what).as_str())
    } else {
        of
    };
    let x2 = if end {
        replaced_first(x1, at_the_end(what).as_str())
    } else {
        x1
    };
    proof! {
        assert forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, first_of, at, s) implies worth_any(
                w,
                x2,
                at,
                trimmed(trim_name(start, end), what@, s),
            ) by {
            assert(strs(s));
            let one = if start { stage_start(s, what@) } else { s };
            if start {
                lemma_replaced_strs(s, Case::Exact, true, at_start(what@), ""@);
            }
            assert(strs(one));
            let two = composed(s, what@, start, end);
            if start {
                assert(worth_any(w, x1, at, one));
            }
            if end {
                assert(worth_any(w, x2, at, stage_end(one, what@)));
            }
            assert(worth_any(w, x2, at, two));
            assert forall|out: Fate<Value>| #[trigger] two(out) implies trimmed(
                trim_name(start, end),
                what@,
                s,
            )(out) by {
                lemma_trim_comes(s, what@, start, end, out);
            }
            lemma_wider_worth_any(w, x2, at, two, trimmed(trim_name(start, end), what@, s));
        }
    }
    Some(x2)
}

/// The pattern that matches at the start of a text only.
#[verus_spec(r =>
    ensures
        r@ == at_start(what@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::single_char_add_str,
        reason = "the proof reads the text that is pushed, a string"
    )
)]
fn at_the_start(what: &str) -> String {
    proof! {
        reveal_strlit("^(?:");
        reveal_strlit(")");
    }
    let mut out = String::new();
    out.push_str("^(?:");
    out.push_str(what);
    out.push_str(")");
    out
}

/// The pattern that matches at the end of a text only.
#[verus_spec(r =>
    ensures
        r@ == at_end(what@),
)]
fn at_the_end(what: &str) -> String {
    proof! {
        reveal_strlit("(?:");
        reveal_strlit(")$");
    }
    let mut out = String::new();
    out.push_str("(?:");
    out.push_str(what);
    out.push_str(")$");
    out
}

/// Whether a pattern has no `)` and no `\Q` or `\E`, which the anchored lemmas ask.
#[verus_spec(r =>
    ensures
        r == plain_pattern(what@),
)]
fn is_plain_pattern(what: &str) -> bool {
    let chars = characters(what);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars@.len(),
            chars@ == what@,
            forall|k: int| 0 <= k < i ==> chars@[k] != ')',
            forall|k: int|
                0 <= k < i && k + 1 < chars@.len() ==> !(#[trigger] chars@[k] == '\\' && (chars@[k + 1] == 'Q'
                    || chars@[k + 1] == 'E')),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        if chars[i] == ')' {
            return false;
        }
        if chars[i] == '\\' && i + 1 < chars.len() && (chars[i + 1] == 'Q' || chars[i + 1] == 'E') {
            proof! { assert(has_quote_escape(what@)); }
            return false;
        }
        i += 1;
    }
    proof! {
        assert(!has_quote_escape(what@));
    }
    true
}

/// A pattern's first match replaced by nothing, the pattern as it is.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, s: Comes|
            strs(s) && #[trigger] worth_any(w, of, at, s) ==> worth_any(
                w,
                r,
                at,
                replaced_by(s, Case::Exact, true, pattern@, ""@),
            ),
)]
fn replaced_first(of: Term, pattern: &str) -> Term {
    proof_decl! { let ghost a = of; }
    let by_pattern = Term::text(pattern);
    proof_decl! { let ghost b = by_pattern; }
    let nothing = Term::text("");
    proof_decl! { let ghost c = nothing; }
    let given = vec![of, by_pattern, nothing];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("replace", given);
    proof_decl! { let ghost m0 = first; }
    let next = first.with("dialect", Dialect::Kusto);
    proof_decl! { let ghost m1 = next; }
    let next = next.with("case", Case::Exact);
    proof_decl! { let ghost m2 = next; }
    let r = next.with("first", true);
    proof! {
        reveal_strlit("first");
        reveal_strlit("");
        assert(args =~= seq![a, b, c]);
        lemma_made_replace_first(m0, m1, m2, r, args, Case::Exact);
        assert forall|w: World, at: Scope, s: Comes|
            strs(s) && #[trigger] worth_any(w, a, at, s)
                implies worth_any(w, r, at, replaced_by(s, Case::Exact, true, pattern@, ""@)) by {
            lemma_text_worth(w, b, at, pattern@);
            lemma_text_worth(w, c, at, ""@);
            lemma_regex_step(w, r, args, at, s, Case::Exact, true, pattern@, ""@);
        }
    }
    r
}

/// Every match of a pattern replaced; `new` as a module writes it.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, s: Comes|
            strs(s) && #[trigger] worth_any(w, of, at, s) ==> worth_any(
                w,
                r,
                at,
                replaced_by(s, Case::Exact, false, pattern@, new@),
            ),
)]
fn replaced(of: Term, pattern: &str, new: &str) -> Term {
    let (case, rest) = split_flag(pattern);
    proof_decl! { let ghost a = of; }
    let by_pattern = Term::text(rest);
    proof_decl! { let ghost b = by_pattern; }
    let by_new = Term::text(new);
    proof_decl! { let ghost c = by_new; }
    let given = vec![of, by_pattern, by_new];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("replace", given);
    proof_decl! { let ghost m0 = first; }
    let next = first.with("dialect", Dialect::Kusto);
    proof_decl! { let ghost m1 = next; }
    let r = next.with("case", case);
    proof! {
        assert(args =~= seq![a, b, c]);
        lemma_made_replace_regex(m0, m1, r, args, case);
        assert forall|w: World, at: Scope, s: Comes|
            strs(s) && #[trigger] worth_any(w, a, at, s)
                implies worth_any(w, r, at, replaced_by(s, Case::Exact, false, pattern@, new@)) by {
            lemma_text_worth(w, b, at, rest@);
            lemma_text_worth(w, c, at, new@);
            lemma_regex_step(w, r, args, at, s, case, false, rest@, new@);
            if case == Case::Simple {
                lemma_flag_alike(s, rest@, new@);
            }
        }
    }
    r
}

/// The letter case that a pattern's flag asks for, and the pattern without it.
#[verus_spec(r =>
    ensures
        flagged(pattern@) ==> r.0 == Case::Simple && pattern@ == "(?i)"@ + r.1@,
        !flagged(pattern@) ==> r.0 == Case::Exact && r.1@ == pattern@,
)]
fn split_flag(pattern: &str) -> (Case, &str) {
    match without_flag(pattern) {
        Some(rest) => (Case::Simple, rest),
        None => (Case::Exact, pattern),
    }
}

/// One group of a pattern's first match, `""` without one. A pattern with the
/// flag `(?i)` is read without it, its letter case given.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        group >= 0 ==> forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, text, at, s)
                ==> worth_any(w, r, at, extracted(s, pattern@, group as nat)),
)]
pub(super) fn captured(pattern: &str, group: i64, text: Term) -> Term {
    let (case, rest) = split_flag(pattern);
    let r = captured_by(rest, case, group, text);
    proof! {
        if group >= 0 {
            assert forall|w: World, at: Scope, s: Comes|
                texts(s) && #[trigger] worth_any(w, text, at, s)
                    implies worth_any(w, r, at, extracted(s, pattern@, group as nat)) by {
                lemma_extracted(s, pattern@, rest@, case, group as nat);
                lemma_wider_worth_any(w, r, at, first_group(s, rest@, case, group as nat), extracted(s, pattern@, group as nat));
            }
        }
    }
    r
}

/// The same, its letter case given.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        group >= 0 ==> forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, text, at, s)
                ==> worth_any(w, r, at, first_group(s, pattern@, case, group as nat)),
)]
pub(super) fn captured_by(pattern: &str, case: Case, group: i64, text: Term) -> Term {
    proof_decl! { let ghost a = text; }
    let of = group_taken(pattern, case, group, text);
    proof_decl! { let ghost taken = of; }
    let empty = Term::text("");
    proof_decl! { let ghost none = empty; }
    let both = vec![of, empty];
    proof_decl! { let ghost pair = both@; }
    let r = Term::call("coalesce", both);
    proof! {
        assert(pair =~= seq![taken, none]);
        lemma_made_coalesce(r, pair);
        lemma_call_is_no_constant(r, "coalesce"@, each_written_out(pair));
        if group >= 0 {
            assert forall|w: World, at: Scope, s: Comes|
                texts(s) && #[trigger] worth_any(w, a, at, s)
                    implies worth_any(w, r, at, first_group(s, pattern@, case, group as nat)) by {
                lemma_captured(w, r, taken, none, a, at, s, pattern@, case, group as nat);
            }
        }
    }
    r
}

/// The group of a pattern's first match, nothing where no match has it.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        group >= 0 ==> made_call(r, capture_of(pattern@, case, group as nat, false), seq![text]),
)]
fn group_taken(pattern: &str, case: Case, group: i64, text: Term) -> Term {
    proof_decl! { let ghost a = text; }
    let given = vec![text];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("capture", given);
    proof_decl! { let ghost m0 = first; }
    let next = first.with("pattern", pattern);
    proof_decl! { let ghost m1 = next; }
    let next = next.with("dialect", Dialect::Kusto);
    proof_decl! { let ghost m2 = next; }
    let next = next.with("case", case);
    proof_decl! { let ghost m3 = next; }
    let number = int(group);
    let r = next.with("group", number);
    proof! {
        assert(args =~= seq![a]);
        lemma_call_is_no_constant(m0, "capture"@, each_written_out(args));
        if group >= 0 {
            lemma_made_capture(m0, m1, m2, m3, r, args, pattern, case, group as int);
        }
    }
    r
}

/// The same with the pattern's flag read, as `extract(…, typeof(dynamic))` gives it over the rows
/// of a table.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        group >= 0 ==> forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, text, at, s)
                ==> worth_any(w, r, at, grouped(s, pattern@, group as nat)),
)]
pub(super) fn captured_or_none(pattern: &str, group: i64, text: Term) -> Term {
    proof_decl! { let ghost a = text; }
    let (case, rest) = split_flag(pattern);
    let r = group_taken(rest, case, group, text);
    proof! {
        if group >= 0 {
            assert forall|w: World, at: Scope, s: Comes|
                texts(s) && #[trigger] worth_any(w, a, at, s)
                    implies worth_any(w, r, at, grouped(s, pattern@, group as nat)) by {
                lemma_grouped(w, r, a, at, s, pattern@, rest@, case, group as nat);
            }
        }
    }
    r
}

/// Whether a pattern that is read has no group of a number.
#[verus_spec(r =>
    ensures
        r ==> !reads_group(pattern@, group as int),
)]
pub(super) fn past_groups(pattern: &str, group: i64) -> bool {
    match groups(pattern) {
        Some(count) => i128::from(group) > count as i128,
        None => false,
    }
}

/// What a group that no pattern has gives, as a type.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        to == Type::Str ==> forall|x: means::Term| #[trigger] says_term(r.formal(), x)
            ==> x == means::Term::Const(Value::Str(""@)),
        to != Type::Str ==> forall|x: means::Term| #[trigger] says_term(r.formal(), x)
            ==> (x matches means::Term::Const(v) && constant_says(Constant::Missing.says(), v)),
)]
pub(super) fn nothing_of(to: Type) -> Term {
    if matches!(to, Type::Str) {
        Term::text("")
    } else {
        Term::constant(Constant::Missing)
    }
}

/// `extract_all(pattern, of)`. A group that takes no part gives "", which a list
/// of matches does not say; and several give lists of lists.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> plainly(x.formal()) && (constant_text(*pattern) matches Some(p)
            && (!flagged(p) ==> forall|w: World, at: Scope, s: Comes|
                texts(s) && #[trigger] worth_any(w, of, at, s)
                    ==> worth_any(w, x, at, extracted_all(s, p)))),
        r matches Some(x) ==> no_constant(x.formal()),
        r is None ==> (constant_text(*pattern) matches Some(p) ==> groups_counted(p) != Some(
            1nat,
        ) || may_skip(p)),
)]
pub(super) fn extract_all(pattern: &Term, of: Term) -> Option<Term> {
    let pattern = text_of(pattern)?;
    proof_decl! { let ghost written = pattern@; }
    if !matches!(groups(pattern), Some(1)) || may_skip_the_group(pattern) {
        return None;
    }
    let (case, pattern) = split_flag(pattern);
    proof_decl! { let ghost a = of; }
    let given = vec![of];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("capture", given);
    proof_decl! { let ghost m0 = first; }
    let next = first.with("pattern", pattern);
    proof_decl! { let ghost m1 = next; }
    let next = next.with("dialect", Dialect::Kusto);
    proof_decl! { let ghost m2 = next; }
    let next = next.with("case", case);
    proof_decl! { let ghost m3 = next; }
    let next = next.with("group", int(1));
    proof_decl! { let ghost m4 = next; }
    let x = next.with("all", true);
    proof! {
        reveal_strlit("all");
        reveal_strlit("row");
        assert(args =~= seq![a]);
        lemma_made_capture_all(m0, m1, m2, m3, m4, x, args, pattern, case, 1);
        // The call is no constant, and the keys put on it make it none.
        lemma_call_is_no_constant(m0, "capture"@, each_written_out(args));
        reveal_strlit("const");
        reveal_strlit("pattern");
        reveal_strlit("dialect");
        reveal_strlit("case");
        reveal_strlit("group");
        if !flagged(written) {
            assert forall|w: World, at: Scope, s: Comes|
                texts(s) && #[trigger] worth_any(w, a, at, s)
                    implies worth_any(w, x, at, extracted_all(s, written)) by {
                lemma_extracted_all(w, x, a, at, s, written);
            }
        }
    }
    Some(x)
}

verus! {

/// Whether a character may leave what stands before it out of a match.
pub(in crate::kql) open spec fn skips(c: char) -> bool {
    c == '|' || c == '?' || c == '*' || c == '{'
}

/// Whether a pattern has such a character. A guess: nothing is said of groups.
pub(in crate::kql) open spec fn may_skip(pattern: Text) -> bool {
    exists|i: int| 0 <= i < pattern.len() && skips(#[trigger] pattern[i])
}

} // verus!
/// Whether a pattern has what may leave a group out of a match.
#[verus_spec(r =>
    ensures
        r == may_skip(pattern@),
)]
fn may_skip_the_group(pattern: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == pattern@,
            forall|i: int| 0 <= i < iter.index() ==> !skips(#[trigger] pattern@[i]),
    ))]
    for c in pattern.chars() {
        proof! { assert(c == pattern@[iter.index() as int]); }
        if c == '|' || c == '?' || c == '*' || c == '{' {
            return true;
        }
    }
    false
}

/// `extract_json(path, of)`.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r is None ==> !(constant_text(*path) matches Some(p) && reads_path(p)),
        r matches Some(x) ==> plainly(x.formal()) && no_constant(x.formal()) && (constant_text(*path) matches Some(p)
            && (reads_path(p) ==> is_at_path(profile.says().rows, of, path_steps(p.drop_first())->0, x))),
)]
pub(super) fn extract_json(profile: &Profile, path: &Term, of: Term) -> Option<Term> {
    let written = text_of(path)?;
    let steps = steps(written)?;
    proof_decl! {
        let ghost (arg, all, read) = (of, steps@, reads_path(written@));
    }
    // Each step is one call inside the next: a longer path is deeper than a module
    // may be, and building it runs out of stack. The row's box then keeps the text.
    if steps.len() > super::DEEPEST {
        return None;
    }
    let given = vec![of];
    proof_decl! { let ghost args = given@; }
    let mut of = Term::call("parse_json", given);
    proof! {
        assert(args =~= seq![arg]);
        lemma_walk_parsed(arg, of, args);
        lemma_call_is_no_constant(of, "parse_json"@, each_written_out(args));
        assert(step_values(all).take(0) =~= Seq::<Value>::empty());
        if read {
            assert forall|k: int| 0 <= k < all.len() implies is_a_step(
                #[trigger] step_value(all[k]),
            ) by {
                assert(step_values(all)[k] == step_value(all[k]));
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            plainly(of.formal()),
            no_constant(of.formal()),
            read ==> forall|k: int| 0 <= k < all.len() ==> is_a_step(#[trigger] step_value(all[k])),
            read ==> walks(arg, of, step_values(all).take(iter.index() as int)),
    ))]
    for step in steps {
        proof_decl! {
            let ghost (before, done) = (of, step_values(all).take(iter.index() as int));
        }
        proof! {
            let k = iter.index() as int;
            assert(step == all[k]);
            assert(step_values(all).take(k + 1) =~= done.push(step_value(step)));
        }
        of = if matches!(step, Constant::Text(_)) {
            let name = Term::constant(step);
            proof_decl! { let ghost named = name; }
            let next = member(of, name);
            proof! {
                if read {
                    lemma_walk_member(arg, before, named, next, done, step_value(step)->Str_0);
                }
            }
            next
        } else {
            let number = Term::constant(step);
            let next = nth(of, number);
            proof! {
                if read {
                    assert(is_a_step(step_value(step)));
                    lemma_walk_element(arg, before, next, done, step_value(step)->Int_0);
                }
            }
            next
        };
    }
    proof_decl! { let ghost walked_to = of; }
    let x = converted(profile, of, Type::Dyn, Type::Str);
    proof! {
        if read {
            assert(step_values(all).take(all.len() as int) =~= step_values(all));
            lemma_at_path(profile.says().rows, arg, walked_to, x, step_values(all));
        }
    }
    Some(x)
}

/// `format_datetime(of, format)`.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r matches Some(x) ==> plainly(x.formal()) && (constant_text(*format) matches Some(f)
            && forall|w: World, at: Scope, t: Comes|
            times_only(t) && #[trigger] worth_any(w, of, at, t) ==> worth_any(
                w,
                x,
                at,
                formatted(t, f),
            )),
)]
pub(super) fn format_datetime(of: Term, format: &Term) -> Option<Term> {
    let written = text_of(format)?;
    let letters = strftime(written)?;
    proof_decl! { let ghost (a, f, f2) = (of, written@, letters@); }
    let given = vec![of];
    proof_decl! { let ghost args = given@; }
    let first = Term::call("format_time", given);
    proof_decl! { let ghost called_as = first; }
    let r = first.with("format", letters.as_str());
    proof! {
        reveal_strlit("format");
        reveal_strlit("row");
        assert(args =~= seq![a]);
        lemma_made_format_time(called_as, r, f2, args);
        assert forall|w: World, at: Scope, t: Comes|
            times_only(t) && #[trigger] worth_any(w, a, at, t)
                implies worth_any(w, r, at, formatted(t, f)) by {
            lemma_format_worth(w, r, a, at, t, f, f2);
        }
    }
    Some(r)
}

/// The next name of a bag, as JSON writes it before its value; `None` for one
/// that the bag has already, or one that is not written.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> constant_text(*key) matches Some(k) && plainly(x.formal())
            && (forall|y: means::Term| #[trigger] says_term(x.formal(), y)
                ==> y == means::Term::Const(Value::Str(bag_part(old(names)@.len() > 0, k))))
            && !views(old(names)@).contains(k) && final(names)@.len() == old(names)@.len() + 1
            && final(names)@.last()@ == k && final(names)@.drop_last() == old(names)@,
        r is None ==> final(names)@ == old(names)@,
)]
pub(super) fn bag_key(names: &mut Vec<String>, key: &Term) -> Option<Term> {
    let key = text_of(key)?;
    if is_among(names.as_slice(), key) {
        return None;
    }
    let mut part = String::new();
    if !names.is_empty() {
        part.push(',');
    }
    let written = quoted(key);
    proof_decl! { let ghost put = names@.len() > 0; }
    part.push_str(written.as_str());
    part.push(':');
    proof! {
        assert(part@ =~= bag_part(put, key@));
    }
    let r = Term::text(&part);
    names.push(key.to_owned());
    proof! {
        assert(names@.drop_last() =~= old(names)@);
    }
    Some(r)
}

/// A value as the JSON a bag has of it: a time is a text.
// unproved(pending #5243): `to_json` of the converted value is `json_text(shown(v))`
// of the text a time or a span is converted to, which is the profile's row; the
// walk's proof of `bag_pack` (K7) needs it with `parse_json` of the parts.
pub(super) fn as_json(profile: &Profile, value: Term, ty: Type) -> Term {
    let value = if matches!(ty, Type::Time | Type::Span) {
        let there = Predicate::present(value.again());
        let text = converted(profile, value, ty, Type::Str);
        Term::choose(vec![(there, text)], None)
    } else {
        value
    };
    Term::call(
        "coalesce",
        vec![Term::call("to_json", vec![value]), Term::text("null")],
    )
}

/// The value that the parts of a JSON text write.
// That `parse_json` of the parts is the bag is the walk's (K7): it reads the
// grammar of `opentide_semantics::grammar` over parts that `bag_key` and `as_json`
// write.
pub(super) fn from_parts(parts: Vec<Term>) -> Term {
    Term::call("parse_json", vec![Term::call("concat", parts)])
}

/// `range(from, to, step)` of constants, written out.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> plainly(x.formal()) && forall|w: World, at: Scope|
            #[trigger] worth_any(
                w,
                x,
                at,
                just(points_of(from as int, to as int, step as int)),
            ),
)]
pub(super) fn range(from: i64, to: i64, step: i64) -> Option<Term> {
    if step <= 0 || from > to || to.checked_sub(from)? / step >= MOST_POINTS {
        return None;
    }
    let mut points = Vec::new();
    let mut n = from;
    proof! { assert(from + points@.len() * step == from) by (nonlinear_arith) requires points@.len() == 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < step,
            from <= to,
            from <= n,
            forall|i: int| 0 <= i < points@.len() ==> json(#[trigger] points@[i])
                == formal::Json::Int(from + i * step) && from + i * step <= to,
        invariant_except_break
            n == from + points@.len() * step,
        ensures
            points@.len() >= 1,
            to < from + points@.len() * step,
        decreases to + step - n,
    ))]
    while n <= to {
        proof! {
            assert((points@.len() + 1) * step == points@.len() * step + step) by (nonlinear_arith);
        }
        points.push(int(n));
        let Some(next) = n.checked_add(step) else {
            break;
        };
        n = next;
    }
    proof_decl! { let ghost written = points@; }
    let all = list(points);
    proof_decl! { let ghost listed_as = json(all); }
    let x = Term::constant(Constant::Json(all));
    proof! {
        let count = written.len() as int;
        let last = count - 1;
        assert(from + last * step <= to) by {
            assert(json(written[last]) == formal::Json::Int(from + last * step));
        }
        assert((to - from) / (step as int) == last) by {
            assert(count * step == last * step + step) by (nonlinear_arith)
                requires
                    count == last + 1,
            ;
            lemma_fundamental_div_mod_converse(to - from, step as int, last, to - from - last * step);
            assert(last * step == step * last) by (nonlinear_arith);
        }
        let out = points_of(from as int, to as int, step as int);
        let value = formal::value_of(listed_as);
        let items = written.map_values(|j| json(j));
        assert(listed_as == formal::Json::List(items)) by {
            assert(listed_as->List_0 =~= items);
        }
        assert(value->List_0.len() == count);
        assert(value->List_0 =~= out->List_0) by {
            assert forall|i: int| 0 <= i < count implies #[trigger] value->List_0[i]
                == Value::Int(from + i * step) by {
                assert(json(written[i]) == formal::Json::Int(from + i * step));
                assert(items[i] == formal::Json::Int(from + i * step));
                assert(i * step >= 0) by (nonlinear_arith)
                    requires
                        0 <= i,
                        0 < step,
                ;
                assert(fits(from + i * step));
                reveal_with_fuel(formal::value_of, 3);
                assert(formal::value_of(items[i]) == Value::Int(from + i * step));
            }
        }
        assert(value == out);
        assert forall|w: World, at: Scope| #[trigger] worth_any(w, x, at, just(out)) by {
            lemma_plain_worth_any(w, x, means::Term::Const(out), at);
        }
    }
    Some(x)
}

/// Where the type of `typeof(…)` is written, when an argument is one.
// unproved(no-promise): reads where a type is written.
pub(super) fn typeof_argument(of: &Expr) -> Option<ByteSpan> {
    match &of.says {
        Says::Call(call)
            if call.name.as_str() == "typeof"
                && !of.is_in_parentheses()
                && !call.args.is_empty() =>
        {
            Some(Argument::at(&call.args[0]))
        }
        _ => None,
    }
}

verus! {

/// The whole numbers that `range` gives.
pub(in crate::kql) open spec fn points_of(from: int, to: int, step: int) -> Value {
    steps_of(from, to, step, |n: int| Value::Int(n))
}

/// What `substring` comes to from a place that the query writes.
pub(in crate::kql) open spec fn cut(s: Comes, start: int, count: Option<int>) -> Comes {
    bind(s, |v: Value| just(Value::Str(cut_text(meant(v), start, count))))
}

/// Whether a term is a text cut from a place that the query writes.
pub(in crate::kql) open spec fn is_the_cut(
    x: Term,
    of: Term,
    start: Term,
    count: Option<Term>,
) -> bool {
    constant_int(start) is Some ==> plainly(x.formal()) && forall|w: World, at: Scope, s: Comes|
        #![trigger worth_any(w, of, at, s)]
        short(s) && worth_any(w, of, at, s) && worth_any(
            w,
            start,
            at,
            just(Value::Int(constant_int(start)->0)),
        ) ==> match count {
            None => worth_any(w, x, at, cut(s, constant_int(start)->0, None)),
            Some(c) => constant_int(c) is Some ==> worth_any(
                w,
                x,
                at,
                cut(s, constant_int(start)->0, constant_int(c)),
            ),
        }
}

/// Texts that no count of 32 bits cuts.
pub(in crate::kql) open spec fn short(may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger]
        may(f) ==> (f matches Ok(v) ==> one(v) is Str && meant(v).len() <= i32::MAX)
}

/// A whole number is itself.
proof fn lemma_whole(n: int)
    requires
        0 <= n <= i64::MAX,
    ensures
        whole(Value::Int(n)) == Some(n),
{
    assert(n % 1 == 0 && n / 1 == n);
}

/// `places` is the count that the call is given, `count` the one that was written.
proof fn lemma_cut(
    w: World,
    x: Term,
    of: Term,
    start: Term,
    held: Term,
    at: Scope,
    s: Comes,
    n: int,
    places: int,
    count: Option<int>,
)
    requires
        made_call(
            x,
            means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) },
            seq![of, start, held],
        ),
        worth_any(w, of, at, s),
        worth_any(w, start, at, just(Value::Int(n))),
        worth_any(w, held, at, just(Value::Int(places))),
        short(s),
        0 <= n <= i64::MAX,
        0 <= places <= i64::MAX,
        match count {
            Some(m) => places == (if m > 0 {
                m
            } else {
                0
            }),
            None => places == i32::MAX,
        },
    ensures
        worth_any(w, x, at, cut(s, n, count)),
{
    let f = means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) };
    let parts = seq![s, just(Value::Int(n)), just(Value::Int(places))];
    let more = cut(s, n, count);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]) && parts[2](fates[2]));
        lemma_three(fates);
        assert(s(fates[0]));
        assert(just(Value::Int(n))(fates[1]));
        assert(just(Value::Int(places))(fates[2]));
        if let Ok(v) = fates[0] {
            let values = seq![v, Value::Int(n), Value::Int(places)];
            lemma_of_values(w.env, f, values, nothing_own());
            let of_one = values.map_values(|v: Value| one(v));
            assert(of_one[0] == one(v));
            assert(of_one[1] == Value::Int(n) && of_one[2] == Value::Int(places));
            let text = meant(v);
            lemma_whole(n);
            lemma_whole(places);
            assert(group_text(as_text(one(v))) == text);
            lemma_between(text, n, n + places);
            assert(between(text, TextUnit::Char, n, n + places) =~= cut_text(text, n, count));
            reveal(function);
            assert(module(values) == Ok::<Value, Stop>(Value::Str(cut_text(text, n, count))));
            assert(just(Value::Str(cut_text(text, n, count)))(out));
        }
    }
    let given = seq![of, start, held];
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, given, at, parts, more);
}

/// Whether a pattern begins with the flag for any letter case.
pub(in crate::kql) open spec fn flagged(pattern: Text) -> bool {
    exists|rest: Text| pattern == #[trigger] ("(?i)"@ + rest)
}

/// A value, and "" for none.
pub(in crate::kql) open spec fn mapped_text(may: Comes) -> Comes {
    mapped(
        may,
        |v: Value|
            if v is Missing {
                Value::Str(Seq::empty())
            } else {
                v
            },
    )
}

/// One group of the first match of a pattern, `""` without one.
pub(in crate::kql) open spec fn first_group(
    s: Comes,
    pattern: Text,
    case: Case,
    group: nat,
) -> Comes {
    bind(
        s,
        |s: Value|
            match regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                case,
                Asks::First,
                meant(s),
            ) {
                Some(matches) => just(
                    Value::Str(
                        if matches.len() == 0 {
                            Seq::empty()
                        } else {
                            group_text(numbered_group(matches[0], group))
                        },
                    ),
                ),
                None => anything(),
            },
    )
}

/// It is what `extract` gives, the pattern's flag read as the letter case that it asks for.
proof fn lemma_extracted(s: Comes, pattern: Text, rest: Text, case: Case, group: nat)
    requires
        (case == Case::Simple && pattern == "(?i)"@ + rest) || (case == Case::Exact && rest
            == pattern),
    ensures
        forall|f: Fate<Value>| #[trigger]
            first_group(s, rest, case, group)(f) ==> extracted(s, pattern, group)(f),
{
    if case == Case::Simple {
        assert forall|v: Value|
            regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                Case::Exact,
                Asks::First,
                #[trigger] meant(v),
            ) == regex_matches(Dialect::Kusto, rest, Seq::empty(), case, Asks::First, meant(v)) by {
            lemma_regex_flag_in(Dialect::Kusto, rest, Seq::empty(), Asks::First, meant(v));
        }
    }
}

proof fn lemma_or_empty(w: World, r: Term, of: Term, none: Term, at: Scope, may: Comes)
    requires
        made_call(
            r,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![of, none],
        ),
        forall|x: means::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means::Term::Const(Value::Str(""@)),
        worth_any(w, of, at, may),
    ensures
        worth_any(w, r, at, mapped_text(may)),
{
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    let f = means::Function::Coalesce { empty: means::Choice::Set(false) };
    let empty = Value::Str(Seq::empty());
    lemma_text_worth(w, none, at, Seq::empty());
    let parts = seq![may, just(empty)];
    let more = mapped_text(may);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(may(fates[0]));
        match fates[0] {
            Ok(v) => {
                lemma_first_there(w.env, v, empty);
                assert(just(
                    if v is Missing {
                        empty
                    } else {
                        v
                    },
                )(out));
            },
            Err(stop) => {},
        }
    }
    let args = seq![of, none];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, r, f, args, at, parts, more);
}

/// `coalesce` of a value and a text is the value where there is one.
proof fn lemma_first_there(e: Env, v: Value, other: Value)
    requires
        !(other is Missing),
    ensures
        called(e, means::Function::Coalesce { empty: means::Choice::Set(false) }, false)(
            seq![v, other],
        ) == Ok::<Value, Stop>(
            if v is Missing {
                other
            } else {
                v
            },
        ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    let keep = |x: Value|
        !(x is Missing) && !(taken(e, means::Choice::<bool>::Set(false)) && x == Value::Str(
            Seq::empty(),
        ));
    let all = seq![v, other];
    assert(all.drop_last() =~= seq![v]);
    assert(seq![v].drop_last() =~= Seq::<Value>::empty());
    assert(seq![v].last() == v);
    assert(all.last() == other);
    if v is Missing {
        assert(all.filter(keep) =~= seq![other]);
    } else {
        assert(all.filter(keep) =~= seq![v, other]);
    }
}

proof fn lemma_split(
    w: World,
    x: Term,
    of: Term,
    by: Term,
    at: Scope,
    s: Comes,
    sep: Text,
    args: Seq<Comes>,
)
    requires
        made_call(x, means::Function::Split, seq![of, by]),
        worth_any(w, of, at, s),
        worth_any(w, by, at, just(Value::Str(sep))),
        texts(s),
        args.len() == 2,
    ensures
        worth_any(w, x, at, split_text(s, just(Value::Str(sep)), args)),
{
    let f = means::Function::Split;
    let b = just(Value::Str(sep));
    let parts = seq![s, b];
    let more = split_text(s, b, args);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(s(fates[0]));
        assert(b(fates[1]));
        if let Ok(v) = fates[0] {
            let values = seq![v, Value::Str(sep)];
            lemma_of_values(w.env, f, values, nothing_own());
            assert(values.map_values(|v: Value| one(v))[0] == one(v));
            reveal(function);
            let list = Value::List(
                split_at_each(meant(v), sep).map_values(|p: Text| Value::Str(p)),
            );
            assert(module(values) == Ok::<Value, Stop>(list));
            assert(meant(Value::Str(sep)) == sep);
            assert(just(list)(out));
        }
    }
    let given = seq![of, by];
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, given, at, parts, more);
}

proof fn lemma_replace_text(w: World, r: Term, args: Seq<Term>, at: Scope, may: Seq<Comes>)
    requires
        made_call(
            r,
            means::Function::Replace {
                dialect: None,
                case: means::Choice::Set(Case::Exact),
                first: means::Choice::Set(false),
            },
            args,
        ),
        args.len() == 3 && may.len() == 3,
        forall|i: int| 0 <= i < 3 ==> worth_any(w, #[trigger] args[i], at, may[i]) && texts(may[i]),
    ensures
        worth_any(w, r, at, swapped_all(may)),
{
    let f = means::Function::Replace {
        dialect: None,
        case: means::Choice::Set(Case::Exact),
        first: means::Choice::Set(false),
    };
    let make = swapping();
    assert forall|fates: Seq<Fate<Value>>, values: Seq<Value>| #[trigger]
        drawn(may, fates) && each(fates.len(), |i: int| fates[i]) == Ok::<Seq<Value>, Stop>(
            values,
        ) implies #[trigger] called(w.env, f, false)(values) == Ok::<Value, Stop>(make(values)) by {
        lemma_each(3, |i: int| fates[i]);
        assert forall|i: int| 0 <= i < 3 implies one(#[trigger] values[i]) is Str by {
            assert(may[i](fates[i]));
            assert(worth_any(w, args[i], at, may[i]));
            assert(texts(may[i]));
            assert((|i: int| fates[i])(i) == Ok::<Value, Stop>(values[i]));
        }
        lemma_of_values(w.env, f, values, nothing_own());
        let of = values.map_values(|v: Value| one(v));
        assert(of[0] == one(values[0]) && of[1] == one(values[1]) && of[2] == one(values[2]));
        assert(one(of[0]) == of[0] && one(of[1]) == of[1] && one(of[2]) == of[2]);
        reveal(function);
        assert(meant(values[1]).len() == 0 ==> swapped(
            meant(values[0]),
            meant(values[1]),
            meant(values[2]),
            Case::Exact,
            false,
        ) == meant(values[0]));
    }
    lemma_comes_all(w, r, f, args, at, may, make);
}

proof fn lemma_captured(
    w: World,
    r: Term,
    of: Term,
    none: Term,
    text: Term,
    at: Scope,
    s: Comes,
    pattern: Text,
    case: Case,
    group: nat,
)
    requires
        made_call(
            r,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![of, none],
        ),
        made_call(of, capture_of(pattern, case, group, false), seq![text]),
        forall|x: means::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means::Term::Const(Value::Str(""@)),
        worth_any(w, text, at, s),
        texts(s),
    ensures
        worth_any(w, r, at, first_group(s, pattern, case, group)),
{
    let f = capture_of(pattern, case, group, false);
    let found = of_each(seq![s], called(w.env, f, false));
    let given = seq![text];
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        seq![s][i],
    ) by {}
    lemma_call_worth_any(w, of, f, false, given, at, seq![s]);
    let c = means::Function::Coalesce { empty: means::Choice::Set(false) };
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    let empty = Value::Str(Seq::empty());
    lemma_text_worth(w, none, at, Seq::empty());
    let parts = seq![found, just(empty)];
    let more = first_group(s, pattern, case, group);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, c, false))(out) implies more(out) by {
        let module = called(w.env, c, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]));
        lemma_two(fates);
        assert(found(fates[0]));
        let inner = choose|inner: Seq<Fate<Value>>| #[trigger]
            drawn(seq![s], inner) && fates[0] == match in_order(inner) {
                Ok(values) => called(w.env, f, false)(values),
                Err(stop) => Err(stop),
            };
        assert(seq![s][0](inner[0]));
        lemma_single(inner);
        assert(s(inner[0]));
        match inner[0] {
            Ok(v) => {
                lemma_one_capture(w.env, v, pattern, case, group);
                let got = called(w.env, f, false)(seq![v])->Ok_0;
                lemma_first_there(w.env, got, empty);
                assert(fates[0] == Ok::<Value, Stop>(got));
            },
            Err(stop) => {},
        }
    }
    let args = seq![of, none];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, r, c, args, at, parts, more);
}

/// A capture alone is the group, or nothing.
proof fn lemma_grouped(
    w: World,
    r: Term,
    text: Term,
    at: Scope,
    s: Comes,
    pattern: Text,
    rest: Text,
    case: Case,
    group: nat,
)
    requires
        made_call(r, capture_of(rest, case, group, false), seq![text]),
        (case == Case::Simple && pattern == "(?i)"@ + rest) || (case == Case::Exact && rest
            == pattern),
        worth_any(w, text, at, s),
        texts(s),
    ensures
        worth_any(w, r, at, grouped(s, pattern, group)),
{
    let f = capture_of(rest, case, group, false);
    let parts = seq![s];
    let more = grouped(s, pattern, group);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]));
        lemma_single(fates);
        assert(s(fates[0]));
        if let Ok(v) = fates[0] {
            lemma_one_capture(w.env, v, rest, case, group);
            if case == Case::Simple {
                lemma_regex_flag_in(Dialect::Kusto, rest, Seq::empty(), Asks::First, meant(v));
            }
        }
    }
    let args = seq![text];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, r, f, args, at, parts, more);
}

/// The function that a capture of one group, or of every match, is read as.
spec fn capture_of(pattern: Text, case: Case, group: nat, all: bool) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Kusto),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(all),
        max: None,
    }
}

/// What it gives of a text.
proof fn lemma_one_capture(e: Env, v: Value, pattern: Text, case: Case, group: nat)
    requires
        one(v) is Str,
    ensures
        called(e, capture_of(pattern, case, group, false), false)(seq![v]) == Ok::<Value, Stop>(
            match regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                case,
                Asks::First,
                meant(v),
            ) {
                None => Value::Missing,
                Some(found) => match if found.len() == 0 {
                    None
                } else {
                    numbered_group(found[0], group)
                } {
                    Some(s) => Value::Str(s),
                    None => Value::Missing,
                },
            },
        ),
{
    let f = capture_of(pattern, case, group, false);
    let values = seq![v];
    lemma_of_values(e, f, values, nothing_own());
    assert(values.map_values(|v: Value| one(v))[0] == one(v));
    reveal(function);
}

proof fn lemma_extracted_all(w: World, x: Term, of: Term, at: Scope, s: Comes, pattern: Text)
    requires
        made_call(x, capture_of(pattern, Case::Exact, 1, true), seq![of]),
        worth_any(w, of, at, s),
        texts(s),
    ensures
        worth_any(w, x, at, extracted_all(s, pattern)),
{
    let f = capture_of(pattern, Case::Exact, 1, true);
    let parts = seq![s];
    let more = extracted_all(s, pattern);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]));
        lemma_single(fates);
        assert(s(fates[0]));
        if let Some(read) = read_pattern(
            Dialect::Kusto,
            pattern,
            Seq::empty(),
            Case::Exact,
            Asks::Groups,
        ) {
            if read.groups == 1 {
                if let Ok(v) = fates[0] {
                    let values = seq![v];
                    lemma_of_values(w.env, f, values, nothing_own());
                    assert(values.map_values(|v: Value| one(v))[0] == one(v));
                    reveal(function);
                    match regex_matches(
                        Dialect::Kusto,
                        pattern,
                        Seq::empty(),
                        Case::Exact,
                        Asks::Groups,
                        meant(v),
                    ) {
                        Some(matches) => {
                            let found = captured_of(matches, CaptureGroup::Number(1));
                            let got = if found.len() == 0 {
                                Value::Missing
                            } else {
                                Value::List(found)
                            };
                            assert(module(values) == Ok::<Value, Stop>(got));
                            assert(just(got)(out));
                        },
                        None => {},
                    }
                }
            }
        }
    }
    let args = seq![of];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, f, args, at, parts, more);
}

/// What the JSON of a bag has before a value: a comma after the first, the name, and a colon.
pub(in crate::kql) open spec fn bag_part(comma: bool, key: Text) -> Text {
    (if comma {
        seq![',']
    } else {
        Seq::empty()
    }) + formal::quoted(key) + seq![':']
}

/// Whether a pattern has a group of a number, as Kusto reads it; of one that is not read
/// nothing is said.
pub(in crate::kql) open spec fn reads_group(pattern: Text, n: int) -> bool {
    read_pattern(Dialect::Kusto, pattern, Seq::empty(), Case::Exact, Asks::First) matches Some(of)
        ==> n <= of.groups
}

/// A rewrite of `replace_regex` as the code writes it: `\1` is `${1}`.
pub(in crate::kql) open spec fn braced(rewrite: Text) -> Text
    decreases rewrite.len(),
{
    if rewrite.len() == 0 {
        rewrite
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && '0' <= rewrite[1] <= '9' {
        seq!['$', '{', rewrite[1], '}'] + braced(rewrite.skip(2))
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1] == '\\' {
        seq!['\\'] + braced(rewrite.skip(2))
    } else if rewrite[0] == '$' {
        seq!['$', '$'] + braced(rewrite.skip(1))
    } else {
        seq![rewrite[0]] + braced(rewrite.skip(1))
    }
}

/// A group written as `${1}` is the group that `$1` is, at its place.
proof fn lemma_braced_digit(rewrite: Text, m: means_text::Match)
    requires
        rewrite.len() >= 2,
        rewrite[0] == '\\',
        '0' <= rewrite[1] <= '9',
    ensures
        filled(braced(rewrite), m) == group_text(numbered_group(m, (rewrite[1] as int - 48) as nat))
            + filled(braced(rewrite.skip(2)), m),
        filled(dollars(rewrite), m) == group_text(
            numbered_group(m, (rewrite[1] as int - 48) as nat),
        ) + filled(dollars(rewrite.skip(2)), m),
{
    let rest = rewrite.skip(2);
    let new = braced(rewrite);
    let d = rewrite[1];
    assert(new[0] == '$' && new[1] == '{' && new[2] == d && new[3] == '}');
    lemma_find_close(new, '}', 2, 3);
    let name = new.subrange(2, 3);
    assert(name =~= seq![d]);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(name.skip(1) =~= Seq::<char>::empty());
    assert(name.drop_last() =~= Seq::<char>::empty());
    assert(leading(name) == 1);
    assert(digits_value(name) == (d as int - 48) as nat);
    assert(new.skip(4) =~= braced(rest));
    let old = dollars(rewrite);
    assert(old[0] == '$' && old[1] == d);
    assert(old.skip(2) =~= dollars(rest));
}

/// What `$$`, a `\\` and any other character come to, each with the same rest.
proof fn lemma_braced_plain(rewrite: Text, m: means_text::Match)
    requires
        rewrite.len() >= 1,
        !(rewrite.len() >= 2 && rewrite[0] == '\\' && '0' <= rewrite[1] <= '9'),
    ensures
        filled(braced(rewrite), m) == (if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1]
            == '\\' {
            seq!['\\'] + filled(braced(rewrite.skip(2)), m)
        } else if rewrite[0] == '$' {
            seq!['$'] + filled(braced(rewrite.skip(1)), m)
        } else {
            seq![rewrite[0]] + filled(braced(rewrite.skip(1)), m)
        }),
        filled(dollars(rewrite), m) == (if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1]
            == '\\' {
            seq!['\\'] + filled(dollars(rewrite.skip(2)), m)
        } else if rewrite[0] == '$' {
            seq!['$'] + filled(dollars(rewrite.skip(1)), m)
        } else {
            seq![rewrite[0]] + filled(dollars(rewrite.skip(1)), m)
        }),
{
    let a = braced(rewrite);
    let b = dollars(rewrite);
    if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1] == '\\' {
        assert(a.skip(1) =~= braced(rewrite.skip(2)));
        assert(b.skip(1) =~= dollars(rewrite.skip(2)));
    } else if rewrite[0] == '$' {
        assert(a.skip(2) =~= braced(rewrite.skip(1)));
        assert(b.skip(2) =~= dollars(rewrite.skip(1)));
    } else {
        assert(a.skip(1) =~= braced(rewrite.skip(1)));
        assert(b.skip(1) =~= dollars(rewrite.skip(1)));
    }
}

/// A group written as `${1}` is the group that `$1` is.
proof fn lemma_braced_filled(rewrite: Text, m: means_text::Match)
    ensures
        filled(braced(rewrite), m) == filled(dollars(rewrite), m),
    decreases rewrite.len(),
{
    if rewrite.len() == 0 {
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && '0' <= rewrite[1] <= '9' {
        lemma_braced_digit(rewrite, m);
        lemma_braced_filled(rewrite.skip(2), m);
    } else {
        lemma_braced_plain(rewrite, m);
        if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1] == '\\' {
            lemma_braced_filled(rewrite.skip(2), m);
        } else {
            lemma_braced_filled(rewrite.skip(1), m);
        }
    }
}

/// The characters of a string, each as JSON writes it, one more.
proof fn lemma_escaped_push(s: Text, c: char)
    ensures
        s.push(c).map_values(|c: char| formal::escaped(c)).flatten() =~= s.map_values(
            |c: char| formal::escaped(c),
        ).flatten() + formal::escaped(c),
{
    s.lemma_push_map_commute(|c: char| formal::escaped(c), c);
    s.map_values(|c: char| formal::escaped(c)).lemma_flatten_push(formal::escaped(c));
}

/// What a step of a path is, as the meaning has it.
pub(in crate::kql) open spec fn step_value(c: Constant) -> Value {
    match c {
        Constant::Text(s) => Value::Str(s@),
        Constant::Int(n) => Value::Int(n as int),
        _ => Value::Missing,
    }
}

/// Whether each value that may come is a time or nothing.
pub(in crate::kql) open spec fn times_only(may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger]
        may(f) ==> (f matches Ok(v) ==> (one(v) is Time || one(v) is Missing))
}

/// What `format_datetime` of a format that is a constant gives of times: the text
/// the meaning's `stamp` writes, and nothing of what is no time.
pub(in crate::kql) open spec fn formatted(t: Comes, f: Text) -> Comes {
    bind(
        t,
        |v: Value|
            match one(v) {
                Value::Time(at) => match stamp(f, at) {
                    Some(s) => just(Value::Str(s)),
                    None => anything(),
                },
                _ => just(Value::Missing),
            },
    )
}

/// A call of `format_time` in `strftime`'s letters comes to what `format_datetime` of
/// the format that those letters are says.
proof fn lemma_format_worth(w: World, x: Term, of: Term, at: Scope, t: Comes, f: Text, f2: Text)
    requires
        made_call(
            x,
            means::Function::FormatTime { format: f2, zone: means::Choice::Set("UTC"@) },
            seq![of],
        ),
        worth_any(w, of, at, t),
        times_only(t),
        strf(f) == Some(f2),
    ensures
        worth_any(w, x, at, formatted(t, f)),
{
    let fun = means::Function::FormatTime { format: f2, zone: means::Choice::Set("UTC"@) };
    let parts = seq![t];
    let more = formatted(t, f);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, fun, false))(out) implies more(out) by {
        let module = called(w.env, fun, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]));
        lemma_single(fates);
        assert(t(fates[0]));
        if let Ok(v) = fates[0] {
            let values = seq![v];
            assert(values.map_values(|v: Value| one(v))[0] == one(v));
            if one(v) is Missing {
                lemma_of_nothing(w.env, fun, values, nothing_own(), 0);
                assert(just(Value::Missing)(out));
            } else {
                lemma_of_values(w.env, fun, values, nothing_own());
                reveal(function);
                if let Value::Time(a) = one(v) {
                    if let Some(s) = stamp(f, a) {
                        lemma_stamped(f, f2, s, a);
                        reveal(opentide_semantics::dated::format_time);
                        reveal_strlit("UTC");
                        assert(opentide_semantics::zone::ahead("UTC"@, a / second()) == 0);
                        assert(opentide_semantics::dated::format_time(f2, "UTC"@, a) == s);
                    }
                }
            }
        }
    }
    let given = seq![of];
    assert forall|i: int| 0 <= i < given.len() implies worth_any(
        w,
        #[trigger] given[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, fun, given, at, parts, more);
}

/// Whether a step is what stands between the brackets `from` and `to` (the `]`):
/// a name in `'`, or digits.
pub(in crate::kql) open spec fn is_bracketed(c: Constant, s: Text, from: int, to: int) -> bool {
    (from + 1 < to && s[from] == '\'' && s[to - 1] == '\'' && is_name(
        c,
        s.subrange(from + 1, to - 1),
    )) || (from < to && (forall|k: int| from <= k < to ==> '0' <= #[trigger] s[k] <= '9')
        && is_number(c, digits_value(s.subrange(from, to)) as int))
}

/// Whether a step is this name.
pub(in crate::kql) open spec fn is_name(c: Constant, t: Text) -> bool {
    match c {
        Constant::Text(x) => x@ == t,
        _ => false,
    }
}

/// Whether a step is this number, which is not below 0.
pub(in crate::kql) open spec fn is_number(c: Constant, n: int) -> bool {
    match c {
        Constant::Int(k) => k >= 0 && k as int == n,
        _ => false,
    }
}

/// What the steps of a path are, as the meaning has them.
pub(in crate::kql) open spec fn step_values(v: Seq<Constant>) -> Seq<Value> {
    v.map_values(|c: Constant| step_value(c))
}

/// Where a step ends, counted from a place further on.
proof fn lemma_next_shift(s: Text, i: nat, k: nat)
    requires
        i <= s.len(),
    ensures
        next_step(s.skip(i as int), k) + i == next_step(s, k + i),
    decreases s.len() - i - k,
{
    let p = s.skip(i as int);
    if k >= p.len() || p[k as int] == '.' || p[k as int] == '[' {
    } else {
        assert(p[k as int] == s[k as int + i as int]);
        lemma_next_shift(s, i, k + 1);
    }
}

/// A pair of characters is found where it first stands.
proof fn lemma_find_pair(p: Text, a: char, b: char, from: nat, at: nat)
    requires
        from <= at,
        at + 1 < p.len(),
        p[at as int] == a,
        p[at as int + 1] == b,
        forall|k: int| from <= k < at ==> !(#[trigger] p[k] == a && p[k + 1] == b),
    ensures
        find(p, seq![a, b], from) == Some(at),
    decreases at - from,
{
    if from == at {
        assert(p.skip(at as int).take(2) =~= seq![a, b]);
    } else {
        assert(!starts(p.skip(from as int), seq![a, b])) by {
            if starts(p.skip(from as int), seq![a, b]) {
                let t = p.skip(from as int).take(2);
                assert(t[0] == a && t[1] == b);
                assert(p[from as int] == a && p[from as int + 1] == b);
            }
        }
        lemma_find_pair(p, a, b, from + 1, at);
    }
}

/// A character is found where it first stands.
proof fn lemma_find_close(p: Text, c: char, from: nat, close: nat)
    requires
        from <= close < p.len(),
        p[close as int] == c,
        forall|k: int| from <= k < close ==> p[k] != c,
    ensures
        find(p, seq![c], from) == Some(close),
{
    crate::called::lemma_find(p, c, from);
    let f = find(p, seq![c], from);
    if f is Some {
        let n = f->0;
        if n < close {
            assert(p[n as int] != c);
        } else if n > close {
            assert(p[close as int] != c);
        }
    } else {
        assert(p[close as int] != c);
    }
}

/// A name after a dot is what the meaning reads there: of a path that the
/// meaning reads, a step and the rest.
proof fn lemma_name_step(s: Text, i: nat, end: nat, name: Text)
    requires
        i + 1 < end <= s.len(),
        s[i as int] == '.',
        end == next_step(s, i + 1),
        name == s.subrange(i as int + 1, end as int),
        path_steps(s.skip(i as int)) is Some,
    ensures
        path_steps(s.skip(end as int)) is Some,
        path_steps(s.skip(i as int)) == Some(
            seq![Value::Str(name)] + path_steps(s.skip(end as int))->0,
        ),
{
    let p = s.skip(i as int);
    reveal_with_fuel(path_steps, 2);
    assert(p[0] == '.');
    lemma_next_shift(s, i, 1);
    assert(next_step(p, 1) == end as int - i as int);
    assert(p.subrange(1, end as int - i as int) =~= name);
    assert(p.skip(end as int - i as int) =~= s.skip(end as int));
}

/// A step between brackets is what the meaning reads there: of a path that
/// the meaning reads, a step and the rest.
proof fn lemma_bracket_step(s: Text, i: nat, close: nat, c: Constant)
    requires
        i < s.len(),
        s[i as int] == '[',
        i + 1 <= close < s.len(),
        s[close as int] == ']',
        forall|k: int| i + 1 <= k < close ==> s[k] != ']',
        is_bracketed(c, s, i as int + 1, close as int),
        path_steps(s.skip(i as int)) is Some,
    ensures
        path_steps(s.skip(close as int + 1)) is Some,
        path_steps(s.skip(i as int)) == Some(
            seq![step_value(c)] + path_steps(s.skip(close as int + 1))->0,
        ),
{
    let p = s.skip(i as int);
    reveal_with_fuel(path_steps, 2);
    assert(p[0] == '[');
    let end = close as int - i as int + 1;
    assert(p.skip(end) =~= s.skip(close as int + 1));
    if i + 2 < close && s[i as int + 1] == '\'' && s[close as int - 1] == '\'' && is_name(
        c,
        s.subrange(i as int + 2, close as int - 1),
    ) {
        assert(p.len() > 2);
        assert(p[1] == '\'');
        let at = (close - 1 - i) as nat;
        assert(p[at as int] == '\'' && p[at as int + 1] == ']');
        assert forall|k: int| 2 <= k < at implies !(#[trigger] p[k] == '\'' && p[k + 1] == ']') by {
            if p[k + 1] == ']' {
                assert(s[i as int + k + 1] == ']');
            }
        }
        lemma_find_pair(p, '\'', ']', 2, at);
        assert(p.subrange(2, at as int) =~= s.subrange(i as int + 2, close as int - 1));
    } else {
        assert(p[1] == s[i as int + 1]);
        assert(p[1] != '\'' && p[1] != '"');
        let at = (close - i) as nat;
        assert(p[at as int] == ']');
        assert forall|k: int| 1 <= k < at implies p[k] != ']' by {
            assert(p[k] == s[i as int + k]);
        }
        lemma_find_close(p, ']', 1, at);
        let digits = p.subrange(1, at as int);
        assert(digits =~= s.subrange(i as int + 1, close as int));
        assert forall|k: int| 0 <= k < digits.len() implies '0' <= #[trigger] digits[k] <= '9' by {
            assert(digits[k] == s[i as int + 1 + k]);
        }
    }
}

/// Whether a term is what stands at some steps of the JSON that another writes.
spec fn walks(arg: Term, of: Term, done: Seq<Value>) -> bool {
    forall|w: World, at: Scope, s: Comes|
        #![trigger worth_any(w, arg, at, s)]
        texts(s) && parsed_alike(s) && worth_any(w, arg, at, s) ==> worth_any(
            w,
            of,
            at,
            walked(held_in(s), done),
        )
}

/// One more step of a walk is one more access.
proof fn lemma_walked_step(v: Comes, done: Seq<Value>, step: Value)
    ensures
        walked(v, done.push(step)) == indexed(walked(v, done), Type::Dyn, false, just(step)),
    decreases done.len(),
{
    reveal_with_fuel(walked, 2);
    let more = done.push(step);
    if done.len() == 0 {
        assert(more.drop_first() =~= Seq::<Value>::empty());
        assert(more[0] == step);
    } else {
        assert(more[0] == done[0]);
        assert(more.drop_first() =~= done.drop_first().push(step));
        lemma_walked_step(indexed(v, Type::Dyn, false, just(done[0])), done.drop_first(), step);
    }
}

/// What `parse_json` makes of one text.
#[verifier::spinoff_prover]
proof fn lemma_parse_value(e: Env, v: Value)
    requires
        one(v) is Str,
        read_json(meant(v)) matches Some(j) ==> formal::parses(j),
    ensures
        call(
            e,
            means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) },
            seq![v],
            false,
            nothing_own(),
        ) == Ok::<Value, Stop>(json_held(meant(v))),
{
    let f = means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) };
    let t = meant(v);
    assert(one(v) == Value::Str(t));
    assert(one(Value::Str(t)) == Value::Str(t));
    assert(as_text(one(v)) == Some(t));
    assert(group_text(Some(t)) == t);
    assert(!reads_lists(f));
    let args = seq![one(v)];
    assert(seq![v].map_values(|u: Value| one(u)) =~= args);
    assert(!some_missing(args)) by {
        assert forall|i: int| 0 <= i < args.len() implies !(#[trigger] args[i] is Missing) by {}
    }
    assert(!some_list(args, 0)) by {
        assert forall|i: int| 0 <= i < args.len() implies !(#[trigger] args[i] is List) by {}
    }
    reveal(function);
    reveal(call);
    let read = function(e, f, args, nothing_own());
    assert(origin_given(f, nothing_own()) is None);
    assert(taken(e, means::Choice::Set(OnFail::Missing)) == OnFail::Missing);
    assert(failed(OnFail::Missing) == Ok::<Value, Stop>(Value::Missing));
    assert(args[0] == Value::Str(t));
    assert(read == Ok::<Value, Stop>(json_held(t)));
    assert(call(e, f, seq![v], false, nothing_own()) == read);
}

/// `parse_json` of texts is what they hold.
proof fn lemma_parsed(w: World, arg: Term, r: Term, at: Scope, s: Comes)
    requires
        made_call(
            r,
            means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) },
            seq![arg],
        ),
        worth_any(w, arg, at, s),
        texts(s),
        parsed_alike(s),
    ensures
        worth_any(w, r, at, held_in(s)),
{
    let f = means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) };
    assert forall|out: Fate<Value>| #[trigger]
        of_each(seq![s], called(w.env, f, false))(out) implies held_in(s)(out) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(seq![s], fates) && out == match in_order(fates) {
                Ok(values) => called(w.env, f, false)(values),
                Err(stop) => Err::<Value, Stop>(stop),
            };
        assert(seq![s][0](fates[0]));
        assert(s(fates[0]));
        lemma_single(fates);
        if let Ok(v) = fates[0] {
            assert(s(Ok::<Value, Stop>(v)));
            lemma_parse_value(w.env, v);
            assert(just(json_held(meant(v)))(out));
        }
    }
    lemma_comes_through(w, r, f, seq![arg], at, seq![s], held_in(s));
}

/// A walk starts at what `parse_json` reads.
proof fn lemma_walk_parsed(arg: Term, r: Term, args: Seq<Term>)
    requires
        args == seq![arg],
        r.formal() == crate::made::call_json("parse_json"@, each_written_out(args)),
    ensures
        walks(arg, r, Seq::empty()),
{
    lemma_made_parse_json(r, args);
    assert forall|w: World, at: Scope, s: Comes|
        texts(s) && parsed_alike(s) && #[trigger] worth_any(w, arg, at, s) implies worth_any(
        w,
        r,
        at,
        walked(held_in(s), Seq::empty()),
    ) by {
        lemma_parsed(w, arg, r, at, s);
    }
}

/// A step by a name.
proof fn lemma_walk_member(arg: Term, of: Term, named: Term, r: Term, done: Seq<Value>, name: Text)
    requires
        walks(arg, of, done),
        is_member(of, named, r),
        forall|x: means::Term| #[trigger]
            says_term(named.formal(), x) ==> x == means::Term::Const(Value::Str(name)),
    ensures
        walks(arg, r, done.push(Value::Str(name))),
{
    assert forall|w: World, at: Scope, s: Comes|
        texts(s) && parsed_alike(s) && #[trigger] worth_any(w, arg, at, s) implies worth_any(
        w,
        r,
        at,
        walked(held_in(s), done.push(Value::Str(name))),
    ) by {
        let a = walked(held_in(s), done);
        lemma_text_worth(w, named, at, name);
        assert(worth_any(w, of, at, a));
        lemma_walked_step(held_in(s), done, Value::Str(name));
        assert forall|out: Fate<Value>| #[trigger] looked(a, name)(out) implies indexed(
            a,
            Type::Dyn,
            false,
            just(Value::Str(name)),
        )(out) by {
            lemma_named_means(a, Type::Dyn, name, out);
        }
        lemma_wider_worth_any(
            w,
            r,
            at,
            looked(a, name),
            walked(held_in(s), done.push(Value::Str(name))),
        );
    }
}

/// A step by a number.
proof fn lemma_walk_element(arg: Term, of: Term, r: Term, done: Seq<Value>, n: int)
    requires
        walks(arg, of, done),
        is_element(of, n, r),
    ensures
        walks(arg, r, done.push(Value::Int(n))),
{
    assert forall|w: World, at: Scope, s: Comes|
        texts(s) && parsed_alike(s) && #[trigger] worth_any(w, arg, at, s) implies worth_any(
        w,
        r,
        at,
        walked(held_in(s), done.push(Value::Int(n))),
    ) by {
        let a = walked(held_in(s), done);
        assert(worth_any(w, of, at, a));
        lemma_walked_step(held_in(s), done, Value::Int(n));
        assert forall|out: Fate<Value>| #[trigger] picked(a, n)(out) implies indexed(
            a,
            Type::Dyn,
            false,
            just(Value::Int(n)),
        )(out) by {
            lemma_picked_means(a, Type::Dyn, n, out);
        }
        lemma_wider_worth_any(w, r, at, picked(a, n), walked(held_in(s), done.push(Value::Int(n))));
    }
}

/// A walk, converted to a text, is what stands at the path.
proof fn lemma_at_path(rows: RowsSay, arg: Term, of: Term, x: Term, steps: Seq<Value>)
    requires
        walks(arg, of, steps),
        no_constant(of.formal()),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, of, at, may)
                ==> worth_any(
                w,
                x,
                at,
                as_written(
                    value_converted(q, may, Type::Dyn, Type::Str),
                    Type::Dyn,
                    Type::Str,
                    constant_in(of),
                ),
            ),
    ensures
        is_at_path(rows, arg, steps, x),
{
    assert forall|q: Asked, w: World, at: Scope, s: Comes|
        #![trigger asks(q, w, at), worth_any(w, arg, at, s)]
        q.rows == rows && asks(q, w, at) && texts(s) && parsed_alike(s) && worth_any(
            w,
            arg,
            at,
            s,
        ) implies worth_any(
        w,
        x,
        at,
        value_converted(q, walked(held_in(s), steps), Type::Dyn, Type::Str),
    ) by {
        let may = walked(held_in(s), steps);
        assert(worth_any(w, of, at, may));
        assert(constant_in(of) is None);
    }
}

/// Whether a path is one that the code reads, however deep.
pub(in crate::kql) open spec fn is_plain_path(path: Text) -> bool {
    &&& path.len() > 0 && path[0] == '$'
    &&& forall|i: int|
        0 <= i < path.len() ==> !(#[trigger] path[i] == '*' || path[i] == '?' || path[i] == '@'
            || path[i] == ' ' || path[i] == '"')
    &&& path_steps(path.drop_first()) matches Some(steps) && forall|i: int|
        0 <= i < steps.len() ==> is_a_step(#[trigger] steps[i])
}

/// Whether a name in `'` stands between two places.
spec fn is_quoted(s: Text, from: int, to: int) -> bool {
    from + 1 < to && s[from] == '\'' && s[to - 1] == '\''
}

/// Whether digits of a number of 64 bits stand between two places.
spec fn is_written_number(s: Text, from: int, to: int) -> bool {
    &&& from < to
    &&& forall|k: int| from <= k < to ==> '0' <= #[trigger] s[k] <= '9'
    &&& digits_value(s.subrange(from, to)) <= i64::MAX
}

/// The first digits write no more than all of them.
proof fn lemma_digits_grow(s: Text, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        digits_value(s.take(n)) <= digits_value(s),
    decreases s.len(),
{
    if n < s.len() {
        lemma_digits_grow(s.drop_last(), n);
        assert(s.drop_last().take(n) =~= s.take(n));
        assert(digits_value(s) >= digits_value(s.drop_last()));
    } else {
        assert(s.take(n) =~= s);
    }
}

/// The next step of a plain path that is read is one.
proof fn lemma_head_is_a_step(path: Text, done: Seq<Value>, i: nat)
    requires
        is_plain_path(path),
        i <= path.len(),
        path_steps(path.skip(i as int)) is Some,
        done + path_steps(path.skip(i as int))->0 == path_steps(path.drop_first())->0,
    ensures
        i < path.len() ==> path_steps(path.skip(i as int))->0.len() > 0 && is_a_step(
            path_steps(path.skip(i as int))->0[0],
        ),
{
    if i < path.len() {
        let p = path.skip(i as int);
        reveal_with_fuel(path_steps, 2);
        let rest = path_steps(p)->0;
        assert(rest.len() > 0);
        let all = path_steps(path.drop_first())->0;
        assert(all[done.len() as int] == rest[0]);
    }
}

/// A name after a dot of a plain path is not empty.
proof fn lemma_dot_is_read(s: Text, i: nat, end: nat)
    requires
        i < s.len(),
        s[i as int] == '.',
        end == next_step(s, i + 1),
        i + 1 <= end <= s.len(),
        path_steps(s.skip(i as int)) is Some,
        path_steps(s.skip(i as int))->0.len() > 0,
        is_a_step(path_steps(s.skip(i as int))->0[0]),
    ensures
        end != i + 1,
{
    let p = s.skip(i as int);
    reveal_with_fuel(path_steps, 2);
    assert(p[0] == '.');
    lemma_next_shift(s, i, 1);
    if end == i + 1 {
        assert(next_step(p, 1) == 1);
        assert(p.subrange(1, 1) =~= Seq::<char>::empty());
    }
}

/// Where a pair of characters is found, they stand.
proof fn lemma_found_pair(p: Text, a: char, b: char, from: nat)
    ensures
        find(p, seq![a, b], from) matches Some(n) ==> from <= n && n + 1 < p.len() && p[n as int]
            == a && p[n as int + 1] == b,
    decreases p.len() + 1 - from,
{
    if from <= p.len() {
        lemma_found_pair(p, a, b, from + 1);
        if starts(p.skip(from as int), seq![a, b]) {
            assert(p.skip(from as int).take(2)[0] == a);
            assert(p.skip(from as int).take(2)[1] == b);
        }
    }
}

/// A `[` of a path that the meaning reads is closed.
proof fn lemma_closed(s: Text, i: nat)
    requires
        i < s.len(),
        s[i as int] == '[',
        path_steps(s.skip(i as int)) is Some,
    ensures
        exists|k: int| i + 1 <= k < s.len() && #[trigger] s[k] == ']',
{
    let p = s.skip(i as int);
    reveal_with_fuel(path_steps, 2);
    assert(p[0] == '[');
    if p.len() > 2 && (p[1] == '\'' || p[1] == '"') {
        lemma_found_pair(p, p[1], ']', 2);
        let n = find(p, seq![p[1], ']'], 2)->0;
        assert(s[i as int + n as int + 1] == ']');
    } else {
        crate::called::lemma_find(p, ']', 1);
        let n = find(p, seq![']'], 1)->0;
        assert(s[i as int + n as int] == ']');
    }
}

/// What stands between the brackets of a plain path is a name in `'` or a number.
proof fn lemma_bracket_is_read(s: Text, i: nat, close: nat)
    requires
        i < s.len(),
        s[i as int] == '[',
        i + 1 <= close < s.len(),
        s[close as int] == ']',
        forall|k: int| i + 1 <= k < close ==> s[k] != ']',
        s[i as int + 1] != '"',
        path_steps(s.skip(i as int)) is Some,
        path_steps(s.skip(i as int))->0.len() > 0,
        is_a_step(path_steps(s.skip(i as int))->0[0]),
    ensures
        is_quoted(s, i as int + 1, close as int) || is_written_number(
            s,
            i as int + 1,
            close as int,
        ),
{
    let p = s.skip(i as int);
    reveal_with_fuel(path_steps, 2);
    assert(p[0] == '[');
    assert(p[1] == s[i as int + 1]);
    if p.len() > 2 && p[1] == '\'' {
        lemma_found_pair(p, '\'', ']', 2);
        let n = find(p, seq!['\'', ']'], 2)->0;
        let name = p.subrange(2, n as int);
        assert(path_steps(p)->0[0] == Value::Str(name));
        assert(s[i as int + n as int + 1] == ']');
        if close < i + n + 1 {
            let k = close - i;
            assert(p[k] == ']');
            if 2 <= k < n {
                assert(name[k - 2] == ']');
                assert(name.contains(']'));
            }
        }
        assert(close == i + n + 1);
        assert(s[close as int - 1] == p[n as int]);
    } else {
        crate::called::lemma_find(p, ']', 1);
        let n = find(p, seq![']'], 1)->0;
        assert(s[i as int + n as int] == ']');
        assert(p[close - i] == ']');
        assert(close == i + n);
        let digits = p.subrange(1, n as int);
        assert(digits =~= s.subrange(i as int + 1, close as int));
        assert(path_steps(p)->0[0] == Value::Int(digits_value(digits) as int));
        assert forall|k: int| i + 1 <= k < close implies '0' <= #[trigger] s[k] <= '9' by {
            assert(s[k] == digits[k - i - 1]);
        }
    }
}

} // verus!

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == text@,
)]
fn characters(text: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ == text@.take(iter.index() as int),
    ))]
    for c in text.chars() {
        out.push(c);
    }
    out
}

/// The text of the characters from one place to another.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn text_between(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to,
            to <= of@.len(),
            out@ == of@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        proof! {
            assert(of@.subrange(from as int, i as int + 1)
                =~= of@.subrange(from as int, i as int).push(of@[i as int]));
        }
        i += 1;
    }
    out
}

/// Whether the character at a place is this one.
#[verus_spec(r =>
    ensures
        r == (at < of@.len() && of@[at as int] == c),
)]
fn is_at(of: &[char], at: usize, c: char) -> bool {
    at < of.len() && of[at] == c
}

/// What replaces a match, `\1` being a group, as a module writes it. It reads
/// each group as the meaning's `$1` does, and is none for a `\` that no number
/// or `\` follows, which the meaning lets a module decline.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> t@ == braced(of@) && forall|m: means_text::Match|
            #[trigger] filled(t@, m) == filled(dollars(of@), m),
        r is None ==> odd_rewrite(of@),
)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_range_contains,
        reason = "Verus reads the comparisons, not `RangeInclusive::contains`"
    )
)]
fn rewritten(of: &str) -> Option<String> {
    let chars = characters(of);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars@.len(),
            chars@ == of@,
            braced(of@) == out@ + braced(of@.skip(i as int)),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        let c = chars[i];
        proof_decl! { let ghost before = out@; }
        proof! { reveal_with_fuel(braced, 2); }
        if c == '$' {
            out.push('$');
            out.push('$');
            proof! {
                assert(out@ =~= before + seq!['$', '$']);
                assert(of@.skip(i as int).skip(1) =~= of@.skip(i as int + 1));
            }
            i += 1;
        } else if c == '\\' {
            if i + 1 >= chars.len() {
                proof! { assert(of@[i as int] == '\\' && !(i + 1 < of@.len())); }
                return None;
            }
            let n = chars[i + 1];
            if n >= '0' && n <= '9' {
                out.push('$');
                out.push('{');
                out.push(n);
                out.push('}');
                proof! {
                    assert(out@ =~= before + seq!['$', '{', n, '}']);
                    assert(of@.skip(i as int).skip(2) =~= of@.skip(i as int + 2));
                }
                i += 2;
            } else if n == '\\' {
                out.push('\\');
                proof! {
                    assert(out@ =~= before + seq!['\\']);
                    assert(of@.skip(i as int).skip(2) =~= of@.skip(i as int + 2));
                }
                i += 2;
            } else {
                proof! { assert(of@[i as int] == '\\' && !('0' <= of@[i as int + 1] <= '9')); }
                return None;
            }
        } else {
            out.push(c);
            proof! {
                assert(out@ =~= before + seq![c]);
                assert(of@.skip(i as int).skip(1) =~= of@.skip(i as int + 1));
            }
            i += 1;
        }
    }
    proof! {
        assert(of@.skip(i as int) =~= Seq::<char>::empty());
        reveal_with_fuel(braced, 1);
        assert(out@ =~= braced(of@));
        assert forall|m: means_text::Match| #[trigger] filled(out@, m) == filled(dollars(of@), m) by {
            lemma_braced_filled(of@, m);
        }
    }
    Some(out)
}

verus! {

/// How many groups [`groups`] counts in a pattern: `None` for one that is not read, or that
/// takes more steps than an evaluation has. Which patterns those are is not said.
pub(in crate::kql) uninterp spec fn groups_counted(pattern: Text) -> Option<nat>;

} // verus!
/// How many groups of a pattern take a part of the text; `None` for one that is not read.
// unproved(library): that the count is a function of the pattern alone, which `groups_counted`
// names, follows from `pattern_groups` having no other input; the rest is its own contract.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == groups_counted(pattern@) is Some,
        r matches Some(many) ==> groups_counted(pattern@) == Some(many as nat)
            && (read_pattern(Dialect::Kusto, pattern@, Seq::empty(), Case::Exact, Asks::First) matches Some(of)
            && of.groups == many),
)]
pub(super) fn groups(pattern: &str) -> Option<usize> {
    pattern_groups(Dialect::Kusto, pattern, "", Case::Exact, Asks::First)
}

/// The steps of a plain path: `$.a[0]['b']`.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> path@.len() > 0 && path@[0] == '$' && (path_steps(
            path@.drop_first(),
        ) is Some ==> step_values(v@) == path_steps(path@.drop_first())->0),
        r is None ==> !is_plain_path(path@),
)]
fn steps(path: &str) -> Option<Vec<Constant>> {
    let chars = characters(path);
    if !is_at(&chars, 0, '$') {
        return None;
    }
    let mut out: Vec<Constant> = Vec::new();
    let mut i = 1;
    proof_decl! { let ghost whole = chars@.skip(1); }
    proof! { assert(whole =~= path@.drop_first()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= chars@.len(),
            whole == chars@.skip(1),
            chars@ == path@,
            path_steps(whole) is Some ==> path_steps(chars@.skip(i as int)) is Some
                && step_values(out@) + path_steps(chars@.skip(i as int))->0
                == path_steps(whole)->0,
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        proof! {
            if is_plain_path(path@) {
                lemma_head_is_a_step(path@, step_values(out@), i as nat);
            }
        }
        if chars[i] == '.' {
            let end = name_end(&chars, i + 1);
            proof! {
                if is_plain_path(path@) {
                    lemma_dot_is_read(chars@, i as nat, end as nat);
                }
            }
            if end == i + 1 || !is_plain_name(&chars, i + 1, end) {
                return None;
            }
            let name = text_between(&chars, i + 1, end);
            proof! {
                if path_steps(whole) is Some {
                    lemma_name_step(chars@, i as nat, end as nat, name@);
                    assert(step_values(out@.push(Constant::Text(name))) =~= step_values(out@)
                        + seq![Value::Str(name@)]);
                }
            }
            out.push(Constant::Text(name));
            i = end;
        } else if chars[i] == '[' {
            proof! {
                if is_plain_path(path@) {
                    lemma_closed(chars@, i as nat);
                }
            }
            let end = bracket_end(&chars, i + 1)?;
            proof! {
                if is_plain_path(path@) {
                    assert(chars@[i as int] != '"');
                    lemma_bracket_is_read(chars@, i as nat, end as nat);
                }
            }
            let step = in_brackets(&chars, i + 1, end)?;
            proof! {
                if path_steps(whole) is Some {
                    lemma_bracket_step(chars@, i as nat, end as nat, step);
                    assert(step_values(out@.push(step)) =~= step_values(out@)
                        + seq![step_value(step)]);
                }
            }
            out.push(step);
            i = end + 1;
        } else {
            proof! {
                reveal_with_fuel(path_steps, 2);
                assert(chars@.skip(i as int)[0] == chars@[i as int]);
            }
            return None;
        }
    }
    proof! {
        reveal_with_fuel(path_steps, 2);
        assert(chars@.skip(i as int) =~= Seq::<char>::empty());
        assert(path@.drop_first() =~= whole);
        if path_steps(whole) is Some {
            assert(step_values(out@) =~= path_steps(whole)->0);
        }
    }
    Some(out)
}

/// Where a name after a `.` ends: before the next `.` or `[`.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r == next_step(of@, from as nat),
        from <= r <= of@.len(),
)]
fn name_end(of: &[char], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            next_step(of@, from as nat) == next_step(of@, i as nat),
        decreases of@.len() - i,
    ))]
    while i < of.len() && of[i] != '.' && of[i] != '[' {
        proof! { reveal_with_fuel(next_step, 2); }
        i += 1;
    }
    i
}

/// Whether a name has none of the characters that a path reads.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r == forall|k: int|
            from <= k < to ==> !(#[trigger] of@[k] == '*' || of@[k] == '?' || of@[k] == '@'
                || of@[k] == ' '),
)]
fn is_plain_name(of: &[char], from: usize, to: usize) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to,
            to <= of@.len(),
            forall|k: int|
                from <= k < i ==> !(#[trigger] of@[k] == '*' || of@[k] == '?' || of@[k] == '@'
                    || of@[k] == ' '),
        decreases to - i,
    ))]
    while i < to {
        let c = of[i];
        if c == '*' || c == '?' || c == '@' || c == ' ' {
            return false;
        }
        i += 1;
    }
    true
}

/// Where the `]` that closes a step is.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r matches Some(at) ==> from <= at < of@.len() && of@[at as int] == ']' && forall|k: int|
            from <= k < at ==> of@[k] != ']',
        r is None ==> forall|k: int| from <= k < of@.len() ==> of@[k] != ']',
)]
fn bracket_end(of: &[char], from: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            forall|k: int| from <= k < i ==> of@[k] != ']',
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == ']' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The step between brackets: a name in `'`, or a number that is 0 at least,
/// written with digits alone.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r matches Some(c) ==> is_bracketed(c, of@, from as int, to as int),
        r is None ==> !is_quoted(of@, from as int, to as int) && !is_written_number(
            of@,
            from as int,
            to as int,
        ),
)]
fn in_brackets(of: &[char], from: usize, to: usize) -> Option<Constant> {
    if to - from > 1 && is_at(of, from, '\'') && is_at(of, to - 1, '\'') {
        return Some(Constant::Text(text_between(of, from + 1, to - 1)));
    }
    let n = digits_of(of, from, to)?;
    Some(Constant::Int(n))
}

/// The number that digits write, and none for what has any other character.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r matches Some(n) ==> n >= 0 && from < to && (forall|k: int|
            from <= k < to ==> '0' <= #[trigger] of@[k] <= '9') && n as int
            == digits_value(of@.subrange(from as int, to as int)),
        r is None ==> !is_written_number(of@, from as int, to as int),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_range_contains,
        reason = "Verus reads the comparisons, not `RangeInclusive::contains`"
    )
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::cast_lossless,
        reason = "Verus reads `as`, and the digit is below 10"
    )
)]
fn digits_of(of: &[char], from: usize, to: usize) -> Option<i64> {
    if from >= to {
        return None;
    }
    let mut n: i64 = 0;
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to,
            to <= of@.len(),
            n >= 0,
            forall|k: int| from <= k < i ==> '0' <= #[trigger] of@[k] <= '9',
            n as int == digits_value(of@.subrange(from as int, i as int)),
        decreases to - i,
    ))]
    while i < to {
        let c = of[i];
        if c < '0' || c > '9' {
            return None;
        }
        let digit = (c as u32 - '0' as u32) as i64;
        proof! {
            let sub = of@.subrange(from as int, i as int + 1);
            assert(sub.drop_last() =~= of@.subrange(from as int, i as int));
            assert(sub.last() == c);
            if is_written_number(of@, from as int, to as int) {
                let all = of@.subrange(from as int, to as int);
                assert(all.take(i as int + 1 - from as int) =~= sub);
                lemma_digits_grow(all, i as int + 1 - from as int);
            }
        }
        n = n.checked_mul(10)?.checked_add(digit)?;
        i += 1;
    }
    Some(n)
}

/// A format of `format_datetime` in strftime's letters; `None` for one with a
/// specifier those do not have.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> strf(format@) == Some(t@),
)]
fn strftime(format: &str) -> Option<String> {
    let chars = characters(format);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(chars@.skip(0) =~= chars@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars@.len(),
            chars@ == format@,
            strf(chars@.skip(i as int)) is Some ==> strf(chars@) == Some(
                out@ + strf(chars@.skip(i as int))->0,
            ),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        let c = chars[i];
        proof_decl! { let ghost before = out@; }
        proof! { reveal_with_fuel(strf, 2); }
        if stands_for_itself(c) {
            out.push(c);
            proof! {
                assert(out@ =~= before + seq![c]);
                assert(chars@.skip(i as int).skip(1) =~= chars@.skip(i as int + 1));
                if strf(chars@.skip(i as int + 1)) is Some {
                    assert(strf(chars@.skip(i as int)) == Some(
                        seq![c] + strf(chars@.skip(i as int + 1))->0,
                    ));
                    assert(out@ + strf(chars@.skip(i as int + 1))->0 =~= before + (seq![c]
                        + strf(chars@.skip(i as int + 1))->0));
                }
            }
            i += 1;
        } else {
            let mut end = i + 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < end <= chars@.len(),
                    forall|k: int| i <= k < end ==> chars@[k] == c,
                decreases chars@.len() - end,
            ))]
            while end < chars.len() && chars[end] == c {
                end += 1;
            }
            proof! {
                let sk = chars@.skip(i as int);
                assert forall|k: int| 0 <= k < (end - i) implies sk[k] == c by {
                    assert(sk[k] == chars@[i as int + k]);
                }
                if end < chars@.len() {
                    assert(sk[(end - i) as int] == chars@[end as int]);
                }
                lemma_run_is(sk, c, (end - i) as nat);
            }
            let letters = specifier(c, end - i)?;
            out.push_str(letters);
            proof! {
                let sk = chars@.skip(i as int);
                assert(sk.skip((end - i) as int) =~= chars@.skip(end as int));
                if strf(chars@.skip(end as int)) is Some {
                    assert(strf(sk) == Some(letters@ + strf(chars@.skip(end as int))->0));
                    assert(out@ + strf(chars@.skip(end as int))->0 =~= before + (letters@
                        + strf(chars@.skip(end as int))->0));
                }
            }
            i = end;
        }
    }
    proof! {
        assert(chars@.skip(i as int) =~= Seq::<char>::empty());
        reveal_with_fuel(strf, 2);
        assert(strf(chars@.skip(i as int)) == Some(Seq::<char>::empty()));
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    if out.is_empty() { None } else { Some(out) }
}

/// The letters of strftime for a run of one letter.
#[verus_spec(r =>
    ensures
        r matches Some(l) ==> letters_of(letter, run as nat) == Some(l@),
        r is None ==> letters_of(letter, run as nat) is None,
)]
fn specifier(letter: char, run: usize) -> Option<&'static str> {
    proof! {
        reveal_strlit("%Y");
        reveal_strlit("%y");
        reveal_strlit("%m");
        reveal_strlit("%d");
        reveal_strlit("%H");
        reveal_strlit("%I");
        reveal_strlit("%M");
        reveal_strlit("%S");
        reveal_strlit("%p");
        reveal_strlit("%3f");
        reveal_strlit("%6f");
    }
    if letter == 'y' && run == 4 {
        Some("%Y")
    } else if letter == 'y' && run == 2 {
        Some("%y")
    } else if letter == 'M' && run == 2 {
        Some("%m")
    } else if letter == 'd' && run == 2 {
        Some("%d")
    } else if letter == 'H' && run == 2 {
        Some("%H")
    } else if letter == 'h' && run == 2 {
        Some("%I")
    } else if letter == 'm' && run == 2 {
        Some("%M")
    } else if letter == 's' && run == 2 {
        Some("%S")
    } else if letter == 't' && run == 2 {
        Some("%p")
    } else if letter == 'f' && run == 3 {
        Some("%3f")
    } else if letter == 'f' && run == 6 {
        Some("%6f")
    } else {
        None
    }
}

/// Whether a format gives a character as it is.
#[verus_spec(r =>
    ensures
        r == delimiter(c),
)]
fn stands_for_itself(c: char) -> bool {
    c == ' '
        || c == '/'
        || c == '-'
        || c == ':'
        || c == ','
        || c == '.'
        || c == '_'
        || c == '['
        || c == ']'
}

/// A text as JSON writes it.
#[verus_spec(r =>
    ensures
        r@ == formal::quoted(of@),
)]
fn quoted(of: &str) -> String {
    let chars = characters(of);
    let mut out = String::new();
    out.push('"');
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars@.len(),
            chars@ == of@,
            out@ == seq!['"'] + chars@.take(i as int).map_values(|c: char| formal::escaped(c)).flatten(),
        decreases chars@.len() - i,
    ))]
    while i < chars.len() {
        let c = chars[i];
        escape_into(&mut out, c);
        proof! {
            lemma_escaped_push(chars@.take(i as int), c);
            assert(chars@.take(i as int + 1) =~= chars@.take(i as int).push(c));
        }
        i += 1;
    }
    out.push('"');
    proof! {
        assert(chars@.take(i as int) =~= of@);
        assert(out@ =~= formal::quoted(of@));
    }
    out
}

/// A character inside a string, as JSON writes it.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + formal::escaped(c),
)]
fn escape_into(out: &mut String, c: char) {
    if c == '"' {
        out.push('\\');
        out.push('"');
    } else if c == '\\' {
        out.push('\\');
        out.push('\\');
    } else if c == '\u{8}' {
        out.push('\\');
        out.push('b');
    } else if c == '\t' {
        out.push('\\');
        out.push('t');
    } else if c == '\n' {
        out.push('\\');
        out.push('n');
    } else if c == '\u{c}' {
        out.push('\\');
        out.push('f');
    } else if c == '\r' {
        out.push('\\');
        out.push('r');
    } else if (c as u32) < 0x20 {
        let n = c as u32;
        out.push('\\');
        out.push('u');
        out.push('0');
        out.push('0');
        out.push(hex_digit(n / 16));
        out.push(hex_digit(n % 16));
    } else {
        out.push(c);
    }
}

/// The character that writes a number below 16.
#[verus_spec(r =>
    requires
        n < 16,
    ensures
        r == formal::hex(n as int),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::cast_possible_truncation, reason = "`n` is below 16")
)]
fn hex_digit(n: u32) -> char {
    if n < 10 {
        (48 + n) as u8 as char
    } else {
        (87 + n) as u8 as char
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_bag_name_is_written_as_json_writes_it() {
        assert_eq!(
            quoted("a\u{8}\t\n\u{c}\r\"\\\u{1}\u{1f}é"),
            "\"a\\b\\t\\n\\f\\r\\\"\\\\\\u0001\\u001fé\""
        );
    }

    #[test]
    fn a_path_takes_names_and_numbers_and_nothing_else() {
        let step = |path: &str| steps(path).map(|v| v.len());
        assert_eq!(step("$"), Some(0));
        assert_eq!(step("$.a[0]['b'].c"), Some(4));
        assert_eq!(step("$.a[+5]"), None);
        assert_eq!(step("$.a[-1]"), None);
        assert_eq!(step("$.a[]"), None);
        assert_eq!(step("$.a['b"), None);
        assert_eq!(step("$..a"), None);
        assert_eq!(step("$.a b"), None);
        assert_eq!(step("a"), None);
        assert_eq!(step("$.a[99999999999999999999]"), None);
    }

    #[test]
    fn groups_are_counted_as_kusto_counts_them() {
        for (pattern, count) in [
            ("a", Some(0)),
            ("(a)(?:b)(?i)", Some(1)),
            (r"\((a)", Some(1)),
            ("[(](a)(?P<n>b)", Some(2)),
            (r"\Q[\E(a)", Some(1)),
            ("[[:alpha:][](b)", Some(1)),
            ("(?=a)(b)", None),
        ] {
            assert_eq!(groups(pattern), count, "{pattern}");
        }
    }

    #[test]
    fn a_format_with_an_unpadded_part_has_no_other_spelling() {
        assert_eq!(
            strftime("yyyy-MM-dd HH:mm:ss.fff").as_deref(),
            Some("%Y-%m-%d %H:%M:%S.%3f")
        );
        assert_eq!(strftime("y-M-d"), None);
    }

    #[test]
    fn a_format_writes_each_run_as_its_letters_and_a_delimiter_as_itself() {
        assert_eq!(
            strftime("hh:mm tt, [yy]//ffffff.fff--").as_deref(),
            Some("%I:%M %p, [%y]//%6f.%3f--")
        );
        assert_eq!(strftime(""), None);
        assert_eq!(strftime("yyy"), None);
        assert_eq!(strftime("yyyyy"), None);
        assert_eq!(strftime("ff"), None);
        assert_eq!(strftime("dd%"), None);
    }

    #[test]
    fn a_trim_takes_a_pattern_that_has_no_parenthesis_to_close() {
        assert!(is_plain_pattern("[ \\t]+|x"));
        assert!(is_plain_pattern("a\\"));
        assert!(!is_plain_pattern("(a|b)"));
        assert!(!is_plain_pattern("a)|(?:b"));
        assert!(!is_plain_pattern("\\Qa"));
        assert!(!is_plain_pattern("a\\E"));
        assert_eq!(at_the_start("x"), "^(?:x)");
        assert_eq!(at_the_end("x"), "(?:x)$");
    }

    #[test]
    fn a_rewrite_keeps_a_dollar_sign() {
        assert_eq!(rewritten(r"[\1]$x\\").as_deref(), Some(r"[${1}]$$x\"));
        assert_eq!(rewritten(r"\n"), None);
    }
}
