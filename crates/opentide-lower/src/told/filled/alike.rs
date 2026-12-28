//! What differs in the terms of an object alone changes nothing of a function,
//! and a call asks its function's own term or predicate for its values alone.

use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Env, Fate, each};
use opentide_semantics::form::{self, Readers, only};
use opentide_semantics::function::{call, function};
use opentide_semantics::json as formal;
use opentide_semantics::lineage::each_same;
use opentide_semantics::module::{Choice, Function};
use opentide_semantics::value::Value;
use opentide_semantics::words::{OnFail, OnUrlFail};
use vstd::prelude::*;

use crate::told::lemma_each;

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a key holds terms or predicates, in an object that a function or a
/// test reads.
pub open spec fn moving(key: Seq<char>) -> bool {
    key == "args"@ || key == "do"@ || key == "where"@ || key == "origin"@ || key == "test"@ || key
        == "values"@
}

/// Whether two objects have the same keys, and the same under each that holds
/// no term.
pub open spec fn options_alike(a: formal::Json, b: formal::Json) -> bool {
    &&& forall|key: Seq<char>| !moving(key) ==> #[trigger] get(a, key) == get(b, key)
    &&& forall|key: Seq<char>| #[trigger] has_key(a, key) == has_key(b, key)
    &&& forall|keys: Seq<Seq<char>>| #[trigger] only(a, keys) == only(b, keys)
}

} // verus!
/// One lemma for each function whose options hold no term.
macro_rules! alike {
    ($($lemma:ident: $form:ident [$($name:literal)*];)*) => { verus! { $(
        proof fn $lemma(r: Readers, q: Readers, a: formal::Json, b: formal::Json)
            requires
                options_alike(a, b),
            ensures
                form::$form(r, a) == form::$form(q, b),
        {
            letters!["args" "do" "where" "origin" "test" "values" $($name)*];
            reveal(form::$form);
        }
    )* } };
}

alike! {
    alike_lower: lower_form ["case"];
    alike_upper: upper_form ["case"];
    alike_length: length_form ["unit"];
    alike_substring: substring_form ["unit"];
    alike_concat: concat_form ["missing"];
    alike_trim: trim_form ["chars" "side"];
    alike_replace: replace_form ["dialect" "flags" "case" "first"];
    alike_capture: capture_form ["pattern" "dialect" "case" "flags" "group" "no_match" "all" "max"];
    alike_truncate: truncate_form ["max" "unit" "past"];
    alike_cast: cast_form ["to" "on_fail" "unit" "fraction"];
    alike_divide: divide_form ["result"];
    alike_modulo: modulo_form ["result"];
    alike_log: log_form ["base"];
    alike_round: round_form ["half" "digits"];
    alike_coalesce: coalesce_form ["empty"];
    alike_date_diff: date_diff_form ["unit" "count" "zone"];
    alike_date_part: date_part_form ["part" "zone"];
    alike_format_time: format_time_form ["format" "zone"];
    alike_parse_time: parse_time_form ["format" "zone" "on_fail"];
    alike_format_number: format_number_form ["base" "width" "decimals" "case" "separator" "negative"];
    alike_parse_json: parse_json_form ["on_fail"];
    alike_url_decode: url_decode_form ["plus" "on_fail" "charset"];
    alike_base64_decode: base64_decode_form ["on_fail" "charset"];
    alike_hex_decode: hex_decode_form ["on_fail" "charset"];
    alike_hash: hash_form ["algorithm"];
}

verus! {

/// Whether a call's function is one whose own term or predicate is read from
/// its object.
pub open spec fn holds_a_part(j: formal::Json) -> bool {
    get(j, "call"@) matches Some(formal::Json::Str(name)) && (name == "list_map"@ || name
        == "list_filter"@ || name == "bin"@)
}

/// A call of one of those three is read by its own form.
#[verifier::spinoff_prover]
pub proof fn lemma_part_named(r: Readers, j: formal::Json)
    requires
        holds_a_part(j),
    ensures
        form::function_form(r, j) == if get(j, "call"@) == Some(formal::Json::Str("list_map"@)) {
            form::list_map_form(r, j)
        } else if get(j, "call"@) == Some(formal::Json::Str("list_filter"@)) {
            form::list_filter_form(r, j)
        } else {
            form::bin_form(r, j)
        },
{
    hide(form::plain);
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split"
        "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor"
        "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff"
        "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list"
        "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
        "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode"
        "hex_decode" "hash"];
    reveal(form::function_form);
}

/// The calls that write a large argument once are read by their own forms.
#[verifier::spinoff_prover]
pub proof fn lemma_once_named(r: Readers, j: formal::Json)
    requires
        get(j, "call"@) matches Some(formal::Json::Str(name)) && (name == "list"@ || name == "get"@
            || name == "coalesce"@),
    ensures
        get(j, "call"@) == Some(formal::Json::Str("list"@)) ==> form::function_form(r, j)
            == form::plain(j, Function::List),
        get(j, "call"@) == Some(formal::Json::Str("get"@)) ==> form::function_form(r, j)
            == form::plain(j, Function::Get),
        get(j, "call"@) == Some(formal::Json::Str("coalesce"@)) ==> form::function_form(r, j)
            == form::coalesce_form(r, j),
{
    hide(form::plain);
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split"
        "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor"
        "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff"
        "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get"
        "list"];
    reveal(form::function_form);
}

/// Any other function is read the same from two objects that differ in their
/// terms alone.
#[verifier::spinoff_prover]
pub proof fn lemma_function_alike(r: Readers, q: Readers, a: formal::Json, b: formal::Json)
    requires
        options_alike(a, b),
        !holds_a_part(a),
    ensures
        form::function_form(r, a) == form::function_form(q, b),
{
    letters!["args" "do" "where" "origin" "test" "values" "call" "lists"];
    reveal(form::function_form);
    assert(get(a, "call"@) == get(b, "call"@));
    alike_lower(r, q, a, b);
    alike_upper(r, q, a, b);
    alike_length(r, q, a, b);
    alike_substring(r, q, a, b);
    alike_concat(r, q, a, b);
    alike_trim(r, q, a, b);
    alike_replace(r, q, a, b);
    alike_capture(r, q, a, b);
    alike_truncate(r, q, a, b);
    alike_cast(r, q, a, b);
    alike_divide(r, q, a, b);
    alike_modulo(r, q, a, b);
    alike_log(r, q, a, b);
    alike_round(r, q, a, b);
    alike_coalesce(r, q, a, b);
    alike_date_diff(r, q, a, b);
    alike_date_part(r, q, a, b);
    alike_format_time(r, q, a, b);
    alike_parse_time(r, q, a, b);
    alike_format_number(r, q, a, b);
    alike_parse_json(r, q, a, b);
    alike_url_decode(r, q, a, b);
    alike_base64_decode(r, q, a, b);
    alike_hex_decode(r, q, a, b);
    alike_hash(r, q, a, b);
}

/// Whether a function has a term or a predicate of its own, which it asks of
/// each element or of the scope of the call.
pub open spec fn takes_part(f: Function) -> bool {
    f is ListMap || f is ListFilter || f is Bin
}

/// Whether a function says nothing of stopping its run: where it cannot read its
/// value it gives `missing`.
pub open spec fn safe(f: Function) -> bool {
    match f {
        Function::Cast { on_fail, .. } => on_fail == Choice::Set(OnFail::Missing),
        Function::ParseTime { on_fail, .. } => on_fail == Choice::Set(OnFail::Missing),
        Function::ParseJson { on_fail } => on_fail == Choice::Set(OnFail::Missing),
        Function::Base64Decode { on_fail, .. } => on_fail == Choice::Set(OnFail::Missing),
        Function::HexDecode { on_fail, .. } => on_fail == Choice::Set(OnFail::Missing),
        Function::UrlDecode { on_fail, .. } => on_fail == Choice::Set(OnUrlFail::Missing),
        _ => true,
    }
}

} // verus!
/// One lemma for each function: what is read of an object with no `on_fail`
/// is a safe one, and it has a part of its own only if it is one of the three.
macro_rules! read_safe {
    ($($lemma:ident: $form:ident $takes:literal;)*) => { verus! { $(
        proof fn $lemma(r: Readers, j: formal::Json)
            requires
                get(j, "on_fail"@) is None,
            ensures
                form::$form(r, j) matches Some(f) ==> safe(f) && takes_part(f) == $takes,
        {
            reveal(form::$form);
        }
    )* } };
}

read_safe! {
    safe_lower: lower_form false;
    safe_upper: upper_form false;
    safe_length: length_form false;
    safe_substring: substring_form false;
    safe_concat: concat_form false;
    safe_trim: trim_form false;
    safe_replace: replace_form false;
    safe_capture: capture_form false;
    safe_truncate: truncate_form false;
    safe_cast: cast_form false;
    safe_divide: divide_form false;
    safe_modulo: modulo_form false;
    safe_log: log_form false;
    safe_round: round_form false;
    safe_coalesce: coalesce_form false;
    safe_bin: bin_form true;
    safe_date_diff: date_diff_form false;
    safe_date_part: date_part_form false;
    safe_format_time: format_time_form false;
    safe_parse_time: parse_time_form false;
    safe_format_number: format_number_form false;
    safe_parse_json: parse_json_form false;
    safe_list_map: list_map_form true;
    safe_list_filter: list_filter_form true;
    safe_url_decode: url_decode_form false;
    safe_base64_decode: base64_decode_form false;
    safe_hex_decode: hex_decode_form false;
    safe_hash: hash_form false;
}

verus! {

/// Whether a call names one of the functions whose options may say that its run
/// fails.
pub open spec fn may_fail(j: formal::Json) -> bool {
    get(j, "call"@) matches Some(formal::Json::Str(name)) && (name == "cast"@ || name
        == "parse_time"@ || name == "parse_json"@ || name == "url_decode"@ || name
        == "base64_decode"@ || name == "hex_decode"@)
}

/// A function read from an object with no `on_fail` is a safe one, and one that
/// is none of the three with a part of their own has none.
#[verifier::spinoff_prover]
pub proof fn lemma_read_safe(r: Readers, j: formal::Json, f: Function)
    requires
        form::function_form(r, j) == Some(f),
        get(j, "on_fail"@) is None,
    ensures
        safe(f),
        !holds_a_part(j) ==> !takes_part(f),
{
    if may_fail(j) {
        lemma_failing_safe(r, j, f);
    } else {
        lemma_others_safe(r, j, f);
    }
}

/// Those that may say it say nothing.
#[verifier::spinoff_prover]
proof fn lemma_failing_safe(r: Readers, j: formal::Json, f: Function)
    requires
        form::function_form(r, j) == Some(f),
        get(j, "on_fail"@) is None,
        may_fail(j),
    ensures
        safe(f),
        !takes_part(f),
{
    let name = get(j, "call"@)->0->Str_0;
    letters!["cast" "parse_time" "parse_json" "url_decode" "base64_decode" "hex_decode" "lower"
        "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate"];
    reveal(form::function_form);
    safe_cast(r, j);
    safe_parse_time(r, j);
    safe_parse_json(r, j);
    safe_url_decode(r, j);
    safe_base64_decode(r, j);
    safe_hex_decode(r, j);
}

/// No other has such an option.
#[verifier::spinoff_prover]
proof fn lemma_others_safe(r: Readers, j: formal::Json, f: Function)
    requires
        form::function_form(r, j) == Some(f),
        get(j, "on_fail"@) is None,
        !may_fail(j),
    ensures
        safe(f),
        !holds_a_part(j) ==> !takes_part(f),
{
    hide(safe);
    hide(takes_part);
    hide(form::plain);
    reveal(form::function_form);
    assert forall|g: Function|
        !(g is Cast || g is ParseTime || g is ParseJson || g is Base64Decode || g is HexDecode
            || g is UrlDecode) && !(g is ListMap || g is ListFilter || g is Bin)
            && #[trigger] form::plain(j, g) == Some(f) implies safe(f) && !takes_part(f) by {
        reveal(form::plain);
        reveal(safe);
        reveal(takes_part);
    }
    safe_lower(r, j);
    safe_upper(r, j);
    safe_length(r, j);
    safe_substring(r, j);
    safe_concat(r, j);
    safe_trim(r, j);
    safe_replace(r, j);
    safe_capture(r, j);
    safe_truncate(r, j);
    safe_divide(r, j);
    safe_modulo(r, j);
    safe_log(r, j);
    safe_round(r, j);
    safe_coalesce(r, j);
    safe_bin(r, j);
    safe_date_diff(r, j);
    safe_date_part(r, j);
    safe_format_time(r, j);
    safe_format_number(r, j);
    safe_list_map(r, j);
    safe_list_filter(r, j);
    safe_hash(r, j);
}

/// Whether two functions differ in their own term or predicate alone.
pub open spec fn same_but_inner(f: Function, g: Function) -> bool {
    match f {
        Function::ListMap { name, .. } => g matches Function::ListMap { name: other, .. } && other
            == name,
        Function::ListFilter { name, .. } => g matches Function::ListFilter { name: other, .. }
            && other == name,
        Function::Bin { width, origin } => g matches Function::Bin { width: w, origin: o } && w
            == width && (o is Some <==> origin is Some),
        _ => f == g,
    }
}

/// What such functions give for the same values is the same.
#[verifier::spinoff_prover]
proof fn lemma_own_value(
    e: Env,
    f: Function,
    g: Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        same_but_inner(f, g),
    ensures
        function(e, f, args, inner) == function(e, g, args, inner),
{
    reveal(function);
}

/// A call gives the same for two such functions whose own parts give the same.
#[verifier::spinoff_prover]
pub proof fn lemma_call_alike(
    e: Env,
    f: Function,
    g: Function,
    values: Seq<Value>,
    each_element: bool,
    h: spec_fn(int, Value) -> Fate<Value>,
    k: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        same_but_inner(f, g),
        forall|i: int, x: Value| #[trigger] h(i, x) == k(i, x),
    ensures
        call(e, f, values, each_element, h) == call(e, g, values, each_element, k),
{
    reveal(call);
    assert(h =~= k);
    assert forall|args: Seq<Value>| #[trigger]
        function(e, f, args, h) == function(e, g, args, h) by {
        lemma_own_value(e, f, g, args, h);
    }
    broadcast use each_same;

}

/// A safe function stops nothing that its own part does not.
#[verifier::spinoff_prover]
proof fn lemma_own_ok(
    e: Env,
    f: Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        safe(f),
        forall|i: int, x: Value| (#[trigger] inner(i, x)) is Ok,
    ensures
        function(e, f, args, inner) is Ok,
{
    reveal(function);
    let v = args[0];
    match f {
        Function::ListMap { .. } => {
            let n = opentide_semantics::value::listed(v).len();
            let of = |i: int| inner(i, opentide_semantics::value::listed(v)[i]);
            lemma_each(n, of);
        },
        Function::ListFilter { .. } => {
            let n = opentide_semantics::value::listed(v).len();
            let of = |i: int| inner(i, opentide_semantics::value::listed(v)[i]);
            lemma_each(n, of);
        },
        _ => {},
    }
}

/// The same of a call.
#[verifier::spinoff_prover]
pub proof fn lemma_call_ok(
    e: Env,
    f: Function,
    values: Seq<Value>,
    each_element: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        safe(f),
        forall|i: int, x: Value| (#[trigger] inner(i, x)) is Ok,
    ensures
        call(e, f, values, each_element, inner) is Ok,
{
    reveal(call);
    assert forall|args: Seq<Value>| (#[trigger] function(e, f, args, inner)) is Ok by {
        lemma_own_ok(e, f, args, inner);
    }
    assert forall|n: nat, of: spec_fn(int) -> Fate<Value>|
        (forall|i: int| 0 <= i < n ==> (#[trigger] of(i)) is Ok) implies (#[trigger] each(
        n,
        of,
    )) is Ok by {
        lemma_each(n, of);
    }
}

} // verus!
