//! What the steps of `texts` and of the dates in `calls` rest on: the constant
//! that a term writes, and how the calls that are made there are read.
use opentide_semantics::alike::lemma_word;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, both, each};
use opentide_semantics::form;
use opentide_semantics::function::{
    between, call, function, length, reads_lists, some_list, some_missing,
};
use opentide_semantics::json as formal;
use opentide_semantics::json::value_of;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::module::CaptureGroup;
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::OnFail;
use opentide_semantics::words::Word;
use opentide_semantics::words::{Case, DateCount, DatePart, DateUnit, Dialect, NoMatch, TextUnit};
use vstd::prelude::*;

use crate::called::{lemma_called, lemma_calls, lemma_option, made_call};
use crate::form::{Constant, Term, Value as _};
use crate::made::constant_says;
use crate::made::{Reads as _, put_in};
use crate::made::{call_json, each as each_written, lemma_read_term, says_function, says_term};
use crate::told::lemma_each;
use crate::told::outcomes::drafts::{
    lemma_call_worth_any, lemma_constant_worth_any, lemma_plain_worth_any, lemma_wider_worth_any,
};
use crate::told::outcomes::{Comes, called, drawn, in_order, just, no_own, of_each, worth_any};

#[cfg_attr(
    verus_keep_ghost,
    allow(unused_macros, reason = "the erased proofs are its only users")
)]
macro_rules! each_reveal {
    () => { verus_proof_expr! {{ reveal_strlit("lower"); reveal_strlit("upper"); reveal_strlit("length"); reveal_strlit("substring"); reveal_strlit("concat"); reveal_strlit("trim"); reveal_strlit("replace"); reveal_strlit("capture"); reveal_strlit("split"); reveal_strlit("join"); reveal_strlit("truncate"); reveal_strlit("cast"); reveal_strlit("add"); reveal_strlit("subtract"); reveal_strlit("multiply"); reveal_strlit("divide"); reveal_strlit("modulo"); reveal_strlit("abs"); reveal_strlit("floor"); reveal_strlit("ceil"); reveal_strlit("sqrt"); reveal_strlit("log"); reveal_strlit("pow"); reveal_strlit("round"); reveal_strlit("least"); reveal_strlit("greatest"); reveal_strlit("coalesce"); reveal_strlit("bin"); reveal_strlit("date_diff"); reveal_strlit("date_part"); reveal_strlit("format_time"); reveal_strlit("parse_time"); reveal_strlit("format_number"); reveal_strlit("parse_json"); reveal_strlit("to_json"); reveal_strlit("get"); reveal_strlit("list"); reveal_strlit("size"); reveal_strlit("list_distinct"); reveal_strlit("list_sort"); reveal_strlit("list_sum"); reveal_strlit("list_concat"); reveal_strlit("list_zip"); reveal_strlit("reverse"); reveal_strlit("bit_and"); reveal_strlit("bit_or"); reveal_strlit("bit_xor"); reveal_strlit("sin"); reveal_strlit("cos"); reveal_strlit("tan"); reveal_strlit("asin"); reveal_strlit("acos"); reveal_strlit("atan"); reveal_strlit("exp"); reveal_strlit("atan2"); reveal_strlit("type_of"); reveal_strlit("index_of"); reveal_strlit("slice"); reveal_strlit("entries"); reveal_strlit("list_map"); reveal_strlit("list_filter"); reveal_strlit("url_decode"); reveal_strlit("base64_decode"); reveal_strlit("hex_decode"); reveal_strlit("hash"); reveal_strlit("args"); reveal_strlit("lists"); reveal_strlit("field"); reveal_strlit("const"); reveal_strlit("row"); reveal_strlit("unit"); reveal_strlit("case"); reveal_strlit("dialect"); reveal_strlit("flags"); reveal_strlit("first"); reveal_strlit("pattern"); reveal_strlit("group"); reveal_strlit("no_match"); reveal_strlit("all"); reveal_strlit("max"); reveal_strlit("empty"); reveal_strlit("part"); reveal_strlit("zone"); reveal_strlit("count"); reveal_strlit("format"); reveal_strlit("on_fail"); reveal_strlit("missing"); }} };
}

pub(in crate::kql) use each_reveal;

pub(in crate::kql) use crate::kql::own::{constant_int, constant_text};

verus! {

/// Whether each value that may come is a text. A module's functions of texts
/// give nothing for nothing, where KQL takes it for "".
pub(in crate::kql) open spec fn texts(may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger] may(f) ==> (f matches Ok(v) ==> one(v) is Str)
}

// ------------------------------------------------------------------ calls
/// A call of a core function comes to whatever `more` has of each outcome of
/// its function.
pub(in crate::kql) proof fn lemma_comes_through(
    w: World,
    r: Term,
    f: means::Function,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
    more: Comes,
)
    requires
        no_own(f),
        made_call(r, f, args),
        args.len() == may.len(),
        forall|i: int| 0 <= i < args.len() ==> worth_any(w, #[trigger] args[i], at, may[i]),
        forall|out: Fate<Value>| #[trigger]
            of_each(may, called(w.env, f, false))(out) ==> more(out),
    ensures
        worth_any(w, r, at, more),
{
    lemma_call_worth_any(w, r, f, false, args, at, may);
    lemma_wider_worth_any(w, r, at, of_each(may, called(w.env, f, false)), more);
}

/// Of two parts: the stop that wins, or both values.
pub(in crate::kql) proof fn lemma_two(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 2,
    ensures
        each(fates.len(), |i: int| fates[i]) == (match both(fates[0], fates[1]) {
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
            Ok((a, b)) => Ok(seq![a, b]),
        }),
{
    reveal_with_fuel(each, 3);
    let f = |i: int| fates[i];
    assert(f(0) == fates[0] && f(1) == fates[1]);
    if let (Ok(a), Ok(b)) = (fates[0], fates[1]) {
        assert(Seq::<Value>::empty().push(a).push(b) =~= seq![a, b]);
    }
}

/// Of three.
pub(in crate::kql) proof fn lemma_three(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 3,
    ensures
        each(fates.len(), |i: int| fates[i]) == (match both(both(fates[0], fates[1]), fates[2]) {
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
            Ok(((a, b), c)) => Ok(seq![a, b, c]),
        }),
{
    reveal_with_fuel(each, 4);
    let f = |i: int| fates[i];
    assert(f(0) == fates[0] && f(1) == fates[1] && f(2) == fates[2]);
    if let (Ok(a), Ok(b), Ok(c)) = (fates[0], fates[1], fates[2]) {
        assert(Seq::<Value>::empty().push(a).push(b).push(c) =~= seq![a, b, c]);
    }
}

/// Of one.
pub(in crate::kql) proof fn lemma_single(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 1,
    ensures
        each(fates.len(), |i: int| fates[i]) == (match fates[0] {
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
            Ok(a) => Ok(seq![a]),
        }),
{
    reveal_with_fuel(each, 2);
    let f = |i: int| fates[i];
    assert(f(0) == fates[0]);
    if let Ok(a) = fates[0] {
        assert(Seq::<Value>::empty().push(a) =~= seq![a]);
    }
}

// ------------------------------------------------------------------ how calls are read
/// A call of `split`.
pub(in crate::kql) proof fn lemma_made_split(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("split"@, each_written(args)),
    ensures
        made_call(r, means::Function::Split, args),
{
    each_reveal!();
    lemma_calls("split"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Split
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "split"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `add`.
pub(in crate::kql) proof fn lemma_made_add(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("add"@, each_written(args)),
    ensures
        made_call(r, means::Function::Add, args),
{
    each_reveal!();
    lemma_calls("add"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Add
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "add"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `subtract`.
pub(in crate::kql) proof fn lemma_made_subtract(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("subtract"@, each_written(args)),
    ensures
        made_call(r, means::Function::Subtract, args),
{
    each_reveal!();
    lemma_calls("subtract"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Subtract
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "subtract"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `multiply`.
pub(in crate::kql) proof fn lemma_made_multiply(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("multiply"@, each_written(args)),
    ensures
        made_call(r, means::Function::Multiply, args),
{
    each_reveal!();
    lemma_calls("multiply"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Multiply
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "multiply"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `list`.
pub(in crate::kql) proof fn lemma_made_list(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("list"@, each_written(args)),
    ensures
        made_call(r, means::Function::List, args),
{
    each_reveal!();
    lemma_calls("list"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::List
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "list"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `get`.
pub(in crate::kql) proof fn lemma_made_get(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("get"@, each_written(args)),
    ensures
        made_call(r, means::Function::Get, args),
{
    each_reveal!();
    lemma_calls("get"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Get
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "get"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `parse_json`.
pub(in crate::kql) proof fn lemma_made_parse_json(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("parse_json"@, each_written(args)),
    ensures
        made_call(
            r,
            means::Function::ParseJson { on_fail: means::Choice::Set(OnFail::Missing) },
            args,
        ),
{
    each_reveal!();
    lemma_calls("parse_json"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::ParseJson {
        on_fail: means::Choice::Set(OnFail::Missing),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "parse_json"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::parse_json_form);
    }
}

/// A call of `to_json`.
pub(in crate::kql) proof fn lemma_made_to_json(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("to_json"@, each_written(args)),
    ensures
        made_call(r, means::Function::ToJson, args),
{
    each_reveal!();
    lemma_calls("to_json"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::ToJson
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "to_json"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `slice`.
pub(in crate::kql) proof fn lemma_made_slice(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("slice"@, each_written(args)),
    ensures
        made_call(r, means::Function::Slice, args),
{
    each_reveal!();
    lemma_calls("slice"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Slice
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "slice"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `least`.
pub(in crate::kql) proof fn lemma_made_least(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("least"@, each_written(args)),
    ensures
        made_call(r, means::Function::Least, args),
{
    each_reveal!();
    lemma_calls("least"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Least
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "least"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `greatest`.
pub(in crate::kql) proof fn lemma_made_greatest(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("greatest"@, each_written(args)),
    ensures
        made_call(r, means::Function::Greatest, args),
{
    each_reveal!();
    lemma_calls("greatest"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Greatest
        && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "greatest"@, each_written(args), x);
        reveal(form::function_form);
    }
}

/// A call of `coalesce` without options.
pub(in crate::kql) proof fn lemma_made_coalesce(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("coalesce"@, each_written(args)),
    ensures
        made_call(r, means::Function::Coalesce { empty: means::Choice::Set(false) }, args),
{
    each_reveal!();
    lemma_calls("coalesce"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Coalesce {
        empty: means::Choice::Set(false),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

/// A call of `concat`.
pub(in crate::kql) proof fn lemma_made_concat(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("concat"@, each_written(args)),
    ensures
        made_call(r, means::Function::Concat { missing: means::Choice::Set("spread"@) }, args),
{
    each_reveal!();
    lemma_calls("concat"@, each_written(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Concat {
        missing: means::Choice::Set("spread"@),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "concat"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::concat_form);
    }
}

/// A call of `replace` of texts.
pub(in crate::kql) proof fn lemma_made_replace_text(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("replace"@, each_written(args)),
        put_in(first.formal(), "case"@, Case::Exact.formal(), r.formal()),
    ensures
        made_call(
            r,
            (means::Function::Replace {
                dialect: None,
                case: means::Choice::Set(Case::Exact),
                first: means::Choice::Set(false),
            }),
            args,
        ),
{
    each_reveal!();
    reveal_strlit("replace");
    Case::Exact.lemma_reads();
    lemma_calls("replace"@, each_written(args));
    lemma_option(
        first.formal(),
        "replace"@,
        each_written(args),
        "case"@,
        Case::Exact.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Replace {
        dialect: None,
        case: means::Choice::Set(Case::Exact),
        first: means::Choice::Set(false),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "replace"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// A call of `replace` of a pattern.
pub(in crate::kql) proof fn lemma_made_replace_regex(
    first: Term,
    m0: Term,
    r: Term,
    args: Seq<Term>,
    case_of: Case,
)
    requires
        first.formal() == call_json("replace"@, each_written(args)),
        put_in(first.formal(), "dialect"@, Dialect::Kusto.formal(), m0.formal()),
        put_in(m0.formal(), "case"@, case_of.formal(), r.formal()),
    ensures
        made_call(
            r,
            (means::Function::Replace {
                dialect: Some((means::Choice::Set(Dialect::Kusto), Seq::empty())),
                case: means::Choice::Set(case_of),
                first: means::Choice::Set(false),
            }),
            args,
        ),
{
    each_reveal!();
    reveal_strlit("replace");
    Dialect::Kusto.lemma_reads();
    case_of.lemma_reads();
    lemma_calls("replace"@, each_written(args));
    lemma_option(
        first.formal(),
        "replace"@,
        each_written(args),
        "dialect"@,
        Dialect::Kusto.formal(),
        m0.formal(),
    );
    lemma_option(
        m0.formal(),
        "replace"@,
        each_written(args),
        "case"@,
        case_of.formal(),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Kusto), Seq::empty())),
        case: means::Choice::Set(case_of),
        first: means::Choice::Set(false),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "replace"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// A call of `replace` of a pattern, for its first match.
pub(in crate::kql) proof fn lemma_made_replace_first(
    first: Term,
    m0: Term,
    m1: Term,
    r: Term,
    args: Seq<Term>,
    case_of: Case,
)
    requires
        first.formal() == call_json("replace"@, each_written(args)),
        put_in(first.formal(), "dialect"@, Dialect::Kusto.formal(), m0.formal()),
        put_in(m0.formal(), "case"@, case_of.formal(), m1.formal()),
        put_in(m1.formal(), "first"@, formal::Json::Bool(true), r.formal()),
    ensures
        made_call(
            r,
            (means::Function::Replace {
                dialect: Some((means::Choice::Set(Dialect::Kusto), Seq::empty())),
                case: means::Choice::Set(case_of),
                first: means::Choice::Set(true),
            }),
            args,
        ),
{
    each_reveal!();
    reveal_strlit("replace");
    Dialect::Kusto.lemma_reads();
    case_of.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    lemma_calls("replace"@, each_written(args));
    lemma_option(
        first.formal(),
        "replace"@,
        each_written(args),
        "dialect"@,
        Dialect::Kusto.formal(),
        m0.formal(),
    );
    lemma_option(
        m0.formal(),
        "replace"@,
        each_written(args),
        "case"@,
        case_of.formal(),
        m1.formal(),
    );
    lemma_option(
        m1.formal(),
        "replace"@,
        each_written(args),
        "first"@,
        formal::Json::Bool(true),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Kusto), Seq::empty())),
        case: means::Choice::Set(case_of),
        first: means::Choice::Set(true),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "replace"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::replace_form);
    }
}

/// A call of `capture` of one group.
pub(in crate::kql) proof fn lemma_made_capture(
    first: Term,
    m0: Term,
    m1: Term,
    m2: Term,
    r: Term,
    args: Seq<Term>,
    pattern: &str,
    case_of: Case,
    group: int,
)
    requires
        first.formal() == call_json("capture"@, each_written(args)),
        put_in(first.formal(), "pattern"@, formal::Json::Str(pattern@), m0.formal()),
        put_in(m0.formal(), "dialect"@, Dialect::Kusto.formal(), m1.formal()),
        put_in(m1.formal(), "case"@, case_of.formal(), m2.formal()),
        put_in(m2.formal(), "group"@, formal::Json::Int(group), r.formal()),
        0 <= group,
    ensures
        made_call(
            r,
            (means::Function::Capture {
                pattern: pattern@,
                dialect: means::Choice::Set(Dialect::Kusto),
                case: means::Choice::Set(case_of),
                flags: Seq::empty(),
                group: Some(CaptureGroup::Number(group as nat)),
                no_match: means::Choice::Set(NoMatch::Missing),
                all: means::Choice::Set(false),
                max: None,
            }),
            args,
        ),
{
    each_reveal!();
    reveal_strlit("capture");
    Dialect::Kusto.lemma_reads();
    case_of.lemma_reads();
    lemma_calls("capture"@, each_written(args));
    lemma_option(
        first.formal(),
        "capture"@,
        each_written(args),
        "pattern"@,
        formal::Json::Str(pattern@),
        m0.formal(),
    );
    lemma_option(
        m0.formal(),
        "capture"@,
        each_written(args),
        "dialect"@,
        Dialect::Kusto.formal(),
        m1.formal(),
    );
    lemma_option(
        m1.formal(),
        "capture"@,
        each_written(args),
        "case"@,
        case_of.formal(),
        m2.formal(),
    );
    lemma_option(
        m2.formal(),
        "capture"@,
        each_written(args),
        "group"@,
        formal::Json::Int(group),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Capture {
        pattern: pattern@,
        dialect: means::Choice::Set(Dialect::Kusto),
        case: means::Choice::Set(case_of),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group as nat)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "capture"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

/// A call of `capture` of every match.
pub(in crate::kql) proof fn lemma_made_capture_all(
    first: Term,
    m0: Term,
    m1: Term,
    m2: Term,
    m3: Term,
    r: Term,
    args: Seq<Term>,
    pattern: &str,
    case_of: Case,
    group: int,
)
    requires
        first.formal() == call_json("capture"@, each_written(args)),
        put_in(first.formal(), "pattern"@, formal::Json::Str(pattern@), m0.formal()),
        put_in(m0.formal(), "dialect"@, Dialect::Kusto.formal(), m1.formal()),
        put_in(m1.formal(), "case"@, case_of.formal(), m2.formal()),
        put_in(m2.formal(), "group"@, formal::Json::Int(group), m3.formal()),
        put_in(m3.formal(), "all"@, formal::Json::Bool(true), r.formal()),
        0 <= group,
    ensures
        made_call(
            r,
            (means::Function::Capture {
                pattern: pattern@,
                dialect: means::Choice::Set(Dialect::Kusto),
                case: means::Choice::Set(case_of),
                flags: Seq::empty(),
                group: Some(CaptureGroup::Number(group as nat)),
                no_match: means::Choice::Set(NoMatch::Missing),
                all: means::Choice::Set(true),
                max: None,
            }),
            args,
        ),
{
    each_reveal!();
    reveal_strlit("capture");
    Dialect::Kusto.lemma_reads();
    case_of.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    lemma_calls("capture"@, each_written(args));
    lemma_option(
        first.formal(),
        "capture"@,
        each_written(args),
        "pattern"@,
        formal::Json::Str(pattern@),
        m0.formal(),
    );
    lemma_option(
        m0.formal(),
        "capture"@,
        each_written(args),
        "dialect"@,
        Dialect::Kusto.formal(),
        m1.formal(),
    );
    lemma_option(
        m1.formal(),
        "capture"@,
        each_written(args),
        "case"@,
        case_of.formal(),
        m2.formal(),
    );
    lemma_option(
        m2.formal(),
        "capture"@,
        each_written(args),
        "group"@,
        formal::Json::Int(group),
        m3.formal(),
    );
    lemma_option(
        m3.formal(),
        "capture"@,
        each_written(args),
        "all"@,
        formal::Json::Bool(true),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Capture {
        pattern: pattern@,
        dialect: means::Choice::Set(Dialect::Kusto),
        case: means::Choice::Set(case_of),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group as nat)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(true),
        max: None,
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "capture"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::capture_form);
    }
}

/// A call of `date_part` of one part, in UTC.
pub(in crate::kql) proof fn lemma_made_date_part(first: Term, r: Term, args: Seq<Term>, name: Text)
    requires
        first.formal() == call_json("date_part"@, each_written(args)),
        put_in(first.formal(), "part"@, formal::Json::Str(name), r.formal()),
        name == "year"@ || name == "month"@ || name == "day"@ || name == "hour"@ || name
            == "minute"@ || name == "second"@ || name == "yearday"@,
    ensures
        forall|part: DatePart|
            part.word() == Value::Str(name) ==> made_call(r, #[trigger] date_part_of(part), args),
{
    each_reveal!();
    reveal_strlit("date_part");
    reveal_strlit("yearday");
    reveal_strlit("year");
    reveal_strlit("month");
    reveal_strlit("day");
    reveal_strlit("hour");
    reveal_strlit("minute");
    reveal_strlit("second");
    lemma_calls("date_part"@, each_written(args));
    lemma_option(
        first.formal(),
        "date_part"@,
        each_written(args),
        "part"@,
        formal::Json::Str(name),
        r.formal(),
    );
    assert forall|part: DatePart| part.word() == Value::Str(name) implies made_call(
        r,
        #[trigger] date_part_of(part),
        args,
    ) by {
        reveal_strlit("weekday");
        assert(value_of(formal::Json::Str(name)) == part.word());
        assert forall|other: DatePart| #[trigger] other.word() == part.word() implies other
            == part by {}
        lemma_word(part, formal::Json::Str(name));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == date_part_of(part)
            && crate::made::terms_say(each_written(args), xs)) by {
            let deep = lemma_called(r.formal(), "date_part"@, each_written(args), x);
            reveal(form::function_form);
            reveal(form::date_part_form);
        }
    }
}

/// A call of `format_time` with its format, in UTC.
pub(in crate::kql) proof fn lemma_made_format_time(
    first: Term,
    r: Term,
    format: Text,
    args: Seq<Term>,
)
    requires
        first.formal() == call_json("format_time"@, each_written(args)),
        put_in(first.formal(), "format"@, formal::Json::Str(format), r.formal()),
    ensures
        made_call(
            r,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            args,
        ),
{
    each_reveal!();
    reveal_strlit("format_time");
    lemma_calls("format_time"@, each_written(args));
    lemma_option(
        first.formal(),
        "format_time"@,
        each_written(args),
        "format"@,
        formal::Json::Str(format),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::FormatTime {
        format,
        zone: means::Choice::Set("UTC"@),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "format_time"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::format_time_form);
        assert(form::format_time_form(form::readers(deep), r.formal()) is Some);
        assert(form::a_format(formal::Json::Str(format)) == Some(format));
    }
}

/// `date_part` of a part, in UTC.
pub(in crate::kql) open spec fn date_part_of(part: DatePart) -> means::Function {
    means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) }
}

/// A call of `date_diff` that counts boundaries in UTC.
pub(in crate::kql) proof fn lemma_made_date_diff(
    first: Term,
    second: Term,
    r: Term,
    args: Seq<Term>,
    name: Text,
)
    requires
        first.formal() == call_json("date_diff"@, each_written(args)),
        put_in(first.formal(), "unit"@, formal::Json::Str(name), second.formal()),
        put_in(second.formal(), "count"@, formal::Json::Str("boundaries"@), r.formal()),
    ensures
        forall|unit: DateUnit|
            unit.word() == Value::Str(name) ==> made_call(r, #[trigger] date_diff_of(unit), args),
{
    each_reveal!();
    reveal_strlit("date_diff");
    reveal_strlit("boundaries");
    reveal_strlit("elapsed");
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("year");
    lemma_calls("date_diff"@, each_written(args));
    lemma_option(
        first.formal(),
        "date_diff"@,
        each_written(args),
        "unit"@,
        formal::Json::Str(name),
        second.formal(),
    );
    lemma_option(
        second.formal(),
        "date_diff"@,
        each_written(args),
        "count"@,
        formal::Json::Str("boundaries"@),
        r.formal(),
    );
    assert forall|unit: DateUnit| unit.word() == Value::Str(name) implies made_call(
        r,
        #[trigger] date_diff_of(unit),
        args,
    ) by {
        assert(value_of(formal::Json::Str(name)) == unit.word());
        assert forall|other: DateUnit| #[trigger] other.word() == unit.word() implies other
            == unit by {}
        lemma_word(unit, formal::Json::Str(name));
        assert forall|other: DateCount| #[trigger]
            other.word() == DateCount::Boundaries.word() implies other
            == DateCount::Boundaries by {}
        lemma_word(DateCount::Boundaries, formal::Json::Str("boundaries"@));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == date_diff_of(unit)
            && crate::made::terms_say(each_written(args), xs)) by {
            let deep = lemma_called(r.formal(), "date_diff"@, each_written(args), x);
            reveal(form::function_form);
            reveal(form::date_diff_form);
        }
    }
}

/// `date_diff` in a unit, of boundaries, in UTC.
pub(in crate::kql) open spec fn date_diff_of(unit: DateUnit) -> means::Function {
    means::Function::DateDiff {
        unit,
        count: DateCount::Boundaries,
        zone: means::Choice::Set("UTC"@),
    }
}

// ------------------------------------------------------------------ what a call gives
/// A function of one value gives nothing where one of its values is nothing.
pub(in crate::kql) proof fn lemma_of_nothing(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
    i: int,
)
    requires
        !reads_lists(f),
        !(f is Coalesce) && !(f is Least) && !(f is Greatest) && !(f is List) && !(f is ListConcat)
            && !(f is Concat) && !(f is Bin),
        0 <= i < args.len(),
        one(args[i]) is Missing,
    ensures
        call(e, f, args, false, inner) == Ok::<Value, Stop>(Value::Missing),
{
    reveal(call);
    let of = args.map_values(|v: Value| one(v));
    assert(of[i] is Missing);
    assert(some_missing(of));
}

/// A function of one value, over values that are there and no lists.
pub(in crate::kql) proof fn lemma_of_values(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        !reads_lists(f),
        !(f is Coalesce) && !(f is Least) && !(f is Greatest) && !(f is List) && !(f is ListConcat)
            && !(f is Concat) && !(f is Bin),
        forall|i: int|
            0 <= i < args.len() ==> !(one(#[trigger] args[i]) is Missing) && !(one(
                args[i],
            ) is List),
    ensures
        call(e, f, args, false, inner) == function(e, f, args.map_values(|v: Value| one(v)), inner),
{
    reveal(call);
    let of = args.map_values(|v: Value| one(v));
    assert(!some_missing(of));
    assert(!some_list(of, 0));
}

/// A call comes to what is made of its arguments, where its function makes that
/// of each of their values.
pub(in crate::kql) proof fn lemma_comes_all(
    w: World,
    r: Term,
    f: means::Function,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
    make: spec_fn(Seq<Value>) -> Value,
)
    requires
        no_own(f),
        made_call(r, f, args),
        args.len() == may.len(),
        forall|i: int| 0 <= i < args.len() ==> worth_any(w, #[trigger] args[i], at, may[i]),
        forall|fates: Seq<Fate<Value>>, values: Seq<Value>| #[trigger]
            drawn(may, fates) && each(fates.len(), |i: int| fates[i]) == Ok::<Seq<Value>, Stop>(
                values,
            ) ==> #[trigger] called(w.env, f, false)(values) == Ok::<Value, Stop>(make(values)),
    ensures
        worth_any(w, r, at, of_each(may, |values: Seq<Value>| Ok::<Value, Stop>(make(values)))),
{
    let more = of_each(may, |values: Seq<Value>| Ok::<Value, Stop>(make(values)));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called(w.env, f, false))(out) implies more(out) by {
        let module = called(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        if let Ok(values) = in_order(fates) {
            assert(module(values) == Ok::<Value, Stop>(make(values)));
        }
        assert(drawn(may, fates));
    }
    lemma_comes_through(w, r, f, args, at, may, more);
}

/// A text that the query writes comes to itself.
pub(in crate::kql) proof fn lemma_text_worth(w: World, of: Term, at: Scope, text: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(text)),
    ensures
        worth_any(w, of, at, just(Value::Str(text))),
{
    lemma_plain_worth_any(w, of, means::Term::Const(Value::Str(text)), at);
}

/// A whole number that the query writes comes to itself.
pub(in crate::kql) proof fn lemma_int_worth(w: World, of: Term, at: Scope, n: i64)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(n).says(),
                v,
            )),
    ensures
        worth_any(w, of, at, just(Value::Int(n as int))),
{
    lemma_constant_worth_any(w, Constant::Int(n), of, at);
}

/// A call of `substring` in characters.
pub(in crate::kql) proof fn lemma_made_substring(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("substring"@, each_written(args)),
        put_in(first.formal(), "unit"@, formal::Json::Str("char"@), r.formal()),
    ensures
        made_call(r, means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) }, args),
{
    each_reveal!();
    reveal_strlit("substring");
    reveal_strlit("char");
    reveal_strlit("unit");
    lemma_calls("substring"@, each_written(args));
    lemma_option(
        first.formal(),
        "substring"@,
        each_written(args),
        "unit"@,
        formal::Json::Str("char"@),
        r.formal(),
    );
    assert(value_of(formal::Json::Str("char"@)) == TextUnit::Char.word());
    assert forall|other: TextUnit| #[trigger] other.word() == TextUnit::Char.word() implies other
        == TextUnit::Char by {}
    lemma_word(TextUnit::Char, formal::Json::Str("char"@));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Substring {
        unit: means::Choice::Set(TextUnit::Char),
    }) && crate::made::terms_say(each_written(args), xs)) by {
        let deep = lemma_called(r.formal(), "substring"@, each_written(args), x);
        reveal(form::function_form);
        reveal(form::substring_form);
    }
}

/// The characters from a place to a place.
pub(in crate::kql) proof fn lemma_between(s: Text, start: int, stop: int)
    requires
        0 <= start,
    ensures
        ({
            let from = if start < s.len() {
                start
            } else {
                s.len() as int
            };
            let to = if stop < from {
                from
            } else if stop < s.len() {
                stop
            } else {
                s.len() as int
            };
            between(s, TextUnit::Char, start, stop) == s.subrange(from, to)
        }),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.subrange(0, 0) =~= s);
    } else {
        let less = s.drop_last();
        lemma_between(less, start, stop);
        lemma_length(less);
        lemma_length(s);
        let from = if start < s.len() {
            start
        } else {
            s.len() as int
        };
        let to = if stop < from {
            from
        } else if stop < s.len() {
            stop
        } else {
            s.len() as int
        };
        let before = between(less, TextUnit::Char, start, stop);
        if start <= less.len() && s.len() <= stop {
            assert(before.push(s.last()) =~= s.subrange(from, to));
        } else {
            assert(before =~= s.subrange(from, to));
        }
    }
}

/// A text is as long as it has characters.
pub(in crate::kql) proof fn lemma_length(s: Text)
    ensures
        length(s, TextUnit::Char) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_length(s.drop_last());
    }
}

} // verus!
