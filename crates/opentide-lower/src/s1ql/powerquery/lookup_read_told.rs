//! What the terms and predicates that `key_test` makes are read as.
//!
//! Only ghost code: a normal build has none of it.

use opentide_s1ql::hunt::How;
use opentide_semantics::address::{ip_text, place, read_network, short_number};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
use opentide_semantics::form;
use opentide_semantics::function::{all_texts, call, function, in_base, type_name};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, folded, lemma_compared_alone, stands_for};
use opentide_semantics::text::{
    decimal, digits_value, find, fold, glob, joined, leading, pieces, split,
};
use opentide_semantics::value::{Text, Value, key, listed, one};
use opentide_semantics::words::{Case, Wildcards};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::calls::{casting, comes, lemma_cast_made, lemma_core};
use super::super::meaning::case_of;
use super::flows::{Hunting, carries, hunted};
use super::lookup_told::*;
use super::meaning::combine::{
    has_pattern, key_matches, like, prefix_length, printed, read_as_texts,
};
use super::meaning::{Hunted, second};
use super::meaning::{cell, on};
use crate::called::{lemma_arguments_give, lemma_call_gives};
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
use crate::made::{
    Reads as _, call_json, case_says, cases_say, compares, dressed, lemma_absent, lemma_dressed,
    lemma_dressed_term, lemma_test, lemma_usual, op_says, open_json, opens, put_in, says,
    says_function, says_term, terms_say,
};
use crate::told::algebra::lemma_choose_gives;
use crate::told::fields::{lemma_open_option, lemma_param_gives};
use crate::told::plans::{Ground, Names, ground};
use crate::told::{
    alike, gives, lemma_each, lemma_open_tells, lemma_test_holds, meets, plain, tells, true_when,
    usual, worth,
};
use crate::words::{As, Elements};

/// The names of functions and members, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What `key_test` makes, read
/// Whether a run reads the two sides of a key as texts, where the key is not known to be one.
pub open spec fn loose_run(e: Env, text: bool) -> bool {
    !text && (e.opened)("powerquery:"@ + "lookup-key-type"@).nth == 1
}

/// Whether a value is the test of one value, whole, that a `lookup` starts from.
pub open spec fn whole_test(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    value: formal::Json,
) -> bool {
    exists|first: formal::Json| #[trigger]
        compares(
            first,
            of,
            op,
            formal::Json::List(seq![value]),
            crate::words::Truth::False.formal(),
        ) && put_in(first, "elements"@, Elements::Whole.formal(), j)
}

/// Whether every reading of an operator is `m`, and of its letter case `c`.
pub open spec fn op_reads(op: Op, w: World, m: means::Op, c: Case) -> bool {
    &&& forall|i: int|
        0 <= i < op.says().len() ==> (#[trigger] op.says()[i]).0 == "case"@ || op.says()[i].0
            == "wildcards"@
    &&& forall|o: means::Op, cs: means::Choice<Case>| #[trigger]
        op_says(op, o) && #[trigger] case_says(op, cs) ==> o == m && taken(w.env, cs) == c
}

/// What a `number_as_text` is asked about.
pub open spec fn text_asked(
    w: World,
    names: Names,
    j: formal::Json,
    of: Term,
    op: Op,
    value: Term,
    at: Scope,
    x: Value,
    y: Value,
    m: means::Op,
    c: Case,
) -> bool {
    &&& carries(w, names)
    &&& whole_test(j, of.formal(), op, value.formal())
    &&& worth(w, of, at, x)
    &&& worth(w, value, at, y)
    &&& op_reads(op, w, m, c)
}

/// What a test of one value, whole, is read as.
pub(super) proof fn lemma_whole_fields(
    first: formal::Json,
    one_more: formal::Json,
    two_more: formal::Json,
    j: formal::Json,
    of: formal::Json,
    op: Op,
    value: formal::Json,
    texts: bool,
    p: means::Predicate,
)
    requires
        compares(
            first,
            of,
            op,
            formal::Json::List(seq![value]),
            crate::words::Truth::False.formal(),
        ),
        put_in(first, "elements"@, Elements::Whole.formal(), one_more),
        put_in(one_more, "both_missing"@, crate::words::Truth::True.formal(), two_more),
        texts ==> put_in(two_more, "as"@, As::Str.formal(), j),
        !texts ==> j == two_more,
        forall|i: int|
            0 <= i < op.says().len() ==> (#[trigger] op.says()[i]).0 == "case"@ || op.says()[i].0
                == "wildcards"@,
        says(j, p),
    ensures
        p is Test,
        says_term(of, p->Test_0.test),
        p->Test_0.values.len() == 1,
        says_term(value, p->Test_0.values[0]),
        op_says(op, p->Test_0.op),
        case_says(op, p->Test_0.case),
        p->Test_0.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p->Test_0.elements == means::Choice::Set(opentide_semantics::words::Elements::Whole),
        p->Test_0.negated == means::Choice::Set(false),
        p->Test_0.missing == means::Choice::Set(opentide_semantics::truth::Truth::False),
        p->Test_0.both_missing == means::Choice::Set(opentide_semantics::truth::Truth::True),
        p->Test_0.convert == if texts {
            Some(means::Choice::Set(opentide_semantics::words::As::Str))
        } else {
            None
        },
{
    letters!["test" "op" "values" "missing" "match" "as" "negated" "elements" "both_missing" "case"
        "wildcards"];
    let list = formal::Json::List(seq![value]);
    let missing = crate::words::Truth::False.formal();
    lemma_test(first, j, of, op, list, missing, p);
    let all = first->Object_0;
    let own = op.says();
    assert(all =~= seq![("test"@, of), ("op"@, formal::Json::Str(op.name())), ("values"@, list)]
        + own + seq![("missing"@, missing)]);
    lemma_absent(all);
    assert forall|k: Seq<char>|
        k == "match"@ || k == "as"@ || k == "negated"@ implies #[trigger] get(first, k) is None by {
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).0 != k by {
            if 3 <= i < 3 + own.len() {
                assert(all[i] == own[i - 3]);
            }
        }
        assert(member(all, k) is None);
    }
    Elements::Whole.lemma_reads();
    crate::words::Truth::True.lemma_reads();
    crate::words::Truth::False.lemma_reads();
    As::Str.lemma_reads();
    assert(get(j, "elements"@) == Some(Elements::Whole.formal()));
    assert(get(j, "both_missing"@) == Some(crate::words::Truth::True.formal()));
    assert(get(j, "match"@) == get(first, "match"@));
    assert(get(j, "negated"@) == get(first, "negated"@));
    assert(texts ==> get(j, "as"@) == Some(As::Str.formal()));
    assert(!texts ==> get(j, "as"@) == get(first, "as"@));
    assert(list->List_0[0] == value);
}

/// Two tests with one operator, case and conversion compare alike.
pub(super) proof fn lemma_compare_alike(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    q: means::Test,
    x: Value,
    y: Value,
)
    requires
        p.op == q.op,
        taken(e, p.case) == taken(e, q.case),
        p.convert == q.convert,
    ensures
        compare(e, own, p, x, y) == compare(e, own, q, x, y),
{
}

/// Whether a predicate answers each question that a `number_as_text` of two tests may be asked:
/// `j` of the values as they are, `loose` of them as texts.
pub open spec fn answers_texts(
    r: Predicate,
    names: Names,
    j: formal::Json,
    loose: formal::Json,
    text: bool,
) -> bool {
    forall|
        w: World,
        at: Scope,
        of: Term,
        op: Op,
        value: Term,
        x: Value,
        y: Value,
        of2: Term,
        op2: Op,
        value2: Term,
        x2: Value,
        y2: Value,
        m: means::Op,
        c: Case,
    |
        #![trigger text_asked(w, names, j, of, op, value, at, x, y, m, c),
            text_asked(w, names, loose, of2, op2, value2, at, x2, y2, m, c)]
        text_asked(w, names, j, of, op, value, at, x, y, m, c) && text_asked(
            w,
            names,
            loose,
            of2,
            op2,
            value2,
            at,
            x2,
            y2,
            m,
            c,
        ) ==> true_when(
            w,
            r,
            at,
            if loose_run(w.env, text) {
                truth(w.env, w.module.tokenizers, m, c, true, x2, y2)
            } else {
                truth(w.env, w.module.tokenizers, m, c, false, x, y)
            },
        )
}

/// A test of one value, whole, with a missing one meeting a missing one, is true as [`truth`]
/// says.
pub proof fn lemma_whole_predicate(
    w: World,
    r: Predicate,
    first: formal::Json,
    one_more: formal::Json,
    two_more: formal::Json,
    j: formal::Json,
    of: Term,
    op: Op,
    value: Term,
    at: Scope,
    x: Value,
    y: Value,
    m: means::Op,
    c: Case,
    texts: bool,
)
    requires
        compares(
            first,
            of.formal(),
            op,
            formal::Json::List(seq![value.formal()]),
            crate::words::Truth::False.formal(),
        ),
        put_in(first, "elements"@, Elements::Whole.formal(), one_more),
        put_in(one_more, "both_missing"@, crate::words::Truth::True.formal(), two_more),
        texts ==> put_in(two_more, "as"@, As::Str.formal(), j),
        !texts ==> j == two_more,
        dressed(r.formal(), j),
        worth(w, of, at, x),
        worth(w, value, at, y),
        op_reads(op, w, m, c),
    ensures
        true_when(w, r, at, truth(w.env, w.module.tokenizers, m, c, texts, x, y)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        truth(w.env, w.module.tokenizers, m, c, texts, x, y),
    ) by {
        lemma_dressed(r.formal(), j, p);
        lemma_whole_fields(first, one_more, two_more, j, of.formal(), op, value.formal(), texts, p);
        let test = p->Test_0;
        assert(op_says(op, test.op) && case_says(op, test.case));
        assert(gives(w, test.test, at, x));
        assert(gives(w, test.values[0], at, y));
        lemma_compare_alike(w.env, w.module.tokenizers, test, probe(m, c, texts), x, y);
        lemma_whole_value(w.env, w.module.tokenizers, test, x, y);
        lemma_one_value_tells(
            w,
            test,
            at,
            x,
            y,
            truth(w.env, w.module.tokenizers, m, c, texts, x, y),
        );
    }
}

/// An open predicate of `lookup-key-type` is true as the one that the run takes.
pub proof fn lemma_open_text(
    w: World,
    r: Predicate,
    made: formal::Json,
    why: Unknown,
    strict: formal::Json,
    loose: formal::Json,
    one_of: Predicate,
    other: Predicate,
    at: Scope,
    holds: bool,
    holds_loose: bool,
)
    requires
        dressed(r.formal(), made),
        forall|p: means::Predicate| #[trigger]
            says(made, p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                one_of.formal(),
                other.formal(),
            )),
        why.name() == "powerquery"@ + seq![':'] + "lookup-key-type"@,
        true_when(w, one_of, at, holds),
        true_when(w, other, at, holds_loose),
    ensures
        true_when(
            w,
            r,
            at,
            if (w.env.opened)("powerquery:"@ + "lookup-key-type"@).nth == 1 {
                holds_loose
            } else {
                holds
            },
        ),
{
    reveal_strlit("powerquery:");
    reveal_strlit("powerquery");
    assert(why.name() =~= "powerquery:"@ + "lookup-key-type"@);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        if (w.env.opened)("powerquery:"@ + "lookup-key-type"@).nth == 1 {
            holds_loose
        } else {
            holds
        },
    ) by {
        lemma_dressed(r.formal(), made, p);
        let open = p->Open_0;
        let of = open.candidates->0;
        assert(tells(w, of[0], at, holds));
        assert(tells(w, of[1], at, holds_loose));
        lemma_open_tells(w, open, at, holds, holds_loose);
    }
}

/// A term with its place is worth what it is worth without.
pub proof fn lemma_dressed_worth(w: World, r: Term, bare: Term, at: Scope, v: Value)
    requires
        dressed(r.formal(), bare.formal()),
        worth(w, bare, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(r.formal(), bare.formal(), x);
    }
}

/// A call with its place is worth what its function gives of what its arguments are worth.
pub(super) proof fn lemma_called_worth(
    w: World,
    r: Term,
    made: Term,
    args: Seq<Term>,
    f: means::Function,
    at: Scope,
    values: Seq<Value>,
    v: Value,
)
    requires
        dressed(r.formal(), made.formal()),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Call(g, xs, false) && terms_say(
                crate::made::each(args),
                xs,
            ) && g == f),
        args.len() == values.len(),
        forall|i: int| 0 <= i < args.len() ==> worth(w, #[trigger] args[i], at, values[i]),
        comes(w.env, f, values, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(r.formal(), made.formal(), x);
        let xs = x->Call_1;
        lemma_arguments_give(w, args, xs, at, values);
        lemma_call_gives(w, f, xs, at, values, v);
    }
}

/// The functions that the calls of a prefix and of a pattern are read as.
pub proof fn lemma_plain_functions(args: formal::Json, f: means::Function)
    ensures
        says_function(call_json("split"@, args), f) ==> f == means::Function::Split,
        says_function(call_json("get"@, args), f) ==> f == means::Function::Get,
        says_function(call_json("coalesce"@, args), f) ==> f == (means::Function::Coalesce {
            empty: means::Choice::Set(false),
        }),
        says_function(call_json("join"@, args), f) ==> f == means::Function::Join,
        says_function(call_json("type_of"@, args), f) ==> f == means::Function::TypeOf,
{
    letters![
        "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
        "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
        "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
        "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
        "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
        "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode"
        "hex_decode" "hash" "args" "call" "empty"
    ];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::coalesce_form);
    reveal_with_fuel(member, 3);
    crate::called::lemma_calls("split"@, args);
    crate::called::lemma_calls("get"@, args);
    crate::called::lemma_calls("coalesce"@, args);
    crate::called::lemma_calls("join"@, args);
    crate::called::lemma_calls("type_of"@, args);
    assert forall|name: Seq<char>| #[trigger]
        get(call_json(name, args), "call"@) == Some(formal::Json::Str(name)) by {
        crate::called::lemma_calls(name, args);
    }
}

/// `split` at `/` of a range.
pub(super) proof fn lemma_split_comes(e: Env, range: Value)
    requires
        is_range(range),
    ensures
        comes(e, means::Function::Split, seq![range, Value::Str("/"@)], parts_of(range)),
{
    reveal_strlit("/");
    assert("/"@ =~= seq!['/']);
    let args = seq![range, Value::Str("/"@)];
    let ones = args.map_values(|v: Value| one(v));
    assert(one(range) == range);
    assert(ones =~= args);
    reveal(call);
    reveal(function);
    assert(!opentide_semantics::function::some_missing(args));
    assert(!opentide_semantics::function::some_list(args, 0));
}

/// `get` of the second part.
pub(super) proof fn lemma_get_comes(e: Env, parts: Value)
    requires
        parts is List,
    ensures
        comes(
            e,
            means::Function::Get,
            seq![parts, Value::Int(1)],
            opentide_semantics::function::get(parts, Value::Int(1)),
        ),
{
    let args = seq![parts, Value::Int(1)];
    reveal(call);
    reveal(function);
    assert(!opentide_semantics::function::some_missing(args));
}

/// `cast` to a whole number.
pub(super) proof fn lemma_int_comes(e: Env, v: Value)
    ensures
        comes(
            e,
            casting(opentide_semantics::words::Kind::Int),
            seq![v],
            opentide_semantics::number::cast(
                v,
                opentide_semantics::words::Kind::Int,
                None,
                opentide_semantics::words::Fraction::Cut,
            ),
        ),
{
    let args = seq![v];
    let ones = args.map_values(|v: Value| one(v));
    assert(ones =~= seq![one(v)]);
    opentide_semantics::value::lemma_one_is_settled(v);
    reveal(call);
    reveal(function);
    if one(v) is Missing {
        assert(opentide_semantics::function::some_missing(ones)) by {
            assert(ones[0] is Missing);
        }
    } else {
        assert(!opentide_semantics::function::some_missing(ones));
        if one(v) is List {
            assert(opentide_semantics::function::some_list(ones, 0)) by {
                assert(ones[0] is List);
            }
        } else {
            assert(!opentide_semantics::function::some_list(ones, 0));
        }
    }
}

// ---- The steps of `key_test`
/// The test that a `whole_test` was made of.
pub open spec fn choose_first(
    j: formal::Json,
    of: formal::Json,
    op: Op,
    value: formal::Json,
) -> formal::Json {
    choose|first: formal::Json| #[trigger]
        compares(
            first,
            of,
            op,
            formal::Json::List(seq![value]),
            crate::words::Truth::False.formal(),
        ) && put_in(first, "elements"@, Elements::Whole.formal(), j)
}

/// A test with `elements` put in it is a whole one.
pub proof fn lemma_made_whole(j: formal::Json, of: formal::Json, op: Op, value: formal::Json)
    requires
        exists|first: formal::Json| #[trigger]
            compares(
                first,
                of,
                op,
                formal::Json::List(seq![value]),
                crate::words::Truth::False.formal(),
            ) && put_in(first, "elements"@, Elements::Whole.formal(), j),
    ensures
        whole_test(j, of, op, value),
{
}

/// A value passed in is read as it was passed.
pub proof fn lemma_passed_read(r: Term, bare: formal::Json, name: Text)
    requires
        dressed(r.formal(), bare),
        forall|x: means::Term| #[trigger] says_term(bare, x) ==> x == means::Term::Param(name),
    ensures
        forall|w: World, here: Scope, v: Value|
            here.params.contains_pair(name, v) ==> #[trigger] worth(w, r, here, v),
{
    assert forall|w: World, here: Scope, v: Value|
        here.params.contains_pair(name, v) implies #[trigger] worth(w, r, here, v) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            lemma_dressed_term(r.formal(), bare, x);
            lemma_param_gives(w, name, here, v);
        }
    }
}

/// An `=` with no case of its own is read as that, exact.
pub proof fn lemma_exact_reads(w: World)
    ensures
        op_reads(Op::Eq(None), w, means::Op::Eq, Case::Exact),
{
}

/// The glob of a pattern of `%` and `_`, whose case is `wildcard-key-case`.
pub proof fn lemma_glob_reads(w: World, why: Unknown, op: Op)
    requires
        op matches Op::Glob(case, wildcards) && case.formal() == open_json(
            why,
            formal::Json::List(seq![Case::Exact.formal(), Case::Ascii.formal()]),
        ) && wildcards == Wildcards::Sql,
        why.name() == "powerquery"@ + seq![':'] + "wildcard-key-case"@,
    ensures
        op_reads(
            op,
            w,
            means::Op::Glob(means::Choice::Set(Wildcards::Sql)),
            if (w.env.opened)("powerquery:"@ + "wildcard-key-case"@).nth == 1 {
                Case::Ascii
            } else {
                Case::Exact
            },
        ),
{
    reveal_strlit("powerquery:");
    reveal_strlit("powerquery");
    reveal_strlit("case");
    reveal_strlit("wildcards");
    assert(why.name() =~= "powerquery:"@ + "wildcard-key-case"@);
    Case::Exact.lemma_reads();
    Case::Ascii.lemma_reads();
    Wildcards::Sql.lemma_reads();
    assert forall|o: means::Op, cs: means::Choice<Case>| #[trigger]
        op_says(op, o) && #[trigger] case_says(op, cs) implies o == means::Op::Glob(
        means::Choice::Set(Wildcards::Sql),
    ) && taken(w.env, cs) == if (w.env.opened)("powerquery:"@ + "wildcard-key-case"@).nth == 1 {
        Case::Ascii
    } else {
        Case::Exact
    } by {
        lemma_open_option(why, Case::Exact, Case::Ascii, cs);
    }
}

/// A `cast` to a text of a term is worth what its value prints as.
pub(super) proof fn lemma_text_cast(
    w: World,
    r: Term,
    made: Term,
    call: formal::Json,
    args: Seq<Term>,
    of: Term,
    at: Scope,
    v: Value,
)
    requires
        dressed(r.formal(), made.formal()),
        call == call_json("cast"@, crate::made::each(args)),
        put_in(call, "to"@, formal::Json::Str("string"@), made.formal()),
        args.len() == 1,
        args[0].formal() == of.formal(),
        worth(w, of, at, v),
    ensures
        worth(
            w,
            r,
            at,
            match opentide_semantics::json::as_text(one(v)) {
                Some(t) => Value::Str(t),
                None => Value::Missing,
            },
        ),
{
    let text = opentide_semantics::words::Kind::Str;
    let f = casting(text);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && terms_say(crate::made::each(args), xs) && g
        == f) by {
        reveal_strlit("string");
        text.lemma_reads();
        lemma_cast_made(call, made.formal(), crate::made::each(args), text, x);
    }
    let u = super::super::meaning::core(w.env, f, seq![v]);
    lemma_core(w.env, f, f, seq![v]);
    assert(worth(w, args[0], at, v));
    lemma_called_worth(w, r, made, args, f, at, seq![v], u);
    lemma_cast_text(w.env, v);
}

/// [`truth`] is the same of a value and of what it is read as.
pub proof fn lemma_truth_one(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    texts: bool,
    x: Value,
    x2: Value,
    y: Value,
    y2: Value,
)
    requires
        one(x) == one(x2),
        one(y) == one(y2),
    ensures
        truth(e, own, op, case, texts, x, y) == truth(e, own, op, case, texts, x2, y2),
{
}

/// A `=:cidr` test, of one value that is taken whole, is true where the address is in the
/// network.
pub proof fn lemma_cidr_predicate(
    w: World,
    r: Predicate,
    first: formal::Json,
    made: formal::Json,
    of: Term,
    value: Term,
    at: Scope,
    x: Value,
    y: Value,
)
    requires
        compares(
            first,
            of.formal(),
            Op::Cidr,
            formal::Json::List(seq![value.formal()]),
            crate::words::Truth::False.formal(),
        ),
        put_in(first, "elements"@, Elements::Whole.formal(), made),
        dressed(r.formal(), made),
        worth(w, of, at, x),
        worth(w, value, at, y),
    ensures
        true_when(
            w,
            r,
            at,
            compare(w.env, w.module.tokenizers, plain(means::Op::Cidr, Case::Exact), x, y) is True,
        ),
{
    let holds = compare(
        w.env,
        w.module.tokenizers,
        plain(means::Op::Cidr, Case::Exact),
        x,
        y,
    ) is True;
    let list = formal::Json::List(seq![value.formal()]);
    let missing = crate::words::Truth::False.formal();
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        letters!["test" "op" "values" "missing" "match" "as" "negated" "elements" "both_missing"
            "case" "wildcards"];
        lemma_dressed(r.formal(), made, p);
        lemma_test(first, made, of.formal(), Op::Cidr, list, missing, p);
        let all = first->Object_0;
        assert(Op::Cidr.says() =~= Seq::empty());
        assert(all =~= seq![
            ("test"@, of.formal()),
            ("op"@, formal::Json::Str(Op::Cidr.name())),
            ("values"@, list),
            ("missing"@, missing),
        ]);
        lemma_absent(all);
        assert forall|k: Seq<char>|
            k == "match"@ || k == "as"@ || k == "negated"@ || k
                == "both_missing"@ implies #[trigger] get(first, k) is None by {
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).0 != k by {}
            assert(member(all, k) is None);
        }
        Elements::Whole.lemma_reads();
        crate::words::Truth::False.lemma_reads();
        assert(get(made, "elements"@) == Some(Elements::Whole.formal()));
        assert(get(made, "both_missing"@) == get(first, "both_missing"@));
        assert(get(made, "match"@) == get(first, "match"@));
        assert(get(made, "negated"@) == get(first, "negated"@));
        assert(get(made, "as"@) == get(first, "as"@));
        let test = p->Test_0;
        assert(says_term(value.formal(), test.values[0])) by {
            assert(list->List_0[0] == value.formal());
        }
        assert(gives(w, test.test, at, x));
        assert(gives(w, test.values[0], at, y));
        assert(op_says(Op::Cidr, test.op));
        assert(test.op == means::Op::Cidr);
        lemma_whole_value(w.env, w.module.tokenizers, test, x, y);
        assert(compare(w.env, w.module.tokenizers, test, x, y) == compare(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Cidr, Case::Exact),
            x,
            y,
        ));
        lemma_one_value_tells(w, test, at, x, y, holds);
    }
}

/// A `Choose` of one case is worth the case's term where its predicate holds, and what stands
/// after it where not.
pub proof fn lemma_chosen_worth(
    w: World,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    other: Term,
    at: Scope,
    holds: bool,
    then: Value,
    or: Value,
    v: Value,
)
    requires
        cases.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && (o matches Some(o) && says_term(other.formal(), *o))),
        true_when(w, cases[0].0, at, holds),
        worth(w, cases[0].1, at, then),
        worth(w, other, at, or),
        v == if holds {
            then
        } else {
            or
        },
    ensures
        worth(w, made, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let (ps, o) = (x->Choose_0, x->Choose_1);
        lemma_choose_gives(
            w,
            ps,
            o,
            at,
            if holds {
                0
            } else {
                1
            },
            seq![holds],
            v,
        );
    }
}

/// A range is read as itself.
pub proof fn lemma_range_one(v: Value)
    ensures
        is_range(one(v)) ==> one(one(v)) == one(v) && prefix_length(one(v)) == prefix_length(v),
{
    opentide_semantics::value::lemma_one_is_settled(v);
}

} // verus!
