//! The proof of `given`: what the columns that are set read of a row, how the terms that set them
//! are read, and that the plan of a rule with them has the rows of the plan without.
//!
//! Only ghost code: a normal build has none of it.
use opentide_sigma::rule::Word;
use vstd::prelude::*;

use opentide_semantics::alike::lemma_word;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::demand::{lemma_column, near as near_in, same_in, stems};
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table, Tuple, each, taken};
use opentide_semantics::form::{self, readers};
use opentide_semantics::function::{call, function, type_name};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, first_case, pred, table, term};
use opentide_semantics::module as means;
use opentide_semantics::number::cast;
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
use opentide_semantics::spelled::{
    inner_of, lemma_call, lemma_choose, lemma_const, lemma_field, lemma_open_pred, lemma_open_term,
    nth_term,
};
use opentide_semantics::test::compare;
use opentide_semantics::text::ascii_lower;
use opentide_semantics::value::{
    Order, Record, Text, Value as Means, column, holds, in_order, listed, one, over, place, texts,
    value_at, with,
};
use opentide_semantics::words::{Fraction, OnFail};
use opentide_sigma::rule::Correlation;

use super::super::super::correlated::{
    self, alike, are_fields, as_a_number, choice, fields_of, has_field, inner, is_field, near,
    read_as_number, resolved, under, when,
};
use super::super::are_once;
use super::super::says::{
    by_column, gives_columns, happened, has_columns, hit_of, is_named, is_own, nests, prepared,
    prepares, same_fields, seen, time_column, value_column,
};
use crate::form::Unknown;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_map_says};
use crate::made::{
    Reads as _, call_json, case_says, cases_say, each as each_json, each_pair, each_says,
    lemma_absent, lemma_read_term, lemma_there, lemma_under, op_says, pair, says, says_function,
    says_plan, says_term, term_opens, terms_say, written,
};
use crate::told::windowed::{
    lemma_map_rows, lemma_reads_row, reads_row, reads_rows, row_with, values_of,
};
use crate::told::{
    gives, lemma_each, lemma_known, lemma_literal_tells, lemma_tests_tell, lemma_text_worth,
    lemma_type_gives, one_meets, plain, tells, tests, type_said, worth,
};
use crate::words::{Case, Kind, Truth};

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- what the columns are to read ----
/// Whether a term, however the definition reads it, reads this of a row.
pub(in super::super) open spec fn reads_term(w: World, of: Term, says: spec_fn(Record) -> Means) -> bool {
    forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> reads_row(w, x, says)
}

/// What a name of the correlation is in a row of the rule at place `n`.
pub(in super::super) open spec fn under_row(
    rules: correlated::Rules,
    of: Correlation,
    name: Word,
    n: int,
) -> spec_fn(Record) -> Means {
    |row: Record| under(rules, of, name, hit_of(rules, of, n, Tuple { row, behind: Set::empty() }))
}

/// The same as it is compared.
pub(in super::super) open spec fn alike_read(e: Env, says: spec_fn(Record) -> Means) -> spec_fn(
    Record,
) -> Means {
    |row: Record| alike(e, says(row))
}

/// The same as a number, where the product reads it as one.
pub(in super::super) open spec fn number_read(e: Env, says: spec_fn(Record) -> Means) -> spec_fn(
    Record,
) -> Means {
    |row: Record| as_a_number(e, says(row))
}

/// The same as a number, also where it is a text.
pub(in super::super) open spec fn any_number_read(says: spec_fn(Record) -> Means) -> spec_fn(
    Record,
) -> Means {
    |row: Record| read_as_number(says(row))
}

/// The same as the condition counts it.
pub(in super::super) open spec fn field_read(
    e: Env,
    of: Correlation,
    says: spec_fn(Record) -> Means,
) -> spec_fn(Record) -> Means {
    if of.kind->0.text@ == "value_count"@ {
        alike_read(e, says)
    } else {
        number_read(e, says)
    }
}

/// The number of a rule.
pub(in super::super) open spec fn rule_read(n: int) -> spec_fn(Record) -> Means {
    |row: Record| Means::Int(n)
}

/// When a row of the rule at place `n` was.
pub(in super::super) open spec fn time_read(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    n: int,
) -> spec_fn(Record) -> Means {
    |row: Record| when(e, hit_of(rules, of, n, Tuple { row, behind: Set::empty() }))
}

/// The names of the columns that are set, in their order.
pub(in super::super) open spec fn names_set(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
) -> Seq<Text> {
    Seq::new(keys.len(), |i: int| by_column(keys[i].text@)) + Seq::new(
        fields.len(),
        |i: int| value_column(fields[i].text@),
    ) + (if near(of.kind->0.text@) {
        seq!["sigma::rule"@]
    } else {
        Seq::empty()
    }) + (if nests(rules, of) {
        seq!["sigma::time"@]
    } else {
        Seq::empty()
    })
}

/// What each of them reads of a row.
pub(in super::super) open spec fn readings(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
) -> Seq<spec_fn(Record) -> Means> {
    Seq::new(keys.len(), |i: int| alike_read(e, under_row(rules, of, *keys[i], n))) + Seq::new(
        fields.len(),
        |i: int| field_read(e, of, under_row(rules, of, *fields[i], n)),
    ) + (if near(of.kind->0.text@) {
        seq![rule_read(n)]
    } else {
        Seq::empty()
    }) + (if nests(rules, of) {
        seq![time_read(e, rules, of, n)]
    } else {
        Seq::empty()
    })
}

/// Whether the column at place `k` is the one that is to be there.
pub(in super::super) open spec fn right_at(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    k: int,
    set: (String, Term),
) -> bool {
    &&& set.0@ == names_set(rules, of, keys, fields)[k]
    &&& forall|w: World| #[trigger]
        reads_term(w, set.1, readings(w.env, rules, of, keys, fields, n)[k])
}

/// Whether the columns that are set are those that are to be.
pub(in super::super) open spec fn sets_right(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    set: Seq<(String, Term)>,
) -> bool {
    &&& set.len() == names_set(rules, of, keys, fields).len()
    &&& forall|k: int|
        0 <= k < set.len() ==> right_at(rules, of, keys, fields, n, k, #[trigger] set[k])
}

/// Whether a name of the correlation is a field in what the rule at place `n` finds.
pub(in super::super) open spec fn is_there(
    rules: correlated::Rules,
    of: Correlation,
    name: Word,
    n: int,
) -> bool {
    resolved(rules, of, name.text@, n) matches Some(field) && has_field(rules, of, field, n)
}

/// Whether each of some is.
pub(in super::super) open spec fn all_there(
    rules: correlated::Rules,
    of: Correlation,
    names: Seq<&Word>,
    n: int,
) -> bool {
    forall|i: int| 0 <= i < names.len() ==> is_there(rules, of, *#[trigger] names[i], n)
}

/// Whether a draft is of a plan that has the rows of another one with the columns of the rule at
/// place `n`.
pub(in super::super) open spec fn given_right(
    rules: correlated::Rules,
    of: Correlation,
    from: formal::Json,
    made: formal::Json,
    n: int,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(made, p) ==> exists|q: means::Plan| #[trigger]
            says_plan(from, q) && gives_columns(rules, of, n, q, p)
}

// ---- the names, each once by its text ----
/// What is a field at one rule for the words that are read once is for all the words.
pub(in super::super) proof fn lemma_all_there(
    rules: correlated::Rules,
    of: Correlation,
    once: Seq<&Word>,
    words: Seq<Word>,
    n: int,
)
    requires
        are_once(once, words),
        0 <= n < of.rules@.len(),
    ensures
        are_fields(rules, of, words) ==> all_there(rules, of, once, n),
{
    if are_fields(rules, of, words) {
        assert forall|i: int| 0 <= i < once.len() implies is_there(
            rules,
            of,
            *#[trigger] once[i],
            n,
        ) by {
            assert(words.contains(*once[i]));
            let k = choose|k: int| 0 <= k < words.len() && words[k] == *once[i];
            assert(is_field(rules, of, words[k]));
            assert(resolved(rules, of, words[k].text@, n) matches Some(field) && has_field(
                rules,
                of,
                field,
                n,
            ));
        }
    }
}

/// And where that holds at each rule, all the words are fields.
pub(in super::super) proof fn lemma_fields(
    rules: correlated::Rules,
    of: Correlation,
    once: Seq<&Word>,
    words: Seq<Word>,
)
    requires
        are_once(once, words),
    ensures
        are_fields(rules, of, words) <==> forall|n: int|
            0 <= n < of.rules@.len() ==> #[trigger] all_there(rules, of, once, n),
{
    if are_fields(rules, of, words) {
        assert forall|n: int| 0 <= n < of.rules@.len() implies #[trigger] all_there(
            rules,
            of,
            once,
            n,
        ) by {
            lemma_all_there(rules, of, once, words, n);
        }
    }
    if forall|n: int| 0 <= n < of.rules@.len() ==> #[trigger] all_there(rules, of, once, n) {
        assert forall|i: int| 0 <= i < words.len() implies is_field(
            rules,
            of,
            #[trigger] words[i],
        ) by {
            let j = choose|j: int|
                0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] words[i]).text@;
            assert forall|n: int| 0 <= n < of.rules@.len() implies (#[trigger] resolved(
                rules,
                of,
                words[i].text@,
                n,
            ) matches Some(field) && has_field(rules, of, field, n)) by {
                assert(all_there(rules, of, once, n));
                assert(is_there(rules, of, *once[j], n));
            }
        }
    }
}

// ---- what a term reads ----
/// A term that has a value at each place reads it.
pub(in super::super) proof fn lemma_rows_read(w: World, x: means::Term, says: spec_fn(Record) -> Means)
    requires
        forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(says(at.row)),
    ensures
        reads_row(w, x, says),
{
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, x, at, says(at.row)) by {
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == says(at.row)) by {
            assert(term(w, x, here) == Ok::<Means, Stop>(says(here.row)));
        }
    }
}

/// Readings that agree on every row are one for a term.
pub(in super::super) proof fn lemma_same_reading(
    w: World,
    x: means::Term,
    a: spec_fn(Record) -> Means,
    b: spec_fn(Record) -> Means,
)
    requires
        reads_row(w, x, a),
        forall|row: Record| #[trigger] a(row) == b(row),
    ensures
        reads_row(w, x, b),
{
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(b(at.row)) by {
        lemma_reads_row(w, x, a, at);
        assert(a(at.row) == b(at.row));
    }
    lemma_rows_read(w, x, b);
}

/// A call of one argument.
pub(in super::super) proof fn lemma_call_one(
    w: World,
    f: means::Function,
    a: means::Term,
    at: Scope,
    v: Means,
)
    requires
        term(w, a, at.part(0)) == Ok::<Means, Stop>(v),
    ensures
        term(w, means::Term::Call(f, seq![a], false), at) == call(
            w.env,
            f,
            seq![v],
            false,
            inner_of(w, f, at.part(1)),
        ),
{
    let args = seq![a];
    lemma_call(w, f, args, false, at);
    let g = nth_term(w, args, at);
    lemma_each(1, g);
    assert(g(0) == Ok::<Means, Stop>(v));
    if let Ok(of) = each(1, g) {
        assert(g(0) == Ok::<Means, Stop>(of[0]));
        assert(of =~= seq![v]);
    }
}

/// And of two.
pub(in super::super) proof fn lemma_call_two(
    w: World,
    f: means::Function,
    a: means::Term,
    b: means::Term,
    at: Scope,
    u: Means,
    v: Means,
)
    requires
        term(w, a, at.part(0)) == Ok::<Means, Stop>(u),
        term(w, b, at.part(1)) == Ok::<Means, Stop>(v),
    ensures
        term(w, means::Term::Call(f, seq![a, b], false), at) == call(
            w.env,
            f,
            seq![u, v],
            false,
            inner_of(w, f, at.part(2)),
        ),
{
    let args = seq![a, b];
    lemma_call(w, f, args, false, at);
    let g = nth_term(w, args, at);
    lemma_each(2, g);
    assert(g(0) == Ok::<Means, Stop>(u));
    assert(g(1) == Ok::<Means, Stop>(v));
    if let Ok(of) = each(2, g) {
        assert(g(0) == Ok::<Means, Stop>(of[0]));
        assert(g(1) == Ok::<Means, Stop>(of[1]));
        assert(of =~= seq![u, v]);
    }
}

/// What a value is when it is converted: a list of several is nothing.
pub(in super::super) open spec fn converted(v: Means, to: Kind, how: Fraction) -> Means {
    match one(v) {
        Means::List(_) => Means::Missing,
        v => cast(v, to, None, how),
    }
}

/// The same of what a reading gives.
pub(in super::super) open spec fn converted_read(
    says: spec_fn(Record) -> Means,
    to: Kind,
    how: Fraction,
) -> spec_fn(Record) -> Means {
    |row: Record| converted(says(row), to, how)
}

/// The kind of a text.
pub(in super::super) open spec fn means_str() -> Kind {
    Kind::Str
}

/// A conversion to a text or a number gives no list.
pub(in super::super) proof fn lemma_no_list(v: Means, to: Kind, how: Fraction)
    requires
        to is Str || to is Int || to is Real,
    ensures
        !(converted(v, to, how) is List),
        one(converted(v, to, how)) == converted(v, to, how),
        to is Str ==> converted(v, to, how) is Str || converted(v, to, how) is Missing,
{
}

/// How `cast` of one value is called.
pub(in super::super) proof fn lemma_cast_value(
    e: Env,
    v: Means,
    to: Kind,
    how: Fraction,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        to is Str || to is Int || to is Real,
    ensures
        call(
            e,
            means::Function::Cast {
                to,
                on_fail: means::Choice::Set(OnFail::Missing),
                unit: None,
                fraction: means::Choice::Set(how),
            },
            seq![v],
            false,
            inner,
        ) == Ok::<Means, Stop>(converted(v, to, how)),
{
    reveal(call);
    reveal(function);
    opentide_semantics::value::lemma_one_is_settled(v);
    let f = means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(how),
    };
    let args = seq![v].map_values(|v: Means| one(v));
    assert(args =~= seq![one(v)]);
    if one(v) is Missing {
        assert(args[0] is Missing);
    } else if one(v) is List {
        assert(args[0] is List);
    }
}

/// How a call with its options is read.
pub(in super::super) open spec fn called(
    name: Text,
    args: formal::Json,
    more: Seq<(Text, formal::Json)>,
) -> formal::Json {
    formal::Json::Object(seq![("call"@, formal::Json::Str(name)), ("args"@, args)] + more)
}

/// What a call with options is read as, but for which function it is.
pub(in super::super) proof fn lemma_read_call(
    name: Text,
    args: formal::Json,
    more: Seq<(Text, formal::Json)>,
    x: means::Term,
) -> (deep: nat)
    requires
        says_term(called(name, args, more), x),
        forall|i: int|
            0 <= i < more.len() ==> (#[trigger] more[i]).0 == "to"@ || more[i].0 == "fraction"@
                || more[i].0 == "case"@,
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && form::function_form(
            readers(deep),
            called(name, args, more),
        ) == Some(f),
        opentide_semantics::canonical::get(called(name, args, more), "call"@) == Some(
            formal::Json::Str(name),
        ),
{
    letters!["field" "const" "call" "args" "lists" "to" "fraction" "case"];
    let j = called(name, args, more);
    let of = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(of);
    assert forall|n: int| 0 < n < of.len() implies (#[trigger] of[n]).0 != of[0].0 by {
        if n >= 2 {
            assert(of[n] == more[n - 2]);
        }
    }
    lemma_there(of, 0);
    assert forall|n: int| 1 < n < of.len() implies (#[trigger] of[n]).0 != of[1].0 by {
        assert(of[n] == more[n - 2]);
    }
    lemma_there(of, 1);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != "field"@ && of[i].0
        != "const"@ && of[i].0 != "lists"@ by {
        if i >= 2 {
            assert(of[i] == more[i - 2]);
        }
    }
    assert(opentide_semantics::canonical::member(of, "field"@) is None);
    assert(opentide_semantics::canonical::member(of, "const"@) is None);
    assert(opentide_semantics::canonical::member(of, "lists"@) is None);
    reveal(form::term_form);
    reveal(says_term);
    deep
}

/// The options of a conversion.
pub(in super::super) open spec fn cast_options(to: Kind, how: Fraction) -> Seq<(Text, formal::Json)> {
    if how is Missing {
        seq![("to"@, to.formal()), ("fraction"@, formal::Json::Str("missing"@))]
    } else {
        seq![("to"@, to.formal())]
    }
}

/// A `cast` of a term reads the conversion of what that reads.
pub(in super::super) proof fn lemma_cast(
    w: World,
    of: formal::Json,
    more: Seq<(Text, formal::Json)>,
    to: Kind,
    how: Fraction,
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        to is Str || to is Int || to is Real,
        how is Cut || how is Missing,
        more == cast_options(to, how),
        says_term(called("cast"@, formal::Json::List(seq![of]), more), x),
        forall|y: means::Term| #[trigger] says_term(of, y) ==> reads_row(w, y, says),
    ensures
        reads_row(w, x, converted_read(says, to, how)),
{
    letters!["field" "const" "call" "args" "lists" "to" "fraction" "case" "on_fail" "unit" "at"
        "via" "written" "open" "cast" "lower" "upper" "length" "substring" "concat" "trim" "replace"
        "capture" "split" "join" "truncate" "int" "real" "string" "missing" "cut" "floor" "round"];
    let args = formal::Json::List(seq![of]);
    let j = called("cast"@, args, more);
    let deep = lemma_read_call("cast"@, args, more, x);
    let r = readers(deep);
    let f = x->Call_0;
    let xs = x->Call_1;
    reveal(form::function_form);
    reveal(form::cast_form);
    assert(form::function_form(r, j) == form::cast_form(r, j));
    let members = j->Object_0;
    lemma_absent(members);
    lemma_there(members, 2);
    if members.len() > 3 {
        lemma_there(members, 3);
    }
    assert(opentide_semantics::canonical::member(members, "on_fail"@) is None);
    assert(opentide_semantics::canonical::member(members, "unit"@) is None);
    to.lemma_reads();
    if how is Missing {
        let word = formal::Json::Str("missing"@);
        assert forall|u: Fraction| #[trigger]
            opentide_semantics::words::Word::word(u) == opentide_semantics::words::Word::word(
                how,
            ) implies u == how by {
            assert("missing"@.len() == 7);
        }
        lemma_word(how, word);
    } else {
        assert(opentide_semantics::canonical::member(members, "fraction"@) is None);
    }
    assert(f == (means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(how),
    }));
    assert(xs.len() == 1);
    let a = xs[0];
    assert(says_term(of, a)) by {
        assert(seq![of][0] == of);
    }
    assert(xs =~= seq![a]);
    let out = converted_read(says, to, how);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let v = says(at.row);
        lemma_reads_row(w, a, says, at.part(0));
        lemma_call_one(w, f, a, at, v);
        lemma_cast_value(w.env, v, to, how, inner_of(w, f, at.part(1)));
    }
    lemma_rows_read(w, x, out);
}

/// `coalesce` takes its argument as it is.
pub(in super::super) proof fn lemma_coalesce_named(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("coalesce"@, args), f),
    ensures
        f == (means::Function::Coalesce { empty: means::Choice::Set(false) }),
{
    letters!["call" "args" "lists" "empty" "at" "via" "written" "lower" "upper" "length" "substring"
        "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract"
        "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least"
        "greatest" "coalesce"];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::coalesce_form);
    let j = call_json("coalesce"@, args);
    let of = j->Object_0;
    lemma_absent(of);
    lemma_there(of, 0);
    assert(opentide_semantics::canonical::member(of, "empty"@) is None);
}

/// The first of two numbers that is one.
pub(in super::super) open spec fn first_there(a: Means, b: Means) -> Means {
    if a is Missing {
        b
    } else {
        a
    }
}

/// What `coalesce` of two values gives.
pub(in super::super) proof fn lemma_coalesce_value(
    e: Env,
    a: Means,
    b: Means,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![a, b],
            false,
            inner,
        ) == Ok::<Means, Stop>(first_there(a, b)),
{
    reveal(call);
    let args = seq![a, b];
    let taken_empty = opentide_semantics::env::taken(e, means::Choice::<bool>::Set(false));
    assert(!taken_empty);
    let p = |v: Means| !(v is Missing) && !(taken_empty && one(v) == Means::Str(Seq::empty()));
    reveal_with_fuel(Seq::filter, 3);
    assert(args.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Means>::empty());
    if !(a is Missing) && !(b is Missing) {
        assert(args.filter(p) =~= seq![a, b]);
    } else if !(a is Missing) {
        assert(args.filter(p) =~= seq![a]);
    } else if !(b is Missing) {
        assert(args.filter(p) =~= seq![b]);
    } else {
        assert(args.filter(p) =~= Seq::<Means>::empty());
    }
}

/// The term of a number reads the number, also of a text.
pub(in super::super) proof fn lemma_number(
    w: World,
    of: formal::Json,
    whole: formal::Json,
    decimal: formal::Json,
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        forall|y: means::Term| #[trigger] says_term(of, y) ==> reads_row(w, y, says),
        whole == called(
            "cast"@,
            formal::Json::List(seq![of]),
            cast_options(Kind::Int, Fraction::Missing),
        ),
        decimal == called(
            "cast"@,
            formal::Json::List(seq![of]),
            cast_options(Kind::Real, Fraction::Cut),
        ),
        x matches means::Term::Call(f, xs, false) && terms_say(
            formal::Json::List(seq![whole, decimal]),
            xs,
        ) && says_function(call_json("coalesce"@, formal::Json::List(seq![whole, decimal])), f),
    ensures
        reads_row(w, x, any_number_read(says)),
{
    let parts = seq![whole, decimal];
    let f = x->Call_0;
    let xs = x->Call_1;
    lemma_coalesce_named(formal::Json::List(parts), f);
    let (a, b) = (xs[0], xs[1]);
    assert(parts[0] == whole && parts[1] == decimal);
    assert(says_term(whole, a) && says_term(decimal, b));
    assert(xs =~= seq![a, b]);
    lemma_cast(
        w,
        of,
        cast_options(Kind::Int, Fraction::Missing),
        Kind::Int,
        Fraction::Missing,
        says,
        a,
    );
    lemma_cast(w, of, cast_options(Kind::Real, Fraction::Cut), Kind::Real, Fraction::Cut, says, b);
    let out = any_number_read(says);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let v = says(at.row);
        let first = converted(v, Kind::Int, Fraction::Missing);
        let second = converted(v, Kind::Real, Fraction::Cut);
        lemma_reads_row(w, a, converted_read(says, Kind::Int, Fraction::Missing), at.part(0));
        lemma_reads_row(w, b, converted_read(says, Kind::Real, Fraction::Cut), at.part(1));
        lemma_call_two(w, f, a, b, at, first, second);
        lemma_coalesce_value(w.env, first, second, inner_of(w, f, at.part(2)));
    }
    lemma_rows_read(w, x, out);
}

/// Whether a value is a number, and no text of one.
pub(in super::super) open spec fn is_number(v: Means) -> bool {
    one(v) is Int || one(v) is Real
}

/// Whether a value is a number, or a text where those are to be read too.
spec fn is_of(v: Means, texts: bool) -> bool {
    is_number(v) || texts && one(v) is Str
}

/// The names of the types of those.
spec fn names_of(texts: bool) -> Seq<Means> {
    if texts {
        seq![Means::Str("int"@), Means::Str("real"@), Means::Str("string"@)]
    } else {
        seq![Means::Str("int"@), Means::Str("real"@)]
    }
}

/// Two texts are equal as written just where they are one.
proof fn lemma_same_text(e: Env, own: Map<Text, Text>, a: Text, b: Text)
    ensures
        compare(e, own, plain(means::Op::Eq, Case::Exact), Means::Str(a), Means::Str(b)) is True
            <==> a == b,
        !(compare(
            e,
            own,
            plain(means::Op::Eq, Case::Exact),
            Means::Missing,
            Means::Str(b),
        ) is True),
{
}

/// A value has the name of a type just where it is of that type.
proof fn lemma_type_names(v: Means)
    ensures
        type_name(v) == "int"@ <==> one(v) is Int,
        type_name(v) == "real"@ <==> one(v) is Real,
        type_name(v) == "string"@ <==> one(v) is Str,
{
    letters!["missing" "bool" "int" "real" "string" "time" "duration" "ip" "list" "map"];
}

/// The name of its type is one of those just where the value is one.
proof fn lemma_type_of_number(e: Env, own: Map<Text, Text>, v: Means, texts: bool)
    ensures
        one_meets(e, own, means::Op::Eq, Case::Exact, type_said(v), names_of(texts)) == is_of(
            v,
            texts,
        ),
{
    hide(compare);
    let named = type_said(v);
    let words = names_of(texts);
    let all = listed(one(named));
    let name = type_name(v);
    let p = plain(means::Op::Eq, Case::Exact);
    lemma_same_text(e, own, name, "int"@);
    lemma_same_text(e, own, name, "real"@);
    lemma_same_text(e, own, name, "string"@);
    if !(v is Missing) {
        lemma_type_names(v);
        assert(all =~= seq![named]);
        assert forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < words.len() implies #[trigger] compare(
            e,
            own,
            p,
            all[i],
            words[j],
        ) is True == (words[j] == named) by {}
        if is_of(v, texts) {
            let j = if one(v) is Int {
                0int
            } else if one(v) is Real {
                1
            } else {
                2
            };
            assert(compare(e, own, p, all[0], words[j]) is True);
        }
    } else {
        assert(forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] is Missing);
    }
}

/// What tells whether a value is to be read as a number: the product reads all as one, the value is
/// a number or a text, or it is a number.
pub(in super::super) open spec fn asks_number(
    is_one: Predicate,
    why: Unknown,
    kinds: (Term, Term),
    words: (Seq<Term>, Seq<Term>),
    ways: Seq<Predicate>,
) -> bool {
    &&& ways.len() == 3
    &&& forall|p: means::Predicate| #[trigger]
        says(is_one.formal(), p) ==> (p matches means::Predicate::Open(open) && open.id
            == why.name() && (open.candidates matches Some(ps) && each_says(ways, ps)))
    &&& forall|p: means::Predicate| #[trigger]
        says(ways[0].formal(), p) ==> p == means::Predicate::Lit(Truth::True)
    &&& forall|p: means::Predicate| #[trigger]
        says(ways[1].formal(), p) ==> tests(p, kinds.0, Op::Eq(None), words.0)
    &&& forall|p: means::Predicate| #[trigger]
        says(ways[2].formal(), p) ==> tests(p, kinds.1, Op::Eq(None), words.1)
}

/// Whether a term is the type of another one.
pub(in super::super) open spec fn is_type_of(kind: Term, of: Term) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(kind.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
            each_json(seq![of]),
            xs,
        ) && says_function(call_json("type_of"@, each_json(seq![of])), f))
}

/// Whether some terms are the names of the types.
pub(in super::super) open spec fn are_names(words: Seq<Term>, texts: bool) -> bool {
    &&& words.len() == if texts {
        3int
    } else {
        2
    }
    &&& forall|y: means::Term| #[trigger]
        says_term(words[0].formal(), y) ==> y == means::Term::Const(Means::Str("int"@))
    &&& forall|y: means::Term| #[trigger]
        says_term(words[1].formal(), y) ==> y == means::Term::Const(Means::Str("real"@))
    &&& texts ==> forall|y: means::Term| #[trigger]
        says_term(words[2].formal(), y) ==> y == means::Term::Const(Means::Str("string"@))
}

/// The test of a type is true just where the value is of one of them.
proof fn lemma_tests_type(
    w: World,
    p: means::Predicate,
    kind: Term,
    of: Term,
    words: Seq<Term>,
    texts: bool,
    at: Scope,
    v: Means,
)
    requires
        tests(p, kind, Op::Eq(None), words),
        is_type_of(kind, of),
        worth(w, of, at, v),
        are_names(words, texts),
    ensures
        pred(w, p, at) matches Ok(t) && (t is True <==> is_of(v, texts)),
{
    reveal(tells);
    assert(crate::told::alike(at, at));
    let (e, own) = (w.env, w.module.tokenizers);
    let t = p->Test_0;
    assert(worth(w, kind, at, type_said(v))) by {
        assert forall|x: means::Term| #[trigger] says_term(kind.formal(), x) implies gives(
            w,
            x,
            at,
            type_said(v),
        ) by {
            let xs = x->Call_1;
            lemma_known("type_of"@, each_json(seq![of]), x->Call_0);
            assert(each_json(seq![of])->List_0[0] == of.formal());
            lemma_type_gives(w, xs, at, v);
        }
    }
    lemma_text_worth(w, words[0], at, "int"@);
    lemma_text_worth(w, words[1], at, "real"@);
    if texts {
        lemma_text_worth(w, words[2], at, "string"@);
    }
    lemma_tests_tell(w, p, kind, Op::Eq(None), words, at, type_said(v), names_of(texts));
    assert(t.op == means::Op::Eq);
    assert(taken(e, t.case) == Case::Exact);
    lemma_type_of_number(e, own, v, texts);
}

/// Whether a value is read as a number.
spec fn is_read(e: Env, v: Means) -> bool {
    let how = choice(e, "conversion"@, 3);
    how == 0 || is_of(v, how == 1)
}

/// It is true just where the product reads the value as a number.
proof fn lemma_asks_number(
    w: World,
    is_one: Predicate,
    why: Unknown,
    kinds: (Term, Term),
    of: (Term, Term),
    words: (Seq<Term>, Seq<Term>),
    ways: Seq<Predicate>,
    p: means::Predicate,
    at: Scope,
    v: Means,
)
    requires
        why.name() == "sigma:"@ + "conversion"@,
        asks_number(is_one, why, kinds, words, ways),
        is_type_of(kinds.0, of.0),
        is_type_of(kinds.1, of.1),
        worth(w, of.0, at, v),
        worth(w, of.1, at, v),
        are_names(words.0, true),
        are_names(words.1, false),
        says(is_one.formal(), p),
    ensures
        pred(w, p, at) matches Ok(t) && (t is True <==> is_read(w.env, v)),
{
    let open = p->Open_0;
    let ps = open.candidates->0;
    lemma_open_pred(w, open, at);
    let nth = choice(w.env, "conversion"@, 3);
    assert(says(ways[nth].formal(), ps[nth]));
    if nth == 0 {
        reveal(tells);
        assert(crate::told::alike(at, at));
        lemma_literal_tells(w, Truth::True, at);
    } else if nth == 1 {
        lemma_tests_type(w, ps[1], kinds.0, of.0, words.0, true, at, v);
    } else {
        lemma_tests_type(w, ps[2], kinds.1, of.1, words.1, false, at, v);
    }
}

/// A term that reads a value of a row is worth it there.
proof fn lemma_worth_here(w: World, of: Term, says: spec_fn(Record) -> Means, at: Scope)
    requires
        reads_term(w, of, says),
    ensures
        worth(w, of, at, says(at.row)),
{
    assert forall|z: means::Term| #[trigger] says_term(of.formal(), z) implies gives(
        w,
        z,
        at,
        says(at.row),
    ) by {
        assert(reads_row(w, z, says));
    }
}

/// The term of a number reads the number, a text only where the product does.
pub(in super::super) proof fn lemma_as_number(
    w: World,
    is_one: Predicate,
    why: Unknown,
    kinds: (Term, Term),
    of: (Term, Term),
    words: (Seq<Term>, Seq<Term>),
    ways: Seq<Predicate>,
    read: Term,
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        why.name() == "sigma:"@ + "conversion"@,
        asks_number(is_one, why, kinds, words, ways),
        is_type_of(kinds.0, of.0),
        is_type_of(kinds.1, of.1),
        reads_term(w, of.0, says),
        reads_term(w, of.1, says),
        reads_term(w, read, any_number_read(says)),
        are_names(words.0, true),
        are_names(words.1, false),
        x matches means::Term::Choose(ps, None) && cases_say(seq![(is_one, read)], ps),
    ensures
        reads_row(w, x, number_read(w.env, says)),
{
    let cases = x->Choose_0;
    assert(seq![(is_one, read)][0] == (is_one, read));
    let (p, y) = cases[0];
    let out = number_read(w.env, says);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let v = says(at.row);
        let here = at.part(0);
        lemma_worth_here(w, of.0, says, here);
        lemma_worth_here(w, of.1, says, here);
        lemma_asks_number(w, is_one, why, kinds, of, words, ways, p, here, v);
        lemma_reads_row(w, y, any_number_read(says), here);
        lemma_choose(w, cases, None, at);
        reveal_with_fuel(first_case, 2);
    }
    lemma_rows_read(w, x, out);
}

/// The reading that is taken of two, where the product picks one.
pub(in super::super) open spec fn picked(
    e: Env,
    name: Text,
    a: spec_fn(Record) -> Means,
    b: spec_fn(Record) -> Means,
) -> spec_fn(Record) -> Means {
    if choice(e, name, 2) == 0 {
        a
    } else {
        b
    }
}

/// One of two terms reads what the one that is taken reads.
pub(in super::super) proof fn lemma_open_reads(
    w: World,
    why: Unknown,
    name: Text,
    first: formal::Json,
    second: formal::Json,
    a: spec_fn(Record) -> Means,
    b: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        why.name() == "sigma:"@ + name,
        x matches means::Term::Open(of) && term_opens(of, why, first, second),
        forall|y: means::Term| #[trigger] says_term(first, y) ==> reads_row(w, y, a),
        forall|y: means::Term| #[trigger] says_term(second, y) ==> reads_row(w, y, b),
    ensures
        reads_row(w, x, picked(w.env, name, a, b)),
{
    let open = x->Open_0;
    let all = open.candidates->0;
    let out = picked(w.env, name, a, b);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        lemma_open_term(w, open, at);
        lemma_reads_row(w, all[0], a, at);
        lemma_reads_row(w, all[1], b, at);
    }
    lemma_rows_read(w, x, out);
}

/// A text in small letters.
pub(in super::super) open spec fn lowered(v: Means) -> Means {
    match v {
        Means::Str(text) => Means::Str(text.map_values(|c: char| ascii_lower(c))),
        _ => Means::Missing,
    }
}

/// The term of a key reads the value as it is compared.
pub(in super::super) proof fn lemma_alike(
    w: World,
    why: Unknown,
    first: formal::Json,
    second: formal::Json,
    lower: formal::Json,
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        why.name() == "sigma:"@ + "key_case"@,
        x matches means::Term::Open(of) && term_opens(of, why, first, lower),
        lower == called(
            "lower"@,
            formal::Json::List(seq![second]),
            seq![("case"@, Case::Ascii.formal())],
        ),
        forall|y: means::Term| #[trigger]
            says_term(first, y) ==> reads_row(w, y, converted_read(says, Kind::Str, Fraction::Cut)),
        forall|y: means::Term| #[trigger]
            says_term(second, y) ==> reads_row(
                w,
                y,
                converted_read(says, Kind::Str, Fraction::Cut),
            ),
    ensures
        reads_row(w, x, alike_read(w.env, says)),
{
    let a = converted_read(says, Kind::Str, Fraction::Cut);
    let b = |row: Record| lowered(converted(says(row), Kind::Str, Fraction::Cut));
    assert forall|y: means::Term| #[trigger] says_term(lower, y) implies reads_row(w, y, b) by {
        lemma_lower(w, second, says, y);
        lemma_same_reading(w, y, lowered_read(says), b);
    }
    lemma_open_reads(w, why, "key_case"@, first, lower, a, b, x);
    let out = picked(w.env, "key_case"@, a, b);
    assert forall|row: Record| #[trigger] out(row) == alike_read(w.env, says)(row) by {
        lemma_no_list(says(row), Kind::Str, Fraction::Cut);
        let v = says(row);
        assert(one(v) is List ==> converted(v, Kind::Str, Fraction::Cut) is Missing);
    }
    lemma_same_reading(w, x, out, alike_read(w.env, says));
}

/// A value as a text in small letters.
pub(in super::super) open spec fn lowered_read(says: spec_fn(Record) -> Means) -> spec_fn(Record) -> Means {
    |row: Record| lowered(converted(says(row), Kind::Str, Fraction::Cut))
}

/// `lower` of the text of a value.
pub(in super::super) proof fn lemma_lower(
    w: World,
    of: formal::Json,
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        says_term(
            called("lower"@, formal::Json::List(seq![of]), seq![("case"@, Case::Ascii.formal())]),
            x,
        ),
        forall|y: means::Term| #[trigger]
            says_term(of, y) ==> reads_row(w, y, converted_read(says, Kind::Str, Fraction::Cut)),
    ensures
        reads_row(w, x, lowered_read(says)),
{
    letters!["field" "const" "call" "args" "lists" "to" "fraction" "case" "at" "via" "written"
        "open" "lower" "ascii"];
    let args = formal::Json::List(seq![of]);
    let more = seq![("case"@, Case::Ascii.formal())];
    let j = called("lower"@, args, more);
    let deep = lemma_read_call("lower"@, args, more, x);
    let r = readers(deep);
    let f = x->Call_0;
    let xs = x->Call_1;
    reveal(form::function_form);
    reveal(form::lower_form);
    assert(form::function_form(r, j) == form::lower_form(r, j));
    let members = j->Object_0;
    lemma_there(members, 2);
    Case::Ascii.lemma_reads();
    assert(f == (means::Function::Lower { case: means::Choice::Set(Case::Ascii) }));
    assert(xs.len() == 1);
    let a = xs[0];
    assert(says_term(of, a)) by {
        assert(seq![of][0] == of);
    }
    assert(xs =~= seq![a]);
    let out = lowered_read(says);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let text = converted(says(at.row), Kind::Str, Fraction::Cut);
        lemma_reads_row(w, a, converted_read(says, Kind::Str, Fraction::Cut), at.part(0));
        lemma_call_one(w, f, a, at, text);
        lemma_no_list(says(at.row), Kind::Str, Fraction::Cut);
        lemma_lower_value(w.env, text, inner_of(w, f, at.part(1)));
    }
    lemma_rows_read(w, x, out);
}

/// What `lower` gives of a text or of nothing.
pub(in super::super) proof fn lemma_lower_value(e: Env, v: Means, inner: spec_fn(int, Means) -> Fate<Means>)
    requires
        v is Str || v is Missing,
    ensures
        call(
            e,
            means::Function::Lower { case: means::Choice::Set(Case::Ascii) },
            seq![v],
            false,
            inner,
        ) == Ok::<Means, Stop>(lowered(v)),
{
    reveal(call);
    reveal(function);
    let args = seq![v].map_values(|v: Means| one(v));
    assert(args =~= seq![v]);
    if v is Missing {
        assert(args[0] is Missing);
    }
}

// ---- the readings of the rows ----
/// A column of the row reads what a name of the correlation is under.
pub(in super::super) proof fn lemma_reads_field(
    rules: correlated::Rules,
    of: Correlation,
    name: Word,
    n: int,
    field: Text,
    at_column: Text,
    x: Term,
)
    requires
        0 <= n < of.rules@.len(),
        resolved(rules, of, name.text@, n) == Some(field),
        at_column == if (inner(rules, of, n) matches Some(of_it) && is_named(
            of_it.group_by@,
            field,
        )) {
            by_column(field)
        } else {
            field
        },
        forall|y: means::Term| #[trigger]
            says_term(x.formal(), y) ==> y == means::Term::Field(at_column, None),
    ensures
        forall|w: World| #[trigger] reads_term(w, x, under_row(rules, of, name, n)),
{
    assert forall|w: World| #[trigger] reads_term(w, x, under_row(rules, of, name, n)) by {
        assert forall|y: means::Term| #[trigger] says_term(x.formal(), y) implies reads_row(
            w,
            y,
            under_row(rules, of, name, n),
        ) by {
            let out = under_row(rules, of, name, n);
            assert forall|at: Scope| #[trigger]
                term(w, y, at) == Ok::<Means, Stop>(out(at.row)) by {
                lemma_field(w, at_column, None, at);
            }
            lemma_rows_read(w, y, out);
        }
    }
}

/// When a row of an event was.
pub(in super::super) proof fn lemma_plain_time(
    w: World,
    rules: correlated::Rules,
    of: Correlation,
    n: int,
    x: means::Term,
)
    requires
        inner(rules, of, n) is None,
        x == means::Term::Field("$time"@, None),
    ensures
        reads_row(w, x, time_read(w.env, rules, of, n)),
{
    let out = time_read(w.env, rules, of, n);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        lemma_field(w, "$time"@, None, at);
        opentide_semantics::value::lemma_one_is_settled(column(Means::Map(at.row), "$time"@));
    }
    lemma_rows_read(w, x, out);
}

/// When a row of another correlation was: at its last event or at its first.
pub(in super::super) proof fn lemma_nested_time(
    w: World,
    rules: correlated::Rules,
    of: Correlation,
    n: int,
    why: Unknown,
    last: formal::Json,
    first: formal::Json,
    x: means::Term,
)
    requires
        inner(rules, of, n) is Some,
        why.name() == "sigma:"@ + "nested_time"@,
        x matches means::Term::Open(open) && term_opens(open, why, last, first),
        forall|y: means::Term| #[trigger]
            says_term(last, y) ==> y == means::Term::Field("sigma::last"@, None),
        forall|y: means::Term| #[trigger]
            says_term(first, y) ==> y == means::Term::Field("sigma::first"@, None),
    ensures
        reads_row(w, x, time_read(w.env, rules, of, n)),
{
    let a = |row: Record| seen(row, "sigma::last"@);
    let b = |row: Record| seen(row, "sigma::first"@);
    assert forall|y: means::Term| #[trigger] says_term(last, y) implies reads_row(w, y, a) by {
        assert forall|at: Scope| #[trigger] term(w, y, at) == Ok::<Means, Stop>(a(at.row)) by {
            lemma_field(w, "sigma::last"@, None, at);
        }
        lemma_rows_read(w, y, a);
    }
    assert forall|y: means::Term| #[trigger] says_term(first, y) implies reads_row(w, y, b) by {
        assert forall|at: Scope| #[trigger] term(w, y, at) == Ok::<Means, Stop>(b(at.row)) by {
            lemma_field(w, "sigma::first"@, None, at);
        }
        lemma_rows_read(w, y, b);
    }
    lemma_open_reads(w, why, "nested_time"@, last, first, a, b, x);
    let out = picked(w.env, "nested_time"@, a, b);
    assert forall|row: Record| #[trigger] out(row) == time_read(w.env, rules, of, n)(row) by {
        opentide_semantics::value::lemma_one_is_settled(column(Means::Map(row), "sigma::last"@));
        opentide_semantics::value::lemma_one_is_settled(column(Means::Map(row), "sigma::first"@));
    }
    lemma_same_reading(w, x, out, time_read(w.env, rules, of, n));
}

/// The number of a rule, as a constant.
pub(in super::super) proof fn lemma_rule_number(w: World, n: int, number: i64, x: means::Term)
    requires
        number == n,
        x matches means::Term::Const(v) && crate::made::constant_says(
            (formal::Json::Int(number as int), None),
            v,
        ),
    ensures
        reads_row(w, x, rule_read(n)),
{
    let out = rule_read(n);
    let v = x->Const_0;
    assert(v == Means::Int(n));
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        lemma_const(w, v, at);
    }
    lemma_rows_read(w, x, out);
}

// ---- the rows with the columns set ----
/// A record in order stays so with one value more, or another.
pub(in super::super) proof fn lemma_with_ordered(r: Record, name: Text, v: Means)
    requires
        in_order(r),
    ensures
        in_order(with(r, name, v)),
        forall|i: int|
            0 <= i < with(r, name, v).len() ==> (#[trigger] with(r, name, v)[i]) == (name, v)
                || r.contains(with(r, name, v)[i]),
    decreases r.len(),
{
    let out = with(r, name, v);
    if r.len() > 0 {
        let less = r.drop_last();
        let last = r.last();
        assert(last == r[r.len() - 1]);
        lemma_texts(last.0, name);
        match texts(last.0, name) {
            Order::Before => {
                assert(out == r.push((name, v)));
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    if k == r.len() && i < r.len() - 1 {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                        lemma_texts_go_on(r[i].0, last.0, name);
                    }
                }
                assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]) == (name, v)
                    || r.contains(out[i]) by {
                    if i < r.len() {
                        assert(r[i] == out[i]);
                    }
                }
            },
            Order::Tied => {
                assert(out == less.push((name, v)));
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    assert(out[i] == r[i]);
                    if k == less.len() {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                    } else {
                        assert(out[k] == r[k]);
                    }
                }
                assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]) == (name, v)
                    || r.contains(out[i]) by {
                    if i < less.len() {
                        assert(r[i] == out[i]);
                    }
                }
            },
            Order::After => {
                assert(in_order(less));
                lemma_with_ordered(less, name, v);
                let before = with(less, name, v);
                assert(out == before.push(last));
                assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                    (#[trigger] out[i]).0,
                    (#[trigger] out[k]).0,
                ) is Before by {
                    if k == before.len() {
                        assert(out[i] == before[i]);
                        if before[i] != (name, v) {
                            let q = choose|q: int| 0 <= q < less.len() && less[q] == before[i];
                            assert(r[q] == less[q]);
                            assert(texts(r[q].0, r[r.len() - 1].0) is Before);
                        }
                    } else {
                        assert(out[i] == before[i] && out[k] == before[k]);
                    }
                }
                assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]) == (name, v)
                    || r.contains(out[i]) by {
                    if i < before.len() {
                        assert(out[i] == before[i]);
                        if before[i] != (name, v) {
                            let q = choose|q: int| 0 <= q < less.len() && less[q] == before[i];
                            assert(r[q] == out[i]);
                        }
                    } else {
                        assert(r[r.len() - 1] == out[i]);
                    }
                }
            },
        }
    }
}

/// And with several.
pub(in super::super) proof fn lemma_over_ordered(r: Record, other: Record)
    requires
        in_order(r),
    ensures
        in_order(over(r, other)),
    decreases other.len(),
{
    if other.len() > 0 {
        lemma_over_ordered(r, other.drop_last());
        lemma_with_ordered(over(r, other.drop_last()), other.last().0, other.last().1);
    }
}

/// The last place of a name is where a record has it.
pub(in super::super) proof fn lemma_last_place(of: Record, k: int)
    requires
        0 <= k < of.len(),
        forall|i: int| k < i < of.len() ==> (#[trigger] of[i]).0 != of[k].0,
    ensures
        place(of, of[k].0) == k,
    decreases of.len(),
{
    if k < of.len() - 1 {
        assert(of.last() == of[of.len() - 1]);
        let less = of.drop_last();
        assert forall|i: int| k < i < less.len() implies (#[trigger] less[i]).0 != less[k].0 by {
            assert(less[i] == of[i]);
        }
        lemma_last_place(less, k);
    }
}

/// A row with columns of their own set, each once: they read as set, a field as before.
pub(in super::super) proof fn lemma_set_row(
    row: Record,
    names: Seq<Text>,
    says: Seq<spec_fn(Record) -> Means>,
)
    requires
        in_order(row),
        names.len() == says.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
        forall|i: int| 0 <= i < names.len() ==> is_own(#[trigger] names[i]),
        forall|i: int| 0 <= i < says.len() ==> one((#[trigger] says[i])(row)) == says[i](row),
    ensures
        in_order(row_with(names, says, row)),
        same_fields(row, row_with(names, says, row)),
        forall|k: int|
            0 <= k < names.len() ==> seen(row_with(names, says, row), #[trigger] names[k])
                == says[k](row),
{
    let cols = Seq::new(names.len(), |k: int| (names[k], values_of(says, row)[k]));
    let made = row_with(names, says, row);
    assert(made == over(row, cols));
    lemma_over_ordered(row, cols);
    assert forall|k: int| 0 <= k < names.len() implies seen(made, #[trigger] names[k]) == says[k](
        row,
    ) by {
        let name = names[k];
        assert forall|i: int| k < i < cols.len() implies (#[trigger] cols[i]).0 != cols[k].0 by {
            assert(names[k] != names[i]);
        }
        lemma_last_place(cols, k);
        lemma_over(row, cols, name);
        assert(holds(cols, name));
        assert(value_at(cols, name) == says[k](row));
        reveal(column);
        assert(column(Means::Map(made), name) == value_at(made, name));
    }
    assert forall|name: Text| !is_own(name) implies #[trigger] seen(row, name) == seen(
        made,
        name,
    ) by {
        let columns = stems(name);
        assert forall|c: Text| #[trigger] columns.names.contains(c) implies same_in(
            row,
            made,
            c,
        ) by {
            lemma_listed(cols, c);
            if holds(cols, c) {
                let i = choose|i: int| 0 <= i < cols.len() && (#[trigger] cols[i]).0 == c;
                assert(is_own(names[i]));
                reveal_strlit("sigma::");
                assert(c.len() <= name.len());
                assert(c =~= name.subrange(0, c.len() as int));
                assert("sigma::"@ =~= name.subrange(0, "sigma::"@.len() as int));
                assert(is_own(name));
            }
            lemma_over(row, cols, c);
        }
        assert(near_in(row, made, columns));
        lemma_column(row, made, columns, name);
    }
}

/// The names of the columns are each once, and all a correlation's own.
pub(in super::super) proof fn lemma_names(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
    ensures
        forall|i: int, j: int|
            0 <= i < j < names_set(rules, of, keys, fields).len() ==> #[trigger] names_set(
                rules,
                of,
                keys,
                fields,
            )[i] != #[trigger] names_set(rules, of, keys, fields)[j],
        forall|i: int|
            0 <= i < names_set(rules, of, keys, fields).len() ==> is_own(
                #[trigger] names_set(rules, of, keys, fields)[i],
            ),
{
    let names = names_set(rules, of, keys, fields);
    assert forall|i: int| 0 <= i < names.len() implies is_own(#[trigger] names[i]) && kind_of(
        names[i],
    ) == kind_at(of, keys, fields, i) by {
        lemma_name(rules, of, keys, fields, i);
    }
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        if names[i] == names[j] {
            assert(kind_at(of, keys, fields, i) == kind_at(of, keys, fields, j));
            let k = keys.len() as int;
            if j < k {
                lemma_after("sigma::by::"@, keys[i].text@, keys[j].text@);
                assert(keys[i].text@ != keys[j].text@);
            } else if k <= i && j < k + fields.len() {
                lemma_after("sigma::value::"@, fields[i - k].text@, fields[j - k].text@);
                assert(fields[i - k].text@ != fields[j - k].text@);
            } else {
                assert(names.len() <= k + fields.len() + 2);
                lemma_name(rules, of, keys, fields, i);
                lemma_name(rules, of, keys, fields, j);
            }
        }
    }
}

/// The letter that tells the columns of a correlation apart.
pub(in super::super) open spec fn kind_of(name: Text) -> char {
    name[7]
}

/// Which the column at place `i` has.
pub(in super::super) open spec fn kind_at(
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    i: int,
) -> char {
    if i < keys.len() {
        'b'
    } else if i < keys.len() + fields.len() {
        'v'
    } else if i == keys.len() + fields.len() && near(of.kind->0.text@) {
        'r'
    } else {
        't'
    }
}

/// What the name at a place is.
pub(in super::super) proof fn lemma_name(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    i: int,
)
    requires
        0 <= i < names_set(rules, of, keys, fields).len(),
    ensures
        is_own(names_set(rules, of, keys, fields)[i]),
        kind_of(names_set(rules, of, keys, fields)[i]) == kind_at(of, keys, fields, i),
        i < keys.len() ==> names_set(rules, of, keys, fields)[i] == by_column(keys[i].text@),
        keys.len() <= i < keys.len() + fields.len() ==> names_set(rules, of, keys, fields)[i]
            == value_column(fields[i - keys.len()].text@),
{
    letters!["sigma::" "sigma::by::" "sigma::value::" "sigma::rule" "sigma::time"];
    let name = names_set(rules, of, keys, fields)[i];
    assert("sigma::"@ =~= name.subrange(0, 7));
}

/// What is put after the same is told apart.
pub(in super::super) proof fn lemma_after(first: Text, a: Text, b: Text)
    ensures
        first + a == first + b ==> a == b,
{
    if first + a == first + b {
        assert(a =~= (first + a).skip(first.len() as int));
        assert(b =~= (first + b).skip(first.len() as int));
    }
}

/// A value as it is compared is one value.
pub(in super::super) proof fn lemma_alike_one(e: Env, v: Means)
    ensures
        one(alike(e, v)) == alike(e, v),
{
    opentide_semantics::value::lemma_one_is_settled(v);
}

/// So is a value as a number.
pub(in super::super) proof fn lemma_number_one(e: Env, v: Means)
    ensures
        one(as_a_number(e, v)) == as_a_number(e, v),
{
    opentide_semantics::value::lemma_one_is_settled(v);
}

/// A name with the same text reads the same, of the hit of the row.
pub(in super::super) proof fn lemma_under_row(
    rules: correlated::Rules,
    of: Correlation,
    one_name: Word,
    other: Word,
    n: int,
    t: Tuple,
)
    requires
        one_name.text@ == other.text@,
    ensures
        under_row(rules, of, one_name, n)(t.row) == under(
            rules,
            of,
            other,
            hit_of(rules, of, n, t),
        ),
{
}

/// Whether a row is one of `row` with the columns set: they read what they are to.
pub(in super::super) open spec fn reads_as_set(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    row: Record,
    made: Record,
) -> bool {
    &&& in_order(made)
    &&& same_fields(row, made)
    &&& forall|k: int|
        0 <= k < names_set(rules, of, keys, fields).len() ==> seen(
            made,
            #[trigger] names_set(rules, of, keys, fields)[k],
        ) == readings(e, rules, of, keys, fields, n)[k](row)
}

/// What each column reads is one value, never a list of one.
pub(in super::super) proof fn lemma_readings_one(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    row: Record,
    i: int,
)
    requires
        0 <= i < readings(e, rules, of, keys, fields, n).len(),
    ensures
        one(readings(e, rules, of, keys, fields, n)[i](row)) == readings(
            e,
            rules,
            of,
            keys,
            fields,
            n,
        )[i](row),
{
    let says = readings(e, rules, of, keys, fields, n);
    let k = keys.len() as int;
    let f = fields.len() as int;
    if i < k {
        assert(says[i] == alike_read(e, under_row(rules, of, *keys[i], n)));
        lemma_alike_one(e, under_row(rules, of, *keys[i], n)(row));
    } else if i < k + f {
        let under = under_row(rules, of, *fields[i - k], n);
        assert(says[i] == field_read(e, of, under));
        lemma_alike_one(e, under(row));
        lemma_number_one(e, under(row));
    } else if i == k + f && near(of.kind->0.text@) {
        assert(says[i] == rule_read(n));
    } else {
        assert(says[i] == time_read(e, rules, of, n));
        let hit = hit_of(rules, of, n, Tuple { row, behind: Set::empty() });
        opentide_semantics::value::lemma_one_is_settled(hit.last);
        opentide_semantics::value::lemma_one_is_settled(hit.first);
    }
}

/// The columns that are set read what they are to, and a field as before.
pub(in super::super) proof fn lemma_reads_as_set(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    row: Record,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        in_order(row),
    ensures
        reads_as_set(
            e,
            rules,
            of,
            keys,
            fields,
            n,
            row,
            row_with(
                names_set(rules, of, keys, fields),
                readings(e, rules, of, keys, fields, n),
                row,
            ),
        ),
{
    let names = names_set(rules, of, keys, fields);
    let says = readings(e, rules, of, keys, fields, n);
    lemma_names(rules, of, keys, fields);
    assert(names.len() == says.len());
    assert forall|i: int| 0 <= i < says.len() implies one((#[trigger] says[i])(row)) == says[i](
        row,
    ) by {
        lemma_readings_one(e, rules, of, keys, fields, n, row, i);
    }
    lemma_set_row(row, names, says);
}

/// The columns of the keys have what the hit is grouped by.
pub(in super::super) proof fn lemma_keys_prepared(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    made: Record,
)
    requires
        are_once(keys, of.group_by@),
        reads_as_set(e, rules, of, keys, fields, n, t.row, made),
    ensures
        forall|i: int|
            0 <= i < of.group_by@.len() ==> seen(
                made,
                by_column((#[trigger] of.group_by@[i]).text@),
            ) == alike(e, under(rules, of, of.group_by@[i], hit_of(rules, of, n, t))),
{
    assert forall|i: int| 0 <= i < of.group_by@.len() implies seen(
        made,
        by_column((#[trigger] of.group_by@[i]).text@),
    ) == alike(e, under(rules, of, of.group_by@[i], hit_of(rules, of, n, t))) by {
        let j = choose|j: int|
            0 <= j < keys.len() && (#[trigger] keys[j]).text@ == (#[trigger] of.group_by@[i]).text@;
        lemma_name(rules, of, keys, fields, j);
        assert(seen(made, names_set(rules, of, keys, fields)[j]) == readings(
            e,
            rules,
            of,
            keys,
            fields,
            n,
        )[j](t.row));
        assert(readings(e, rules, of, keys, fields, n)[j] == alike_read(
            e,
            under_row(rules, of, *keys[j], n),
        ));
        lemma_under_row(rules, of, *keys[j], of.group_by@[i], n, t);
    }
}

/// The columns of the counted values have them.
pub(in super::super) proof fn lemma_values_prepared(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    made: Record,
)
    requires
        are_once(fields, fields_of(of)),
        reads_as_set(e, rules, of, keys, fields, n, t.row, made),
    ensures
        forall|i: int|
            0 <= i < fields_of(of).len() ==> seen(
                made,
                value_column((#[trigger] fields_of(of)[i]).text@),
            ) == if of.kind->0.text@ == "value_count"@ {
                alike(e, under(rules, of, fields_of(of)[i], hit_of(rules, of, n, t)))
            } else {
                as_a_number(e, under(rules, of, fields_of(of)[i], hit_of(rules, of, n, t)))
            },
{
    let k = keys.len() as int;
    assert forall|i: int| 0 <= i < fields_of(of).len() implies seen(
        made,
        value_column((#[trigger] fields_of(of)[i]).text@),
    ) == if of.kind->0.text@ == "value_count"@ {
        alike(e, under(rules, of, fields_of(of)[i], hit_of(rules, of, n, t)))
    } else {
        as_a_number(e, under(rules, of, fields_of(of)[i], hit_of(rules, of, n, t)))
    } by {
        let j = choose|j: int|
            0 <= j < fields.len() && (#[trigger] fields[j]).text@ == (#[trigger] fields_of(
                of,
            )[i]).text@;
        lemma_name(rules, of, keys, fields, k + j);
        assert(seen(made, names_set(rules, of, keys, fields)[k + j]) == readings(
            e,
            rules,
            of,
            keys,
            fields,
            n,
        )[k + j](t.row));
        assert(readings(e, rules, of, keys, fields, n)[k + j] == field_read(
            e,
            of,
            under_row(rules, of, *fields[j], n),
        ));
        lemma_under_row(rules, of, *fields[j], fields_of(of)[i], n, t);
    }
}

/// The rule's number, the event and the time are where the nodes read them.
pub(in super::super) proof fn lemma_marks_prepared(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
    made: Record,
)
    requires
        0 <= n < of.rules@.len(),
        reads_as_set(e, rules, of, keys, fields, n, t.row, made),
    ensures
        near(of.kind->0.text@) ==> seen(made, "sigma::rule"@) == Means::Int(n),
        seen(made, "$id"@) == hit_of(rules, of, n, t).id,
        seen(made, time_column(rules, of)) == when(e, hit_of(rules, of, n, t)),
{
    let names = names_set(rules, of, keys, fields);
    let says = readings(e, rules, of, keys, fields, n);
    let row = t.row;
    let at = keys.len() + fields.len() as int;
    if near(of.kind->0.text@) {
        assert(names[at] == "sigma::rule"@);
        assert(says[at] == rule_read(n));
        assert(seen(made, names[at]) == says[at](row));
    }
    letters!["sigma::" "$id" "$time"];
    assert(!is_own("$id"@)) by {
        assert("$id"@.len() == 3);
    }
    assert(seen(row, "$id"@) == seen(made, "$id"@));
    if nests(rules, of) {
        let last = names.len() - 1;
        assert(names[last] == "sigma::time"@);
        assert(says[last] == time_read(e, rules, of, n));
        assert(seen(made, names[last]) == says[last](row));
    } else {
        assert(!is_own("$time"@)) by {
            assert("$time"@.len() == 5);
        }
        assert(seen(row, "$time"@) == seen(made, "$time"@));
        assert(inner(rules, of, n) is None);
        opentide_semantics::value::lemma_one_is_settled(column(Means::Map(row), "$time"@));
    }
}

/// A row of a rule with the columns set has what the nodes of the correlation read of its hit.
pub(in super::super) proof fn lemma_row_prepared(
    e: Env,
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    t: Tuple,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        happened(rules, of, n, t),
    ensures
        ({
            let made = row_with(
                names_set(rules, of, keys, fields),
                readings(e, rules, of, keys, fields, n),
                t.row,
            );
            &&& same_fields(t.row, made)
            &&& prepared(e, rules, of, hit_of(rules, of, n, t), made)
        }),
{
    let made = row_with(
        names_set(rules, of, keys, fields),
        readings(e, rules, of, keys, fields, n),
        t.row,
    );
    lemma_reads_as_set(e, rules, of, keys, fields, n, t.row);
    lemma_keys_prepared(e, rules, of, keys, fields, n, t, made);
    lemma_values_prepared(e, rules, of, keys, fields, n, t, made);
    lemma_marks_prepared(e, rules, of, keys, fields, n, t, made);
}

/// Where nothing is set, the rows of a rule are prepared as they are.
pub(in super::super) proof fn lemma_as_they_are(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        names_set(rules, of, keys, fields).len() == 0,
    ensures
        has_columns(rules, of, n, w, p, table(w, p, at)),
{
    if let Ok(rows) = table(w, p, at) {
        if forall|i: int| 0 <= i < rows.len() ==> happened(rules, of, n, #[trigger] rows[i]) {
            let names = names_set(rules, of, keys, fields);
            assert forall|i: int| 0 <= i < rows.len() implies {
                &&& (#[trigger] rows[i]).behind == rows[i].behind
                &&& same_fields(rows[i].row, rows[i].row)
                &&& prepared(w.env, rules, of, hit_of(rules, of, n, rows[i]), rows[i].row)
            } by {
                let says = readings(w.env, rules, of, keys, fields, n);
                lemma_row_prepared(w.env, rules, of, keys, fields, n, rows[i]);
                let cols = Seq::new(
                    names.len(),
                    |k: int| (names[k], values_of(says, rows[i].row)[k]),
                );
                assert(cols.len() == 0);
                assert(row_with(names, says, rows[i].row) == over(rows[i].row, cols));
            }
            assert(prepares(w.env, rules, of, n, rows, rows));
        }
    }
    assert(table(w, p, at) == table(w, p, at));
}

/// What a `map` that was made to set these is read as.
pub(in super::super) proof fn lemma_map_read(
    made: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        says_plan(made, p),
        is_node(made, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
    ensures
        p matches means::Plan::Map { input, set: read, keep, drop } && keep is None
            && drop.names.len() == 0 && drop.like.len() == 0 && says_plan(from, *input)
            && read.len() == set.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] read[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                read[i].1,
            ),
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    let all = seq![("node"@, formal::Json::Str("map"@))] + seq![
        ("input"@, from),
        ("set"@, each_pair(set)),
    ];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "input"@, 1);
    lemma_under(all, "set"@, 2);
    lemma_under(all, "keep"@, -1);
    lemma_under(all, "keep_like"@, -1);
    lemma_under(all, "drop"@, -1);
    lemma_under(all, "drop_like"@, -1);
    assert(get(made, "node"@) == member(all, "node"@));
    assert(get(made, "input"@) == member(all, "input"@));
    assert(get(made, "set"@) == member(all, "set"@));
    assert(get(made, "keep"@) == member(all, "keep"@));
    assert(get(made, "keep_like"@) == member(all, "keep_like"@));
    assert(get(made, "drop"@) == member(all, "drop"@));
    assert(get(made, "drop_like"@) == member(all, "drop_like"@));
    lemma_map_says(made, p);
    let read = p->Map_set;
    let written = each_pair(set)->List_0;
    assert(written.len() == set.len());
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] read[i]).0 == set[i].0@
        && says_term(set[i].1.formal(), read[i].1) by {
        assert(written[i] == pair(set[i]));
    }
}

/// The rows of a `map` that sets the columns of a rule are prepared.
pub(in super::super) proof fn lemma_mapped(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    set: Seq<(String, Term)>,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        sets_right(rules, of, keys, fields, n, set),
        p matches means::Plan::Map { set: read, keep, drop, .. } && keep is None && drop.names.len()
            == 0 && drop.like.len() == 0 && read.len() == set.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] read[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                read[i].1,
            ),
    ensures
        p matches means::Plan::Map { input, .. } && has_columns(
            rules,
            of,
            n,
            w,
            *input,
            table(w, p, at),
        ),
{
    let read = p->Map_set;
    let input = *p->Map_input;
    let names = names_set(rules, of, keys, fields);
    let says = readings(w.env, rules, of, keys, fields, n);
    assert(names.len() == says.len());
    let terms = read.map_values(|s: (Text, means::Term)| s.1);
    assert forall|i: int| 0 <= i < terms.len() implies reads_row(
        w,
        #[trigger] terms[i],
        says[i],
    ) by {
        assert(right_at(rules, of, keys, fields, n, i, set[i]));
        assert(reads_term(w, set[i].1, says[i]));
        assert(says_term(set[i].1.formal(), read[i].1));
    }
    assert(reads_rows(w, terms, says));
    lemma_map_rows(w, p, at, says);
    let set_names = read.map_values(|s: (Text, means::Term)| s.0);
    assert forall|i: int| 0 <= i < set_names.len() implies #[trigger] set_names[i] == names[i] by {
        assert(read[i].0 == set[i].0@);
        assert(right_at(rules, of, keys, fields, n, i, set[i]));
    }
    assert(set_names =~= names);
    let below = at.part(0);
    if let Ok(rows) = table(w, input, below) {
        let out = rows.map_values(|t: Tuple| Tuple { row: row_with(names, says, t.row), ..t });
        assert(table(w, p, at) == Ok::<Table, Stop>(out));
        if forall|i: int| 0 <= i < rows.len() ==> happened(rules, of, n, #[trigger] rows[i]) {
            assert forall|i: int| 0 <= i < rows.len() implies {
                &&& (#[trigger] out[i]).behind == rows[i].behind
                &&& same_fields(rows[i].row, out[i].row)
                &&& prepared(w.env, rules, of, hit_of(rules, of, n, rows[i]), out[i].row)
            } by {
                lemma_row_prepared(w.env, rules, of, keys, fields, n, rows[i]);
            }
            assert(prepares(w.env, rules, of, n, rows, out));
        }
    }
    assert(table(w, input, below) == table(w, input, below));
}

/// The draft that is made of a rule's: its plan with the columns, or itself where there are none.
pub(in super::super) proof fn lemma_given(
    rules: correlated::Rules,
    of: Correlation,
    keys: Seq<&Word>,
    fields: Seq<&Word>,
    n: int,
    from: formal::Json,
    made: formal::Json,
    set: Seq<(String, Term)>,
)
    requires
        are_once(keys, of.group_by@),
        are_once(fields, fields_of(of)),
        0 <= n < of.rules@.len(),
        sets_right(rules, of, keys, fields, n, set),
        set.len() == 0 ==> made == from,
        set.len() > 0 ==> is_node(made, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
    ensures
        given_right(rules, of, from, made, n),
{
    assert forall|p: means::Plan| #[trigger] says_plan(made, p) implies exists|q: means::Plan|
     #[trigger]
        says_plan(from, q) && gives_columns(rules, of, n, q, p) by {
        if set.len() == 0 {
            assert forall|w: World, at: Scope|
                has_columns(rules, of, n, w, p, #[trigger] table(w, p, at)) by {
                lemma_as_they_are(rules, of, keys, fields, n, w, p, at);
            }
            assert(says_plan(from, p) && gives_columns(rules, of, n, p, p));
        } else {
            lemma_map_read(made, from, set, p);
            let q = *p->Map_input;
            assert forall|w: World, at: Scope|
                has_columns(rules, of, n, w, q, #[trigger] table(w, p, at)) by {
                lemma_mapped(rules, of, keys, fields, n, set, w, p, at);
            }
            assert(says_plan(from, q) && gives_columns(rules, of, n, q, p));
        }
    }
}

} // verus!
