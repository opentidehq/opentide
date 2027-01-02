//! What is meant by the calls that ask of a value or choose one of some (#5243): `isempty`,
//! `isnull` and their opposites, and for which arguments the proof covers a call of them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::calls::{arguments_taken, as_they_are, has_of, is_mixed, none_empty, none_missing};
use super::choosing::Choice;
use super::frame::{covered, values_of};
use super::meaning::calls::{
    any_type, builtin, builtin_type, case_from, case_type, denied, empty_of, first_present,
    is_true, null_of, taken,
};
use super::meaning::values::{converted, mapped, of_all};
use super::meaning::{self, Asked, constant, found, loose, number_type, type_of};
use super::own::constant_in;
use super::rows::no_constant;
use super::scalar::Expressed;
use super::tree::{Argument, Expr, Says};
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::{Constant, Predicate, Term, Value as _};
use crate::made::says;
use crate::told::exact::{May, comes_to, lemma_not_comes, may_be, not_of};
use crate::told::outcomes::{
    Comes, as_truth, as_value, chooses, chosen, drawn, in_order, lemma_truth_again, told_truth,
    told_value, worth_any,
};

verus! {

// ------------------------------------------------------------------ what is asked of a value
/// A test, or that it is not so.
pub(in crate::kql) open spec fn denied_may(may: May, negated: bool) -> May {
    if negated {
        not_of(may)
    } else {
        may
    }
}

/// What `isempty(a)` comes to as a test, or `isnotempty(a)`.
pub(in crate::kql) open spec fn empty_may(q: Asked, a: Comes, ty: Type, negated: bool) -> May {
    denied_may(told_truth(empty_of(q, a, ty)), negated)
}

/// What `isnull(a)` does, or `isnotnull(a)`.
pub(in crate::kql) open spec fn null_may(q: Asked, a: Comes, ty: Type, negated: bool) -> May {
    denied_may(told_truth(null_of(q, a, ty)), negated)
}

/// A predicate that is not another one comes to the other truth values.
pub(in crate::kql) proof fn lemma_not_may_be(
    w: World,
    r: Predicate,
    of: Predicate,
    at: Scope,
    may: May,
)
    requires
        may_be(w, of, at, may),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Not(o) && says(
                of.formal(),
                *o,
            )),
    ensures
        may_be(w, r, at, not_of(may)),
{
    assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        not_of(may),
    ) by {
        let o = match p {
            means_as::Predicate::Not(o) => o,
            _ => arbitrary(),
        };
        lemma_not_comes(w, *o, at, may);
    }
}

/// A test that is denied is, as a value, the value of the test denied.
proof fn lemma_denied(may: May, f: Fate<Value>)
    requires
        told_value(not_of(may))(f),
    ensures
        mapped(told_value(may), |v: Value| denied(v))(f),
{
    let t = choose|t: Fate<Truth>| #[trigger] not_of(may)(t) && f == as_value(t);
    let g = choose|g: Fate<Truth>| #[trigger] may(g) && t == crate::told::exact::turned(g);
    let was = as_value(g);
    assert(told_value(may)(was));
    if let Ok(v) = was {
        assert(crate::told::outcomes::just(denied(v))(f));
    }
}

// ------------------------------------------------------------------ which calls
/// What a name asks or chooses, of so many arguments.
pub(in crate::kql) open spec fn choice_named(name: Text, n: nat) -> Option<Choice> {
    if n == 1 && name == "isempty"@ {
        Some(Choice::Empty(false))
    } else if n == 1 && (name == "isnotempty"@ || name == "notempty"@) {
        Some(Choice::Empty(true))
    } else if n == 1 && name == "isnull"@ {
        Some(Choice::Null(false))
    } else if n == 1 && (name == "isnotnull"@ || name == "notnull"@) {
        Some(Choice::Null(true))
    } else if n == 3 && (name == "iff"@ || name == "iif"@) {
        Some(Choice::Case)
    } else if n >= 3 && n % 2 == 1 && name == "case"@ {
        Some(Choice::Case)
    } else if n >= 2 && name == "coalesce"@ {
        Some(Choice::Coalesce)
    } else {
        None
    }
}

/// Whether an expression names a column of the row.
pub(in crate::kql) open spec fn names_a_column(q: Asked, of: Expr) -> bool {
    of.says matches Says::Name(name) && found(q.columns, name.text@) is Some
}

/// What each of some values comes to.
pub(in crate::kql) open spec fn values_said(q: Asked, of: Seq<Expr>) -> Seq<Comes> {
    of.map_values(|one: Expr| meaning::value(q, one))
}

/// The type of each.
pub(in crate::kql) open spec fn types_said(q: Asked, of: Seq<Expr>) -> Seq<Type> {
    of.map_values(|one: Expr| type_of(q, one))
}

/// Whether a value of one type stays what it is as a choice's type, or is made its text where
/// the choice is of texts.
pub(in crate::kql) open spec fn stays(from: Type, to: Type, as_text: bool) -> bool {
    ||| from == to
    ||| loose(to)
    ||| from == Type::Int && to == Type::Long
    ||| loose(from) && (number_type(to) || to == Type::Bool || to == Type::Time || to == Type::Span)
    ||| as_text && to == Type::Str
}

/// Whether the values of a choice are some texts and some `dynamic` values.
pub(in crate::kql) open spec fn is_texts(types: Seq<Type>) -> bool {
    has_of(types, Type::Str) && has_of(types, Type::Dyn)
}

/// The type of a choice of values of these types, as a lowering has it.
pub(in crate::kql) open spec fn chosen_type(types: Seq<Type>) -> Type {
    if is_texts(types) {
        Type::Str
    } else {
        any_type(types)
    }
}

/// How many conditions a `case` of so many arguments has.
pub(in crate::kql) open spec fn conditions(n: nat) -> nat {
    (n / 2) as nat
}

/// The number of the argument that is a value of `case`: the last has no condition.
pub(in crate::kql) open spec fn value_at(n: nat, i: int) -> int {
    if i < conditions(n) {
        2 * i + 1
    } else {
        n - 1
    }
}

/// The values of a `case`, of all its arguments.
pub(in crate::kql) open spec fn picked<T>(all: Seq<T>) -> Seq<T> {
    Seq::new(conditions(all.len()) + 1, |i: int| all[value_at(all.len(), i)])
}

/// The conditions of a `case`.
pub(in crate::kql) open spec fn asked_first<T>(all: Seq<T>) -> Seq<T> {
    Seq::new(conditions(all.len()), |i: int| all[2 * i])
}

/// Whether the proof covers a `case` of these: each condition is a `bool`, as Kusto asks, and
/// each value stays what it is as the type of all, or is a `dynamic` value beside a text.
pub(in crate::kql) open spec fn fits_case(q: Asked, of: Seq<Expr>) -> bool {
    let whens = asked_first(of);
    let types = types_said(q, picked(of));
    let to = case_type(types_said(q, of));
    &&& of.len() >= 3 && of.len() % 2 == 1
    &&& forall|i: int| 0 <= i < whens.len() ==> type_of(q, #[trigger] whens[i]) == Type::Bool
    &&& chosen_type(types) == to
    &&& forall|i: int|
        0 <= i < types.len() ==> stays(
            #[trigger] types[i],
            to,
            types[i] == Type::Dyn && is_texts(types),
        )
    &&& is_texts(types) ==> settles_no_loose(q, picked(of))
}

/// A condition of a `case` that the proof covers is a `bool`.
pub(in crate::kql) proof fn lemma_a_condition(q: Asked, of: Seq<Expr>, i: int)
    requires
        fits_case(q, of),
        0 <= i,
        2 * i + 1 < of.len(),
    ensures
        type_of(q, of[2 * i]) == Type::Bool,
{
    assert(asked_first(of)[i] == of[2 * i]);
}

/// Whether the query settles none of the values that may be of several types.
pub(in crate::kql) open spec fn settles_no_loose(q: Asked, of: Seq<Expr>) -> bool {
    forall|i: int|
        0 <= i < of.len() && loose(type_of(q, #[trigger] of[i])) ==> constant(q, of[i]) is None
}

/// Whether the proof covers a `coalesce` of these. A `string` is to be there and a value of
/// another type no text of nothing, as Kusto has them and a row should.
pub(in crate::kql) open spec fn fits_coalesce(q: Asked, of: Seq<Expr>) -> bool {
    let types = types_said(q, of);
    let to = any_type(types);
    let mixed = is_mixed(types, to);
    &&& of.len() >= 2
    &&& forall|i: int| 0 <= i < types.len() ==> stays(#[trigger] types[i], to, loose(types[i]))
    &&& to == Type::Str ==> settles_no_loose(q, of)
    &&& !mixed && to == Type::Str ==> none_missing(values_said(q, of))
    &&& !mixed && to != Type::Str ==> none_empty(values_said(q, of))
}

/// Whether the proof covers such a call of these values, each of which it covers. Of a
/// `string` that is computed, `isnull` is left out: a module reads it for nothing.
pub(in crate::kql) open spec fn fits_choice(q: Asked, choice: Choice, of: Seq<Expr>) -> bool {
    match choice {
        Choice::Empty(_) => of.len() == 1,
        Choice::Null(_) => of.len() == 1 && (type_of(q, of[0]) == Type::Str ==> names_a_column(
            q,
            of[0],
        ) || constant(q, of[0]) is Some),
        Choice::Case => fits_case(q, of),
        Choice::Coalesce => fits_coalesce(q, of),
    }
}

/// Whether the proof covers a call of this name with these values.
#[verifier::opaque_outside_module]
pub(in crate::kql) open spec fn is_chosen(q: Asked, name: Text, of: Seq<Expr>) -> bool {
    choice_named(name, of.len()) matches Some(choice) && fits_choice(q, choice, of)
}

/// Whether such a call is a test.
pub(in crate::kql) open spec fn is_asking(choice: Choice) -> bool {
    choice is Empty || choice is Null
}

/// What such a call comes to as a test, where it is one.
pub(in crate::kql) open spec fn choice_may(q: Asked, choice: Choice, of: Seq<Expr>) -> May {
    let (a, ty) = (meaning::value(q, of[0]), type_of(q, of[0]));
    match choice {
        Choice::Empty(negated) => empty_may(q, a, ty, negated),
        Choice::Null(negated) => null_may(q, a, ty, negated),
        _ => arbitrary(),
    }
}

/// The type of one that is a value.
pub(in crate::kql) open spec fn choice_type(q: Asked, choice: Choice, of: Seq<Expr>) -> Type {
    if choice is Case {
        case_type(types_said(q, of))
    } else {
        any_type(types_said(q, of))
    }
}

/// What one comes to that is a value.
pub(in crate::kql) open spec fn choice_value(q: Asked, choice: Choice, of: Seq<Expr>) -> Comes {
    let (args, types) = (values_said(q, of), types_said(q, of));
    let to = choice_type(q, choice, of);
    if choice is Case {
        case_from(q, args, types, to, 0)
    } else {
        first_of(arguments_taken(q, args, types, to))
    }
}

/// What the first of some values that is there comes to.
pub(in crate::kql) open spec fn first_of(args: Seq<Comes>) -> Comes {
    of_all(args, |v: Seq<Value>| first_present(v))
}

/// Whether what a walk made is what is meant by such a call.
pub(in crate::kql) open spec fn made_choice(
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
    choice: Choice,
    of: Seq<Expr>,
) -> bool {
    match r {
        Expressed::Test(p) => is_asking(choice) && may_be(w, p, at, choice_may(q, choice, of)),
        Expressed::Value(t, ty) => !is_asking(choice) && ty == choice_type(q, choice, of)
            && no_constant(t.formal()) && worth_any(w, t, at, choice_value(q, choice, of)),
    }
}

/// What the functions here are called is no conversion, no window and no `parse_json`.
proof fn lemma_apart(name: Text, n: nat)
    requires
        choice_named(name, n) is Some,
    ensures
        meaning::calls::conversion_target(name) is None,
        !meaning::calls::is_parse_json(name),
        !meaning::calls::is_window(name),
        !super::told_calls::is_a_row(name),
        name != "abs"@ && name != "round"@ && name != "split"@ && name != "extract_all"@ && name
            != "extractall"@ && name != "bag_pack"@ && name != "pack"@ && name != "pack_dictionary"@
            && name != "pack_array"@ && name != "range"@ && name != "array_slice"@,
        name != "strcat"@ && name != "strcat_delim"@ && name != "substring"@ && name
            != "replace_string"@ && name != "replace"@ && name != "replace_regex"@ && name
            != "trim"@ && name != "trim_start"@ && name != "trim_end"@ && name != "format_datetime"@
            && name != "extract"@ && name != "extract_json"@ && name != "extractjson"@,
{
    letters!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"
        "todatetime" "totimespan" "totime" "toguid" "parse_json" "todynamic" "parsejson" "prev"
        "next" "row_number" "row_cumsum" "abs" "round" "split" "extract_all" "extractall"
        "bag_pack" "pack" "pack_dictionary" "pack_array" "range" "array_slice" "strcat"
        "strcat_delim" "substring" "replace_string" "replace" "replace_regex" "trim"
        "trim_start" "trim_end" "format_datetime" "extract" "extract_json" "extractjson"
        "isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case"
        "coalesce"];
    assert(super::calls::is_named(super::calls::Known::Iff, "iff"@));
    assert(super::calls::is_named(super::calls::Known::Iff, "iif"@));
    assert(super::calls::is_named(super::calls::Known::Case, "case"@));
    assert(super::calls::is_named(super::calls::Known::Coalesce, "coalesce"@));
    assert(super::calls::is_named(super::calls::Known::IsEmpty(false), "isempty"@));
    assert(super::calls::is_named(super::calls::Known::IsEmpty(true), "isnotempty"@));
    assert(super::calls::is_named(super::calls::Known::IsEmpty(true), "notempty"@));
    assert(super::calls::is_named(super::calls::Known::IsNull(false), "isnull"@));
    assert(super::calls::is_named(super::calls::Known::IsNull(true), "isnotnull"@));
    assert(super::calls::is_named(super::calls::Known::IsNull(true), "notnull"@));
}

/// A call that is chosen is none that is told.
pub(in crate::kql) proof fn lemma_chosen_apart(q: Asked, name: Text, of: Seq<Expr>)
    requires
        is_chosen(q, name, of),
    ensures
        meaning::calls::conversion_target(name) is None,
        !super::told_calls::is_a_row(name),
        choice_named(name, of.len()) is Some,
        !meaning::calls::is_parse_json(name),
{
    lemma_apart(name, of.len());
}

/// A call that is chosen is none of the functions of times.
pub(in crate::kql) proof fn lemma_chosen_untimed(name: Text, args: Seq<super::tree::Argument>)
    requires
        choice_named(name, args.len()) is Some,
    ensures
        super::told_times::timed_by(name, args) is None,
{
    letters!["isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case"
        "coalesce" "now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart"];
}

/// What the proof covers of a call that asks of a value.
pub(in crate::kql) proof fn lemma_a_choice_fits(
    q: Asked,
    name: Text,
    of: Seq<Expr>,
    choice: Choice,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    requires
        choice_named(name, of.len()) == Some(choice),
        super::told_calls::is_told(q.rows, name, types) || is_chosen(q, name, of),
    ensures
        fits_choice(q, choice, of),
{
    lemma_apart(name, of.len());
    super::told_calls::lemma_told_name(q.rows, name, types);
}

/// What KQL means by a call that asks of a value: the truth values of its test.
pub(in crate::kql) proof fn lemma_asks(
    q: Asked,
    name: Text,
    choice: Choice,
    of: Seq<Expr>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        choice_named(name, of.len()) == Some(choice),
        consts.len() == of.len(),
        is_asking(choice),
    ensures
        !meaning::calls::is_parse_json(name),
        !meaning::calls::is_window(name),
        builtin_type(q.rows, name, types_said(q, of), consts[0], typed, q.columns) == Type::Bool,
        forall|f: Fate<Value>| #[trigger]
            told_value(choice_may(q, choice, of))(f) ==> builtin(
                q,
                name,
                values_said(q, of),
                types_said(q, of),
                consts,
                written,
                typed,
            )(f),
{
    lemma_apart(name, of.len());
    let (a, ty) = (meaning::value(q, of[0]), type_of(q, of[0]));
    assert(values_said(q, of)[0] == a);
    assert(types_said(q, of)[0] == ty);
    letters!["isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case"
        "coalesce" "not"];
    let plain = match choice {
        Choice::Empty(_) => told_truth(empty_of(q, a, ty)),
        _ => told_truth(null_of(q, a, ty)),
    };
    let more = builtin(q, name, values_said(q, of), types_said(q, of), consts, written, typed);
    assert forall|f: Fate<Value>| #[trigger] told_value(choice_may(q, choice, of))(f) implies more(
        f,
    ) by {
        match choice {
            Choice::Empty(true) | Choice::Null(true) => lemma_denied(plain, f),
            _ => {},
        }
    }
}

/// What KQL means by a call that chooses a value.
pub(in crate::kql) proof fn lemma_chooses(
    q: Asked,
    name: Text,
    choice: Choice,
    of: Seq<Expr>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        choice_named(name, of.len()) == Some(choice),
        consts.len() == of.len(),
        !is_asking(choice),
    ensures
        !meaning::calls::is_parse_json(name),
        !meaning::calls::is_window(name),
        builtin_type(q.rows, name, types_said(q, of), consts[0], typed, q.columns) == choice_type(
            q,
            choice,
            of,
        ),
        builtin(q, name, values_said(q, of), types_said(q, of), consts, written, typed)
            == choice_value(q, choice, of),
{
    lemma_apart(name, of.len());
    letters!["isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case"
        "coalesce" "not"];
    let (args, types) = (values_said(q, of), types_said(q, of));
    if of.len() == 3 {
        reveal_with_fuel(case_type, 2);
        assert(types.skip(2).last() == types[2]);
    }
    if choice is Coalesce {
        let to = any_type(types);
        assert(Seq::new(args.len(), |i: int| taken(q, args[i], types[i], to)) =~= arguments_taken(
            q,
            args,
            types,
            to,
        ));
    }
}

// ------------------------------------------------------------------ iff and case
/// A value of a choice as a lowering takes it: a `dynamic` beside a text as its text.
pub(in crate::kql) open spec fn said_at(
    q: Asked,
    vals: Seq<Comes>,
    types: Seq<Type>,
    i: int,
) -> Comes {
    if is_texts(types) && types[i] == Type::Dyn {
        converted(q, vals[i], Type::Dyn, Type::Str)
    } else {
        vals[i]
    }
}

/// The cases of a choice, by what each condition and each value comes to.
pub(in crate::kql) open spec fn said_cases(
    q: Asked,
    whens: Seq<May>,
    vals: Seq<Comes>,
    types: Seq<Type>,
) -> Seq<(May, Comes)> {
    Seq::new(whens.len(), |i: int| (whens[i], said_at(q, vals, types, i)))
}

/// Whether the cases and the last value come to these.
pub(in crate::kql) open spec fn cases_worth(
    w: World,
    at: Scope,
    cases: Seq<(Predicate, Term)>,
    other: Term,
    whens: Seq<May>,
    vals: Seq<Comes>,
) -> bool {
    &&& whens.len() == cases.len()
    &&& vals.len() == cases.len() + 1
    &&& forall|i: int|
        0 <= i < cases.len() ==> may_be(w, (#[trigger] cases[i]).0, at, whens[i]) && worth_any(
            w,
            cases[i].1,
            at,
            vals[i],
        )
    &&& worth_any(w, other, at, vals[cases.len() as int])
}

/// Whether none of the `dynamic` values among them is a constant.
pub(in crate::kql) open spec fn texts_unsettled(
    cases: Seq<(Predicate, Term)>,
    other: Term,
    types: Seq<Type>,
) -> bool {
    &&& forall|i: int|
        0 <= i < cases.len() && types[i] == Type::Dyn ==> constant_in(
            (#[trigger] cases[i]).1,
        ) is None
    &&& types[cases.len() as int] == Type::Dyn ==> constant_in(other) is None
}

/// A value that stays is one that the meaning takes.
proof fn lemma_stays(q: Asked, a: Comes, from: Type, to: Type)
    requires
        stays(from, to, false),
    ensures
        forall|f: Fate<Value>| #[trigger] a(f) ==> taken(q, a, from, to)(f),
{
}

/// The first true condition on, KQL's `case` gives what the cases choose.
proof fn lemma_case_from(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    to: Type,
    cases: Seq<(May, Comes)>,
    last: Comes,
    j: nat,
    f: Fate<Value>,
)
    requires
        args.len() == types.len() == 2 * cases.len() + 1,
        j <= cases.len(),
        forall|i: int| 0 <= i < cases.len() ==> #[trigger] types[2 * i] == Type::Bool,
        forall|i: int, t: Fate<Truth>|
            0 <= i < cases.len() && #[trigger] cases[i].0(t) ==> told_truth(args[2 * i])(t),
        forall|i: int, g: Fate<Value>|
            0 <= i < cases.len() && #[trigger] cases[i].1(g) ==> taken(
                q,
                args[2 * i + 1],
                types[2 * i + 1],
                to,
            )(g),
        forall|g: Fate<Value>| #[trigger] last(g) ==> taken(q, args.last(), types.last(), to)(g),
        chooses(cases.skip(j as int), Some(last), f),
    ensures
        case_from(q, args, types, to, 2 * j)(f),
    decreases cases.len() - j,
{
    let left = cases.skip(j as int);
    if j < cases.len() {
        let (when, then) = left[0];
        let i = j as int;
        assert(left[0] == cases[i]);
        assert(left.drop_first() =~= cases.skip(i + 1));
        assert(types[2 * i] == Type::Bool);
        let given = args[2 * i];
        assert(converted(q, given, types[2 * i], Type::Bool) == given);
        let rest = case_from(q, args, types, to, 2 * j + 2);
        if f matches Err(stop) && when(Err(stop)) {
            let t = Err::<Truth, opentide_semantics::env::Stop>(f->Err_0);
            assert(cases[i].0(t));
            let g = choose|g: Fate<Value>| #[trigger] given(g) && t == as_truth(g);
            assert(given(g) && g == f);
        } else if when(Ok(Truth::True)) && then(f) {
            let t = Ok::<Truth, opentide_semantics::env::Stop>(Truth::True);
            assert(cases[i].0(t));
            let g = choose|g: Fate<Value>| #[trigger] given(g) && t == as_truth(g);
            assert(given(g) && is_true(g->Ok_0));
            assert(cases[i].1(f));
        } else {
            lemma_case_from(q, args, types, to, cases, last, (j + 1) as nat, f);
            assert(rest(f));
            let t = if when(Ok(Truth::False)) {
                Ok::<Truth, opentide_semantics::env::Stop>(Truth::False)
            } else {
                Ok::<Truth, opentide_semantics::env::Stop>(Truth::Unknown)
            };
            assert(cases[i].0(t));
            let g = choose|g: Fate<Value>| #[trigger] given(g) && t == as_truth(g);
            assert(given(g) && !is_true(g->Ok_0));
        }
    } else {
        assert(left.len() == 0);
        assert(last(f));
    }
}

/// What a condition comes to as a test is what its value holds.
proof fn lemma_condition(q: Asked, e: Expr)
    requires
        type_of(q, e) == Type::Bool,
    ensures
        forall|t: Fate<Truth>| #[trigger]
            meaning::test(q, e)(t) ==> told_truth(meaning::value(q, e))(t),
{
    broadcast use lemma_truth_again;

    let (may, value) = (meaning::test(q, e), meaning::value(q, e));
    assert forall|t: Fate<Truth>| #[trigger] may(t) implies told_truth(value)(t) by {
        if meaning::is_test(e) {
            assert(value(as_value(t)));
            assert(as_truth(as_value(t)) == t);
        }
    }
}

/// The tests of the conditions of a `case`.
pub(in crate::kql) open spec fn tests_said(q: Asked, of: Seq<Expr>) -> Seq<May> {
    of.map_values(|one: Expr| meaning::test(q, one))
}

/// What a lowering chooses from the arguments of a `case`.
pub(in crate::kql) open spec fn case_said(q: Asked, of: Seq<Expr>) -> Comes {
    let (vals, types) = (values_said(q, picked(of)), types_said(q, picked(of)));
    let whens = tests_said(q, asked_first(of));
    chosen(said_cases(q, whens, vals, types), Some(said_at(q, vals, types, whens.len() as int)))
}

/// What the cases choose is what KQL means by a `case`.
pub(in crate::kql) proof fn lemma_cases_mean(q: Asked, of: Seq<Expr>)
    requires
        fits_case(q, of),
    ensures
        forall|f: Fate<Value>| #[trigger]
            case_said(q, of)(f) ==> choice_value(q, Choice::Case, of)(f),
{
    let (args, all) = (values_said(q, of), types_said(q, of));
    let (vals, types) = (values_said(q, picked(of)), types_said(q, picked(of)));
    let whens = tests_said(q, asked_first(of));
    let cases = said_cases(q, whens, vals, types);
    let last = said_at(q, vals, types, whens.len() as int);
    let to = case_type(all);
    assert forall|i: int| 0 <= i < cases.len() implies #[trigger] all[2 * i] == Type::Bool by {
        assert(type_of(q, asked_first(of)[i]) == Type::Bool);
    }
    assert forall|i: int, t: Fate<Truth>|
        0 <= i < cases.len() && #[trigger] cases[i].0(t) implies told_truth(args[2 * i])(t) by {
        let one = asked_first(of)[i];
        assert(type_of(q, one) == Type::Bool);
        lemma_condition(q, one);
        assert(whens[i] == meaning::test(q, one));
    }
    assert forall|i: int, g: Fate<Value>|
        0 <= i < cases.len() && #[trigger] cases[i].1(g) implies taken(
        q,
        args[2 * i + 1],
        all[2 * i + 1],
        to,
    )(g) by {
        lemma_said_taken(q, of, i, g);
    }
    assert forall|g: Fate<Value>| #[trigger] last(g) implies taken(q, args.last(), all.last(), to)(
        g,
    ) by {
        lemma_said_taken(q, of, whens.len() as int, g);
    }
    assert(case_said(q, of) == chosen(cases, Some(last)));
    assert forall|f: Fate<Value>| #[trigger] case_said(q, of)(f) implies choice_value(
        q,
        Choice::Case,
        of,
    )(f) by {
        assert(cases.skip(0) =~= cases);
        lemma_case_from(q, args, all, to, cases, last, 0, f);
    }
}

/// A value of a `case` as a lowering takes it is as the meaning does.
proof fn lemma_said_taken(q: Asked, of: Seq<Expr>, i: int, g: Fate<Value>)
    requires
        fits_case(q, of),
        0 <= i <= conditions(of.len()),
        said_at(q, values_said(q, picked(of)), types_said(q, picked(of)), i)(g),
    ensures
        ({
            let k = value_at(of.len(), i);
            taken(q, values_said(q, of)[k], types_said(q, of)[k], case_type(types_said(q, of)))(g)
        }),
{
    let types = types_said(q, picked(of));
    let k = value_at(of.len(), i);
    assert(types[i] == types_said(q, of)[k]);
    assert(values_said(q, picked(of))[i] == values_said(q, of)[k]);
    let to = case_type(types_said(q, of));
    assert(stays(types[i], to, types[i] == Type::Dyn && is_texts(types)));
    if !(is_texts(types) && types[i] == Type::Dyn) {
        lemma_stays(q, values_said(q, of)[k], types[i], to);
    }
}

// ------------------------------------------------------------------ coalesce
/// A value of `coalesce` as a lowering takes it: where the choice is a text, one that may be
/// of several types as its text.
pub(in crate::kql) open spec fn said_args(
    q: Asked,
    may: Seq<Comes>,
    types: Seq<Type>,
    to: Type,
) -> Seq<Comes> {
    Seq::new(
        may.len(),
        |i: int|
            if to == Type::Str && loose(types[i]) {
                converted(q, may[i], types[i], Type::Str)
            } else {
                may[i]
            },
    )
}

/// More of each value is more of the first that is there.
pub(in crate::kql) proof fn lemma_first_wider(a: Seq<Comes>, b: Seq<Comes>)
    requires
        a.len() == b.len(),
        forall|i: int, f: Fate<Value>| 0 <= i < a.len() && #[trigger] a[i](f) ==> b[i](f),
    ensures
        forall|f: Fate<Value>| #[trigger] first_of(a)(f) ==> first_of(b)(f),
{
    let make = |v: Seq<Value>| Ok::<Value, opentide_semantics::env::Stop>(first_present(v));
    assert forall|f: Fate<Value>| #[trigger] first_of(a)(f) implies first_of(b)(f) by {
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(a, fates) && f == match in_order(fates) {
                Ok(values) => Ok(first_present(values)),
                Err(stop) => Err(stop),
            };
        assert(drawn(b, fates)) by {
            assert forall|i: int| 0 <= i < b.len() implies b[i](#[trigger] fates[i]) by {
                assert(a[i](fates[i]));
            }
        }
    }
}

/// What `coalesce` is given is what the meaning takes, where the proof covers it.
pub(in crate::kql) proof fn lemma_coalesce_taken(q: Asked, of: Seq<Expr>)
    requires
        fits_coalesce(q, of),
    ensures
        ({
            let (args, types) = (values_said(q, of), types_said(q, of));
            let to = any_type(types);
            &&& !is_mixed(types, to) ==> as_they_are(q, args, types, to)
            &&& forall|f: Fate<Value>| #[trigger]
                first_of(said_args(q, args, types, to))(f) ==> choice_value(
                    q,
                    Choice::Coalesce,
                    of,
                )(f)
        }),
{
    let (args, types) = (values_said(q, of), types_said(q, of));
    let to = any_type(types);
    let (said, more) = (said_args(q, args, types, to), arguments_taken(q, args, types, to));
    assert forall|i: int, f: Fate<Value>|
        0 <= i < said.len() && #[trigger] said[i](f) implies more[i](f) by {
        assert(stays(types[i], to, loose(types[i])));
        if !(to == Type::Str && loose(types[i])) {
            lemma_stays(q, args[i], types[i], to);
        }
    }
    lemma_first_wider(said, more);
    if !is_mixed(types, to) {
        assert forall|i: int, f: Fate<Value>|
            0 <= i < args.len() && #[trigger] args[i](f) implies taken(q, args[i], types[i], to)(
            f,
        ) by {
            assert(stays(types[i], to, loose(types[i])));
            assert(types[i] != Type::Dyn && types[i] != Type::Unknown);
            lemma_stays(q, args[i], types[i], to);
        }
    }
}

// ------------------------------------------------------------------ what is covered is met
/// `name(of…)`, a function of KQL.
pub(in crate::kql) open spec fn is_call(e: Expr, name: Text, of: Seq<Expr>) -> bool {
    e.says matches Says::Call(c) && c.name@ == name && meaning::own_function(c) is None
        && c.args@.len() == of.len() && forall|i: int|
        0 <= i < of.len() ==> #[trigger] c.args@[i] == Argument::Of(of[i])
}

/// A column of a type, whose name needs no other in a module.
pub(in crate::kql) open spec fn is_column(q: Asked, e: Expr, ty: Type) -> bool {
    e.says matches Says::Name(name) && found(q.columns, name.text@) == Some(ty) && doubled(
        name.text@,
    ) == name.text@ && (ty == Type::Str ==> q.names.contains(name.text@))
}

/// A literal.
pub(in crate::kql) open spec fn is_literal(e: Expr, c: Constant, ty: Type) -> bool {
    e.says matches Says::Literal(of) && of.value == Some((c, ty)) && crate::told::value_in(
        c,
    ) is Some
}

/// A call of these names is covered where its values fit.
proof fn lemma_is_covered(q: Asked, e: Expr, name: Text, of: Seq<Expr>)
    requires
        q.group is None,
        is_call(e, name, of),
        forall|i: int| 0 <= i < of.len() ==> covered(q, #[trigger] of[i]),
        is_chosen(q, name, of),
    ensures
        covered(q, e),
{
    if let Says::Call(c) = e.says {
        assert(values_of(c.args@) =~= of);
        assert forall|i: int| 0 <= i < c.args@.len() implies (
        #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)) by {
            assert(covered(q, of[i]));
        }
    }
}

/// `not(b)` as a value: `x = not(b)`.
proof fn check_not(q: Asked, e: Expr, b: Expr)
    requires
        q.group is None,
        e.says matches Says::Not(c) && c.args@ == seq![Argument::Of(b)],
        is_column(q, b, Type::Bool),
    ensures
        covered(q, e),
        type_of(q, e) == Type::Bool,
        meaning::value(q, e) == told_value(not_of(meaning::test(q, b))),
{
    assert(covered(q, b));
    assert(super::frame::holds(q, b));
    reveal_with_fuel(meaning::value, 2);
    assert(meaning::value(q, e) =~= told_value(not_of(meaning::test(q, b))));
}

/// `isempty(s)` and `isnotnull(s)` of a `string`, and `isnull(d)` of a `dynamic`.
proof fn check_asks(q: Asked, e: Expr, f: Expr, g: Expr, s: Expr, d: Expr)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        is_column(q, d, Type::Dyn),
        is_call(e, "isempty"@, seq![s]),
        is_call(f, "isnotnull"@, seq![s]),
        is_call(g, "isnull"@, seq![d]),
    ensures
        covered(q, e) && covered(q, f) && covered(q, g),
{
    letters!["isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull"];
    lemma_is_covered(q, e, "isempty"@, seq![s]);
    lemma_is_covered(q, f, "isnotnull"@, seq![s]);
    lemma_is_covered(q, g, "isnull"@, seq![d]);
}

/// The type of a call that asks of a value.
proof fn lemma_asks_a_bool(q: Asked, e: Expr, name: Text, of: Seq<Expr>, choice: Choice)
    requires
        q.group is None,
        is_call(e, name, of),
        choice_named(name, of.len()) == Some(choice),
        is_asking(choice),
    ensures
        type_of(q, e) == Type::Bool,
{
    if let Says::Call(c) = e.says {
        assert(values_of(c.args@) =~= of);
        assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] c.args@[i] is Of by {
            assert(c.args@[i] == Argument::Of(of[i]));
        }
        super::frame::lemma_choice_means(q, e, c, choice);
    }
}

/// `iff(isempty(s), n, 5)`, whose condition is such a call.
proof fn check_iff(q: Asked, e: Expr, asks: Expr, s: Expr, n: Expr, five: Expr)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        is_column(q, n, Type::Int),
        is_literal(five, Constant::Int(5), Type::Long),
        is_call(asks, "isempty"@, seq![s]),
        is_call(e, "iff"@, seq![asks, n, five]),
    ensures
        covered(q, e),
{
    assert(covered(q, s) && covered(q, n) && covered(q, five));
    lemma_is_covered(q, asks, "isempty"@, seq![s]);
    lemma_asks_a_bool(q, asks, "isempty"@, seq![s], Choice::Empty(false));
    lemma_an_iff(q, e, asks, n, five);
}

/// `iff(b, "a", d)`: a text or the text of a `dynamic`.
proof fn check_iff_of_texts(q: Asked, e: Expr, b: Expr, a: Expr, d: Expr, text: Constant)
    requires
        q.group is None,
        is_column(q, b, Type::Bool),
        is_column(q, d, Type::Dyn),
        is_literal(a, text, Type::Str),
        is_call(e, "iff"@, seq![b, a, d]),
    ensures
        covered(q, e),
{
    assert(covered(q, b) && covered(q, a) && covered(q, d));
    lemma_an_iff(q, e, b, a, d);
}

/// Two such values are those of a choice that is told.
#[verifier::spinoff_prover]
proof fn lemma_iff_is_chosen(q: Asked, b: Expr, x: Expr, y: Expr)
    requires
        type_of(q, b) == Type::Bool,
        fits_two(type_of(q, x), type_of(q, y)),
        type_of(q, y) == Type::Dyn ==> constant(q, y) is None,
    ensures
        is_chosen(q, "iff"@, seq![b, x, y]),
{
    lemma_two_fit(q, b, x, y);
}

/// `iff` of a `bool` and two values, of a kind or one a `dynamic` beside a text.
proof fn lemma_an_iff(q: Asked, e: Expr, b: Expr, x: Expr, y: Expr)
    requires
        q.group is None,
        is_call(e, "iff"@, seq![b, x, y]),
        covered(q, b) && covered(q, x) && covered(q, y),
        type_of(q, b) == Type::Bool,
        fits_two(type_of(q, x), type_of(q, y)),
        type_of(q, y) == Type::Dyn ==> constant(q, y) is None,
    ensures
        covered(q, e),
{
    let of = seq![b, x, y];
    lemma_iff_is_chosen(q, b, x, y);
    assert forall|i: int| 0 <= i < of.len() implies covered(q, #[trigger] of[i]) by {
        assert(of[i] == b || of[i] == x || of[i] == y);
    }
    lemma_is_covered(q, e, "iff"@, of);
}

/// Whether two types are those of a choice that is plain to read.
spec fn fits_two(s: Type, t: Type) -> bool {
    s == t || (s == Type::Int && t == Type::Long) || (s == Type::Str && t == Type::Dyn)
}

/// A `bool` and two values of such types fit.
proof fn lemma_two_fit(q: Asked, b: Expr, x: Expr, y: Expr)
    requires
        type_of(q, b) == Type::Bool,
        fits_two(type_of(q, x), type_of(q, y)),
        type_of(q, y) == Type::Dyn ==> constant(q, y) is None,
    ensures
        fits_case(q, seq![b, x, y]),
{
    let of = seq![b, x, y];
    let (s, t) = (type_of(q, x), type_of(q, y));
    let types = types_said(q, picked(of));
    reveal_with_fuel(any_type, 3);
    reveal_with_fuel(case_type, 2);
    assert(picked(of) =~= seq![x, y]);
    assert(types =~= seq![s, t]);
    assert(types.drop_last() =~= seq![s]);
    assert(asked_first(of) =~= seq![b]);
    assert(types_said(q, of).skip(2) =~= seq![t]);
    assert(types[0] == s && types[1] == t);
}

/// What two types of a `long` come to, and those of `case(bool, long, bool, long, long)`.
proof fn lemma_case_types()
    ensures
        any_type(seq![Type::Long, Type::Long, Type::Long]) == Type::Long,
        case_type(seq![Type::Bool, Type::Long, Type::Bool, Type::Long, Type::Long]) == Type::Long,
{
    reveal_with_fuel(any_type, 4);
    reveal_with_fuel(case_type, 3);
    let three = seq![Type::Long, Type::Long, Type::Long];
    assert(three.drop_last() =~= seq![Type::Long, Type::Long]);
    assert(three.drop_last().drop_last() =~= seq![Type::Long]);
    let all = seq![Type::Bool, Type::Long, Type::Bool, Type::Long, Type::Long];
    assert(all.skip(2) =~= seq![Type::Bool, Type::Long, Type::Long]);
    assert(all.skip(2).skip(2) =~= seq![Type::Long]);
}

/// `case(b, n, b, n, n)` of a `long`.
proof fn check_case(q: Asked, e: Expr, b: Expr, n: Expr)
    requires
        q.group is None,
        is_column(q, b, Type::Bool),
        is_column(q, n, Type::Long),
        is_call(e, "case"@, seq![b, n, b, n, n]),
    ensures
        covered(q, e),
{
    let of = seq![b, n, b, n, n];
    letters!["case" "iff" "iif"];
    lemma_case_types();
    assert(picked(of) =~= seq![n, n, n]);
    assert(types_said(q, picked(of)) =~= seq![Type::Long, Type::Long, Type::Long]);
    assert(types_said(q, of) =~= seq![Type::Bool, Type::Long, Type::Bool, Type::Long, Type::Long]);
    assert(asked_first(of) =~= seq![b, b]);
    assert(fits_case(q, of));
    lemma_is_covered(q, e, "case"@, of);
}

/// `coalesce(n, 5)` of a `long` that is there or null.
proof fn check_coalesce(q: Asked, e: Expr, n: Expr, five: Expr)
    requires
        q.group is None,
        is_column(q, n, Type::Long),
        is_literal(five, Constant::Int(5), Type::Long),
        forall|v: Value| #[trigger] meaning::value(q, n)(Ok(v)) ==> v is Int || v is Missing,
        is_call(e, "coalesce"@, seq![n, five]),
    ensures
        covered(q, e),
{
    letters!["case" "iff" "iif" "coalesce"];
    reveal_with_fuel(any_type, 3);
    let of = seq![n, five];
    let types = types_said(q, of);
    assert(types =~= seq![Type::Long, Type::Long]);
    assert(types.drop_last() =~= seq![Type::Long]);
    let said = values_said(q, of);
    assert(meaning::value(q, five) == crate::told::outcomes::just(Value::Int(5)));
    assert forall|i: int, f: Fate<Value>| 0 <= i < said.len() && #[trigger] said[i](f) implies (
    f matches Ok(v) ==> v != Value::Str(Seq::empty())) by {
        if let Ok(v) = f {
            assert(said[i] == meaning::value(q, of[i]));
        }
    }
    lemma_is_covered(q, e, "coalesce"@, of);
}

/// `coalesce(s, d)` of a `string` and a `dynamic`.
proof fn check_coalesce_of_texts(q: Asked, e: Expr, s: Expr, d: Expr)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        is_column(q, d, Type::Dyn),
        is_call(e, "coalesce"@, seq![s, d]),
    ensures
        covered(q, e),
{
    letters!["case" "iff" "iif" "coalesce"];
    reveal_with_fuel(any_type, 3);
    let of = seq![s, d];
    let types = types_said(q, of);
    assert(types =~= seq![Type::Str, Type::Dyn]);
    assert(types.drop_last() =~= seq![Type::Str]);
    assert(types[1] == Type::Dyn);
    lemma_is_covered(q, e, "coalesce"@, of);
}

} // verus!
